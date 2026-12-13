module

public import ListDecoding.BlockScheduleBits
public import ListDecoding.FiniteParameters
public import ListDecoding.ScoreResourceBounds
public import ListDecoding.TailPadding

/-! Bit-size bounds for the actual public block tolerances and scalar request fields. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem ceilPowerRoot_castBits (power : ℕ) (value : ℚ) (hp : 0 < power) :
    scoreRatBits (ceilPowerRoot power value : ℚ) ≤ 2 * scoreRatBits value + 6 := by
  by_cases hv : 0 < value
  · let u := ⌈value⌉₊
    have hu : (1 : ℕ) ≤ u := Nat.ceil_pos.mpr hv
    have hval : value ≤ (u : ℚ) := Nat.le_ceil _
    have hu' : (1 : ℚ) ≤ u := by exact_mod_cast hu
    have hRoot : ceilPowerRoot power value ≤ u := by
      apply le_of_not_gt
      intro hh
      have hbad := (ceilPowerRoot_spec hp hv).2 u hh
      exact (not_lt_of_ge (hval.trans (le_self_pow₀ hu' hp.ne'))) hbad
    have hceil : u ≤ 2 ^ scoreRatBits value :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (scoreClogQ_le_ratBits value)
    have hsize : (ceilPowerRoot power value).size ≤ scoreRatBits value + 1 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      have h := hRoot.trans hceil
      have hpos : 0 < 2 ^ scoreRatBits value := by positivity
      omega
    exact (encRat_natCast_size_bound _).trans (by omega)
  · rw [show ceilPowerRoot power value = 0 by simp only [ceilPowerRoot, ite_eq_left (le_of_not_gt hv)]]
    have h : (encRat (0 : ℚ)).length ≤ 6 := by decide
    exact h.trans (by omega)

private theorem rat_ceilPowerRoot {A : Type} {size : A → ℕ} {power : A → ℕ} {v : A → ℚ}
    (hp : ∀ a, 0 < power a) (hv : RatBits size v) :
    RatBits size (fun a => (ceilPowerRoot (power a) (v a) : ℚ)) :=
  (((PolyBounded.const 2).mul hv).add (PolyBounded.const 6)).mono (fun a => ceilPowerRoot_castBits _ _ (hp a))

private theorem rat_sub {A : Type} {size : A → ℕ} {f g : A → ℚ}
    (hf : RatBits size f) (hg : RatBits size g) : RatBits size (fun a => f a - g a) :=
  ((PolyBounded.const 3).mul (hf.add hg)).mono (fun _ => length_encRat_sub_le _ _)

private theorem blockInlierCount_le {p : Parameters} {m : ℕ} (hα : 0 < p.α) (hα₁ : p.α ≤ 1) :
    inlierCount (p.α / 4) m ≤ m := by
  have h0 : 0 ≤ p.α / 4 * (m : ℚ) := by positivity
  have h1 : p.α / 4 * (m : ℚ) ≤ m := by
    have h := mul_le_mul_of_nonneg_right (show p.α / 4 ≤ 1 by linarith only [hα₁]) (Nat.cast_nonneg m : (0 : ℚ) ≤ m)
    simpa only [one_mul] using h
  exact_mod_cast (Nat.floor_le h0).trans h1

def blockSolverScalarWords (p : BlockSolverParams) (T slack tol : ℚ) : List ℚ :=
  [0, 1, -1, (p.inliers : ℚ), p.momentUpper, p.momentGramScale,
    (p.layout.records : ℚ) + p.Rbar ^ 2 + 1, p.momentRadius, T, slack, tol]

def blockSolverScalarWordSum (p : BlockSolverParams) (T slack tol : ℚ) : ℕ :=
  ((blockSolverScalarWords p T slack tol).map scoreRatBits).sum

theorem blockSolverScalarWordSum_ge (p : BlockSolverParams) (T slack tol : ℚ) (z : ℚ)
    (hz : z ∈ blockSolverScalarWords p T slack tol) : scoreRatBits z ≤ blockSolverScalarWordSum p T slack tol :=
  List.le_sum_of_mem (List.mem_map_of_mem hz)

set_option maxHeartbeats 1200000 in
/-- Uniform scalar bit lengths for the configured block solver and the normalized
DensestBall header, with no sample-size premises. -/
theorem finiteBlockPublic_rationalBits {A : Type} (size : A → ℕ) (c : FiniteConstants)
    (p : A → Parameters) (n d T ell : A → ℕ)
    (hValid : ∀ a, (p a).Valid (n a) (d a) 1) (hShape : ∀ a, BlockShape (p a) (n a) (T a))
    (hn : PolyBounded size n) (hd : PolyBounded size d) (ht : PolyBounded size (fun a => (p a).t))
    (hα : RatBits size (fun a => (p a).α)) (hε : RatBits size (fun a => (p a).ε))
    (hβ : RatBits size (fun a => (p a).β)) (hR : RatBits size (fun a => (p a).R))
    (hLayout : PolyBounded size (fun a => (chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)).block.layout.size))
    (solve : SoS.Solver.Input → SoS.Solver.Output) (X : A → ℕ → ℕ → ℚ) :
    let f := fun a => chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)
    let delta := fun a => (f a).threshold ^ 2
    let searchAt := fun a => blockSearchThreshold solve (f a).block (X a) (delta a)
    PolyBounded size (fun a => blockSolverScalarWordSum (f a).block (searchAt a)
      (blockSearchSlack (delta a)) (blockSearchTolerance (f a).block (delta a))) ∧
    RatBits size (fun a => (f a).Rbar) ∧ RatBits size (fun a => (f a).radialAccuracy) ∧
    RatBits size (fun a => ((f a).aggregation.densestInput []).radius) ∧
    RatBits size (fun a => ((f a).aggregation.densestInput []).epsilon) ∧
    RatBits size (fun a => ((f a).aggregation.densestInput []).beta) := by
  intro f delta searchAt
  let t := fun a => (p a).t
  let m := fun a => n a / T a
  let q := fun a => min (finiteSketchRank (p a)) (d a)
  have hp (a : A) : 0 < t a := by
    change 0 < (p a).t
    have hh := (hValid a).2.2.1
    omega
  have hm : PolyBounded size m := hn.mono (fun a => Nat.div_le_self _ _)
  have hq : PolyBounded size q := hd.mono (fun a => min_le_right _ _)
  have hHalf : PolyBounded size (fun a => t a / 2) := ht.mono (fun _ => Nat.div_le_self _ _)
  have hOrder : PolyBounded size (fun a => (f a).block.degree / 2) :=
    ((PolyBounded.const c.degreeMultiplier).mul ht).mono (fun _ => Nat.div_le_self _ _)
  have hRankCoef : RatBits size (fun a => rankCoefficient (p a).model) := by
    refine ((rat_const (size := size) 12).add (rat_const 17)).mono ?_
    intro a
    dsimp only [rankCoefficient]
    split <;> omega
  have hRankExp : PolyBounded size (fun a => 2 * t a - 2) :=
    ((PolyBounded.const 2).mul ht).mono (fun _ => Nat.sub_le _ _)
  have hRank : RatBits size (fun a => (finiteSketchRank (p a) : ℚ)) :=
    rat_ceilPowerRoot hp (rat_div (rat_pow hRankCoef ht) (rat_pow hα hRankExp))
  have hFar : RatBits size (fun a => (f a).Rbar) := rat_add hR (rat_mul
    (rat_ceilPowerRoot (fun _ => by decide : ∀ _ : A, 0 < (2 : ℕ)) (rat_nat ht))
    (rat_ceilPowerRoot hp (rat_nat hn)))
  have hTau : RatBits size (fun a => (f a).radialAccuracy) := by
    refine ((PolyBounded.const 2).mul ((PolyBounded.const 6).add (((hn.add (PolyBounded.const 20)).mul
      (PolyBounded.const (scoreRatBits (2 : ℚ))))))).mono ?_
    intro a
    change scoreRatBits ((2 : ℚ) ^ (-((n a + 20 : ℕ) : ℤ))) ≤ _
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using scoreRatBits_dyadic_le (-((n a + 20 : ℕ) : ℤ))
  have hDen : RatBits size (fun a => if (p a).model = .additive then 1 else (p a).α) := by
    refine ((rat_const (size := size) 1).add hα).mono ?_
    intro a
    dsimp only
    split <;> omega
  have hModel : RatBits size (fun a => finiteModelMomentPower (p a)) :=
    rat_div (rat_pow (rat_nat ht) hHalf) hDen
  have hUpper : RatBits size (fun a => (f a).block.momentUpper) :=
    rat_mul (rat_mul (rat_const 3) (rat_pow (rat_const 2) ht)) hModel
  have hGram : RatBits size (fun a => (f a).block.momentGramScale) := rat_mul hUpper
    (rat_pow (rat_nat (hq.add ht)) hHalf)
  have hBall : RatBits size (fun a => ((m a : ℕ) : ℚ) + (f a).Rbar ^ 2 + 1) :=
    rat_add (rat_add (rat_nat hm) (rat_pow hFar (PolyBounded.const 2))) (rat_const 1)
  have hRadius : RatBits size (fun a => (f a).block.momentRadius) := rat_add
    (rat_pow (rat_mul (rat_nat (hLayout.add (PolyBounded.const 1))) (rat_add
      (rat_add (rat_const 1) (rat_nat hm)) (rat_pow hFar (PolyBounded.const 2)))) hOrder) (rat_const 1)
  have hInlier : PolyBounded size (fun a => (f a).block.inliers) := hm.mono fun a =>
    blockInlierCount_le (hValid a).2.2.2.2.1 (hValid a).2.2.2.2.2.1
  have hThresh : RatBits size (fun a => (f a).threshold) := rat_div hTau
    (rat_pow (rat_mul (rat_mul (rat_nat hn) hRank) hFar) ((PolyBounded.const c.precisionMultiplier).mul hHalf))
  have hDelta : RatBits size delta := rat_pow hThresh (PolyBounded.const 2)
  have hδ₂ := rat_pow hDelta (PolyBounded.const 2)
  have hSlack : RatBits size (fun a => blockSearchSlack (delta a)) := rat_sub hDelta hδ₂
  have hTol : RatBits size (fun a => blockSearchTolerance (f a).block (delta a)) :=
    rat_div hδ₂ (rat_mul (rat_const 8) (rat_add (rat_nat hm) (rat_const 1)))
  have hRes : RatBits size (fun a => blockSearchResolution (delta a)) := rat_div hδ₂ (rat_const 4)
  have hCap : RatBits size (fun a => blockSearchCap (f a).block) := rat_mul (rat_const 2) (rat_nat hm)
  have hSearch : RatBits size searchAt := by
    refine ((((PolyBounded.const 7).mul hCap).add ((PolyBounded.const 12).mul hRes)).add
      (PolyBounded.const 24)).mono (fun a => blockSearchThreshold_bit_bound solve (f a).block (X a) (delta a))
  have hWords : PolyBounded size (fun a => blockSolverScalarWordSum (f a).block (searchAt a)
      (blockSearchSlack (delta a)) (blockSearchTolerance (f a).block (delta a))) := by
    have h := ((((((((((rat_const (size := size) 0).add (rat_const 1)).add (rat_const (-1))).add
      (rat_nat hInlier)).add hUpper).add hGram).add hBall).add hRadius).add hSearch).add hSlack).add hTol
    refine h.mono (fun a => ?_)
    have he : (f a).block.layout.records = m a := rfl
    simp [blockSolverScalarWordSum, blockSolverScalarWords, Nat.add_assoc, he]
    exact le_rfl
  have hSlots : PolyBounded size (fun a => (f a).aggregation.candidatesPerBlock) :=
    ((PolyBounded.const 81).mul hn).mono (fun a => finiteAggregationSlots_le_n
      (hValid a).2.2.2.2.1 (hValid a).2.2.2.2.2.1 (hShape a))
  have hρ : RatBits size (fun a => (f a).aggregation.radius) := rat_div (rat_ceilPowerRoot hp
    (rat_div (rat_mul (rat_pow (rat_const (4000 * 41)) ht) hModel) hα)) (rat_const 4000)
  exact ⟨hWords, hFar, hTau, rat_div hρ hR,
    rat_div (rat_div hε (rat_const 2)) (rat_mul (rat_const 4) (rat_pow (rat_nat hSlots) (PolyBounded.const 2))),
    rat_div (rat_div hβ (rat_const 4)) (rat_mul (rat_const 2) (rat_nat hSlots))⟩

end ListDecoding
