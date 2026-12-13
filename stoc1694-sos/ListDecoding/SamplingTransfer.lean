module

public import ListDecoding.Cited
public import ListDecoding.Covariance
public import ListDecoding.Rounding
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The clean-sample event for bounded moments

The sampling event holds before the adversary acts. The certificate for the rounded
data holds for every admissible corruption on this event, in both contamination models.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset MvPolynomial SoS
open scoped ENNReal

namespace ListDecoding

noncomputable section

private theorem direction_half {d : ℕ} (x : Vec d) :
    direction ((1 / 2 : ℝ) • x) = C (1 / 2 : ℝ) * direction x := by
  simp only [direction, PiLp.smul_apply, smul_eq_mul, C_mul, mul_assoc, mul_sum]

private theorem empiricalMoment_half {m d : ℕ} (X : Data m d) (I : Finset (Fin m))
    (μ : Vec d) (s : ℕ) :
    empiricalMoment (fun i ↦ (1 / 2 : ℝ) • X i) I ((1 / 2 : ℝ) • μ) s =
      C ((1 / 2 : ℝ) ^ s) * empiricalMoment X I μ s := by
  simp only [empiricalMoment, ← smul_sub, direction_half, mul_pow, ← C_pow, ← mul_sum]
  ring

private theorem momentBound_half {m d s : ℕ} {X : Data m d} {I : Finset (Fin m)}
    {μ : Vec d} {B : ℝ} (h : MomentBound X I μ s B) :
    MomentBound (fun i ↦ (1 / 2 : ℝ) • X i) I ((1 / 2 : ℝ) • μ) s (B / 2 ^ s) := by
  obtain ⟨q, Z, h⟩ := h
  have hscale : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
  refine ⟨q, (1 / 2 : ℝ) ^ s * Z, (h.C_mul hscale).congr ?_⟩
  have hc : (1 / 2 : ℝ) ^ s * B = B / (2 : ℝ) ^ s := by
    simp [div_eq_inv_mul]
  rw [empiricalMoment_half, mul_sub, ← mul_assoc, ← C_mul, hc]

private theorem roundPoint_two_eq_half {d : ℕ} (x : Vec d) :
    roundPoint 2 x = roundPoint 1 ((1 / 2 : ℝ) • x) := by
  funext j
  have hc : x j / 2 = 1 / 2 * x j := by ring
  simp only [roundPoint, Rat.cast_ofNat, Rat.cast_one, div_one, PiLp.smul_apply,
    smul_eq_mul, hc]

private theorem roundedCleanMoments {m d : ℕ} (Y : Data m d) (μ : Vec d) (j : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hj : 2 ≤ j)
    (h2 : MomentBound Y Finset.univ μ 2 3)
    (hhigh : MomentBound Y Finset.univ μ (2 ^ j)
      (2 * ((2 ^ j : ℕ) : ℝ) ^ (2 ^ j / 2))) :
    ∀ s ∈ ({2, 2 ^ j} : Finset ℕ),
      MomentBound (fun i ↦ ofRat (roundPoint 2 (Y i))) Finset.univ ((1 / 2 : ℝ) • μ)
        s ((s : ℝ) ^ (s / 2)) := by
  let Y' : Data m d := fun i ↦ (1 / 2 : ℝ) • Y i
  let μ' := (1 / 2 : ℝ) • μ
  have hI : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have ht : 4 ≤ (2 : ℕ) ^ j := by
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have htwo := certificateTransfer Y' Finset.univ μ' 1 hd (by decide) hI
  have htwo' : MomentBound Y' Finset.univ μ' 2 (3 / 4) := by
    have h := momentBound_half h2
    convert h using 1
    norm_num
  have hfirst := htwo htwo'
  have ht_ne : (2 : ℕ) ^ j ≠ 2 := by omega
  have hsecond := certificateTransfer Y' Finset.univ μ' j hd (by omega) hI
  have hhigh' := momentBound_half hhigh
  have hlast := hsecond (by simpa only [ht_ne, ↓reduceIte] using hhigh')
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · simpa only [roundPoint_two_eq_half, pow_one, Y', μ'] using hfirst
  · simpa only [roundPoint_two_eq_half, Y', μ'] using hlast

private theorem empiricalMoment_map {m n d : ℕ} {X : Data n d} {Y : Data m d}
    (f : Fin m ↪ Fin n) (I : Finset (Fin m)) (h : ∀ i ∈ I, X (f i) = Y i)
    (μ : Vec d) (s : ℕ) :
    empiricalMoment X (I.map f) μ s = empiricalMoment Y I μ s := by
  simp only [empiricalMoment, Finset.card_map, Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl (fun i hi ↦ by rw [h i hi])

private theorem moments_for_corruption {p : Parameters} {n d : ℕ} {Y : Data (cleanSize p n) d}
    {X : Data n d} (μ : Vec d) (hc : Corrupts p Y X)
    (hy : ∀ s ∈ ({2, p.t} : Finset ℕ),
      MomentBound (fun i ↦ ofRat (roundPoint 2 (Y i))) Finset.univ μ
        s ((s : ℝ) ^ (s / 2))) :
    InputMoments p.model (inlierCount p.α n) p.t
      (fun i ↦ ofRat (roundPoint 2 (X i))) μ := by
  cases p with
  | mk model t α ε β R =>
    cases model with
    | additive =>
      change ∃ f : Fin (inlierCount α n) ↪ Fin n, ∀ i, X (f i) = Y i at hc
      obtain ⟨f, hf⟩ := hc
      refine ⟨Finset.univ.map f, by simp, ?_⟩
      intro s hs
      have heq := empiricalMoment_map (X := fun i ↦ ofRat (roundPoint 2 (X i)))
        (Y := fun i ↦ ofRat (roundPoint 2 (Y i))) f Finset.univ
        (fun i _ ↦ congrArg (fun z ↦ ofRat (roundPoint 2 z)) (hf i)) μ s
      exact Eq.mpr (congrArg (fun P : Poly d ↦ HasSoSCertificate s
        (C ((s : ℝ) ^ (s / 2)) * normPower d s - P)) heq) (hy s hs)
    | strong =>
      change AgreesOn (inlierCount α n) X Y at hc
      obtain ⟨I, hcard, hI⟩ := hc
      refine ⟨fun i ↦ ofRat (roundPoint 2 (Y i)), ⟨I, hcard, ?_⟩, hy⟩
      exact fun i hi ↦ congrArg (fun z ↦ ofRat (roundPoint 2 z)) (hI i hi)

private theorem empiricalSamples_chebyshev {p : Parameters} {n d : ℕ}
    (ht : 4 ≤ p.t) (h : EmpiricalSamples p n d) : 16 * d ^ 10 ≤ cleanSize p n := by
  obtain ⟨hd, hn⟩ := h
  have hpow : 2 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hd _
  have hbig : d ^ (10 + 3) ≤ d ^ (100 * p.t) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc
    16 * d ^ 10 = 2 * (2 ^ 3 * d ^ 10) := by ring
    _ ≤ 2 * (d ^ 3 * d ^ 10) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
    _ = 2 * d ^ (10 + 3) := by rw [pow_add, mul_comm (d ^ 10)]
    _ ≤ 2 * d ^ (100 * p.t) := Nat.mul_le_mul_left _ hbig
    _ ≤ cleanSize p n := hn

private theorem halfMean_norm_le {m d : ℕ} (Y : Data m d) (μ : Vec d) {R : ℝ}
    (hR : 1 ≤ R) (hμ : ‖μ‖ ≤ R) (hY : ‖meanOf Y - μ‖ ≤ 1) :
    ‖(1 / 2 : ℝ) • meanOf Y‖ ≤ R := by
  have htriangle : ‖meanOf Y‖ ≤ ‖meanOf Y - μ‖ + ‖μ‖ := by
    conv_lhs => rw [← sub_add_cancel (meanOf Y) μ]
    exact norm_add_le _ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- Before the adversary acts, the clean-sample law gives a good event except with mass
`3d⁻⁸`. On that event, every allowed corruption of either kind has the appropriate
certificate after scaling and rounding, at the common empirical center scaled by two. -/
theorem certifiableSamples_goodEvent (hHL : Cited.HopkinsLiEmpiricalMoments) :
    ∃ dMin : ℕ → ℕ,
      ∀ (p : Parameters) (n d : ℕ) (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (μ : Vec d),
        p.Valid n d 2 → (∃ j : ℕ, 2 ≤ j ∧ p.t = 2 ^ j) → dMin p.t ≤ d →
        IsMean ν μ → ‖μ‖ ≤ (p.R : ℝ) → CertifiablyBoundedMoments ν μ (10 * p.t) →
        EmpiricalSamples p n d →
        sampleLaw ν (cleanSize p n) {Y |
          ¬ (‖meanOf Y - μ‖ ≤ 1 ∧ ‖(1 / 2 : ℝ) • meanOf Y‖ ≤ (p.R : ℝ) ∧
            ∀ X, Corrupts p Y X →
              InputMoments p.model (inlierCount p.α n) p.t
                (fun i ↦ ofRat (roundPoint 2 (X i))) ((1 / 2 : ℝ) • meanOf Y))} ≤
          ENNReal.ofReal (3 / (d : ℝ) ^ 8) := by
  classical
  let dMin (t : ℕ) := if h : 4 ≤ t ∧ ∃ j : ℕ, t = 2 ^ j then (hHL t h.1 h.2).choose else 0
  refine ⟨dMin, ?_⟩
  intro p n d ν _ μ hvalid hp htDim hmean hμ hpop hsamples
  obtain ⟨j, hj, heq⟩ := hp
  have ht : 4 ≤ p.t := by
    rw [heq]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have hT : 4 ≤ p.t ∧ ∃ j : ℕ, p.t = 2 ^ j := ⟨ht, ⟨j, heq⟩⟩
  have hdim : (hHL p.t hT.1 hT.2).choose ≤ d := by
    simpa [dMin, hT] using htDim
  let m := cleanSize p n
  have hsampleCount : 16 * d ^ 10 ≤ m := empiricalSamples_chebyshev ht hsamples
  have hd : 0 < d := by have := hsamples.1; omega
  have hm : 0 < m := (by positivity : 0 < 16 * d ^ 10).trans_le hsampleCount
  have h2R : (2 : ℝ) ≤ p.R := by exact_mod_cast hvalid.2.2.2.2.2.2.2.2.2.2.1
  let E₁ : Set (Data m d) := {Y | ¬ MomentBound Y Finset.univ (meanOf Y) p.t
    (2 * (p.t : ℝ) ^ (p.t / 2))}
  let E₂ : Set (Data m d) := {Y | ¬ (‖meanOf Y - μ‖ ≤ 1 ∧
    MomentBound Y Finset.univ (meanOf Y) 2 3)}
  have hE₁ : sampleLaw ν m E₁ ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 8) := by
    simpa only [E₁, MomentBound, one_div] using
      (hHL p.t hT.1 hT.2).choose_spec d m hdim hsamples.2 ν μ hmean.2 hpop
  have hE₂ : sampleLaw ν m E₂ ≤ ENNReal.ofReal (2 / (d : ℝ) ^ 8) :=
    empiricalCovarianceChebyshev hd hsampleCount hmean hpop (by omega)
  have hbad :
      {Y : Data m d |
        ¬ (‖meanOf Y - μ‖ ≤ 1 ∧ ‖(1 / 2 : ℝ) • meanOf Y‖ ≤ (p.R : ℝ) ∧
          ∀ X, Corrupts p Y X →
            InputMoments p.model (inlierCount p.α n) p.t
              (fun i ↦ ofRat (roundPoint 2 (X i))) ((1 / 2 : ℝ) • meanOf Y))} ⊆ E₁ ∪ E₂ := by
    intro Y hy
    by_contra hnot
    simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    apply hy
    refine ⟨hnot.2.1, halfMean_norm_le Y μ (by linarith) hμ hnot.2.1, ?_⟩
    intro X hc
    refine moments_for_corruption _ hc ?_
    have hhigh := hnot.1
    rw [heq] at hhigh
    simpa only [heq] using roundedCleanMoments Y (meanOf Y) j hm hd hj hnot.2.2 hhigh
  refine (measure_mono hbad).trans ((measure_union_le _ _).trans ?_)
  calc
    _ ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 8) + ENNReal.ofReal (2 / (d : ℝ) ^ 8) :=
      add_le_add hE₁ hE₂
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]; norm_num

/-- Public recordwise rounding, followed by scaling the output, preserves replacement
privacy and the list-size bound. A replacement can collapse to equality after rounding. -/
theorem roundedLaw_privateLists {n d : ℕ} (A : Program) (p : Parameters) (scale : ℚ)
    (cap : ℝ) (hε : 0 ≤ (p.ε : ℝ))
    (h : PrivateLists (fun X : QData n d ↦ lawOf A (mkInput p 0 X)) d p.ε cap) :
    PrivateLists (fun X : Data n d ↦ roundedLaw A p scale X) d p.ε cap := by
  let f : Data n d → QData n d := fun X i ↦ roundPoint scale (X i)
  let g : Output → Output := List.map (List.map (scale * ·))
  have hpre : Cslib.Privacy.DifferentiallyPrivate Replacement
      (fun X : Data n d ↦ lawOf A (mkInput p 0 (f X))) p.ε 0 := by
    intro X X' hAdj E
    obtain ⟨j, _, hrest⟩ := hAdj
    have hother : ∀ i, i ≠ j → f X i = f X' i :=
      fun i hi ↦ congrArg (roundPoint scale) (hrest i hi)
    by_cases hj : f X j = f X' j
    · have heq : f X = f X' := by
        funext i
        by_cases hi : i = j
        · simpa [hi] using hj
        · exact hother i hi
      change (lawOf A (mkInput p 0 (f X))).toOuterMeasure E ≤
        ENNReal.ofReal (Real.exp (p.ε : ℝ)) *
          (lawOf A (mkInput p 0 (f X'))).toOuterMeasure E + 0
      rw [heq, add_zero]
      have hfactor : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (p.ε : ℝ)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hε)
      calc
        _ = 1 * (lawOf A (mkInput p 0 (f X'))).toOuterMeasure E := (one_mul _).symm
        _ ≤ _ := by gcongr
    · exact h.1 ⟨j, hj, hother⟩ E
  refine ⟨hpre.map g, ?_⟩
  intro X L hL
  have hL' : L ∈ ((lawOf A (mkInput p 0 (f X))).map g).support := hL
  obtain ⟨L₀, hL₀, rfl⟩ := (PMF.mem_support_map_iff g _ L).mp hL'
  obtain ⟨hsize, hdim⟩ := h.2 (f X) L₀ hL₀
  refine ⟨by simpa [g] using hsize, ?_⟩
  intro y hy
  change y ∈ L₀.map (List.map (scale * ·)) at hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  simpa using hdim z hz

private theorem doubled_hits {d : ℕ} {L : Output} {μ x : Vec d} {err : ℝ}
    (hμ : ‖x - μ‖ ≤ 1) (h : Hits L ((1 / 2 : ℝ) • x) err) :
    Hits (L.map (List.map ((2 : ℚ) * ·))) μ (2 * err + 1) := by
  obtain ⟨y, hy, v, rfl, hv⟩ := h
  let w : QPoint d := fun i ↦ 2 * v i
  have hw : ofRat w = (2 : ℝ) • ofRat v := by
    apply PiLp.ext
    intro i
    norm_num [ofRat, w, PiLp.smul_apply]
  refine ⟨(List.ofFn v).map ((2 : ℚ) * ·), List.mem_map_of_mem hy, w, ?_, ?_⟩
  · exact List.ofFn_comp' v _
  have hdiff : ofRat w - x = (2 : ℝ) • (ofRat v - (1 / 2 : ℝ) • x) := by
    rw [hw, smul_sub, smul_smul]
    norm_num
  have hrescale : ‖ofRat w - x‖ ≤ 2 * err := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
  calc
    ‖ofRat w - μ‖ = ‖(ofRat w - x) + (x - μ)‖ := by
      congr 1
      abel
    _ ≤ ‖ofRat w - x‖ + ‖x - μ‖ := norm_add_le _ _
    _ ≤ 2 * err + 1 := add_le_add hrescale hμ

/-- Corollary A follows from the shared rational main algorithm, using the same program
and constants. The main algorithm argument is discharged by the deterministic main
theorems with their common implementation. -/
theorem corollaryA_of_main (hHL : Cited.HopkinsLiEmpiricalMoments)
    (C : ℚ) (A : Program) (hC : 0 < C) (hRuntime : MainRuntime A)
    (hMain : ∀ (p : Parameters) (n d : ℕ), p.Valid n d 2 →
      PrivateLists (fun X : QData n d ↦ lawOf A (mkInput p 0 X)) d p.ε (324 / (p.α : ℝ)) ∧
      ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
        mainThreshold C p d ≤ n →
        InputMoments p.model (inlierCount p.α n) p.t (fun i ↦ ofRat (X i)) μ →
        (lawOf A (mkInput p 0 X)).toOuterMeasure
          {L | ¬ Hits L μ (mainErrorConstant p.model * errorFactor p.model p.t p.α)} ≤
            ENNReal.ofReal p.β) :
    CorollaryA := by
  classical
  obtain ⟨dMin, hS⟩ := certifiableSamples_goodEvent hHL
  refine ⟨C, dMin, A, hC, hRuntime, ?_⟩
  intro p n d ν _ μ hvalid hp hdim hmean hμ hpop
  have hε : (0 : ℝ) ≤ p.ε := by
    exact_mod_cast (le_of_lt hvalid.2.2.2.2.2.2.1)
  obtain ⟨hPrivate, hUtil⟩ := hMain p n d hvalid
  refine ⟨roundedLaw_privateLists A p 2 _ hε hPrivate, ?_⟩
  intro hSamples hSize
  have hBad := hS p n d ν μ hvalid hp hdim hmean hμ hpop hSamples
  unfold StatisticalGuarantee
  apply (measure_mono ?_).trans hBad
  intro Y hY
  by_contra hNot
  simp only [Set.mem_ofPred_eq, not_not] at hNot
  obtain ⟨hCenter, hRad, hMoments⟩ := hNot
  apply hY
  intro X hCor
  let Xq : QData n d := fun i ↦ roundPoint 2 (X i)
  let μq : Vec d := (1 / 2 : ℝ) • meanOf Y
  let err := mainErrorConstant p.model * errorFactor p.model p.t p.α
  have hCoin := hUtil Xq μq hRad hSize (hMoments X hCor)
  have herr : 2 * err + 1 =
      2 * mainErrorConstant p.model * errorFactor p.model p.t p.α + 1 := by
    dsimp [err]
    ring
  rw [← herr]
  change ((lawOf A (mkInput p 0 Xq)).map (List.map (List.map ((2 : ℚ) * ·)))).toOuterMeasure
    {L | ¬ Hits L μ (2 * err + 1)} ≤ ENNReal.ofReal p.β
  rw [PMF.toOuterMeasure_map_apply]
  refine (measure_mono (μ := (lawOf A (mkInput p 0 Xq)).toOuterMeasure) ?_).trans hCoin
  intro L hL hHit
  exact hL (doubled_hits hCenter hHit)

/-- The frozen Gaussian degree is an exact power of two of degree at least four. -/
theorem gaussianDegree_power (α : ℚ) : ∃ j : ℕ, 2 ≤ j ∧ gaussianDegree α = 2 ^ j := by
  let M := max 4 (2 * Nat.clog 2 ⌈α⁻¹⌉₊)
  have h := Nat.clog_mono_right 2 (le_max_left 4 (2 * Nat.clog 2 ⌈α⁻¹⌉₊))
  change Nat.clog 2 (2 ^ 2) ≤ Nat.clog 2 M at h
  rw [Nat.clog_pow 2 2 (by decide)] at h
  exact ⟨Nat.clog 2 M, h, rfl⟩

/-- Explicit comparison with the natural logarithm for the Gaussian and sub-Gaussian rates. -/
theorem gaussianDegree_log_bounds (α : ℚ) (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    let L := Real.log (1 / (α : ℝ))
    1 / 2 ≤ L ∧ 2 * L ≤ (gaussianDegree α : ℝ) ∧ (gaussianDegree α : ℝ) ≤ 16 * L := by
  intro L
  let q := ⌈α⁻¹⌉₊
  let k := Nat.clog 2 q
  let M := max 4 (2 * k)
  let j := Nat.clog 2 M
  let t := 2 ^ j
  have h2inv : (2 : ℚ) ≤ α⁻¹ := by
    rw [← one_div, le_div_iff₀ hα]
    linarith
  have hq2 : 2 ≤ q := by
    have h : (2 : ℚ) ≤ (q : ℚ) := h2inv.trans (Nat.le_ceil α⁻¹)
    exact_mod_cast h
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega : 1 < q)
  have hM : 4 ≤ M := le_max_left _ _
  have hj : 0 < j := Nat.clog_pos (by decide) (by omega : 1 < M)
  have hinv2 : (2 : ℝ) ≤ 1 / (α : ℝ) := by
    exact_mod_cast (show (2 : ℚ) ≤ 1 / α by simpa only [one_div] using h2inv)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : (1 / 2 : ℝ) ≤ L := hlog2.trans (Real.log_le_log (by norm_num) hinv2)
  have hk_lo : L ≤ (k : ℝ) := by
    have hpow : q ≤ 2 ^ k := Nat.le_pow_clog (by decide) q
    have hrat : α⁻¹ ≤ (2 : ℚ) ^ k := by
      apply (Nat.le_ceil α⁻¹).trans
      exact_mod_cast hpow
    have hre : 1 / (α : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (show 1 / α ≤ (2 : ℚ) ^ k by simpa only [one_div] using hrat)
    have hh := Real.log_le_log (by positivity : 0 < 1 / (α : ℝ)) hre
    rw [Real.log_pow] at hh
    exact hh.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg k))
  have hk_hi : (k : ℝ) ≤ 4 * L := by
    have hpow : (2 : ℕ) ^ k.pred < q := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < q)
    have hrat : (2 : ℚ) ^ k.pred < α⁻¹ := by
      have hh := Nat.lt_ceil.mp hpow
      exact_mod_cast hh
    have hre : (2 : ℝ) ^ k.pred < 1 / (α : ℝ) := by
      exact_mod_cast (show (2 : ℚ) ^ k.pred < 1 / α by simpa only [one_div] using hrat)
    have hh := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ k.pred) hre
    rw [Real.log_pow] at hh
    have hpred : (k.pred : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast Nat.succ_pred_eq_of_pos hk
    have hlo : (k.pred : ℝ) * (1 / 2) ≤ (k.pred : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    change (k.pred : ℝ) * Real.log 2 < L at hh
    linarith
  have ht_lo : 2 * k ≤ t := (le_max_right _ _).trans (Nat.le_pow_clog (by decide) M)
  have ht_hi : t ≤ 2 * M := by
    have hpred : j.pred + 1 = j := Nat.succ_pred_eq_of_pos hj
    have hpow : (2 : ℕ) ^ j.pred < M := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)
    change (2 : ℕ) ^ j ≤ 2 * M
    rw [← hpred, pow_succ, mul_comm (2 ^ j.pred)]
    exact Nat.mul_le_mul_left _ hpow.le
  have hM_hi : (M : ℝ) ≤ 8 * L := by
    change ((max 4 (2 * k) : ℕ) : ℝ) ≤ _
    push_cast
    exact max_le (by linarith) (by linarith)
  have hlo : 2 * (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_lo
  have hhi : (t : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast ht_hi
  exact ⟨hL, by change 2 * L ≤ (t : ℝ); linarith,
    by change (t : ℝ) ≤ 16 * L; linarith⟩

/-- A shared explicit constant for the population error after the Gaussian degree choice. -/
theorem gaussianDegree_error_le (model : Model) (α : ℚ) (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    2 * mainErrorConstant model * errorFactor model (gaussianDegree α) α + 1 ≤
      10000 * Real.sqrt (Real.log (1 / (α : ℝ))) := by
  let L := Real.log (1 / (α : ℝ))
  let t := gaussianDegree α
  let k : ℝ := if model = .additive then 1 else 2
  obtain ⟨hL, hlo, hhi⟩ := gaussianDegree_log_bounds α hα hhalf
  change (1 / 2 : ℝ) ≤ L at hL
  change 2 * L ≤ (t : ℝ) at hlo
  change (t : ℝ) ≤ 16 * L at hhi
  have ht : (0 : ℝ) < t := by linarith
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hk : k ≤ 2 := by cases model <;> norm_num [k]
  have hpow : (α : ℝ) ^ (-k / (t : ℝ)) ≤ 3 := by
    rw [Real.rpow_def_of_pos hα']
    suffices h : Real.log (α : ℝ) * (-k / (t : ℝ)) ≤ 1 from
      (Real.exp_le_exp.mpr h).trans Real.exp_one_lt_three.le
    have hlog : Real.log (α : ℝ) = -L := by simp [L, one_div, Real.log_inv]
    rw [hlog, show -L * (-k / (t : ℝ)) = k * L / (t : ℝ) by ring, div_le_iff₀ ht, one_mul]
    exact (mul_le_mul_of_nonneg_right hk (by linarith)).trans hlo
  have hsqrt : Real.sqrt (t : ℝ) ≤ 4 * Real.sqrt L := calc
    _ ≤ Real.sqrt (16 * L) := Real.sqrt_le_sqrt hhi
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]; norm_num
  have hsmall : (1 : ℝ) ≤ 2 * Real.sqrt L := by
    have hh := Real.sqrt_le_sqrt (show (1 / 4 : ℝ) ≤ L by linarith)
    have hquarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hquarter] at hh
    linarith
  have hfactor : errorFactor model t α ≤ 12 * Real.sqrt L := by
    change Real.sqrt (t : ℝ) * (α : ℝ) ^ (-k / (t : ℝ)) ≤ _
    calc
      _ ≤ (4 * Real.sqrt L) * 3 :=
        mul_le_mul hsqrt hpow (Real.rpow_nonneg (le_of_lt hα') _) (by positivity)
      _ = _ := by ring
  have hconstant : mainErrorConstant model ≤ 364 := by cases model <;> norm_num [mainErrorConstant]
  have hfn : 0 ≤ errorFactor model t α := by
    unfold errorFactor
    positivity
  change 2 * mainErrorConstant model * errorFactor model t α + 1 ≤ 10000 * Real.sqrt L
  calc
    _ ≤ 2 * 364 * (12 * Real.sqrt L) + 2 * Real.sqrt L :=
      add_le_add (mul_le_mul
        (mul_le_mul_of_nonneg_left hconstant (by norm_num)) hfactor hfn (by norm_num)) hsmall
    _ ≤ _ := by linarith [Real.sqrt_nonneg L]

private theorem mainThreshold_nonneg_of_valid {C : ℝ} {p : Parameters} {n d : ℕ}
    (hC : 0 ≤ C) (hValid : p.Valid n d 2) : 0 ≤ mainThreshold C p d := by
  obtain ⟨_, _, _, _, hαq, _, hεq, _, _, _, hRq, _⟩ := hValid
  have hα : 0 < (p.α : ℝ) := by exact_mod_cast hαq
  have hε : 0 < (p.ε : ℝ) := by exact_mod_cast hεq
  have hR : (2 : ℝ) ≤ p.R := by exact_mod_cast hRq
  have hlog : 0 ≤ Real.log p.R := Real.log_nonneg (by linarith)
  have hblock : 0 ≤ blockTerm p.t p.α := by unfold blockTerm; split <;> positivity
  unfold mainThreshold
  positivity

/-- The explicit Gaussian threshold implies both of the thresholds in Corollary A. -/
theorem gaussianThreshold_implies {C : ℝ} {p : Parameters} {n d : ℕ}
    (hC : 0 ≤ C) (hValid : p.Valid n d 2) (hd : 2 ≤ d)
    (h : gaussianThreshold C p d ≤ n) :
    EmpiricalSamples p n d ∧ mainThreshold C p d ≤ n := by
  have hmain := mainThreshold_nonneg_of_valid hC hValid
  obtain ⟨_, _, _, _, hαq, hα1q, _, _, _, _, _, hCount⟩ := hValid
  have hα : 0 < (p.α : ℝ) := by exact_mod_cast hαq
  have hα1 : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα1q
  let s : ℝ := 2 * (d : ℝ) ^ (100 * p.t)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  change s / (p.α : ℝ) + mainThreshold C p d ≤ n at h
  have hb : s / (p.α : ℝ) ≤ n :=
    (le_add_of_nonneg_right hmain).trans h
  have hb' : s ≤ (p.α : ℝ) * n := by
    simpa only [mul_comm] using (div_le_iff₀ hα).mp hb
  refine ⟨⟨hd, ?_⟩, (le_add_of_nonneg_left (by positivity : 0 ≤ s / (p.α : ℝ))).trans h⟩
  cases hm : p.model with
  | additive =>
    have heq : cleanSize p n = inlierCount p.α n := by simp [cleanSize, hm]
    rw [heq]
    rw [← hCount] at hb'
    dsimp [s] at hb'
    exact_mod_cast hb'
  | strong =>
    have heq : cleanSize p n = n := by simp [cleanSize, hm]
    rw [heq]
    have hb'' := hb'.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg n))
    dsimp [s] at hb''
    exact_mod_cast hb''

/-- Increasing the distance allowance preserves the sample-first guarantee. -/
theorem StatisticalGuarantee.mono_error {n d : ℕ} {p : Parameters} {ν : Measure (Vec d)}
    {μ : Vec d} {P : Data n d → PMF Output} {e e' sf cf : ℝ} (he : e ≤ e')
    (h : StatisticalGuarantee p ν μ P e sf cf) :
    StatisticalGuarantee p ν μ P e' sf cf := by
  apply (measure_mono ?_).trans h
  intro Y hY hGood
  apply hY
  intro X hC
  apply (measure_mono ?_).trans (hGood X hC)
  intro L hL
  exact fun ⟨y, hy, v, hv, hd⟩ ↦ hL ⟨y, hy, v, hv, hd.trans he⟩

/-- Corollary 11.9, derived from Corollary A with the same rational program and failure budget. -/
theorem corollaryC_of_A (hA : CorollaryA) : CorollaryC := by
  obtain ⟨C, dMin, A, hC, hRun, hA⟩ := hA
  refine ⟨C, 10000, dMin, A, hC, by norm_num, hRun, ?_⟩
  intro p n d μ hValid hHalf hT hd hDMin hμ
  have hPow : ∃ j : ℕ, 2 ≤ j ∧ p.t = 2 ^ j := hT ▸ gaussianDegree_power p.α
  obtain ⟨hpriv, hutil⟩ := hA p n d
    (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)) μ hValid hPow hDMin
    (multivariateGaussian_isMean μ) hμ (multivariateGaussian_certifiablyBoundedMoments μ (10 * p.t))
  refine ⟨hpriv, ?_⟩
  intro hSize
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC.le
  obtain ⟨hEmp, hMain⟩ := gaussianThreshold_implies hC' hValid hd hSize
  refine (hutil hEmp hMain).mono_error ?_
  have hα : 0 < p.α := hValid.2.2.2.2.1
  rw [hT]
  simpa only [Rat.cast_ofNat] using gaussianDegree_error_le p.model p.α hα hHalf

end

end ListDecoding
