module

public import ListDecoding.FiniteStagesRuntime
public import ListDecoding.FinitePreciseAccuracy
public import ListDecoding.FiniteCertificateFieldsRuntime
public import ListDecoding.TailPadding

/-! Exact readers for the configured scalar fields of the post-projection program. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM

set_option maxHeartbeats 1600000

/-- The scalar conditions used by the DensestBall branch of the finite tail. -/
structure FiniteTailValid (c : FiniteStageParameters) : Prop where
  decoderDimension : c.block.layout.dimension = c.aggregation.dimension
  positiveDimension : 0 < c.aggregation.dimension
  positiveSlots : 0 < c.aggregation.candidatesPerBlock
  positiveRadius : 0 < c.aggregation.radius
  positiveEpsilon : 0 < c.aggregation.ε
  epsilon_le_one : c.aggregation.ε ≤ 1
  positiveBeta : 0 < c.aggregation.β
  beta_le_one : c.aggregation.β ≤ 1
  positiveAccuracy : 0 < c.radialAccuracy

theorem chooseFiniteParameters_tailValid (c : FiniteConstants) {p : Parameters} {n d : ℕ}
    (T ell : ℕ) (hp : p.Valid n d 1) :
    FiniteTailValid (chooseFiniteParameters c p n d T ell) := by
  obtain ⟨_, hd, ht, heven, hα, hα₁, he, he₁, hb, hb₁, _, _⟩ := hp
  have hRank : 0 < finiteSketchRank p := by have := finiteBlockRank_two_le p ht hα hα₁; omega
  have hF : 1 ≤ errorFactor p.model p.t p.α := errorFactor_one_le p ht hα hα₁
  have hρ : 0 < finiteAggregationRadius p := by
    have h : (0 : ℝ) < finiteAggregationRadius p :=
      (by linarith only [hF] : 0 < 41 * errorFactor p.model p.t p.α).trans_le
        (finiteAggregationRadius_bounds p ht heven hα hα₁).1
    exact_mod_cast h
  exact ⟨rfl, lt_min hRank hd, aggregationSlots_pos hα, hρ, by change 0 < p.ε / 2; positivity,
    by change p.ε / 2 ≤ 1; linarith only [he₁], by change 0 < p.β / 4; positivity,
    by change p.β / 4 ≤ 1; linarith only [hb₁],
    by change (0 : ℚ) < (2 : ℚ) ^ (-((n + 20 : ℕ) : ℤ)); positivity⟩

/-- The tail needs one full, width-sized tape for each adaptive aggregation round. -/
theorem coinBlocks_mem_length_of_budget {width slots : ℕ} {tape : List Bool}
    (hBudget : slots * width ≤ tape.length) {t : List Bool}
    (ht : t ∈ coinBlocks width slots tape) : t.length = width := by
  rw [coinBlocks_eq_ofFn] at ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  have hi := Nat.mul_le_mul_right width (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hi
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

/-- Native scalar readers for the fields used by the finite tail. -/
structure FiniteTailRuntimeFields {A : Type} (encA : A ↪ List Bool)
    (c : A → FiniteStageParameters) : Prop where
  radiusBar : ComputableInPolyTime (fun a => (c a).Rbar) encA encRat
  dimension : ComputableInPolyTime (fun a => (c a).aggregation.dimension) encA encUnary
  slots : ComputableInPolyTime (fun a => (c a).aggregation.candidatesPerBlock) encA encUnary
  radius : ComputableInPolyTime (fun a => (c a).aggregation.radius) encA encRat
  bound : ComputableInPolyTime (fun a => (c a).aggregation.bound) encA encRat
  epsilon : ComputableInPolyTime (fun a => (c a).aggregation.ε) encA encRat
  beta : ComputableInPolyTime (fun a => (c a).aggregation.β) encA encRat
  densestBetaInv : ComputableInPolyTime (fun a => ⌈1 / ((c a).aggregation.densestInput []).beta⌉₊) encA encUnary
  candidateWidth : ComputableInPolyTime (fun a => (c a).candidateDrawWidth) encA encUnary
  aggregationWidth : ComputableInPolyTime (fun a => (c a).aggregationWidth) encA encUnary

/-- The budget of the actual post-projection tape, excluding the first-stage bits. -/
def finiteTailBudget (c : FiniteStageParameters) (n T : ℕ) (beta : ℚ) : ℕ :=
  n * partitionKeyWidth n beta + T * blockDrawBudget c + c.aggregation.rounds * c.aggregationWidth

/-- The recovered frame is encoded by its actual columns, in the decoder's dimension. -/
def FiniteTailColumns (c : FiniteStageParameters) (d : ℕ) (columns : Output) : Prop :=
  projectionColumns (projectionOfColumns d (min c.rank d) columns) = columns

theorem finiteTailColumns_of_projectionColumns (c : FiniteStageParameters) (d : ℕ)
    (U : Matrix (Fin d) (Fin (min c.rank d)) ℚ) : FiniteTailColumns c d (projectionColumns U) := by
  unfold FiniteTailColumns
  rw [projectionOfColumns_projectionColumns]

private theorem unaryRat {A : Type} {encA : A ↪ List Bool} {n : A → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun a => (n a : ℚ)) encA encRat :=
  ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)

theorem aggregationSlots_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → Parameters} {n T : A → ℕ}
    (hα : ComputableInPolyTime (fun a => (p a).α) encA encRat)
    (hn : ComputableInPolyTime n encA encUnary)
    (hαpos : ∀ a, 0 < (p a).α) (hαle : ∀ a, (p a).α ≤ 1)
    (hShape : ∀ a, BlockShape (p a) (n a) (T a)) :
    ComputableInPolyTime (fun a => aggregationSlots (p a).α) encA encUnary :=
  (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 81) hn)
    (MaxCut.TM.natCeil_polyTime' ((ComputableInPolyTime.const 80).rat_div' hα))).of_enc_eq fun a =>
      congrArg encUnary (Nat.min_eq_right (finiteAggregationSlots_le_n (hαpos a) (hαle a) (hShape a))).symm

theorem finiteRadialAccuracy_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → Parameters} {n d T ell : A → ℕ} (c : FiniteConstants)
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun a => (chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)).radialAccuracy)
      encA encRat := by
  have hPow := ComputableInPolyTime.rat_pow'
    (ComputableInPolyTime.const (encIn := encA) (encOut := encRat) (2 : ℚ))
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 20))
  exact (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hPow).of_enc_eq fun a => by
    simp only [chooseFiniteParameters, zpow_neg, zpow_natCast, one_div]

theorem chooseFiniteTailRuntimeFields {A : Type} {encA : A ↪ List Bool}
    {p : A → Parameters} {n d T ell : A → ℕ} (c : FiniteConstants)
    (hValid : ∀ a, (p a).Valid (n a) (d a) 1)
    (hShape : ∀ a, BlockShape (p a) (n a) (T a))
    (hAdd : ComputableInPolyTime (fun a => decide ((p a).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun a => (p a).t) encA encUnary)
    (hα : ComputableInPolyTime (fun a => (p a).α) encA encRat)
    (hε : ComputableInPolyTime (fun a => (p a).ε) encA encRat)
    (hβ : ComputableInPolyTime (fun a => (p a).β) encA encRat)
    (hR : ComputableInPolyTime (fun a => (p a).R) encA encRat)
    (hβInv : ComputableInPolyTime (fun a => ⌈1 / (p a).β⌉₊) encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary) (hd : ComputableInPolyTime d encA encUnary)
    (hAggWidth : ComputableInPolyTime (fun a => bitBound c.paddingConstant c.paddingExponent
      c.paddingExponent (n a) (d a) (p a).t (p a).β (ell a)) encA encUnary) :
    FiniteTailRuntimeFields encA (fun a => chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)) := by
  let f (a : A) := chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)
  have hq : ComputableInPolyTime (fun a => (f a).aggregation.dimension) encA encUnary :=
    (ComputableInPolyTime.binary_min_unary' hd (finiteSketchRank_binary_polyTime hAdd ht hα)).of_enc_eq
      (fun _ => congrArg encUnary (Nat.min_comm _ _))
  have hS : ComputableInPolyTime (fun a => (f a).aggregation.candidatesPerBlock) encA encUnary :=
    aggregationSlots_polyTime hα hn
      (fun a => (hValid a).2.2.2.2.1) (fun a => (hValid a).2.2.2.2.2.1) hShape
  have hB : ComputableInPolyTime (fun a => (f a).aggregation.β) encA encRat :=
    ComputableInPolyTime.rat_div' hβ (ComputableInPolyTime.const 4)
  have hRadius : ComputableInPolyTime (fun a => (f a).aggregation.radius) encA encRat :=
    finiteAggregationRadius_polyTime hAdd ht hα
  refine ⟨finiteFarBound_polyTime ht hR hn, hq, hS, hRadius, hR,
    ComputableInPolyTime.rat_div' hε (ComputableInPolyTime.const 2), hB, ?_, ?_, hAggWidth⟩
  · let B (a : A) := (648 * n a + 1) * (⌈(1 : ℚ) / (p a).β⌉₊ + 1)
    have hBound : ComputableInPolyTime B encA encUnary := by
      unfold B
      polytime
    have hBetaDiv := hB.rat_div' ((ComputableInPolyTime.const 2).rat_mul' (unaryRat hS))
    have hBin := MaxCut.TM.natCeil_polyTime' ((ComputableInPolyTime.const 1).rat_div' hBetaDiv)
    refine (ComputableInPolyTime.binary_min_unary' hBound hBin).of_enc_eq fun a => ?_
    have hTrue := finiteAggregation_inverseBeta_bound c (p a) (n a) (d a) (T a) (ell a)
      (hValid a).2.2.2.2.1 (hValid a).2.2.2.2.2.1 (hValid a).2.2.2.2.2.2.2.2.1
      (hShape a) []
    have hCeil (x : ℚ) : (Rat.ceil x).toNat = ⌈x⌉₊ := by
      have hx : x.ceil = ⌈x⌉ := Rat.ceil_eq_neg_floor_neg x
      rw [hx, Int.ceil_toNat]
    dsimp only at hTrue
    rw [hCeil] at hTrue
    have hle : ⌈1 / ((f a).aggregation.densestInput []).beta⌉₊ ≤ B a := by
      have hne : ⌈1 / ((f a).aggregation.densestInput []).beta⌉₊ + 1 ≤ B a := hTrue
      omega
    exact congrArg encUnary (Nat.min_eq_right hle).symm
  · have hN : ComputableInPolyTime (fun a => 8 * n a * n a * (f a).aggregation.candidatesPerBlock)
        encA encUnary := by polytime
    have hL := finiteThreshold_polyTime (d := d) (T := T) (ell := ell) c hAdd ht hα hR hn
    have hA := finiteRadialAccuracy_polyTime (p := p) (d := d) (T := T) (ell := ell) c hn
    have hRat := (unaryRat hN).rat_div' (hL.rat_mul' hA)
    exact ComputableInPolyTime.unary_add' (MaxCut.TM.clogQ_polyTime' hRat) (ComputableInPolyTime.const 1)

end ListDecoding
