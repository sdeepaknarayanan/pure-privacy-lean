module

public import ListDecoding.MixtureWeights
public import MaxCut.TM.ParamsCert
public import MaxCut.TM.WalkCert

/-! Bit-machine certificates for the rational exponential coefficients of A.69. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding.ScoreMixture

theorem expSum_polyTime {A : Type} {encA : A ↪ List Bool} {n : A → ℕ} {x : A → ℚ}
    (hn : ComputableInPolyTime n encA encUnary) (hx : ComputableInPolyTime x encA encRat) :
    ComputableInPolyTime (fun a => MaxCut.expSum (n a) (x a)) encA encRat := by
  simp only [MaxCut.TM.expSum_eq]
  change ComputableInPolyTime
    (fun a => ((List.range (n a)).map fun j => x a ^ j / MaxCut.TM.factQ j).sum) _ _
  polytime

theorem expTerms_polyTime {A : Type} {encA : A ↪ List Bool} {tolerance : A → ℚ}
    (ht : ComputableInPolyTime tolerance encA encRat) :
    ComputableInPolyTime (fun a => expTerms (tolerance a)) encA encUnary := by
  unfold expTerms
  have h := MaxCut.TM.clogQ_polyTime' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 4) ht)
  polytime

theorem oneMinusExpWeight_polyTime {A : Type} {encA : A ↪ List Bool} {δ x : A → ℚ}
    (hδ : ComputableInPolyTime δ encA encRat) (hx : ComputableInPolyTime x encA encRat) :
    ComputableInPolyTime (fun a => oneMinusExpWeight (δ a) (x a)) encA encRat := by
  unfold oneMinusExpWeight
  have htol := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' hδ hx) (ComputableInPolyTime.const 4)
  have hsum := expSum_polyTime (expTerms_polyTime htol) (ComputableInPolyTime.rat_neg.comp hx)
  exact ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const 1) hsum

theorem baselineWeight_polyTime {A : Type} {encA : A ↪ List Bool} {δ x : A → ℚ}
    (hδ : ComputableInPolyTime δ encA encRat) (hx : ComputableInPolyTime x encA encRat) :
    ComputableInPolyTime (fun a => baselineWeight (δ a) (x a)) encA encRat := by
  unfold baselineWeight
  have h := oneMinusExpWeight_polyTime hδ hx
  refine (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) h).of_enc_eq fun _ => ?_
  rw [one_div]

private theorem scoreRatAbs_polyTime {A : Type} {encA : A ↪ List Bool} {f : A → ℚ}
    (hf : ComputableInPolyTime f encA encRat) :
    ComputableInPolyTime (fun a => |f a|) encA encRat := by
  have hn := ComputableInPolyTime.rat_lt' hf (ComputableInPolyTime.const 0)
  refine (ComputableInPolyTime.ite hn (ComputableInPolyTime.rat_neg.comp hf) hf).of_enc_eq fun a => ?_
  by_cases h : f a < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

/-- A unary upper bound on the number of rescaling factors discharges the only magnitude
dependence in the rational exponential routine. Its Taylor degree depends on bit lengths. -/
theorem expWeight_polyTime {A : Type} {encA : A ↪ List Bool} {δ x : A → ℚ} {pad : A → ℕ}
    (hδ : ComputableInPolyTime δ encA encRat) (hx : ComputableInPolyTime x encA encRat)
    (hp : ComputableInPolyTime pad encA encUnary) (hb : ∀ a, ⌈|x a|⌉₊ + 1 ≤ pad a) :
    ComputableInPolyTime (fun a => expWeight (δ a) (x a)) encA encRat := by
  let scale (a : A) := ⌈|x a|⌉₊ + 1
  have hscaleBin : ComputableInPolyTime scale encA encNat :=
    ComputableInPolyTime.binary_add' (MaxCut.TM.natCeil_polyTime' (scoreRatAbs_polyTime hx))
      (ComputableInPolyTime.const 1)
  have hscale : ComputableInPolyTime scale encA encUnary :=
    (ComputableInPolyTime.binary_min_unary' hp hscaleBin).of_enc_eq
      fun a => congrArg encUnary (Nat.min_eq_right (hb a)).symm
  have hscaleQ := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hscale)
  have htol := ComputableInPolyTime.rat_div' hδ
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 8) hscaleQ)
  have hterm := expSum_polyTime (expTerms_polyTime htol) (ComputableInPolyTime.rat_div' hx hscaleQ)
  unfold expWeight
  change ComputableInPolyTime
    (fun a => MaxCut.expSum (expTerms (δ a / (8 * scale a))) (x a / scale a) ^ scale a) encA encRat
  polytime

theorem thresholdWeight_polyTime {A : Type} {encA : A ↪ List Bool}
    {δ lam ζ threshold : A → ℚ} {level pad : A → ℕ} {last : A → Bool}
    (hδ : ComputableInPolyTime δ encA encRat) (hl : ComputableInPolyTime lam encA encRat)
    (hζ : ComputableInPolyTime ζ encA encRat) (hT : ComputableInPolyTime threshold encA encRat)
    (hk : ComputableInPolyTime level encA encUnary) (hlast : ComputableInPolyTime last encA encBool)
    (hp : ComputableInPolyTime pad encA encUnary)
    (hb : ∀ a, ⌈|lam a * ((level a : ℚ) - threshold a)|⌉₊ + 1 ≤ pad a) :
    ComputableInPolyTime (fun a => thresholdWeight (δ a) (lam a) (ζ a) (threshold a) (level a) (last a))
      encA encRat := by
  have hδ' := ComputableInPolyTime.rat_div' hδ (ComputableInPolyTime.const 2)
  have hkQ := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hk)
  have hexp := expWeight_polyTime hδ'
    (ComputableInPolyTime.rat_mul' hl (ComputableInPolyTime.rat_sub' hkQ hT)) hp hb
  exact ComputableInPolyTime.rat_mul' hexp
    (ComputableInPolyTime.ite hlast (ComputableInPolyTime.const 1) (oneMinusExpWeight_polyTime hδ' hζ))

/-- The exact threshold arguments use only linearly many scale factors in the number of levels. -/
theorem thresholdWeightScale_le {lam threshold : ℚ} {k levels : ℕ}
    (hl : 0 < lam) (hl₁ : lam ≤ 1) (hT₀ : 0 ≤ threshold)
    (hT₁ : threshold ≤ (k : ℚ) + 1 / lam + 1) (hk : k ≤ levels) :
    ⌈|lam * ((k : ℚ) - threshold)|⌉₊ + 1 ≤ levels + 3 := by
  have hUpper : lam * ((k : ℚ) - threshold) ≤ (levels : ℚ) := calc
    _ ≤ lam * (k : ℚ) := mul_le_mul_of_nonneg_left (sub_le_self _ hT₀) hl.le
    _ ≤ (k : ℚ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hl₁
    _ ≤ _ := by exact_mod_cast hk
  have hLower : -2 ≤ lam * ((k : ℚ) - threshold) := by
    have h := mul_le_mul_of_nonneg_left hT₁ hl.le
    have hh : lam * (1 / lam) = 1 := by field_simp
    nlinarith only [h, hh, hl₁]
  have hs : ⌈|lam * ((k : ℚ) - threshold)|⌉₊ ≤ levels + 2 := by
    apply Nat.ceil_le.2
    push_cast
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℚ) levels], by linarith⟩
  omega

end ListDecoding.ScoreMixture
