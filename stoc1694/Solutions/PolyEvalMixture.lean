import Solutions.PolyEvalDyadic
import Solutions.PolyEvalCoinArithmetic

set_option autoImplicit false

/-! Stable rational formulas for the three mixture probabilities of Lemma A.30. -/

namespace PurePrivacy1694.PolyEval

open KSA37 PolyComputable PolyRational

private abbrev pairCodec := citedCodec.prod citedCodec

/-- Formula (A.57) in terms of a bounded exponential, with the two arguments
clipped to their valid ranges. -/
def extensionCenter (p : ℚ × ℚ) : ℚ :=
  (1 - clipUnit p.2) / (1 + (max 1 p.1 - 1) * clipUnit p.2)

theorem poly_extensionCenter : PolyComputable pairCodec citedCodec extensionCenter := by
  have one : PolyComputable pairCodec citedCodec (fun _ => (1 : ℚ)) := const 1
  have e := poly_clipUnit.comp (snd : PolyComputable pairCodec citedCodec Prod.snd)
  have R : PolyComputable pairCodec citedCodec (fun p => max 1 p.1) := by
    have cmp := poly_rat_le.comp (one.pair (fst : PolyComputable pairCodec citedCodec Prod.fst))
    exact (cond cmp fst one).congr fun p => by by_cases hp : 1 ≤ p.1 <;> simp [hp, max_def]
  have m := poly_rat_sub.comp (R.pair one)
  have d := poly_rat_add.comp (one.pair (poly_rat_mul.comp (m.pair e)))
  have a := poly_rat_sub.comp (one.pair e)
  exact poly_rat_div.comp (a.pair d)

/-- The bounded-exponential form of the extension weight. -/
theorem weight_neg_exp (R s t : ℝ) :
    weight R s t = (1 - Real.exp (-(s * t))) / (1 + (R - 1) * Real.exp (-(s * t))) := by
  have h := (Real.exp_pos (s * t)).ne'
  rw [weight, Real.exp_neg]
  have hn : 1 - (Real.exp (s * t))⁻¹ = (Real.exp (s * t) - 1) / Real.exp (s * t) := by
    field_simp [h]
  have hd : 1 + (R - 1) * (Real.exp (s * t))⁻¹ = (Real.exp (s * t) + R - 1) / Real.exp (s * t) := by
    field_simp [h]
    ring
  rw [hn, hd, div_div_div_cancel_right₀ h]

/-- Error of the rational extension center on the exact `numV` target. -/
theorem extensionCenter_error {R s t : ℝ} (hR : 1 ≤ R) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (r e : ℚ) :
    |(extensionCenter (r, e) : ℝ) - weight R s t| ≤
      (max 1 (r : ℝ)) * |(e : ℝ) - Real.exp (-(s * t))| + |(r : ℝ) - R| := by
  let u : ℝ := (clipUnit e : ℝ)
  let v : ℝ := Real.exp (-(s * t))
  let r' : ℝ := max 1 (r : ℝ)
  have hu : 0 ≤ u := by
    dsimp [u, clipUnit]
    push_cast
    exact le_max_left _ _
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    simpa [v] using Real.exp_monotone (neg_nonpos.mpr (mul_nonneg hs ht))
  have hr : 1 ≤ r' := le_max_left _ _
  have hd : 1 ≤ 1 + (r' - 1) * u := by linarith [mul_nonneg (sub_nonneg.mpr hr) hu]
  have hD : 1 ≤ 1 + (R - 1) * v := by linarith [mul_nonneg (sub_nonneg.mpr hR) hv.1]
  have hprob : (1 - v) / (1 + (R - 1) * v) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← weight_neg_exp R s t]
    exact ⟨weight_nonneg _ _ _ hR hs ht, weight_le_one _ _ _ hR⟩
  have e₀ := probability_div_error (a := 1 - u) (d := 1 + (r' - 1) * u)
    (by linarith : 0 < 1 + (r' - 1) * u) (by linarith : 1 + (R - 1) * v ≠ 0) hprob
  have hnum : |(1 - u) - (1 - v)| = |u - v| := by
    rw [show 1 - u - (1 - v) = v - u by ring, abs_sub_comm]
  have hden : |1 + (r' - 1) * u - (1 + (R - 1) * v)| ≤
      (r' - 1) * |u - v| + |r' - R| := by
    rw [show 1 + (r' - 1) * u - (1 + (R - 1) * v) = (r' - 1) * (u - v) + (r' - R) * v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr), abs_of_nonneg hv.1]
    exact add_le_add (le_refl _) (mul_le_of_le_one_right (abs_nonneg _) hv.2)
  have huh := clipUnit_error e hv
  have hrh : |r' - R| ≤ |(r : ℝ) - R| := by
    rcases le_or_gt (r : ℝ) 1 with h | h
    · dsimp [r']
      rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr hR),
        abs_of_nonpos (sub_nonpos.mpr (h.trans hR))]
      linarith
    · simp [r', max_eq_right h.le]
  rw [weight_neg_exp R s t]
  change |(extensionCenter (r, e) : ℝ) - (1 - v) / (1 + (R - 1) * v)| ≤ _
  have he : (extensionCenter (r, e) : ℝ) = (1 - u) / (1 + (r' - 1) * u) := by
    simp [extensionCenter, u, r', Rat.cast_max]
  rw [he]
  refine e₀.trans ((div_le_self (by positivity) hd).trans ?_)
  rw [hnum]
  calc
    _ ≤ |u - v| + ((r' - 1) * |u - v| + |r' - R|) := add_le_add (le_refl _) hden
    _ = r' * |u - v| + |r' - R| := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left huh (by linarith)) hrh

/-- The quotient of (A.51), given approximations to its numerator and to
`exp εp`. -/
def repairCenter (p : ℚ × ℚ) : ℚ := p.1 / (p.2 - 1 + p.1)

theorem poly_repairCenter : PolyComputable pairCodec citedCodec repairCenter := by
  have a : PolyComputable pairCodec citedCodec Prod.fst := fst
  have p : PolyComputable pairCodec citedCodec Prod.snd := snd
  have d := poly_rat_add.comp ((poly_rat_sub.comp (p.pair (const 1))).pair a)
  exact poly_rat_div.comp (a.pair d)

theorem repairCenter_error {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp) (x p : ℚ)
    (hp : 0 < (p : ℝ) - 1 + (x : ℝ)) :
    let X := (2 : ℝ) ^ n * (1 + Real.exp I.εa) * A37Inputs.tauIn n
    |(repairCenter (x, p) : ℝ) - I.lamIn| ≤
      (2 * |(x : ℝ) - X| + |(p : ℝ) - Real.exp I.εp|) / ((p : ℝ) - 1 + (x : ℝ)) := by
  dsimp only
  let X := (2 : ℝ) ^ n * (1 + Real.exp I.εa) * A37Inputs.tauIn n
  have hx : 0 ≤ X := by unfold X A37Inputs.tauIn; positivity
  have hδ : 0 < Real.exp I.εp - 1 := by
    have he := Real.exp_lt_exp.mpr I.εp_pos
    simpa using he
  have hlam : I.lamIn = X / (Real.exp I.εp - 1 + X) := by
    rw [I.lamIn_eq_paper]
    simp [KS.FiniteRepair.repairWeight, X]
  have hprob : X / (Real.exp I.εp - 1 + X) ∈ Set.Icc (0 : ℝ) 1 :=
    hlam ▸ ⟨I.lamIn_mem.1, I.lamIn_mem.2⟩
  have h := probability_div_error (a := (x : ℝ)) hp (by linarith) hprob
  rw [← hlam] at h
  simp only [repairCenter, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one]
  refine h.trans (div_le_div_of_nonneg_right ?_ hp.le)
  rw [show (p : ℝ) - 1 + (x : ℝ) - (Real.exp I.εp - 1 + X) =
    ((p : ℝ) - Real.exp I.εp) + ((x : ℝ) - X) by ring]
  linarith [abs_add_le ((p : ℝ) - Real.exp I.εp) ((x : ℝ) - X)]

/-- The reference mixture (A.55) from approximations to its outer terms. -/
def referenceCenter (p : ℚ × ℚ) : ℚ := 1 - clipUnit (p.1 / p.2)

theorem poly_referenceCenter : PolyComputable pairCodec citedCodec referenceCenter := by
  have h := poly_clipUnit.comp (poly_rat_div : PolyComputable pairCodec citedCodec _)
  exact poly_rat_sub.comp ((const 1).pair h)

/-- Absolute error of the rational reference center on the exact `numR` target. -/
theorem referenceCenter_error {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (b r : ℚ) (hr : 0 < (r : ℝ)) :
    let B := KSCompare.outerB (2 ^ n) I.lamIn (A37Inputs.tauIn n)
    |(referenceCenter (b, r) : ℝ) - I.rhoComp| ≤
      (|(b : ℝ) - B| + |(r : ℝ) - I.R2|) / (r : ℝ) := by
  dsimp only
  let B := KSCompare.outerB (2 ^ n) I.lamIn (A37Inputs.tauIn n)
  have he : 0 ≤ I.bσ * (n : ℝ) + 2 * I.ξ := by
    have := I.bσ_nonneg
    have := I.ξ_nonneg
    positivity
  have hK : 1 ≤ I.Kn := by
    unfold A37Inputs.Kn
    linarith [Real.one_le_exp he]
  have h0 : 0 ≤ A37Inputs.tauIn n := by unfold A37Inputs.tauIn; positivity
  have hA := KSCompare.outerWeight_mem hK h0 (by positivity : (0 : ℝ) ≤ 2 ^ n)
    I.lamIn_mem.1 I.lamIn_mem.2
  have hpro : B / I.R2 ∈ Set.Icc (0 : ℝ) 1 := hA
  have hR : I.R2 ≠ 0 := by linarith [I.one_le_R2]
  have hc := clipUnit_error (b / r) hpro
  have hcast : ((b / r : ℚ) : ℝ) = (b : ℝ) / (r : ℝ) := Rat.cast_div _ _
  rw [hcast] at hc
  simp only [referenceCenter, Rat.cast_sub, Rat.cast_one, A37Inputs.rhoComp]
  change |1 - (clipUnit (b / r) : ℝ) - (1 - KSCompare.clipWeight (B / I.R2))| ≤ _
  rw [show KSCompare.clipWeight (B / I.R2) = B / I.R2 by
      simp [KSCompare.clipWeight, min_eq_right hpro.2, max_eq_right hpro.1],
    show 1 - (clipUnit (b / r) : ℝ) - (1 - B / I.R2) =
      -((clipUnit (b / r) : ℝ) - B / I.R2) by ring,
    abs_neg]
  exact hc.trans (probability_div_error hr hR hpro)

end PurePrivacy1694.PolyEval
