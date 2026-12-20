import Solutions.KSPrivacyRepair

/-!
# General finite-output TV repair, Lemma 8.15

The exact paper weight is used, with no small-ε approximation. The repair is an
actual normalized PMF mixture. The theorem includes τ=0, εa=0, and every larger
weight up to one, with both total-variation utility bounds. Arbitrary real weights
are analytical probabilities here; this file makes no finite-bit runtime claim.
-/

set_option autoImplicit false

namespace PurePrivacy1694.KS.FiniteRepair

open SBM1694FiniteWalk SBM
open scoped BigOperators ENNReal

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- A genuine finite PMF mixture, with the second component selected with weight w. -/
def mixtureLaw (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (P U : PMF Ω) : PMF Ω :=
  PMF.ofFintype (fun x => ENNReal.ofReal ((1 - w) * mass P x + w * mass U x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (mass_nonneg P x))
        (mul_nonneg hw (mass_nonneg U x))),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass_sum, mass_sum]
    simp)

theorem mixtureLaw_mass (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (P U : PMF Ω) (x : Ω) :
    mass (mixtureLaw w hw hw1 P U) x = (1 - w) * mass P x + w * mass U x := by
  rw [mass, mixtureLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (mass_nonneg P x))
    (mul_nonneg hw (mass_nonneg U x))

@[simp] theorem mixtureLaw_zero (P U : PMF Ω) :
    mixtureLaw 0 (by norm_num) (by norm_num) P U = P := by
  ext x
  simp [mixtureLaw, PMF.ofFintype_apply, mass, ENNReal.ofReal_toReal (P.apply_ne_top x)]

theorem mixtureLaw_eventMass (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (P U : PMF Ω) (A : Set Ω) :
    eventMass (mass (mixtureLaw w hw hw1 P U)) A =
      (1 - w) * eventMass (mass P) A + w * eventMass (mass U) A := by
  classical
  unfold eventMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp [mixtureLaw_mass]

theorem totalVariation_nonneg (P R : PMF Ω) : 0 ≤ totalVariation P R := by
  unfold totalVariation
  positivity

theorem totalVariation_le_one (P R : PMF Ω) : totalVariation P R ≤ 1 := by
  have hs : (∑ x, |mass P x - mass R x|) ≤ 2 := by
    calc
      _ ≤ ∑ x, (mass P x + mass R x) := by
        apply Finset.sum_le_sum
        intro x _
        apply abs_le.mpr
        constructor <;> linarith [mass_nonneg P x, mass_nonneg R x]
      _ = 2 := by rw [Finset.sum_add_distrib, mass_sum, mass_sum]; norm_num
  unfold totalVariation
  linarith

/-- Exact change caused by the mixture, before the universal bound TV≤1. -/
theorem mixtureLaw_tv_self (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (P U : PMF Ω) :
    totalVariation (mixtureLaw w hw hw1 P U) P = w * totalVariation U P := by
  unfold totalVariation
  have h (x : Ω) : |mass (mixtureLaw w hw hw1 P U) x - mass P x| =
      w * |mass U x - mass P x| := by
    rw [mixtureLaw_mass, show (1 - w) * mass P x + w * mass U x - mass P x =
      w * (mass U x - mass P x) by ring, abs_mul, abs_of_nonneg hw]
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

theorem mixtureLaw_tv_reference (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (P U R : PMF Ω) :
    totalVariation (mixtureLaw w hw hw1 P U) R ≤
      (1 - w) * totalVariation P R + w * totalVariation U R := by
  have hs : (∑ x, |mass (mixtureLaw w hw hw1 P U) x - mass R x|) ≤
      (1 - w) * (∑ x, |mass P x - mass R x|) +
        w * (∑ x, |mass U x - mass R x|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [mixtureLaw_mass, show (1 - w) * mass P x + w * mass U x - mass R x =
      (1 - w) * (mass P x - mass R x) + w * (mass U x - mass R x) by ring]
    simpa only [abs_mul, abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr hw1)] using
      abs_add_le ((1 - w) * (mass P x - mass R x)) (w * (mass U x - mass R x))
  unfold totalVariation
  linarith

/-- Both utility conclusions of Lemma 8.15 hold for any mixture component U. -/
theorem mixtureLaw_utility (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (P U R : PMF Ω) (τ : ℝ) (hTV : totalVariation P R ≤ τ) :
    totalVariation (mixtureLaw w hw hw1 P U) P ≤ w ∧
    totalVariation (mixtureLaw w hw hw1 P U) R ≤ w + (1 - w) * τ := by
  constructor
  · rw [mixtureLaw_tv_self]
    simpa using mul_le_mul_of_nonneg_left (totalVariation_le_one U P) hw
  · calc
      _ ≤ (1 - w) * totalVariation P R + w * totalVariation U R :=
        mixtureLaw_tv_reference w hw hw1 P U R
      _ ≤ (1 - w) * τ + w * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hTV (sub_nonneg.mpr hw1))
        (mul_le_mul_of_nonneg_left (totalVariation_le_one U R) hw)
      _ = _ := by ring

/-- The exact coefficient in (8.42), with N the output cardinality. -/
def repairWeight (N : ℕ) (εa εp τ : ℝ) : ℝ :=
  (N : ℝ) * (1 + Real.exp εa) * τ /
    (Real.exp εp - 1 + (N : ℝ) * (1 + Real.exp εa) * τ)

@[simp] theorem repairWeight_zero (N : ℕ) (εa εp : ℝ) : repairWeight N εa εp 0 = 0 := by
  simp [repairWeight]

omit [Fintype Ω] in
theorem repairWeight_mem (N : ℕ) (εa εp τ : ℝ) (hεp : 0 < εp) (hτ : 0 ≤ τ) :
    0 ≤ repairWeight N εa εp τ ∧ repairWeight N εa εp τ ≤ 1 := by
  have he : 0 < Real.exp εp - 1 := by
    have h := Real.exp_lt_exp.mpr hεp
    simpa using h
  have hnum : 0 ≤ (N : ℝ) * (1 + Real.exp εa) * τ := by positivity
  have hden : 0 < Real.exp εp - 1 + (N : ℝ) * (1 + Real.exp εa) * τ := by linarith
  constructor
  · exact div_nonneg hnum hden.le
  · apply (div_le_iff₀ hden).mpr
    linarith

/-- The exact weight cancels the per-atom additive privacy error. -/
theorem repairWeight_budget (N : ℕ) (εa εp τ : ℝ)
    (hN : 0 < N) (hεp : 0 < εp) (hτ : 0 ≤ τ) :
    (1 - repairWeight N εa εp τ) * ((1 + Real.exp εa) * τ) =
      repairWeight N εa εp τ * (Real.exp εp - 1) / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have he : 0 < Real.exp εp - 1 := by
    have h := Real.exp_lt_exp.mpr hεp
    simpa using h
  have hden : 0 < Real.exp εp - 1 + (N : ℝ) * (1 + Real.exp εa) * τ :=
    add_pos_of_pos_of_nonneg he (by positivity)
  unfold repairWeight
  field_simp
  ring

/-- Increasing the repair weight preserves the scalar privacy budget. -/
theorem largerWeight_budget (N : ℕ) (εa εp τ w : ℝ)
    (hN : 0 < N) (hεp : 0 < εp) (hτ : 0 ≤ τ)
    (hw : repairWeight N εa εp τ ≤ w) :
    (1 - w) * ((1 + Real.exp εa) * τ) ≤ w * (Real.exp εp - 1) / (N : ℝ) := by
  have ha : 0 ≤ (1 + Real.exp εa) * τ := by positivity
  have he : 0 ≤ (Real.exp εp - 1) / (N : ℝ) := by
    apply div_nonneg
    · have h := Real.exp_le_exp.mpr hεp.le
      simpa using h
    · positivity
  calc
    _ ≤ (1 - repairWeight N εa εp τ) * ((1 + Real.exp εa) * τ) :=
      mul_le_mul_of_nonneg_right (by linarith) ha
    _ = repairWeight N εa εp τ * (Real.exp εp - 1) / (N : ℝ) :=
      repairWeight_budget N εa εp τ hN hεp hτ
    _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hw he

/-- TV approximation costs exactly (1+exp εa)τ in each output atom. -/
theorem approximate_private_atom_exact (P P' R R' : PMF Ω) (εa τ : ℝ)
    (hpriv : ∀ x, mass R x ≤ Real.exp εa * mass R' x)
    (hTV : totalVariation P R ≤ τ) (hTV' : totalVariation P' R' ≤ τ) (x : Ω) :
    mass P x ≤ Real.exp εa * mass P' x + (1 + Real.exp εa) * τ := by
  have he := abs_le.mp ((mass_sub_le_totalVariation P R x).trans hTV)
  have he' := abs_le.mp ((mass_sub_le_totalVariation P' R' x).trans hTV')
  calc
    mass P x ≤ mass R x + τ := by linarith
    _ ≤ Real.exp εa * mass R' x + τ := add_le_add (hpriv x) le_rfl
    _ ≤ Real.exp εa * (mass P' x + τ) + τ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith : mass R' x ≤ mass P' x + τ)
        (Real.exp_pos εa).le) le_rfl
    _ = _ := by ring

/-- The scalar absorption argument uses the target privacy exponent directly. -/
theorem repair_atom (p p' u a w εa εp : ℝ)
    (hp' : 0 ≤ p') (_hw : 0 ≤ w) (hw1 : w ≤ 1) (hε : εa ≤ εp)
    (happrox : p ≤ Real.exp εa * p' + a)
    (hbudget : (1 - w) * a ≤ w * (Real.exp εp - 1) * u) :
    (1 - w) * p + w * u ≤ Real.exp εp * ((1 - w) * p' + w * u) := by
  have hm : (1 - w) * p ≤ Real.exp εp * ((1 - w) * p') + (1 - w) * a := by
    calc
      _ ≤ (1 - w) * (Real.exp εa * p' + a) :=
        mul_le_mul_of_nonneg_left happrox (sub_nonneg.mpr hw1)
      _ = Real.exp εa * ((1 - w) * p') + (1 - w) * a := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε)
          (mul_nonneg (sub_nonneg.mpr hw1) hp')) le_rfl
  calc
    _ ≤ Real.exp εp * ((1 - w) * p') + ((1 - w) * a + w * u) := by linarith
    _ ≤ Real.exp εp * ((1 - w) * p') + (w * (Real.exp εp - 1) * u + w * u) :=
      add_le_add le_rfl (add_le_add hbudget le_rfl)
    _ = _ := by ring

variable [Nonempty Ω]

/-- Uniform-mixture repair on an arbitrary finite output alphabet. -/
def uniformRepairLaw (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (P : PMF Ω) : PMF Ω :=
  mixtureLaw w hw hw1 P (PMF.uniformOfFintype Ω)

theorem uniform_mass (x : Ω) : mass (PMF.uniformOfFintype Ω) x = (Fintype.card Ω : ℝ)⁻¹ := by
  simp [mass, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]

/-- Full privacy conclusion of Lemma 8.15, including every larger mixing weight. -/
theorem uniformRepair_private {D : Type*} (adj : D → D → Prop)
    (P R : D → PMF Ω) (εa εp τ w : ℝ)
    (hεp : 0 < εp) (_hεa : 0 ≤ εa) (hε : εa ≤ εp) (hτ : 0 ≤ τ)
    (hw : repairWeight (Fintype.card Ω) εa εp τ ≤ w) (hw1 : w ≤ 1)
    (href : Gated.PureDP adj R εa) (hTV : ∀ d, totalVariation (P d) (R d) ≤ τ) :
    Gated.PureDP adj
      (fun d => uniformRepairLaw w (le_trans (repairWeight_mem _ _ _ _ hεp hτ).1 hw) hw1 (P d)) εp := by
  apply finite_pureDP_of_atom_inequality
  intro d d' hadj x
  change mass (uniformRepairLaw _ _ _ (P d)) x ≤ Real.exp εp * mass (uniformRepairLaw _ _ _ (P d')) x
  simp only [uniformRepairLaw, mixtureLaw_mass]
  apply repair_atom _ _ _ ((1 + Real.exp εa) * τ) w εa εp
    (mass_nonneg _ _) (le_trans (repairWeight_mem _ _ _ _ hεp hτ).1 hw) hw1 hε
  · exact approximate_private_atom_exact (P d) (P d') (R d) (R d') εa τ
      (fun y => Gated.atom_le_of_private href hadj y) (hTV d) (hTV d') x
  · rw [uniform_mass]
    simpa only [div_eq_mul_inv] using largerWeight_budget (Fintype.card Ω) εa εp τ w
      Fintype.card_pos hεp hτ hw

/-- The complete paper conclusion: exact-weight privacy and both TV bounds.
The stated range τ≤1 is unnecessary for the argument, so the result is slightly stronger. -/
theorem lemma8_20 {D : Type*} (adj : D → D → Prop) (P R : D → PMF Ω)
    (εa εp τ : ℝ) (hεp : 0 < εp) (hεa : 0 ≤ εa) (hε : εa ≤ εp) (hτ : 0 ≤ τ)
    (href : Gated.PureDP adj R εa) (hTV : ∀ d, totalVariation (P d) (R d) ≤ τ) :
    let w := repairWeight (Fintype.card Ω) εa εp τ
    let hw := repairWeight_mem (Fintype.card Ω) εa εp τ hεp hτ
    Gated.PureDP adj (fun d => uniformRepairLaw w hw.1 hw.2 (P d)) εp ∧
      ∀ d, totalVariation (uniformRepairLaw w hw.1 hw.2 (P d)) (P d) ≤ w ∧
        totalVariation (uniformRepairLaw w hw.1 hw.2 (P d)) (R d) ≤ w + (1 - w) * τ := by
  dsimp only
  constructor
  · exact uniformRepair_private adj P R εa εp τ _ hεp hεa hε hτ le_rfl
      (repairWeight_mem _ _ _ _ hεp hτ).2 href hTV
  · intro d
    exact mixtureLaw_utility _ (repairWeight_mem _ _ _ _ hεp hτ).1
      (repairWeight_mem _ _ _ _ hεp hτ).2 (P d) (PMF.uniformOfFintype Ω) (R d) τ (hTV d)

/-- The full statement for any larger mixing weight, with that weight substituted
in both utility bounds as required in the final sentence of Lemma 8.15. -/
theorem lemma8_20_largerWeight {D : Type*} (adj : D → D → Prop) (P R : D → PMF Ω)
    (εa εp τ w : ℝ) (hεp : 0 < εp) (hεa : 0 ≤ εa) (hε : εa ≤ εp) (hτ : 0 ≤ τ)
    (hw : repairWeight (Fintype.card Ω) εa εp τ ≤ w) (hw1 : w ≤ 1)
    (href : Gated.PureDP adj R εa) (hTV : ∀ d, totalVariation (P d) (R d) ≤ τ) :
    let hw0 := (repairWeight_mem (Fintype.card Ω) εa εp τ hεp hτ).1.trans hw
    Gated.PureDP adj (fun d => uniformRepairLaw w hw0 hw1 (P d)) εp ∧
      ∀ d, totalVariation (uniformRepairLaw w hw0 hw1 (P d)) (P d) ≤ w ∧
        totalVariation (uniformRepairLaw w hw0 hw1 (P d)) (R d) ≤ w + (1 - w) * τ := by
  dsimp only
  constructor
  · exact uniformRepair_private adj P R εa εp τ w hεp hεa hε hτ hw hw1 href hTV
  · intro d
    exact mixtureLaw_utility w ((repairWeight_mem _ _ _ _ hεp hτ).1.trans hw) hw1
      (P d) (PMF.uniformOfFintype Ω) (R d) τ (hTV d)

end

end PurePrivacy1694.KS.FiniteRepair
