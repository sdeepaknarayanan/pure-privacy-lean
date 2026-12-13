import Solutions.KSCanonical
import Solutions.SBMSamplerTransfer
import Solutions.SBMGatedComposition

/-!
The exact final dyadic privacy repair in submitted (A.59)--(A.61), Lemma A.36.
The simulator and comparison law are genuine PMFs. Their uniform TV approximation
and comparison-law privacy are explicit inputs; the finite simulator itself is not
constructed here. The repair coin is an executable threshold on exactly `29*n` bits.
-/

set_option autoImplicit false

namespace PurePrivacy1694.KS

open scoped BigOperators ENNReal
open SBM1694FiniteWalk SBM

noncomputable def simulationTolerance (n : ℕ) : ℝ := ((2 : ℝ) ^ (30 * n))⁻¹
noncomputable def repairWeight (n q0 : ℕ) : ℝ := 2 * (q0 : ℝ) / (2 : ℝ) ^ (29 * n)

def repairTicket (n q0 : ℕ) (r : Fin (2 ^ (29 * n))) : Bool :=
  decide (r.val < 2 * q0)

def repairCoin (n q0 : ℕ) (bits : BitBlock (29 * n)) : Bool :=
  repairTicket n q0 (blockEquivFin (29 * n) bits)

noncomputable def repairCoinLaw (n q0 : ℕ) : PMF Bool :=
  (blockLaw (29 * n)).map (repairCoin n q0)

theorem repairCoinLaw_uniform (n q0 : ℕ) :
    repairCoinLaw n q0 =
      (PMF.uniformOfFintype (Fin (2 ^ (29 * n)))).map (repairTicket n q0) := by
  rw [← blockEquivFin_uniform (29 * n), PMF.map_comp]
  rfl

theorem repairCoinLaw_true (n q0 : ℕ) (hthreshold : 2 * q0 ≤ 2 ^ (29 * n)) :
    repairCoinLaw n q0 true = (2 * q0 : ℕ) / (2 ^ (29 * n) : ℕ) := by
  classical
  rw [repairCoinLaw_uniform, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, repairTicket,
    eq_comm (a := true), decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun r =>
    if r < 2 * q0 then ((2 ^ (29 * n) : ℕ) : ℝ≥0∞)⁻¹ else 0)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (2 ^ (29 * n))).filter (fun r => r < 2 * q0) =
      Finset.range (2 * q0) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf]
  simp [div_eq_mul_inv]

theorem repairCoinLaw_mass_true (n q0 : ℕ) (hthreshold : 2 * q0 ≤ 2 ^ (29 * n)) :
    mass (repairCoinLaw n q0) true = repairWeight n q0 := by
  rw [mass, repairCoinLaw_true n q0 hthreshold]
  simp [repairWeight, ENNReal.toReal_div]

theorem repairCoinLaw_mass_false (n q0 : ℕ) (hthreshold : 2 * q0 ≤ 2 ^ (29 * n)) :
    mass (repairCoinLaw n q0) false = 1 - repairWeight n q0 := by
  have h := mass_sum (repairCoinLaw n q0)
  simp only [Fintype.sum_bool, repairCoinLaw_mass_true n q0 hthreshold] at h
  linarith

theorem repairWeight_nonneg (n q0 : ℕ) : 0 ≤ repairWeight n q0 := by
  unfold repairWeight
  positivity

theorem threshold_le_of_repairWeight_le_half (n q0 : ℕ)
    (hweight : repairWeight n q0 ≤ 1 / 2) : 2 * q0 ≤ 2 ^ (29 * n) := by
  have hp : (0 : ℝ) < 2 ^ (29 * n) := by positivity
  have h := (div_le_iff₀ hp).mp hweight
  have hreal : 2 * (q0 : ℝ) ≤ (2 : ℝ) ^ (29 * n) := by linarith
  exact_mod_cast hreal

/-- The actual finite repair coin selects either a fresh uniform canonical label
or the finite simulator. Its normalization is supplied by PMF bind. -/
noncomputable def repairLaw (n q0 : ℕ) (P : PMF (CanonicalLabel n)) :
    PMF (CanonicalLabel n) :=
  (repairCoinLaw n q0).bind (fun b => if b then uniformCanonical n else P)

theorem repairLaw_mass (n q0 : ℕ) (P : PMF (CanonicalLabel n))
    (hthreshold : 2 * q0 ≤ 2 ^ (29 * n)) (x : CanonicalLabel n) :
    mass (repairLaw n q0 P) x = (1 - repairWeight n q0) * mass P x +
      repairWeight n q0 * mass (uniformCanonical n) x := by
  have h := Gated.atom_bind (repairCoinLaw n q0)
    (fun b => if b then uniformCanonical n else P) x
  change mass (repairLaw n q0 P) x =
    ∑ b, mass (repairCoinLaw n q0) b * mass (if b then uniformCanonical n else P) x at h
  simpa only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    repairCoinLaw_mass_true n q0 hthreshold, repairCoinLaw_mass_false n q0 hthreshold,
    add_comm] using h

theorem repairLaw_eventMass (n q0 : ℕ) (P : PMF (CanonicalLabel n))
    (hthreshold : 2 * q0 ≤ 2 ^ (29 * n)) (A : Set (CanonicalLabel n)) :
    eventMass (mass (repairLaw n q0 P)) A =
      (1 - repairWeight n q0) * eventMass (mass P) A +
      repairWeight n q0 * eventMass (mass (uniformCanonical n)) A := by
  classical
  unfold eventMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp [repairLaw_mass n q0 P hthreshold]

theorem pmf_eventMass_nonneg {Ω : Type*} [Fintype Ω] (P : PMF Ω) (A : Set Ω) :
    0 ≤ eventMass (mass P) A := by
  classical
  unfold eventMass
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact mass_nonneg _ _
  · exact le_refl 0

theorem pmf_eventMass_le_one {Ω : Type*} [Fintype Ω] (P : PMF Ω) (A : Set Ω) :
    eventMass (mass P) A ≤ 1 := by
  classical
  rw [← mass_sum P]
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> simp [mass_nonneg]

/-- Utility degradation from finite simulation and the final uniform repair. -/
theorem repair_event_le_reference_add (n q0 : ℕ)
    (P R : PMF (CanonicalLabel n)) (τ : ℝ)
    (hTV : totalVariation P R ≤ τ) (hweight : repairWeight n q0 ≤ 1 / 2)
    (A : Set (CanonicalLabel n)) :
    eventMass (mass (repairLaw n q0 P)) A ≤
      eventMass (mass R) A + τ + repairWeight n q0 := by
  rw [repairLaw_eventMass n q0 P (threshold_le_of_repairWeight_le_half n q0 hweight)]
  have he := (eventMass_sub_le_totalVariation P R A).trans hTV
  have hp := pmf_eventMass_nonneg P A
  have hu := pmf_eventMass_le_one (uniformCanonical n) A
  have hl := repairWeight_nonneg n q0
  have hpu : (1 - repairWeight n q0) * eventMass (mass P) A ≤ eventMass (mass P) A := by
    nlinarith
  have huu : repairWeight n q0 * eventMass (mass (uniformCanonical n)) A ≤
      repairWeight n q0 := by nlinarith
  have he' := (abs_le.mp he).2
  linarith

theorem approximate_private_atom {Ω : Type*} [Fintype Ω]
    (P P' R R' : PMF Ω) (b τ : ℝ) (hb : b ≤ 1) (hτ : 0 ≤ τ)
    (hpriv : ∀ x, mass R x ≤ Real.exp b * mass R' x)
    (hTV : totalVariation P R ≤ τ) (hTV' : totalVariation P' R' ≤ τ) (x : Ω) :
    mass P x ≤ Real.exp b * mass P' x + 4 * τ := by
  have he := abs_le.mp ((mass_sub_le_totalVariation P R x).trans hTV)
  have he' := abs_le.mp ((mass_sub_le_totalVariation P' R' x).trans hTV')
  have hE : Real.exp b ≤ 3 :=
    (Real.exp_le_exp.mpr hb).trans Real.exp_one_lt_three.le
  calc
    mass P x ≤ mass R x + τ := by linarith
    _ ≤ Real.exp b * mass R' x + τ := add_le_add (hpriv x) le_rfl
    _ ≤ Real.exp b * (mass P' x + τ) + τ := by
      have hR : mass R' x ≤ mass P' x + τ := by linarith
      exact add_le_add (mul_le_mul_of_nonneg_left hR (Real.exp_pos b).le) le_rfl
    _ = Real.exp b * mass P' x + (1 + Real.exp b) * τ := by ring
    _ ≤ Real.exp b * mass P' x + 4 * τ := by nlinarith

/-- The scalar cancellation: the common uniform mass absorbs the additive error. -/
theorem uniform_repair_atom (p p' u w b τ : ℝ)
    (hp' : 0 ≤ p') (hu : 0 ≤ u) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hb : 0 ≤ b)
    (hτ : 0 ≤ τ) (happrox : p ≤ Real.exp b * p' + 4 * τ)
    (hbudget : 4 * τ ≤ w * (2 * b) * u) :
    (1 - w) * p + w * u ≤ Real.exp (2 * b) * ((1 - w) * p' + w * u) := by
  have hE : Real.exp b ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr (by linarith)
  have hlin : 2 * b ≤ Real.exp (2 * b) - 1 := by
    have := Real.add_one_le_exp (2 * b)
    linarith
  have hmain : (1 - w) * p ≤ Real.exp (2 * b) * ((1 - w) * p') + (1 - w) * (4 * τ) := by
    calc
      _ ≤ (1 - w) * (Real.exp b * p' + 4 * τ) :=
        mul_le_mul_of_nonneg_left happrox (by linarith)
      _ = Real.exp b * ((1 - w) * p') + (1 - w) * (4 * τ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hE (mul_nonneg (by linarith) hp')) le_rfl
  have hrest : (1 - w) * (4 * τ) + w * u ≤ Real.exp (2 * b) * (w * u) := by
    calc
      _ ≤ 4 * τ + w * u := by nlinarith
      _ ≤ w * (2 * b) * u + w * u := add_le_add hbudget le_rfl
      _ = (2 * b) * (w * u) + w * u := by ring
      _ ≤ (Real.exp (2 * b) - 1) * (w * u) + w * u :=
        add_le_add (mul_le_mul_of_nonneg_right hlin (mul_nonneg hw hu)) le_rfl
      _ = _ := by ring
  calc
    _ ≤ Real.exp (2 * b) * ((1 - w) * p') + ((1 - w) * (4 * τ) + w * u) := by linarith
    _ ≤ Real.exp (2 * b) * ((1 - w) * p') + Real.exp (2 * b) * (w * u) :=
      add_le_add le_rfl hrest
    _ = _ := by ring

/-- The constants 30n and 29n cancel against the canonical uniform atom floor. -/
theorem paper_repair_budget (n q0 : ℕ) (b : ℝ) (hb : 0 < b)
    (hq0 : 2 / b ≤ (q0 : ℝ)) (x : CanonicalLabel n) :
    4 * simulationTolerance n ≤
      repairWeight n q0 * (2 * b) * mass (uniformCanonical n) x := by
  have hq : 2 ≤ (q0 : ℝ) * b := (div_le_iff₀ hb).mp hq0
  have hτ : 0 ≤ simulationTolerance n := by unfold simulationTolerance; positivity
  have hpowers : (2 : ℝ) ^ (30 * n) = (2 : ℝ) ^ (29 * n) * (2 : ℝ) ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hid : repairWeight n q0 * (2 * b) * ((2 : ℝ) ^ n)⁻¹ =
      4 * (q0 : ℝ) * b * simulationTolerance n := by
    unfold repairWeight simulationTolerance
    rw [hpowers]
    field_simp
    ring
  calc
    4 * simulationTolerance n ≤ 4 * (q0 : ℝ) * b * simulationTolerance n :=
      mul_le_mul_of_nonneg_right (by nlinarith) hτ
    _ = repairWeight n q0 * (2 * b) * ((2 : ℝ) ^ n)⁻¹ := hid.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (uniformCanonical_mass_floor n x)
      (mul_nonneg (repairWeight_nonneg n q0) (by linarith))

/-- Lemma A.36 on the large-size branch, for the actual dyadic repair PMF. -/
theorem finite_uniform_repair_pureDP {D : Type*} (adj : D → D → Prop)
    (n q0 : ℕ) (P R : D → PMF (CanonicalLabel n)) (b ε : ℝ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hq0 : 2 / b ≤ (q0 : ℝ))
    (hweight : repairWeight n q0 ≤ 1 / 2) (hε : 2 * b ≤ ε)
    (href : Gated.PureDP adj R b)
    (hTV : ∀ d, totalVariation (P d) (R d) ≤ simulationTolerance n) :
    Gated.PureDP adj (fun d => repairLaw n q0 (P d)) ε := by
  apply Gated.private_mono (ε := 2 * b) _ hε
  apply finite_pureDP_of_atom_inequality
  intro d d' hadj x
  change mass (repairLaw n q0 (P d)) x ≤
    Real.exp (2 * b) * mass (repairLaw n q0 (P d')) x
  have ht := threshold_le_of_repairWeight_le_half n q0 hweight
  rw [repairLaw_mass n q0 (P d) ht, repairLaw_mass n q0 (P d') ht]
  apply uniform_repair_atom _ _ _ _ b (simulationTolerance n)
    (mass_nonneg _ _) (mass_nonneg _ _) (repairWeight_nonneg n q0)
    (by linarith) hb.le (by unfold simulationTolerance; positivity)
  · apply approximate_private_atom (P d) (P d') (R d) (R d') b (simulationTolerance n)
      hb1 (by unfold simulationTolerance; positivity) _ (hTV d) (hTV d') x
    intro y
    exact Gated.atom_le_of_private href hadj y
  · exact paper_repair_budget n q0 b hb hq0 x

theorem graph_independent_pureDP {D Ω : Type*} [Fintype Ω]
    (adj : D → D → Prop) (P : PMF Ω) (ε : ℝ) (hε : 0 ≤ ε) :
    Gated.PureDP adj (fun _ => P) ε := by
  apply finite_pureDP_of_atom_inequality
  intro d d' _ x
  have hexp : 1 ≤ Real.exp ε := by simpa using Real.exp_le_exp.mpr hε
  simpa [Gated.atom, mass] using mul_le_mul_of_nonneg_right hexp (mass_nonneg P x)

/-- Public small-size branch, including the unique empty label at n=0. -/
noncomputable def finalLaw (n cutoff q0 : ℕ) (P : PMF (CanonicalLabel n)) :
    PMF (CanonicalLabel n) :=
  if n = 0 ∨ n < cutoff then uniformCanonical n else repairLaw n q0 P

theorem finalLaw_small_private {D : Type*} (adj : D → D → Prop)
    (n cutoff q0 : ℕ) (P : D → PMF (CanonicalLabel n)) (ε : ℝ)
    (hsmall : n = 0 ∨ n < cutoff) (hε : 0 ≤ ε) :
    Gated.PureDP adj (fun d => finalLaw n cutoff q0 (P d)) ε := by
  simpa only [finalLaw, hsmall, if_true] using graph_independent_pureDP adj (uniformCanonical n) ε hε

theorem finalLaw_private {D : Type*} (adj : D → D → Prop)
    (n cutoff q0 : ℕ) (P R : D → PMF (CanonicalLabel n)) (b ε : ℝ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hq0 : 2 / b ≤ (q0 : ℝ))
    (hweight : cutoff ≤ n → repairWeight n q0 ≤ 1 / 2) (hε : 2 * b ≤ ε)
    (href : Gated.PureDP adj R b)
    (hTV : ∀ d, totalVariation (P d) (R d) ≤ simulationTolerance n) :
    Gated.PureDP adj (fun d => finalLaw n cutoff q0 (P d)) ε := by
  by_cases hs : n = 0 ∨ n < cutoff
  · exact finalLaw_small_private adj n cutoff q0 P ε hs (by linarith)
  · simpa only [finalLaw, hs, if_false] using finite_uniform_repair_pureDP adj n q0 P R b ε
      hb hb1 hq0 (hweight (by omega)) hε href hTV

end PurePrivacy1694.KS
