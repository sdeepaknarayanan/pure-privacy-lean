module

public import MaxCut.ReleaseConcrete
public import MaxCut.Selection

@[expose] public section

/-!
# The executed selection

* `catDraw`: a draw from exact rational probabilities `pr` on `Fin N`, from one block; within
  `e^{±a}` of every law with these probabilities (`catDraw_envelope`) once `N 2^{-q} ≤ a p₀/16`
  for a floor `p₀` of `pr`.
* `selProb`: with a rational base `β ≥ 1`, the selector `selectLaw (4 log β)` has the rational
  probabilities `β^{c_j} / ∑ β^{c_{j'}}` (`selectLaw_eq_selProb`), at least `β^{-E}/J` when every
  cut value is at most `E` (`floor_le_selProb`).
-/

set_option autoImplicit false

open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

open Classical

/-! ### Exact rational categorical draws -/

variable {N : ℕ}

/-- A draw from rational probabilities on `Fin N`, from one block. -/
def catDraw (hN : 0 < N) (q : ℕ) (pr : Fin N → ℚ) (b : BitBlock q) : Fin N :=
  (oe hN).symm (pick q (fun i ↦ pr ((oe hN).symm (some i))) b)

theorem catDraw_envelope (hN : 0 < N) (q : ℕ) {pr : Fin N → ℚ} (P : PMF (Fin N))
    (hP : ∀ z, P z = ENNReal.ofReal (pr z)) (hpr0 : ∀ z, 0 ≤ pr z) (hsum : ∑ z, pr z = 1)
    {p₀ a : ℝ} (hp₀ : 0 ≤ p₀) (hfloor : ∀ z, p₀ ≤ pr z) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : (N : ℝ) * (2 ^ q : ℝ)⁻¹ ≤ a * p₀ / 16) :
    Envelope P ((blockLaw q).map (catDraw hN q pr)) a := by
  set lower : Fin (N - 1) → ℚ := fun i ↦ pr ((oe hN).symm (some i))
  have hsumR : ∑ z, (pr z : ℝ) = 1 := by exact_mod_cast hsum
  have hsplit := hsumR
  rw [← (oe hN).symm.sum_comp, Fintype.sum_option] at hsplit
  have hlo : ∀ i, 0 ≤ lower i := fun i ↦ hpr0 _
  have hsum1 : ∑ i, (lower i : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ pr ((oe hN).symm none) := by exact_mod_cast hpr0 _
    simp only [lower]; linarith
  have hts := transitionCounts_sum_of q lower hlo hsum1
  have hideal : ∀ o, idealAtom lower o = pr ((oe hN).symm o) := by
    intro o
    cases o with
    | some i => rfl
    | none => simp only [idealAtom, withRemainder, lower]; linarith
  have hmassLaw : ∀ o, mass (P.map (oe hN)) o = idealAtom lower o := by
    intro o
    rw [mass, map_equiv_apply, hP, hideal, ENNReal.toReal_ofReal (by exact_mod_cast hpr0 _)]
  have hq' : (((N - 1 : ℕ) : ℝ) + 1) * (2 ^ q : ℝ)⁻¹ ≤ a * p₀ / 16 := by
    rw [show (((N - 1 : ℕ) : ℝ) + 1) = N by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    exact hq
  have henv : Envelope (P.map (oe hN)) (roundedOptionLaw q lower hts) a := by
    refine Envelope.of_mass fun o ↦ ?_
    rw [hmassLaw]
    exact pick_envelope q lower hlo hsum1 hts hp₀ (fun o ↦ by rw [hideal]; exact hfloor _) ha ha1
      hq' o
  have h2 := henv.map (oe hN).symm
  rw [map_equiv_symm_map] at h2
  have hlaw : (blockLaw q).map (catDraw hN q pr) = (roundedOptionLaw q lower hts).map (oe hN).symm := by
    rw [← blockLaw_map_pick q _ hts, PMF.map_comp]; rfl
  rw [hlaw]
  exact h2

/-! ### The selector with a rational base -/

variable {n J : ℕ}

/-- The weights `β^{c_j}`. -/
noncomputable def selWt (β : ℚ) (cuts : Fin J → Fin n → Bool) (G : SimpleGraph (Fin n))
    (j : Fin J) : ℚ :=
  β ^ cutSize G (cuts j)

/-- The rational probabilities of the selector. -/
noncomputable def selProb (β : ℚ) (cuts : Fin J → Fin n → Bool) (G : SimpleGraph (Fin n))
    (j : Fin J) : ℚ :=
  selWt β cuts G j / ∑ j', selWt β cuts G j'

theorem selWt_pos {β : ℚ} (hβ : 0 < β) (cuts : Fin J → Fin n → Bool) (G : SimpleGraph (Fin n))
    (j : Fin J) : 0 < selWt β cuts G j := by unfold selWt; positivity

theorem selProb_nonneg {β : ℚ} (hβ : 0 < β) (cuts : Fin J → Fin n → Bool)
    (G : SimpleGraph (Fin n)) (j : Fin J) : 0 ≤ selProb β cuts G j := by
  unfold selProb
  exact div_nonneg (selWt_pos hβ cuts G j).le
    (Finset.sum_nonneg fun j' _ ↦ (selWt_pos hβ cuts G j').le)

theorem sum_selProb [NeZero J] {β : ℚ} (hβ : 0 < β) (cuts : Fin J → Fin n → Bool)
    (G : SimpleGraph (Fin n)) : ∑ j, selProb β cuts G j = 1 := by
  unfold selProb
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ selWt_pos hβ cuts G j) Finset.univ_nonempty).ne'

/-- **The selector at `ε_S = 4 log β` has the probabilities `selProb`.** -/
theorem selectLaw_eq_selProb [NeZero J] {β : ℚ} (hβ : 0 < β) (cuts : Fin J → Fin n → Bool)
    (G : SimpleGraph (Fin n)) (j : Fin J) :
    selectLaw (4 * Real.log β) cuts G j = ENNReal.ofReal (selProb β cuts G j) := by
  have hw : ∀ j', Real.exp (4 * Real.log β / 2 * (cutSize G (cuts j') : ℝ) / (2 * 1)) =
      (selWt β cuts G j' : ℝ) := by
    intro j'
    rw [show 4 * Real.log β / 2 * (cutSize G (cuts j') : ℝ) / (2 * 1) =
      (cutSize G (cuts j') : ℝ) * Real.log β by ring, Real.exp_natCast_mul,
      Real.exp_log (by exact_mod_cast hβ)]
    simp [selWt]
  rw [selectLaw, Cslib.Privacy.exponentialMechanism_apply]
  simp only [hw, selProb]
  push_cast
  rfl

/-- The floor `β^{-E}/J`, when every cut value is at most `E`. -/
theorem floor_le_selProb [NeZero J] {β : ℚ} (hβ : 1 ≤ β) (cuts : Fin J → Fin n → Bool)
    (G : SimpleGraph (Fin n)) {E : ℕ} (hE : ∀ j, cutSize G (cuts j) ≤ E) (j : Fin J) :
    (β⁻¹ ^ E / J : ℚ) ≤ selProb β cuts G j := by
  have hβ0 : 0 < β := by linarith
  have hJ : (0 : ℚ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hS : 0 < ∑ j', selWt β cuts G j' :=
    Finset.sum_pos (fun j _ ↦ selWt_pos hβ0 cuts G j) Finset.univ_nonempty
  have hle : ∑ j', selWt β cuts G j' ≤ J * β ^ E := by
    calc ∑ j', selWt β cuts G j' ≤ ∑ _j' : Fin J, β ^ E :=
          Finset.sum_le_sum fun j' _ ↦ pow_le_pow_right₀ hβ (hE j')
      _ = J * β ^ E := by simp
  have h1 : 1 ≤ selWt β cuts G j := one_le_pow₀ hβ
  unfold selProb
  rw [div_le_div_iff₀ hJ hS, inv_pow]
  calc (β ^ E)⁻¹ * ∑ j', selWt β cuts G j' ≤ (β ^ E)⁻¹ * (J * β ^ E) := by gcongr
    _ = J := by field_simp
    _ ≤ selWt β cuts G j * J := le_mul_of_one_le_left (by positivity) h1

end MaxCut
