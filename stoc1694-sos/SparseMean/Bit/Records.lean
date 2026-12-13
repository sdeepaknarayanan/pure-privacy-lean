import SparseMean.Bit.Statement
import SparseMean.Rounding
import SparseMean.Robust.Sound

/-!
# The record map: privacy, corruptions, resilience, Lemma 10.8 for records

`numerical_implementation.tex`, `def:sparse-record-map` (lines 54–64) and the items after
`lem:sparse-rounding` (lines 186–214), for the record map `π` of `SparseMean/Bit/Statement.lean`
(`roundRec` returns the integers `2^{ℓ₀} π(x)_j`; `recReal` is `π(x)` as a real point).

* `recReal_close`: `‖π(x) - x‖_∞ ≤ 2^{-ℓ₀}` when `‖x‖_∞ ≤ R̄` (line 69).
* `mesh_le`, `mesh_le_psi`: `2^{-ℓ₀} ≤ η/(20k) ≤ ψ(η)/(20k)` for `ℓ₀ = meshOf k η`
  (lines 56 and 70–74, (eqn:sparse-mesh)).
* `dp_records` (privacy, lines 188–190): an algorithm that is private on all integer records stays
  private on the records of real points, since `π` maps neighbors to neighbors.
* `corruption_records` (corruptions, lines 192–195).
* `resilient_records` (resilience, lines 197–206): `lem:sparse-rounding` with `ζ = 2^{-ℓ₀}`
  (the Lean lemma `resilient_of_rounding`, whose `τ` is the tex `ζ`).
* `records_sound` (lines 206–209): Lemma 10.8 for every `η`-corruption of the records, with
  `C_rob' = 1 + √(25 + 20 C_res)`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace SparseMean.Bit

variable {n d : ℕ}

/-- The record `π(x)` of `x` as a real point: `2^{-ℓ₀}` times `roundRec`. -/
def recReal (ℓ₀ : ℕ) (Rb : ℚ) (x : Vec d) : Vec d :=
  WithLp.toLp 2 fun j => (roundRec ℓ₀ Rb x j : ℝ) / 2 ^ ℓ₀

theorem recReal_apply (ℓ₀ : ℕ) (Rb : ℚ) (x : Vec d) (j : Fin d) :
    recReal ℓ₀ Rb x j = (roundRec ℓ₀ Rb x j : ℝ) / 2 ^ ℓ₀ := rfl

/-- `‖π(x) - x‖_∞ ≤ 2^{-ℓ₀}` for `‖x‖_∞ ≤ R̄` (`numerical_implementation.tex` line 69). -/
theorem recReal_close {ℓ₀ : ℕ} {Rb : ℚ} {x : Vec d} (h : ∀ j, |x j| ≤ (Rb : ℝ)) (j : Fin d) :
    |recReal ℓ₀ Rb x j - x j| ≤ (1 / 2 : ℝ) ^ ℓ₀ := by
  have hr : roundRec ℓ₀ Rb x j = ⌊x j * 2 ^ ℓ₀⌋ := by
    unfold roundRec
    split_ifs with hc
    · exact absurd hc (by push Not; exact h)
    · rfl
  rw [recReal_apply, hr]
  have h2 : (0 : ℝ) < 2 ^ ℓ₀ := by positivity
  have hf1 := Int.floor_le (x j * 2 ^ ℓ₀)
  have hf2 := Int.lt_floor_add_one (x j * 2 ^ ℓ₀)
  have hq : (1 / 2 : ℝ) ^ ℓ₀ = 1 / 2 ^ ℓ₀ := by rw [div_pow, one_pow]
  have e1 : (⌊x j * 2 ^ ℓ₀⌋ : ℝ) / 2 ^ ℓ₀ ≤ x j := by rw [div_le_iff₀ h2]; linarith
  have e2 : x j < (⌊x j * 2 ^ ℓ₀⌋ : ℝ) / 2 ^ ℓ₀ + 1 / 2 ^ ℓ₀ := by
    rw [← add_div, lt_div_iff₀ h2]; linarith
  rw [hq, abs_le]
  constructor <;> linarith

/-- `2^{-ℓ₀} ≤ η/(20k)` for `ℓ₀ = meshOf k η` (`def:sparse-record-map`, line 56). -/
theorem mesh_le {k : ℕ} (hk : 1 ≤ k) {η : ℚ} (hη : 0 < η) :
    (1 / 2 : ℝ) ^ meshOf k η ≤ η / (20 * k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have key : ∀ q : ℚ, (q : ℝ) = 20 * k / η →
      (1 / 2 : ℝ) ^ Nat.clog 2 ⌈q⌉₊ ≤ η / (20 * k) := by
    intro q hq
    have a := Nat.le_ceil q
    have b := Nat.le_pow_clog one_lt_two ⌈q⌉₊
    have c : (q : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈q⌉₊ := by
      have : q ≤ ((2 ^ Nat.clog 2 ⌈q⌉₊ : ℕ) : ℚ) := a.trans (by exact_mod_cast b)
      exact_mod_cast this
    rw [hq, div_le_iff₀ hη'] at c
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold meshOf
  exact key _ (by push_cast; ring)

/-- `ψ(η) ≥ η` for `η ≤ 1/8`, since `log(1/η) ≥ 1` (line 70). -/
theorem le_psi {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 8) : x ≤ psi x := by
  unfold psi
  have h1 := one_le_log_inv hx0 hx
  have h2 : 1 ≤ Real.sqrt (Real.log (1 / x)) := Real.one_le_sqrt.2 h1
  nlinarith

/-- (eqn:sparse-mesh): `2^{-ℓ₀} ≤ ψ(η)/(20k)`. -/
theorem mesh_le_psi {k : ℕ} (hk : 1 ≤ k) {η : ℚ} (hη : 0 < η) (hη8 : (η : ℝ) ≤ 1 / 8) :
    (1 / 2 : ℝ) ^ meshOf k η ≤ psi η / (20 * k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (mesh_le hk hη).trans ?_
  exact div_le_div_of_nonneg_right (le_psi (by exact_mod_cast hη) hη8) (by positivity)

/-! ### Privacy and corruptions -/

/-- `π` maps neighbors to neighbors. -/
theorem neighbor_records (ℓ₀ : ℕ) (Rb : ℚ) {X X' : Fin n → Vec d} (h : Neighbor X X') :
    QNeighbor (fun i => roundRec ℓ₀ Rb (X i)) (fun i => roundRec ℓ₀ Rb (X' i)) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun i hi => by simp only [hj i hi]⟩

/-- **Privacy on records** (`numerical_implementation.tex` lines 188–190): an algorithm that is
differentially private on all data sets of integer records is differentially private on real
data sets when run on their records. -/
theorem dp_records {R : Type*} {M : Data n d → PMF R} {ε : ℝ}
    (h : Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d)) M ε 0)
    (ℓ₀ : ℕ) (Rb : ℚ) :
    Cslib.Privacy.DifferentiallyPrivate (Neighbor (n := n) (d := d))
      (fun X => M fun i => roundRec ℓ₀ Rb (X i)) ε 0 :=
  fun _ _ hXX' S => h (neighbor_records ℓ₀ Rb hXX') S

/-- A corruption is a corruption for every larger fraction. -/
theorem IsCorruption.mono {η η' : ℝ} {Xs X : Fin n → Vec d} (h : IsCorruption η Xs X)
    (hη : η ≤ η') : IsCorruption η' Xs X :=
  le_trans h (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg n))

/-- **Corruptions** (lines 192–195): the records of an `η`-corruption are an `η`-corruption of the
records. -/
theorem corruption_records (ℓ₀ : ℕ) (Rb : ℚ) {η : ℝ} {Xs X : Fin n → Vec d}
    (h : IsCorruption η Xs X) :
    IsCorruption η (fun i => recReal ℓ₀ Rb (Xs i)) (fun i => recReal ℓ₀ Rb (X i)) := by
  classical
  refine le_trans ?_ h
  exact_mod_cast Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun hX => hi (by rw [hX])

/-! ### Resilience and Lemma 10.8 for records -/

/-- **Resilience of the records** (lines 197–206): if `X⋆` is `(η/4)`-resilient and
`‖X⋆ᵢ‖_∞ ≤ R̄`, the records `π(X⋆ᵢ)` with `ℓ₀ = meshOf k η` are `η`-resilient with the constant
`2 C_res + 1` (`lem:sparse-rounding` with `ζ = 2^{-ℓ₀}`). -/
theorem resilient_records {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℚ} (hη : 0 < η)
    (hη8 : (η : ℝ) ≤ 1 / 8) {Cres : ℝ} {μs : Vec d} {Xs : Fin n → Vec d} (Rb : ℚ)
    (hres : Resilient k ((η : ℝ) / 4) Cres μs Xs) (hbd : ∀ i j, |Xs i j| ≤ (Rb : ℝ)) :
    Resilient k η (2 * Cres + 1) μs (fun i => recReal (meshOf k η) Rb (Xs i)) :=
  resilient_of_rounding hk hkd (by exact_mod_cast hη) hη8 hres (by positivity)
    (mesh_le_psi hk hη hη8) fun i a => recReal_close (hbd i) a

/-- `1 + √(15 + 10 (2 C_res + 1)) = 1 + √(25 + 20 C_res)` (the constant `C_rob'`, line 208). -/
theorem crob_records (Cres : ℝ) :
    1 + Real.sqrt (15 + 10 * (2 * Cres + 1)) = 1 + Real.sqrt (25 + 20 * Cres) := by
  ring_nf

/-- **Lemma 10.8 for records** (lines 206–209): for `(η/4)`-resilient samples with
`‖X⋆ᵢ‖_∞ ≤ R̄`, both parts of Lemma 10.8 hold for every `η`-corruption of the records, with
`C_rob' = 1 + √(25 + 20 C_res)`. -/
theorem records_sound {k m : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℚ} (hη : 0 < η)
    (hη8 : (η : ℝ) ≤ 1 / 8) {R Cres : ℝ} (hC : 0 ≤ Cres) (A : Vec d →ₗ[ℝ] Vec m) {μs : Vec d}
    {Xs : Fin n → Vec d} (hn : 0 < n) (Rb : ℚ)
    (hres : Resilient k ((η : ℝ) / 4) Cres μs Xs) (hbd : ∀ i j, |Xs i j| ≤ (Rb : ℝ))
    (hμR : ‖μs‖ ≤ R) (hAμ : ‖A μs‖ ≤ 2 * R) (X : Fin n → Vec d)
    (hX : IsCorruption η (fun i => recReal (meshOf k η) Rb (Xs i)) X) :
    SoundConclusions paperFamily k R η (1 + Real.sqrt (25 + 20 * Cres)) A μs X := by
  rw [← crob_records]
  exact soundConclusions_paper A hn (by exact_mod_cast hη) (by linarith)
    (resilient_records hk hkd hη hη8 Rb hres hbd) hμR hAμ X hX

end SparseMean.Bit
