import SparseMean.BasisPursuit
import SparseMean.Psi

/-!
# The radius profile and Lemma 10.9

* `sketch_lemma`: Lemma 10.9 (`lem:sparse-sketch`) for the family `F`.
* `profile_*`: Definition 10.10 (`def:sparse-profile`) and Lemma 10.11 (`lem:sparse-profile`).
-/

open scoped BigOperators

noncomputable section

namespace SparseMean

variable (F : CertFamily) {n d m : ℕ}

theorem neighbor_symm {X X' : Fin n → Vec d} (h : Neighbor X X') : Neighbor X' X := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun i hi => (hj i hi).symm⟩

/-- `‖μ‖₁ ≤ √k ‖μ‖₂` for `k`-sparse `μ`. -/
theorem l1Norm_le_sqrt_mul_norm {k : ℕ} {μ : Vec d} (hμ : IsSparse k μ) :
    l1Norm μ ≤ Real.sqrt k * ‖μ‖ := by
  have h := l1_restrict_le_sparseNorm (k := k) hμ μ
  rw [restrictTo_of_supp_subset (subset_refl _)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine ciSup_le fun S => ?_
  have : ‖restrictTo S.1 μ‖ ^ 2 ≤ ‖μ‖ ^ 2 := by
    rw [norm_restrictTo_sq, norm_sq_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- `‖μ⋆‖₁ ≤ ‖x‖₁ + √k ‖x - μ⋆‖_{2,k}` for `k`-sparse `μ⋆` (proof of Lemma 10.13, upper bound
on `L⋆`). -/
theorem l1_le_of_sparseNorm {k : ℕ} {μ : Vec d} (hμ : IsSparse k μ) (x : Vec d) :
    l1Norm μ ≤ l1Norm x + Real.sqrt k * sparseNorm k (x - μ) := by
  set S := supp μ
  have e : μ = restrictTo S x - restrictTo S (x - μ) := by
    rw [restrictTo_sub, restrictTo_of_supp_subset (subset_refl _)]; abel
  have h1 := l1Norm_sub_le (restrictTo S x) (restrictTo S (x - μ))
  rw [← e] at h1
  have h2 := l1Norm_restrictTo_le S x
  have h3 := l1_restrict_le_sparseNorm (k := k) hμ (x - μ)
  linarith

/-- **Lemma 10.5** (`lem:sparse-sketch`). Assume the conclusions of Lemma 10.8 for `X`, that
`‖A(x)‖₂ ≤ 2‖x‖₂` for `k`-sparse `x`, `ρ = η + T/n ≤ 1/8` and `L ≤ L⋆ + Δ`. Then every
`μ̃ ∈ M_T(X) ∩ 𝓑₁(L)` has `‖A(μ̃) - A(μ⋆)‖₂ ≤ 6 C_rob ψ(ρ) + 2Δ/√k`. -/
theorem sketch_lemma {k : ℕ} (hk : 0 < k) {R η Crob : ℝ} {A : Vec d →ₗ[ℝ] Vec m}
    {μs : Vec d} {X : Fin n → Vec d} (hsound : SoundConclusions F k R η Crob A μs X)
    (hA : ∀ x : Vec d, IsSparse k x → ‖A x‖ ≤ 2 * ‖x‖) (hμ : IsSparse k μs) {T : ℕ}
    (hT : T ≤ n) (hρ : η + T / n ≤ 1 / 8) {L Δ : ℝ} (hL : L ≤ l1Norm μs + Δ) {x : Vec d}
    (hx : x ∈ F.M k R η A X T ∩ l1Ball d L) :
    ‖A x - A μs‖ ≤ 6 * (Crob * psi (η + T / n)) + 2 * Δ / Real.sqrt k := by
  have h1 := sketch_bound hk A hA hμ (z := x) (Δ := Δ) (hx.2.trans hL)
  have h2 := hsound.2 T hT hρ x hx.1
  linarith

/-! ### The profile -/

variable {F}

/-- Under the standing assumptions, `n` belongs to the set that defines the profile. -/
theorem profile_set_nonempty {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} (X : Fin n → Vec d)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R) {L : ℝ} (hL : 0 ≤ L) :
    n ∈ {T | T ≤ n ∧ (F.M k R η A X T ∩ l1Ball d L).Nonempty} :=
  ⟨le_rfl, 0, F.zero_mem k R η A X hη hη8 hR, by simp [l1Ball, l1Norm, hL]⟩

theorem profile_spec {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} (X : Fin n → Vec d)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R) {L : ℝ} (hL : 0 ≤ L) :
    profile F k R η A X L ≤ n ∧
      (F.M k R η A X (profile F k R η A X L) ∩ l1Ball d L).Nonempty :=
  Nat.sInf_mem ⟨n, profile_set_nonempty X hη hη8 hR hL⟩

theorem profile_le_n {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} (X : Fin n → Vec d)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R) {L : ℝ} (hL : 0 ≤ L) :
    profile F k R η A X L ≤ n :=
  (profile_spec X hη hη8 hR hL).1

theorem profile_le_of_mem {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X : Fin n → Vec d}
    {L : ℝ} {T : ℕ} (hT : T ≤ n) {x : Vec d} (hx : x ∈ F.M k R η A X T ∩ l1Ball d L) :
    profile F k R η A X L ≤ T :=
  Nat.sInf_le ⟨hT, x, hx⟩

/-- The profile is nonincreasing in `L`. -/
theorem profile_antitone {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} (X : Fin n → Vec d)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R) {L L' : ℝ} (hL : 0 ≤ L) (hLL : L ≤ L') :
    profile F k R η A X L' ≤ profile F k R η A X L := by
  obtain ⟨hle, x, hx1, hx2⟩ := profile_spec X hη hη8 hR hL
  exact profile_le_of_mem hle ⟨hx1, le_trans hx2 hLL⟩

/-- **Lemma 10.11** (`lem:sparse-profile`), part 1: `f_{X'}(L) ≤ f_X(L) + 1` for neighbors. -/
theorem profile_neighbor_le {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X X' : Fin n → Vec d}
    (hXX : Neighbor X X') (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R) {L : ℝ} (hL : 0 ≤ L) :
    profile F k R η A X' L ≤ profile F k R η A X L + 1 := by
  obtain ⟨hle, x, hx1, hx2⟩ := profile_spec X hη hη8 hR hL
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact profile_le_of_mem hlt ⟨F.neighbor k R η A X X' _ hXX hlt hx1, hx2⟩
  · have := profile_le_n X' hη hη8 hR hL (F := F) (A := A) (k := k)
    omega

/-- **Lemma 10.11**, part 1: `|f_X(L) - f_{X'}(L)| ≤ 1`. -/
theorem profile_abs_sub_le {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X X' : Fin n → Vec d}
    (hXX : Neighbor X X') (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R) {L : ℝ} (hL : 0 ≤ L) :
    |(profile F k R η A X L : ℝ) - profile F k R η A X' L| ≤ 1 := by
  have h1 := profile_neighbor_le hXX hη hη8 hR hL (F := F) (k := k) (A := A)
  have h2 := profile_neighbor_le (neighbor_symm hXX) hη hη8 hR hL (F := F) (k := k) (A := A)
  rw [abs_le]
  constructor
  · have : (profile F k R η A X' L : ℝ) ≤ profile F k R η A X L + 1 := by exact_mod_cast h1
    linarith
  · have : (profile F k R η A X L : ℝ) ≤ profile F k R η A X' L + 1 := by exact_mod_cast h2
    linarith

/-- **Lemma 10.11**, part 2: under the conclusions of Lemma 10.8, `f_X(L) ≤ η n` for `L ≥ L⋆`. -/
theorem profile_le_eta {k : ℕ} {R η Crob : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {μs : Vec d}
    {X : Fin n → Vec d} (hsound : SoundConclusions F k R η Crob A μs X) (hη : 0 < η)
    (hη1 : η ≤ 1) {L : ℝ} (hL : l1Norm μs ≤ L) :
    (profile F k R η A X L : ℝ) ≤ η * n := by
  have hfl : ⌊η * n⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h := profile_le_of_mem hfl ⟨hsound.1 _ hfl le_rfl, hL⟩ (F := F) (R := R) (A := A) (k := k)
  calc (profile F k R η A X L : ℝ) ≤ ⌊η * n⌋₊ := by exact_mod_cast h
    _ ≤ η * n := Nat.floor_le (by positivity)

end SparseMean
