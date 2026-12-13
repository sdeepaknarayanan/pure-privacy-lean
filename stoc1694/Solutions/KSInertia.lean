import Solutions.KSPosIndex

set_option autoImplicit false

/-!
# Inertia facts for the positive index

Source: STOC 2027 submission 1694, the eigenvalue-count step in the proof of
Proposition 8.5 (printed p.70).

`PosIndexLE M p` (defined in `KSPosIndex`) says that every subspace on which
`xᵀ M x` is positive definite has dimension at most `p`. This file proves the
five facts about it that the paper's argument uses.

* A symmetric matrix with at most `p` positive eigenvalues has positive index
  at most `p` (`posIndexLE_of_positiveEigenvalues`).
* If `wᵀ H w > 0`, the rank-one correction `H − (H w)(H w)ᵀ / (wᵀ H w)` has
  positive index one less than `H` (`PosIndexLE.rankOne_sub`).
* Conjugation `M ↦ W M W` by a symmetric `W` does not increase the positive
  index (`PosIndexLE.conj`).
* Subtracting `s I` with `s ≥ 0` does not increase the positive index
  (`PosIndexLE.sub_smul_one`).
* Positive index at most one forces `λ₂ ≤ 0` in Mathlib's sorted spectrum
  (`eigenvalues₀_one_nonpos`).

All statements hold for every `n`, including `n = 0`.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-! ## Algebra of the quadratic form -/

private theorem quadForm_zero (M : Matrix (Fin n) (Fin n) ℝ) : quadForm M 0 = 0 := by
  simp [quadForm]

/-- For a symmetric matrix, `xᵀ H y = yᵀ H x`. -/
private theorem dotProduct_mulVec_symm {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ H.mulVec y = y ⬝ᵥ H.mulVec x := by
  rw [Matrix.dotProduct_mulVec x H y, ← Matrix.mulVec_transpose H x, hH.eq, dotProduct_comm]

/-- Bilinear expansion of `(y + c w)ᵀ H (y + c w)` for symmetric `H`. -/
private theorem quadForm_add_smul {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (y w : Fin n → ℝ) (c : ℝ) :
    quadForm H (y + c • w) =
      quadForm H y + 2 * c * (y ⬝ᵥ H.mulVec w) + c ^ 2 * quadForm H w := by
  simp only [quadForm_eq_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_symm hH w y]
  ring

/-- The quadratic form of `H − g gᵀ / den`. -/
private theorem quadForm_sub_rankOneQuot (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (den : ℝ) (x : Fin n → ℝ) :
    quadForm (H - rankOneQuot g den) x = quadForm H x - (x ⬝ᵥ g) ^ 2 / den := by
  unfold quadForm
  simp only [Matrix.sub_apply, rankOneQuot, dotProduct]
  rw [sq, Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The quadratic form of `W M W` at `x` is that of `M` at `W x`, for symmetric `W`. -/
private theorem quadForm_conj {M W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (x : Fin n → ℝ) : quadForm (W * M * W) x = quadForm M (W.mulVec x) := by
  rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x W, ← Matrix.mulVec_transpose W x, hW.eq]

/-- The quadratic form of `M − s I`. -/
private theorem quadForm_sub_smul_one (M : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (x : Fin n → ℝ) : quadForm (M - s • 1) x = quadForm M x - s * (x ⬝ᵥ x) := by
  simp only [quadForm_eq_dotProduct, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-! ## The three operations of the paper's argument -/

/-- Removing one positive direction: if `wᵀ H w > 0`, the rank-one correction
`H - (H w)(H w)ᵀ / (wᵀ H w)` has positive index one less. -/
theorem PosIndexLE.rankOne_sub {H : Matrix (Fin n) (Fin n) ℝ} {p : ℕ}
    (hH : PosIndexLE H (p + 1)) (hsymm : H.IsSymm) (w : Fin n → ℝ)
    (hq : 0 < quadForm H w) :
    PosIndexLE (H - rankOneQuot (H.mulVec w) (quadForm H w)) p := by
  intro V hV
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [quadForm_zero] at hq
    exact lt_irrefl _ hq
  -- the corrected form vanishes at `w`, so `w` is not in `V`
  have hwV : w ∉ V := by
    intro hw
    have h := hV w hw hw0
    rw [quadForm_sub_rankOneQuot, ← quadForm_eq_dotProduct] at h
    have hqq : quadForm H w ^ 2 / quadForm H w = quadForm H w := by
      rw [sq, mul_div_assoc, div_self hq.ne', mul_one]
    rw [hqq, sub_self] at h
    exact lt_irrefl _ h
  -- `H` is positive definite on `V + ℝ w`
  have hpos : ∀ x ∈ V ⊔ Submodule.span ℝ {w}, x ≠ 0 → 0 < quadForm H x := by
    intro x hx hx0
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    by_cases hy0 : y = 0
    · subst hy0
      have hc : c ≠ 0 := by
        rintro rfl
        exact hx0 (by simp)
      rw [quadForm_add_smul hsymm, quadForm_zero, zero_dotProduct, mul_zero, zero_add, zero_add]
      exact mul_pos (by positivity) hq
    · have hy' := hV y hy hy0
      have key : quadForm H (y + c • w) =
          quadForm (H - rankOneQuot (H.mulVec w) (quadForm H w)) y +
            (y ⬝ᵥ H.mulVec w + c * quadForm H w) ^ 2 / quadForm H w := by
        rw [quadForm_add_smul hsymm, quadForm_sub_rankOneQuot]
        field_simp
        ring
      have hsq : 0 ≤ (y ⬝ᵥ H.mulVec w + c * quadForm H w) ^ 2 / quadForm H w :=
        div_nonneg (sq_nonneg _) hq.le
      rw [key]
      linarith
  have hdisj : V ⊓ Submodule.span ℝ {w} = ⊥ :=
    disjoint_iff.mp ((Submodule.disjoint_span_singleton' hw0).mpr hwV)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {w})
  rw [hdisj, finrank_bot, finrank_span_singleton hw0, add_zero] at hdim
  have hle := hH _ hpos
  omega

/-- Conjugation by a symmetric matrix does not increase the positive index. -/
theorem PosIndexLE.conj {M : Matrix (Fin n) (Fin n) ℝ} {p : ℕ} (hM : PosIndexLE M p)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) : PosIndexLE (W * M * W) p := by
  intro V hV
  -- `x ↦ W x` is injective on `V`
  have hinj : Function.Injective ((Matrix.mulVecLin W).domRestrict V) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    by_contra hx0
    have h := hV x.1 x.2 fun h => hx0 (Subtype.ext h)
    have hx' : W.mulVec x.1 = 0 := hx
    rw [quadForm_conj hW, hx', quadForm_zero] at h
    exact lt_irrefl _ h
  -- `M` is positive definite on the image of `V`
  have hpos : ∀ z ∈ V.map (Matrix.mulVecLin W), z ≠ 0 → 0 < quadForm M z := by
    rintro z ⟨x, hx, rfl⟩ hz
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hz (map_zero _)
    have h := hV x hx hx0
    rw [quadForm_conj hW] at h
    exact h
  have hdim : Module.finrank ℝ (V.map (Matrix.mulVecLin W)) = Module.finrank ℝ V := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinj
  rw [← hdim]
  exact hM _ hpos

/-- Subtracting a nonnegative multiple of the identity does not increase the positive index. -/
theorem PosIndexLE.sub_smul_one {M : Matrix (Fin n) (Fin n) ℝ} {p : ℕ} (hM : PosIndexLE M p)
    {s : ℝ} (hs : 0 ≤ s) : PosIndexLE (M - s • 1) p := by
  intro V hV
  refine hM V fun x hx hx0 => ?_
  have h := hV x hx hx0
  rw [quadForm_sub_smul_one] at h
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hsx : 0 ≤ s * (x ⬝ᵥ x) := mul_nonneg hs hxx
  linarith

/-! ## Comparison with the eigenvalues of a symmetric matrix -/

private theorem inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The quadratic form in the orthonormal eigenbasis: `xᵀ M x = ∑ₐ λₐ ⟨φₐ, x⟩²`. -/
private theorem quadForm_eq_sum_eigenvalues {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (x : Fin n → ℝ) :
    quadForm M x = ∑ a, hM.eigenvalues a * ((hM.eigenvectorBasis a).ofLp ⬝ᵥ x) ^ 2 := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hcoord : ∀ a, inner ℝ (hM.eigenvectorBasis a) (Matrix.toEuclideanLin M (WithLp.toLp 2 x)) =
      hM.eigenvalues a * inner ℝ (hM.eigenvectorBasis a) (WithLp.toLp 2 x) := by
    intro a
    have hvec : Matrix.toEuclideanLin M (hM.eigenvectorBasis a) =
        hM.eigenvalues a • hM.eigenvectorBasis a := by
      ext k
      exact congrFun (hM.mulVec_eigenvectorBasis a) k
    have hs := hsymm (hM.eigenvectorBasis a) (WithLp.toLp 2 x)
    rw [hvec, real_inner_smul_left] at hs
    exact hs.symm
  have h1 : quadForm M x =
      inner ℝ (WithLp.toLp 2 x) (Matrix.toEuclideanLin M (WithLp.toLp 2 x)) := by
    rw [quadForm_eq_dotProduct, inner_eq_dotProduct, Matrix.toLpLin_apply]
  rw [h1, ← hM.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x)
    (Matrix.toEuclideanLin M (WithLp.toLp 2 x))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : inner ℝ (WithLp.toLp 2 x) (hM.eigenvectorBasis a) =
      (hM.eigenvectorBasis a).ofLp ⬝ᵥ x := by
    rw [inner_eq_dotProduct, dotProduct_comm]
  have e2 : inner ℝ (hM.eigenvectorBasis a) (WithLp.toLp 2 x) =
      (hM.eigenvectorBasis a).ofLp ⬝ᵥ x := inner_eq_dotProduct _ _
  rw [hcoord, e1, e2]
  ring

/-- A symmetric matrix with at most `p` positive eigenvalues, counted as roots
of its characteristic polynomial, has positive index at most `p`. -/
theorem posIndexLE_of_positiveEigenvalues {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {p : ℕ} (h : positiveEigenvalues M ≤ p) : PosIndexLE M p := by
  have hH : M.IsHermitian := (Matrix.conjTranspose_eq_transpose_of_trivial M).trans hM
  -- at most `p` indices of the eigenbasis carry a positive eigenvalue
  have hcard : Fintype.card {a : Fin n // 0 < hH.eigenvalues a} ≤ p := by
    refine le_trans (le_of_eq ?_) h
    unfold positiveEigenvalues
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map,
      Fintype.card_subtype]
    simp [Finset.card_def, Finset.filter_val]
  intro V hV
  by_contra hlt
  have hlt' : p < Module.finrank ℝ V := lt_of_not_ge hlt
  -- coordinates of a vector of `V` along the positive eigenvectors
  let T : V →ₗ[ℝ] ({a : Fin n // 0 < hH.eigenvalues a} → ℝ) :=
    { toFun := fun x a => (hH.eigenvectorBasis a.1).ofLp ⬝ᵥ x.1
      map_add' := fun x y => by
        ext a
        simp [dotProduct_add]
      map_smul' := fun c x => by
        ext a
        simp [dotProduct_smul] }
  have hker : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨x, hxker, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hTx : ∀ a, 0 < hH.eigenvalues a → (hH.eigenvectorBasis a).ofLp ⬝ᵥ x.1 = 0 := by
    intro a ha
    exact congrFun (LinearMap.mem_ker.mp hxker) ⟨a, ha⟩
  have hpos := hV x.1 x.2 fun h => hx0 (Subtype.ext h)
  rw [quadForm_eq_sum_eigenvalues hH] at hpos
  have hnonpos : ∑ a, hH.eigenvalues a * ((hH.eigenvectorBasis a).ofLp ⬝ᵥ x.1) ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun a _ => ?_
    by_cases ha : 0 < hH.eigenvalues a
    · rw [hTx a ha]
      simp
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp ha) (sq_nonneg _)
  linarith

/-- The eigenvectors with positive eigenvalue span a subspace on which the form
is positive definite, so their number is at most the positive index. -/
private theorem card_pos_eigenvalues_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    {p : ℕ} (h : PosIndexLE Q p) : Fintype.card {a : Fin n // 0 < hQ.eigenvalues a} ≤ p := by
  let L : ({a : Fin n // 0 < hQ.eigenvalues a} → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Fintype.linearCombination ℝ fun a => (hQ.eigenvectorBasis a.1).ofLp
  -- coordinates of `L c` in the eigenbasis
  have hcoord : ∀ (c : {a : Fin n // 0 < hQ.eigenvalues a} → ℝ) (a' : Fin n),
      (hQ.eigenvectorBasis a').ofLp ⬝ᵥ L c =
        ∑ a : {a : Fin n // 0 < hQ.eigenvalues a}, c a * if a' = a.1 then 1 else 0 := by
    intro c a'
    change (hQ.eigenvectorBasis a').ofLp ⬝ᵥ
      (∑ a : {a : Fin n // 0 < hQ.eigenvalues a}, c a • (hQ.eigenvectorBasis a.1).ofLp) = _
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotProduct_smul, smul_eq_mul, ← inner_eq_dotProduct, hQ.eigenvectorBasis.inner_eq_ite]
  have hcoord_pos : ∀ (c : {a : Fin n // 0 < hQ.eigenvalues a} → ℝ)
      (a : {a : Fin n // 0 < hQ.eigenvalues a}),
      (hQ.eigenvectorBasis a.1).ofLp ⬝ᵥ L c = c a := by
    intro c a
    rw [hcoord]
    simp [Subtype.val_inj]
  have hcoord_zero : ∀ (c : {a : Fin n // 0 < hQ.eigenvalues a} → ℝ) (a' : Fin n),
      ¬ 0 < hQ.eigenvalues a' → (hQ.eigenvectorBasis a').ofLp ⬝ᵥ L c = 0 := by
    intro c a' ha'
    rw [hcoord]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : a' ≠ a.1 := fun heq => ha' (heq ▸ a.2)
    simp [hne]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    funext a
    have := hcoord_pos c a
    rw [hc, dotProduct_zero] at this
    exact this.symm
  have hpos : ∀ x ∈ LinearMap.range L, x ≠ 0 → 0 < quadForm Q x := by
    rintro x ⟨c, rfl⟩ hx
    have hc : c ≠ 0 := by
      rintro rfl
      exact hx (map_zero _)
    obtain ⟨a0, ha0⟩ := Function.ne_iff.mp hc
    have ha0' : c a0 ≠ 0 := ha0
    rw [quadForm_eq_sum_eigenvalues hQ]
    refine Finset.sum_pos' (fun a' _ => ?_) ⟨a0.1, Finset.mem_univ _, ?_⟩
    · by_cases ha' : 0 < hQ.eigenvalues a'
      · exact mul_nonneg ha'.le (sq_nonneg _)
      · rw [hcoord_zero c a' ha']
        simp
    · rw [hcoord_pos c a0]
      exact mul_pos a0.2 (by positivity)
  have hdim : Module.finrank ℝ (LinearMap.range L) =
      Fintype.card {a : Fin n // 0 < hQ.eigenvalues a} := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  rw [← hdim]
  exact h _ hpos

/-- A Hermitian matrix of positive index at most one has nonpositive second-largest eigenvalue. -/
theorem eigenvalues₀_one_nonpos (hn : 2 ≤ n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (h : PosIndexLE Q 1) :
    hQ.eigenvalues₀ ⟨1, by simpa only [Fintype.card_fin] using (show 1 < n by omega)⟩ ≤ 0 := by
  by_contra hneg
  have h1 := lt_of_not_ge hneg
  have hcard := card_pos_eigenvalues_le hQ h
  have hn0 : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have h0 : 0 < hQ.eigenvalues₀ ⟨0, hn0⟩ :=
    lt_of_lt_of_le h1 (hQ.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le 1)))
  have he : ∀ k : Fin (Fintype.card (Fin n)),
      hQ.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) k) = hQ.eigenvalues₀ k := by
    intro k
    change hQ.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      (Fintype.equivOfCardEq (Fintype.card_fin _) k)) = _
    rw [Equiv.symm_apply_apply]
  have htwo : 1 < Fintype.card {a : Fin n // 0 < hQ.eigenvalues a} := by
    rw [Fintype.one_lt_card_iff]
    refine ⟨⟨_, (he _).symm ▸ h0⟩, ⟨_, (he _).symm ▸ h1⟩, fun heq => ?_⟩
    have h01 := (Fintype.equivOfCardEq (Fintype.card_fin _)).injective (congrArg Subtype.val heq)
    exact absurd (congrArg Fin.val h01) (by norm_num)
  omega

end PurePrivacy1694.KSCert
