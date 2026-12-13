import Solutions.KSLemma8_6Forms
import Solutions.KSInertia
import Solutions.KSTruncationBounds
import Solutions.KSWalkBounds

set_option autoImplicit false

/-!
# Lemma 8.6 at a rational parameter

Source: STOC 2027 submission 1694, Lemma 8.6 (printed p.67) and the finite
algorithm of Appendix A.4.1 (printed p.223), which computes the certificate
matrix in exact rational arithmetic and therefore needs a RATIONAL parameter `t`.

`Solutions/KSLemma8_6Forms.lean` splits Lemma 8.6 into its two published inputs,
`WalkWitness` (one real `t`) and `BetheHessianInertia` (every `t` in the
interval, for the UNTRUNCATED Bethe-Hessian). This file derives the form that the
finite algorithm needs.

1. **Truncation** (the interlacing argument of p.67). Deleting the edges at the
   vertices of degree above `B` does not increase the number of positive
   eigenvalues of `-H(t)`, for `0 ≤ t < 1`
   (`positiveEigenvalues_filteredBetheHessian_le`). On the retained vertices the
   filtered matrix agrees with `-H(t)`. At a removed vertex its row is
   `(t² - 1) e_i`. Hence `xᵀ H° x ≤ x_Rᵀ (-H(t)) x_R`, where `x_R` sets the removed
   coordinates to zero, and `x ↦ x_R` maps a positive definite subspace of `H°`
   injectively onto a positive definite subspace of `-H(t)`.
2. **Inertia for the truncated matrix** at every `t ∈ (1/(dγ), 1/√d)`
   (`truncatedInertiaAt_of_betheHessianInertia`).
3. **Continuity in `t`.** The normalized planted form
   `σᵀ W H°(t) W σ / n` is Lipschitz in `t ∈ [-1, 1]` with constant
   `walkWitnessLip B ℓ = B^{2ℓ} (B + 2 (B + 1))`, uniformly in the graph, the
   labelling and `n` (`abs_walkForm_sub_le`). Hence the walk witness at `t`
   with margin `α_w` gives the walk witness at every nearby `t'` with margin
   `α_w / 2` (`walkWitnessAt_of_lip_le`, `walkWitnessAt_of_near`).
4. **Rational form** (`exists_rat_walkWitnessAndInertiaAt`): a rational `t`
   strictly inside the interval, close to the real `t` of the walk witness.
   Its corollary recovers the original hypothesis `WalkWitnessAndInertia`
   (`walkWitnessAndInertia_of_published`).

Everything is deterministic except the two probabilistic inputs, which enter
only through monotonicity of event probabilities.
-/

open scoped BigOperators
open PurePrivacy1694.KSCert

namespace PurePrivacy1694.KSMain

variable {n : ℕ}

/-! ## Event probabilities -/

private theorem eventProb_le_one' {Y : Type*} (P : PMF Y) (E : Set Y) : eventProb P E ≤ 1 := by
  have h1 : P.toOuterMeasure Set.univ = 1 :=
    (P.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hE : P.toOuterMeasure E ≤ 1 := (MeasureTheory.measure_mono (Set.subset_univ E)).trans h1.le
  unfold eventProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hE)

private theorem eventProb_mono' {Y : Type*} (P : PMF Y) {E F : Set Y} (h : E ⊆ F) :
    eventProb P E ≤ eventProb P F := by
  have h1 : P.toOuterMeasure Set.univ = 1 :=
    (P.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hF : P.toOuterMeasure F ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((MeasureTheory.measure_mono (Set.subset_univ F)).trans h1.le)
  unfold eventProb
  exact ENNReal.toReal_mono hF (MeasureTheory.measure_mono h)

/-! ## Positive eigenvalues and the positive index -/

private theorem quadForm_zero' (M : Matrix (Fin n) (Fin n) ℝ) : quadForm M 0 = 0 := by
  simp [quadForm]

private theorem inner_eq_dotProduct' (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The quadratic form in the orthonormal eigenbasis (as in `Solutions/KSInertia.lean`). -/
private theorem quadForm_eq_sum_eigenvalues' {M : Matrix (Fin n) (Fin n) ℝ}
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
    rw [quadForm_eq_dotProduct, inner_eq_dotProduct', Matrix.toLpLin_apply]
  rw [h1, ← hM.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x)
    (Matrix.toEuclideanLin M (WithLp.toLp 2 x))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : inner ℝ (WithLp.toLp 2 x) (hM.eigenvectorBasis a) =
      (hM.eigenvectorBasis a).ofLp ⬝ᵥ x := by
    rw [inner_eq_dotProduct', dotProduct_comm]
  have e2 : inner ℝ (hM.eigenvectorBasis a) (WithLp.toLp 2 x) =
      (hM.eigenvectorBasis a).ofLp ⬝ᵥ x := inner_eq_dotProduct' _ _
  rw [hcoord, e1, e2]
  ring

/-- The eigenvectors with positive eigenvalue span a positive definite subspace
(as in `Solutions/KSInertia.lean`, where this lemma is private). -/
private theorem card_pos_eigenvalues_le' {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    {p : ℕ} (h : PosIndexLE Q p) : Fintype.card {a : Fin n // 0 < hQ.eigenvalues a} ≤ p := by
  let L : ({a : Fin n // 0 < hQ.eigenvalues a} → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Fintype.linearCombination ℝ fun a => (hQ.eigenvectorBasis a.1).ofLp
  have hcoord : ∀ (c : {a : Fin n // 0 < hQ.eigenvalues a} → ℝ) (a' : Fin n),
      (hQ.eigenvectorBasis a').ofLp ⬝ᵥ L c =
        ∑ a : {a : Fin n // 0 < hQ.eigenvalues a}, c a * if a' = a.1 then 1 else 0 := by
    intro c a'
    change (hQ.eigenvectorBasis a').ofLp ⬝ᵥ
      (∑ a : {a : Fin n // 0 < hQ.eigenvalues a}, c a • (hQ.eigenvectorBasis a.1).ofLp) = _
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotProduct_smul, smul_eq_mul, ← inner_eq_dotProduct', hQ.eigenvectorBasis.inner_eq_ite]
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
    rw [quadForm_eq_sum_eigenvalues' hQ]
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

/-- For a symmetric matrix, positive index at most `p` gives at most `p` positive
eigenvalues (the converse of `posIndexLE_of_positiveEigenvalues`). -/
private theorem positiveEigenvalues_le_of_posIndexLE {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {p : ℕ} (h : PosIndexLE M p) : positiveEigenvalues M ≤ p := by
  have hH : M.IsHermitian := (Matrix.conjTranspose_eq_transpose_of_trivial M).trans hM
  have hcard : Fintype.card {a : Fin n // 0 < hH.eigenvalues a} = positiveEigenvalues M := by
    unfold positiveEigenvalues
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map,
      Fintype.card_subtype]
    simp [Finset.card_def, Finset.filter_val]
  rw [← hcard]
  exact card_pos_eigenvalues_le' hH h

/-! ## Step 1: truncation does not increase the number of positive eigenvalues -/

private theorem adjMatrix_isSymm' (G : Graph n) : (adjMatrix G).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    unfold adjMatrix
    rw [adj_comm]

private theorem neg_betheHessian_isSymm (t : ℝ) (G : Graph n) : (-betheHessian t G).IsSymm := by
  unfold betheHessian
  have hA := adjMatrix_isSymm' G
  have hD : (degreeMatrix G).IsSymm := Matrix.isSymm_diagonal _
  exact ((Matrix.isSymm_one.sub (hA.smul t)).add ((hD.sub Matrix.isSymm_one).smul (t ^ 2))).neg

/-- The diagonal projection onto the retained coordinates. -/
private def retainedProj (B : ℕ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if degree G i ≤ B then 1 else 0

private theorem retainedProj_mulVec_apply (B : ℕ) (G : Graph n) (x : Fin n → ℝ) (i : Fin n) :
    (retainedProj B G).mulVec x i = (if degree G i ≤ B then 1 else 0) * x i :=
  Matrix.mulVec_diagonal _ _ _

/-- Between two retained vertices the filtered matrix agrees with `-H(t)`. -/
private theorem filtered_apply_of_le {B : ℕ} {t : ℝ} {G : Graph n} {i j : Fin n}
    (hi : degree G i ≤ B) (hj : degree G j ≤ B) :
    filteredBetheHessian B t G i j = (-betheHessian t G) i j := by
  by_cases hij : i = j
  · subst hij
    simp [filteredBetheHessian, betheHessian, truncAdjMatrix, adjMatrix, retainedDegrees,
      degreeMatrix, truncAdj, adj_self, hi]
    ring
  · simp [filteredBetheHessian, betheHessian, truncAdjMatrix, adjMatrix, retainedDegrees,
      degreeMatrix, truncAdj, hi, hj, hij]

/-- The row of a removed vertex is `(t² - 1) e_i`. -/
private theorem filtered_apply_of_not_le_left {B : ℕ} {t : ℝ} {G : Graph n} {i : Fin n}
    (hi : ¬degree G i ≤ B) (j : Fin n) :
    filteredBetheHessian B t G i j = if i = j then t ^ 2 - 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [filteredBetheHessian, truncAdjMatrix_eq_zero_of_not_le B G hi, retainedDegrees, hi]
    ring
  · simp [filteredBetheHessian, truncAdjMatrix_eq_zero_of_not_le B G hi, retainedDegrees, hij]

/-- The column of a removed vertex is `(t² - 1) e_j`. -/
private theorem filtered_apply_of_not_le_right {B : ℕ} {t : ℝ} {G : Graph n} {j : Fin n}
    (hj : ¬degree G j ≤ B) (i : Fin n) :
    filteredBetheHessian B t G i j = if i = j then t ^ 2 - 1 else 0 := by
  rw [← (filteredBetheHessian_isSymm B t G).apply i j, filtered_apply_of_not_le_left hj i]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm]
  · rw [if_neg hij, if_neg fun h => hij h.symm]

/-- `xᵀ H° x ≤ x_Rᵀ (-H(t)) x_R` for `t² ≤ 1`. -/
private theorem quadForm_filtered_le {B : ℕ} {t : ℝ} (ht : t ^ 2 ≤ 1) (G : Graph n)
    (x : Fin n → ℝ) :
    quadForm (filteredBetheHessian B t G) x ≤
      quadForm (-betheHessian t G) ((retainedProj B G).mulVec x) := by
  unfold quadForm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [retainedProj_mulVec_apply, retainedProj_mulVec_apply]
  by_cases hi : degree G i ≤ B
  · by_cases hj : degree G j ≤ B
    · rw [if_pos hi, if_pos hj, filtered_apply_of_le hi hj, one_mul, one_mul]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [if_neg hj, filtered_apply_of_not_le_right hj, if_neg hij]
      simp
  · rw [if_neg hi, filtered_apply_of_not_le_left hi]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have h1 : 0 ≤ x i ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
      have h2 : x i * (t ^ 2 - 1) * x i = -(x i ^ 2 * (1 - t ^ 2)) := by ring
      rw [h2]
      simp only [zero_mul]
      linarith
    · rw [if_neg hij]
      simp

/-- Positive index transfers from `-H(t)` to the filtered matrix. -/
private theorem posIndexLE_filtered {B : ℕ} {t : ℝ} (ht : t ^ 2 ≤ 1) (G : Graph n) {p : ℕ}
    (h : PosIndexLE (-betheHessian t G) p) : PosIndexLE (filteredBetheHessian B t G) p := by
  intro V hV
  have hinj : Function.Injective ((Matrix.mulVecLin (retainedProj B G)).domRestrict V) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    by_contra hx0
    have h1 := hV x.1 x.2 fun h => hx0 (Subtype.ext h)
    have hx' : (retainedProj B G).mulVec x.1 = 0 := hx
    have h2 := quadForm_filtered_le (B := B) ht G x.1
    rw [hx', quadForm_zero'] at h2
    linarith
  have hpos : ∀ z ∈ V.map (Matrix.mulVecLin (retainedProj B G)), z ≠ 0 →
      0 < quadForm (-betheHessian t G) z := by
    rintro z ⟨x, hx, rfl⟩ hz
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hz (map_zero _)
    exact lt_of_lt_of_le (hV x hx hx0) (quadForm_filtered_le ht G x)
  have hdim : Module.finrank ℝ (V.map (Matrix.mulVecLin (retainedProj B G))) =
      Module.finrank ℝ V := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinj
  rw [← hdim]
  exact h _ hpos

/-- **Truncation step of Lemma 8.6 (p.67).** For `0 ≤ t < 1`, the filtered
Bethe-Hessian has at most as many positive eigenvalues as the negative of the
untruncated Bethe-Hessian. -/
theorem positiveEigenvalues_filteredBetheHessian_le (B : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (G : Graph n) (p : ℕ)
    (h : positiveEigenvalues (-betheHessian t G) ≤ p) :
    positiveEigenvalues (filteredBetheHessian B t G) ≤ p := by
  have ht : t ^ 2 ≤ 1 := by nlinarith
  exact positiveEigenvalues_le_of_posIndexLE (filteredBetheHessian_isSymm B t G)
    (posIndexLE_filtered ht G (posIndexLE_of_positiveEigenvalues (neg_betheHessian_isSymm t G) h))

/-! ## Step 2: inertia of the truncated matrix -/

private theorem one_div_sqrt_lt_one {d : ℝ} (hd : 1 < d) : 1 / Real.sqrt d < 1 := by
  have h1 : 1 < Real.sqrt d := by
    have h := Real.sqrt_lt_sqrt zero_le_one hd
    rwa [Real.sqrt_one] at h
  rw [div_lt_one (by linarith)]
  exact h1

/-- **Inertia clause of Lemma 8.6 for the truncated matrix**, at every `t` in
`(1/(dγ), 1/√d)` and every cutoff `B`, from the untruncated inertia bound. -/
theorem truncatedInertiaAt_of_betheHessianInertia {d γ : ℝ} (hd : 1 < d) (hγ : 0 < γ)
    (hI : BetheHessianInertia d γ) (t : ℝ) (ht1 : 1 / (d * γ) < t)
    (ht2 : t < 1 / Real.sqrt d) (B : ℕ) : TruncatedInertiaAt d γ B t := by
  have hdγ : 0 < d * γ := mul_pos (by linarith) hγ
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1.le
  have htl : t < 1 := lt_trans ht2 (one_div_sqrt_lt_one hd)
  intro δ hδ
  obtain ⟨N, hN⟩ := hI t ht1 ht2 δ hδ
  refine ⟨N, fun n hn he x hx => (hN n hn he x hx).trans (eventProb_mono' _ fun G hG => ?_)⟩
  exact positiveEigenvalues_filteredBetheHessian_le B ht0 htl G 2 hG

/-! ## Step 3: the walk witness at a nearby parameter -/

/-- The Lipschitz constant `B^{2ℓ} (B + 2 (B + 1))` of the normalized planted form
in `t ∈ [-1, 1]`. -/
noncomputable def walkWitnessLip (B ℓ : ℕ) : ℝ := (B : ℝ) ^ (2 * ℓ) * (B + 2 * (B + 1))

/-- The Lipschitz constant is nonnegative. -/
theorem walkWitnessLip_nonneg (B ℓ : ℕ) : 0 ≤ walkWitnessLip B ℓ := by
  unfold walkWitnessLip
  positivity

private theorem signQuadForm_sub' (M M' : Matrix (Fin n) (Fin n) ℝ) (σ : Label n) :
    signQuadForm (M - M') σ = signQuadForm M σ - signQuadForm M' σ := by
  simp only [signQuadForm, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- `|σᵀ M σ| ≤ n r` when every row of `M` has absolute sum at most `r`. -/
private theorem abs_signQuadForm_le (M : Matrix (Fin n) (Fin n) ℝ) (σ : Label n) {r : ℝ}
    (hrow : ∀ i, ∑ j, |M i j| ≤ r) : |signQuadForm M σ| ≤ n * r := by
  have hs : ∀ b, |sign b| = 1 := by
    intro b
    cases b <;> simp [sign]
  unfold signQuadForm
  calc |∑ i, ∑ j, sign (σ i) * M i j * sign (σ j)|
      ≤ ∑ i, ∑ j, |sign (σ i) * M i j * sign (σ j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∑ j, |M i j| := by simp [abs_mul, hs]
    _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun i _ => hrow i
    _ = n * r := by simp

/-- **Lipschitz bound.** For `|t|, |t'| ≤ 1`, every graph and every labelling, the
normalized planted forms `σᵀ W H°(t) W σ / n` at `t` and `t'` differ by at most
`walkWitnessLip B ℓ * |t - t'|`. -/
theorem abs_walkForm_sub_le (B ℓ : ℕ) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (G : Graph n) (σ : Label n) :
    |(1 / (n : ℝ)) *
        signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) σ -
      (1 / (n : ℝ)) *
        signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t' G * walkMatrix B ℓ G) σ| ≤
      walkWitnessLip B ℓ * |t - t'| := by
  have hdiff : filteredBetheHessian B t G - filteredBetheHessian B t' G =
      (t - t') • truncAdjMatrix B G - (t ^ 2 - t' ^ 2) • (retainedDegrees B G - 1) := by
    unfold filteredBetheHessian
    rw [sub_smul, sub_smul]
    abel
  have hD := ((truncAdjMatrix_localBounds (n := n) B).smul (t - t')).sub
    (((retainedDegrees_localBounds (n := n) B).sub LocalBounds.one).smul (t ^ 2 - t' ^ 2))
  have hW := walkMatrix_localBounds (n := n) B ℓ (truncAdjMatrix_localBounds B)
  have hM := (hW.mul hD).mul hW
  have hrow : ∀ i, ∑ j, |(walkMatrix B ℓ G *
      (filteredBetheHessian B t G - filteredBetheHessian B t' G) * walkMatrix B ℓ G) i j| ≤
      (B : ℝ) ^ ℓ * (|t - t'| * B + |t ^ 2 - t' ^ 2| * (B + 1)) * (B : ℝ) ^ ℓ := by
    intro i
    rw [hdiff]
    exact hM.row G i
  have hq : signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) σ -
      signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t' G * walkMatrix B ℓ G) σ =
      signQuadForm (walkMatrix B ℓ G *
        (filteredBetheHessian B t G - filteredBetheHessian B t' G) * walkMatrix B ℓ G) σ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, signQuadForm_sub']
  have habs := abs_signQuadForm_le _ σ hrow
  rw [← hq] at habs
  have hsq : |t ^ 2 - t' ^ 2| ≤ 2 * |t - t'| := by
    rw [show t ^ 2 - t' ^ 2 = (t - t') * (t + t') by ring, abs_mul]
    have h2 : |t + t'| ≤ 2 := (abs_add_le t t').trans (by linarith)
    nlinarith [abs_nonneg (t - t')]
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hBl : (0 : ℝ) ≤ (B : ℝ) ^ ℓ := pow_nonneg hB ℓ
  have hR : (B : ℝ) ^ ℓ * (|t - t'| * B + |t ^ 2 - t' ^ 2| * (B + 1)) * (B : ℝ) ^ ℓ ≤
      walkWitnessLip B ℓ * |t - t'| := by
    have h1 : |t - t'| * B + |t ^ 2 - t' ^ 2| * (B + 1) ≤ (B + 2 * (B + 1)) * |t - t'| := by
      nlinarith
    calc (B : ℝ) ^ ℓ * (|t - t'| * B + |t ^ 2 - t' ^ 2| * (B + 1)) * (B : ℝ) ^ ℓ
        = ((B : ℝ) ^ ℓ * (B : ℝ) ^ ℓ) * (|t - t'| * B + |t ^ 2 - t' ^ 2| * (B + 1)) := by ring
      _ ≤ ((B : ℝ) ^ ℓ * (B : ℝ) ^ ℓ) * ((B + 2 * (B + 1)) * |t - t'|) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hBl hBl)
      _ = walkWitnessLip B ℓ * |t - t'| := by
          unfold walkWitnessLip
          rw [pow_mul']
          ring
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hn0 : (n : ℝ) = 0 := by exact_mod_cast hn
    rw [hn0, div_zero, zero_mul, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (walkWitnessLip_nonneg B ℓ) (abs_nonneg _)
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    calc 1 / (n : ℝ) * |signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t G *
            walkMatrix B ℓ G) σ - signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t' G *
            walkMatrix B ℓ G) σ|
        ≤ 1 / (n : ℝ) *
            (n * ((B : ℝ) ^ ℓ * (|t - t'| * B + |t ^ 2 - t' ^ 2| * (B + 1)) * (B : ℝ) ^ ℓ)) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (B : ℝ) ^ ℓ * (|t - t'| * B + |t ^ 2 - t' ^ 2| * (B + 1)) * (B : ℝ) ^ ℓ := by
          field_simp
      _ ≤ walkWitnessLip B ℓ * |t - t'| := hR

/-- **Walk witness at a nearby parameter.** If `walkWitnessLip B ℓ * |t' - t| ≤ α_w / 2`
and `|t|, |t'| ≤ 1`, the walk witness at `t` with margin `α_w` gives the walk witness
at `t'` with margin `α_w / 2`. -/
theorem walkWitnessAt_of_lip_le {d γ : ℝ} {B ℓ : ℕ} {t t' αw : ℝ}
    (h : WalkWitnessAt d γ B ℓ t αw) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hclose : walkWitnessLip B ℓ * |t' - t| ≤ αw / 2) :
    WalkWitnessAt d γ B ℓ t' (αw / 2) := by
  unfold WalkWitnessAt at h ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => eventProb_mono' _ ?_) (fun n => eventProb_le_one' _ _)
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have h1 := abs_walkForm_sub_le B ℓ ht ht' p.2 p.1
  rw [abs_sub_comm t t'] at h1
  have h2 := (abs_le.mp h1).2
  linarith

/-- **Walk witness at a nearby parameter, quotient form.** If
`|t' - t| ≤ α_w / (2 walkWitnessLip B ℓ)`, `α_w ≥ 0` and `|t|, |t'| ≤ 1`, the walk
witness at `t` with margin `α_w` gives the walk witness at `t'` with margin `α_w / 2`. -/
theorem walkWitnessAt_of_near {d γ : ℝ} {B ℓ : ℕ} {t t' αw : ℝ}
    (h : WalkWitnessAt d γ B ℓ t αw) (hαw : 0 ≤ αw)
    (hclose : |t' - t| ≤ αw / (2 * walkWitnessLip B ℓ)) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    WalkWitnessAt d γ B ℓ t' (αw / 2) := by
  refine walkWitnessAt_of_lip_le h ht ht' ?_
  rcases (walkWitnessLip_nonneg B ℓ).eq_or_lt with hC | hC
  · rw [← hC, zero_mul]
    linarith
  · calc walkWitnessLip B ℓ * |t' - t|
        ≤ walkWitnessLip B ℓ * (αw / (2 * walkWitnessLip B ℓ)) :=
          mul_le_mul_of_nonneg_left hclose hC.le
      _ = αw / 2 := by
          field_simp

/-! ## Step 4: the rational form -/

/-- **Lemma 8.6 at a rational parameter.** The two published inputs give a degree
cutoff `B`, a walk length `ℓ ≥ 1`, a RATIONAL `t ∈ (1/(dγ), 1/√d)` and `α_w > 0`
at which both clauses of Lemma 8.6 hold for the truncated matrix. -/
theorem exists_rat_walkWitnessAndInertiaAt {d γ : ℝ} (hd : 1 < d) (hγ : 0 < γ)
    (hW : WalkWitness d γ) (hI : BetheHessianInertia d γ) :
    ∃ (B ℓ : ℕ) (t : ℚ) (αw : ℝ), 1 ≤ ℓ ∧ 1 / (d * γ) < t ∧ (t : ℝ) < 1 / Real.sqrt d ∧
      0 < αw ∧ WalkWitnessAndInertiaAt d γ B ℓ t αw := by
  obtain ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, hw⟩ := hW
  have hC := walkWitnessLip_nonneg B ℓ
  have hδ : 0 < αw / (2 * (walkWitnessLip B ℓ + 1)) := by positivity
  have hlo : max (1 / (d * γ)) (t - αw / (2 * (walkWitnessLip B ℓ + 1))) <
      min (1 / Real.sqrt d) (t + αw / (2 * (walkWitnessLip B ℓ + 1))) :=
    max_lt (lt_min (ht1.trans ht2) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
  have hq_lo1 : 1 / (d * γ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have hq_lo2 : t - αw / (2 * (walkWitnessLip B ℓ + 1)) < q :=
    lt_of_le_of_lt (le_max_right _ _) hq1
  have hq_hi1 : (q : ℝ) < 1 / Real.sqrt d := lt_of_lt_of_le hq2 (min_le_left _ _)
  have hq_hi2 : (q : ℝ) < t + αw / (2 * (walkWitnessLip B ℓ + 1)) :=
    lt_of_lt_of_le hq2 (min_le_right _ _)
  have hdγ : 0 < 1 / (d * γ) := by
    have : 0 < d * γ := mul_pos (by linarith) hγ
    positivity
  have hs := one_div_sqrt_lt_one hd
  have habs_t : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_q : |(q : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hclose : walkWitnessLip B ℓ * |(q : ℝ) - t| ≤ αw / 2 := by
    have h1 : |(q : ℝ) - t| ≤ αw / (2 * (walkWitnessLip B ℓ + 1)) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc walkWitnessLip B ℓ * |(q : ℝ) - t|
        ≤ (walkWitnessLip B ℓ + 1) * (αw / (2 * (walkWitnessLip B ℓ + 1))) :=
          mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith)
      _ = αw / 2 := by
          field_simp
  refine ⟨B, ℓ, q, αw / 2, hℓ, hq_lo1, hq_hi1, by positivity, ?_, ?_⟩
  · exact walkWitnessAt_of_lip_le hw habs_t habs_q hclose
  · exact truncatedInertiaAt_of_betheHessianInertia hd hγ hI q hq_lo1 hq_hi1 B

/-- The two published inputs of Lemma 8.6 imply its original packaging
`WalkWitnessAndInertia` of `Solutions/KSMainStatement.lean`. -/
theorem walkWitnessAndInertia_of_published {d γ : ℝ} (hd : 1 < d) (hγ : 0 < γ)
    (hW : WalkWitness d γ) (hI : BetheHessianInertia d γ) : WalkWitnessAndInertia d γ := by
  obtain ⟨B, ℓ, t, αw, hℓ, h1, h2, hα, h⟩ := exists_rat_walkWitnessAndInertiaAt hd hγ hW hI
  exact walkWitnessAndInertia_of_at hℓ h1 h2 hα h

end PurePrivacy1694.KSMain
