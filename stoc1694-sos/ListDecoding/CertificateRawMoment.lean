module

public import ListDecoding.DecoderRawMoment

/-! Evaluation of the main score system's actual moment Gram equations. -/

@[expose] public section

open MvPolynomial SoS SoS.Solver Finset
open scoped BigOperators

namespace ListDecoding.RawCertificate

theorem Layout.y_lt_size (a : Layout) {i j : ℕ} (hi : i < a.records) (hj : j < a.dimension) :
    a.y i j < a.size := by
  have hm : i * a.dimension + j < a.records * a.dimension := by
    calc
      _ < i * a.dimension + a.dimension := Nat.add_lt_add_left hj _
      _ = (i + 1) * a.dimension := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  unfold Layout.y Layout.size Layout.covarianceStart Layout.gramStart Layout.mean
  omega

/-- The internal deviation appearing in the score certificate. -/
noncomputable def scoreDeviation (a : Layout) (i : Fin a.records) (j : Fin a.dimension) :
    MvPolynomial (Fin a.size) ℝ :=
  X ⟨a.y i j, a.y_lt_size i.isLt j.isLt⟩ - X ⟨a.mean j, a.mean_lt_size j.isLt⟩

theorem scoreDeviation_degree (a : Layout) (i : Fin a.records) (j : Fin a.dimension) :
    (scoreDeviation a i j).totalDegree ≤ 1 := by
  unfold scoreDeviation
  exact (totalDegree_sub _ _).trans (by simp)

theorem scoreDeviation_norm (a : Layout) (i : Fin a.records) (j : Fin a.dimension) :
    coeffNorm1 (scoreDeviation a i j) ≤ 2 := by
  unfold scoreDeviation
  have h := coeffNorm1_sub_le
    (X ⟨a.y i j, a.y_lt_size i.isLt j.isLt⟩ : MvPolynomial (Fin a.size) ℝ)
    (X ⟨a.mean j, a.mean_lt_size j.isLt⟩)
  norm_num only [coeffNorm1_X, one_add_one_eq_two] at h
  exact h

private theorem directionAt_homogeneous (a : Layout) (i : Fin a.records) :
    DirectionHomogeneous a 1 (directionAt a i) := by
  unfold directionAt
  apply DirectionHomogeneous.flatMap
  intro j hj
  have hj' := List.mem_range.mp hj
  exact ((directionHomogeneous_internal a (a.y i j) (a.y_lt_size i.isLt hj')).sub
    (directionHomogeneous_internal a (a.mean j) (a.mean_lt_size hj'))).mul
      (directionHomogeneous_external a ⟨j, hj'⟩)

private theorem scoreSum_map_range {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Coords.sum_map_getElem]
  exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp

theorem substituteDirection_directionAt (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (i : Fin a.records) :
    substituteDirection a v ((directionAt a i).toPoly (a.size + a.dimension)) =
      ∑ j : Fin a.dimension, scoreDeviation a i j * v j := by
  unfold directionAt
  rw [MaxCut.toPoly_flatMap, scoreSum_map_range, map_sum]
  apply sum_congr rfl
  intro j _
  unfold deviation scoreDeviation
  simp only [Layout.extendedSize]
  rw [toPoly_mul, toPoly_sub, map_mul, map_sub,
    substituteDirection_raw_internal a v _ (a.y_lt_size i.isLt j.isLt),
    substituteDirection_raw_internal a v _ (a.mean_lt_size j.isLt),
    substituteDirection_raw_external]

def scoreMomentResidualRaw (a : Layout) (m cap gramScale : ℚ) : RawPoly :=
  let moments := (List.range a.records).flatMap fun i => pow a.extendedSize (directionAt a i) a.order
  sub (sub (scale cap (directionNormPower a)) (scale (1 / m) moments))
    (scale gramScale (gramPolynomial a))

private theorem momentRows_eq (a : Layout) (m cap gramScale : ℚ) :
    momentEquations a m cap gramScale =
      (homogeneousExponents a.dimension a.order).map fun e =>
        directionCoefficient a e (scoreMomentResidualRaw a m cap gramScale) := rfl

private theorem scoreMomentResidual_homogeneous (a : Layout) (m cap gramScale : ℚ)
    (heven : Even a.order) : DirectionHomogeneous a a.order (scoreMomentResidualRaw a m cap gramScale) := by
  have hMoment : DirectionHomogeneous a a.order
      ((List.range a.records).flatMap fun i => pow a.extendedSize (directionAt a i) a.order) := by
    apply DirectionHomogeneous.flatMap
    intro i hi
    simpa only [Nat.one_mul] using (directionAt_homogeneous a ⟨i, List.mem_range.mp hi⟩).pow a.order
  exact (((directionHomogeneous_normPower a heven).scale cap).sub
    (hMoment.scale (1 / m))).sub ((directionHomogeneous_gram a heven).scale gramScale)

noncomputable def scoreMomentGap (a : Layout) (m cap : ℚ)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) : MvPolynomial (Fin a.size) ℝ :=
  C (cap : ℝ) * (∑ j, v j ^ 2) ^ (a.order / 2) -
    C ((1 / m : ℚ) : ℝ) * ∑ i : Fin a.records, (∑ j : Fin a.dimension, scoreDeviation a i j * v j) ^ a.order

private theorem scoreMomentResidual_substitute (a : Layout) (m cap gramScale : ℚ)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    substituteDirection a v ((scoreMomentResidualRaw a m cap gramScale).toPoly (a.size + a.dimension)) =
      scoreMomentGap a m cap v -
        C (gramScale : ℝ) * ∑ u : Fin a.directionBasis.length, (blockGramColumn a v u) ^ 2 := by
  have hm : substituteDirection a v (RawPoly.toPoly (a.size + a.dimension)
      ((List.range a.records).flatMap fun i => pow a.extendedSize (directionAt a i) a.order)) =
      ∑ i : Fin a.records, (∑ j : Fin a.dimension, scoreDeviation a i j * v j) ^ a.order := by
    rw [MaxCut.toPoly_flatMap, scoreSum_map_range, map_sum]
    apply sum_congr rfl
    intro i _
    simp only [Layout.extendedSize]
    rw [toPoly_pow, map_pow, substituteDirection_directionAt]
  simp only [scoreMomentResidualRaw, toPoly_sub, toPoly_scale, map_sub, map_mul,
    substituteDirection_constant, substituteDirection_normPower, substituteDirection_gram,
    scoreMomentGap, hm]

theorem scoreMomentGap_eq_rows (a : Layout) (m cap gramScale : ℚ) (heven : Even a.order)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    scoreMomentGap a m cap v =
      (∑ u : Fin a.directionBasis.length, C (gramScale : ℝ) * (blockGramColumn a v u) ^ 2) +
      ∑ e ∈ (homogeneousExponents a.dimension a.order).toFinset,
        (directionCoefficient a e (scoreMomentResidualRaw a m cap gramScale)).toPoly a.size *
          directionMonomial a v e := by
  have h := (scoreMomentResidual_homogeneous a m cap gramScale heven).substitute_eq_sum a v
  rw [scoreMomentResidual_substitute] at h
  rw [← Finset.mul_sum]
  linear_combination h

/-- Degree and coefficient growth under a polynomial direction substitution. -/
theorem directionMonomial_bounds_graded (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (e : List ℕ) (b : ℕ) {B : ℝ}
    (he : e.length = a.dimension)
    (hd : ∀ j, (v j).totalDegree ≤ b) (hB : ∀ j, coeffNorm1 (v j) ≤ B) :
    (directionMonomial a v e).totalDegree ≤ e.sum * b ∧
      coeffNorm1 (directionMonomial a v e) ≤ B ^ e.sum := by
  have hsum : (∑ j : Fin a.dimension, e.getD j 0) = e.sum := by
    rw [← Mono.sum_getD_eq_sum]
    exact Fintype.sum_equiv (finCongr he.symm) _ _ fun j => rfl
  unfold directionMonomial
  constructor
  · rw [← hsum, Finset.sum_mul]
    exact (totalDegree_finsetProd _ _).trans (sum_le_sum fun j _ =>
      totalDegree_pow_le_of_le (e.getD j 0) (hd j))
  · refine (coeffNorm1_prod_le _ _).trans ((prod_le_prod₀ (fun j _ => coeffNorm1_nonneg _)
      (fun j _ => coeffNorm1_pow_le_of_le (hB j) _)).trans_eq ?_)
    rw [Finset.prod_pow_eq_pow_sum, hsum]

theorem gramColumn_bounds_graded (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (b : ℕ) {B : ℝ}
    (hd : ∀ j, (v j).totalDegree ≤ b) (hB : ∀ j, coeffNorm1 (v j) ≤ B)
    (u : Fin a.directionBasis.length) :
    (blockGramColumn a v u).totalDegree ≤ 1 + (a.order / 2) * b ∧
      coeffNorm1 (blockGramColumn a v u) ≤ (a.directionBasis.length : ℝ) * B ^ (a.order / 2) := by
  have h (i : Fin a.directionBasis.length) := by
    have hi : a.directionBasis.getD i [] ∈ homogeneousExponents a.dimension (a.order / 2) := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact List.getElem_mem i.isLt
    obtain ⟨hlen, hsum⟩ := mem_homogeneousExponents.mp hi
    simpa only [hsum] using directionMonomial_bounds_graded a v (a.directionBasis.getD i []) b hlen hd hB
  constructor
  · unfold blockGramColumn
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_left (h i).1 _
  · unfold blockGramColumn
    have hh (i : Fin a.directionBasis.length) (hi : i ∈ Finset.univ) :
        coeffNorm1 (X ⟨a.gram i u, a.gram_lt_size i.isLt u.isLt⟩ *
          directionMonomial a v (a.directionBasis.getD i [])) ≤ B ^ (a.order / 2) := by
      simpa only [coeffNorm1_X, one_mul] using coeffNorm1_mul_le_of_le
        (le_rfl : coeffNorm1 (X (⟨a.gram i u, a.gram_lt_size i.isLt u.isLt⟩ : Fin a.size) :
          MvPolynomial (Fin a.size) ℝ) ≤ _ ) (h i).2
    simpa only [Finset.card_univ, Fintype.card_fin] using coeffNorm1_sum_le_card_mul _ _ hh

/-- The main solver's paired moment equations control each substituted
moment test, including the degree-two residual direction in A.64. -/
theorem scoreMomentGap_local_lower (a : Layout) (m cap gramScale : ℚ) (heven : Even a.order)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) (b D : ℕ) {δ B : ℝ}
    (hδ : 0 ≤ δ) (hg : 0 ≤ gramScale) (hpos : LocalCertificate L D 1 δ)
    (hvd : ∀ j, (v j).totalDegree ≤ b) (hvB : ∀ j, coeffNorm1 (v j) ≤ B)
    (hD : 2 * (1 + (a.order / 2) * b) ≤ D)
    (hrows : ∀ g ∈ momentEquations a m cap gramScale,
      LocalCertificate L D (g.toPoly a.size) δ ∧
      LocalCertificate L D (-(g.toPoly a.size)) δ ∧
      (g.toPoly a.size).totalDegree + 2 * (a.order * b) ≤ D) :
    let P := (a.directionBasis.length : ℝ)
    let Q := ((homogeneousExponents a.dimension a.order).toFinset.card : ℝ);
    -(δ * P * (gramScale : ℝ) * (P * B ^ (a.order / 2)) ^ 2 +
      δ * Q * (B ^ (2 * a.order) + 1)) ≤ L (scoreMomentGap a m cap v) := by
  intro P Q
  let E := (homogeneousExponents a.dimension a.order).toFinset
  let g := fun e => (directionCoefficient a e (scoreMomentResidualRaw a m cap gramScale)).toPoly a.size
  let eGram := δ * (gramScale : ℝ) * (P * B ^ (a.order / 2)) ^ 2
  let eRow := δ * (B ^ (2 * a.order) + 1)
  have hg' : (0 : ℝ) ≤ gramScale := by exact_mod_cast hg
  have hGram (u : Fin a.directionBasis.length) :
      -eGram ≤ L (C (gramScale : ℝ) * (blockGramColumn a v u) ^ 2) := by
    obtain ⟨hd, hn⟩ := gramColumn_bounds_graded a v b hvd hvB u
    have h := decoder_local_square_lower (p := blockGramColumn a v u) hδ hpos (by
      simp only [totalDegree_one]
      omega)
    rw [one_mul] at h
    rw [C_mul', map_smul, smul_eq_mul]
    have hBound := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2) hδ
    have hCert := mul_le_mul_of_nonneg_left h hg'
    have hBound' := mul_le_mul_of_nonneg_left hBound hg'
    unfold eGram P
    linarith only [hCert, hBound']
  have hRows (e : List ℕ) (he : e ∈ E) :
      -eRow ≤ L (g e * directionMonomial a v e) := by
    obtain ⟨hl, hs⟩ := mem_homogeneousExponents.mp (List.mem_toFinset.mp he)
    have hc : directionCoefficient a e (scoreMomentResidualRaw a m cap gramScale) ∈
        momentEquations a m cap gramScale := by
      rw [momentRows_eq]
      exact List.mem_map_of_mem (List.mem_toFinset.mp he)
    obtain ⟨hp, hn, hDegree⟩ := hrows _ hc
    obtain ⟨hd, hb⟩ := directionMonomial_bounds_graded a v e b hl hvd hvB
    rw [hs] at hd hb
    have h := decoder_local_eq_mul_abs (p := directionMonomial a v e) hδ hp hn (by omega)
    have hNorm := pow_le_pow_left₀ (coeffNorm1_nonneg _) hb 2
    rw [← pow_mul, Nat.mul_comm a.order] at hNorm
    have hScale := mul_le_mul_of_nonneg_left (add_le_add hNorm (le_rfl : (1 : ℝ) ≤ 1)) hδ
    unfold eRow
    change |L (g e * directionMonomial a v e)| ≤ _ at h
    linarith only [(abs_le.mp h).1, hScale]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun u _ => hGram u
  have h₂ := Finset.sum_le_sum (s := E) hRows
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
  rw [Finset.sum_const, nsmul_eq_mul] at h₂
  rw [scoreMomentGap_eq_rows a m cap gramScale heven, map_add, map_sum, map_sum]
  unfold P Q eGram eRow E g at *
  linarith only [h₁, h₂]

theorem homogeneousExponents_length_le (d t : ℕ) :
    (homogeneousExponents d t).length ≤ (d + 1) ^ t :=
  (List.length_filter_le _ _).trans (Mono.length_all_le _ _)

theorem homogeneousExponents_card_le (d t : ℕ) :
    (homogeneousExponents d t).toFinset.card ≤ (d + 1) ^ t :=
  (List.toFinset_card_le _).trans (homogeneousExponents_length_le _ _)

/-- The evaluated directional moment inequality obtained by clearing the
public mass from the normalized main score Gram equation. -/
theorem scoreMoment_sum_le (a : Layout) (m cap gramScale : ℚ) (hm : 0 < m) (heven : Even a.order)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) (b D : ℕ) {δ B : ℝ}
    (hδ : 0 ≤ δ) (hg : 0 ≤ gramScale) (hpos : LocalCertificate L D 1 δ)
    (hvd : ∀ j, (v j).totalDegree ≤ b) (hvB : ∀ j, coeffNorm1 (v j) ≤ B)
    (hD : 2 * (1 + (a.order / 2) * b) ≤ D)
    (hrows : ∀ g ∈ momentEquations a m cap gramScale,
      LocalCertificate L D (g.toPoly a.size) δ ∧
      LocalCertificate L D (-(g.toPoly a.size)) δ ∧
      (g.toPoly a.size).totalDegree + 2 * (a.order * b) ≤ D) :
    let P := (a.directionBasis.length : ℝ)
    let Q := ((homogeneousExponents a.dimension a.order).toFinset.card : ℝ)
    L (∑ i : Fin a.records, (∑ j : Fin a.dimension, scoreDeviation a i j * v j) ^ a.order) ≤
      (m : ℝ) * (cap : ℝ) * L ((∑ j, v j ^ 2) ^ (a.order / 2)) +
      (m : ℝ) * (δ * P * (gramScale : ℝ) * (P * B ^ (a.order / 2)) ^ 2 +
        δ * Q * (B ^ (2 * a.order) + 1)) := by
  intro P Q
  have h := scoreMomentGap_local_lower a m cap gramScale heven v L b D hδ hg hpos hvd hvB hD hrows
  let q := (∑ j, v j ^ 2) ^ (a.order / 2)
  let y := ∑ i : Fin a.records, (∑ j : Fin a.dimension, scoreDeviation a i j * v j) ^ a.order
  let E := δ * P * (gramScale : ℝ) * (P * B ^ (a.order / 2)) ^ 2 +
    δ * Q * (B ^ (2 * a.order) + 1)
  change -E ≤ L (C (cap : ℝ) * q - C ((1 / m : ℚ) : ℝ) * y) at h
  simp only [map_sub, C_mul', map_smul, smul_eq_mul, one_div, Rat.cast_inv] at h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hMul := mul_le_mul_of_nonneg_left h hmR.le
  have hEq : (m : ℝ) * ((cap : ℝ) * L q - (m : ℝ)⁻¹ * L y) =
      (m : ℝ) * (cap : ℝ) * L q - L y := by field_simp
  rw [hEq] at hMul
  change L y ≤ (m : ℝ) * (cap : ℝ) * L q + (m : ℝ) * E
  linarith only [hMul]

/-- The explicit cleared Gram error is polynomial in the public envelope
raised to a constant multiple of the moment order. -/
theorem scoreMoment_defect_le (a : Layout) (C₀ : ℕ) {m G A δ B : ℝ}
    (ht : 1 ≤ a.order) (hA : 2 ≤ A) (hd : (a.dimension : ℝ) + 1 ≤ A)
    (hm₀ : 0 ≤ m) (hm : m ≤ A) (hδ : 0 ≤ δ) (hG₀ : 0 ≤ G)
    (hG : G ≤ A ^ (C₀ * a.order)) (hB₀ : 0 ≤ B) (hB : B ≤ A ^ 2) :
    let P := (a.directionBasis.length : ℝ)
    let Q := ((homogeneousExponents a.dimension a.order).toFinset.card : ℝ)
    m * (δ * P * G * (P * B ^ (a.order / 2)) ^ 2 + δ * Q * (B ^ (2 * a.order) + 1)) ≤
      δ * A ^ ((C₀ + 8) * a.order) := by
  intro P Q
  let t := a.order
  have hA₀ : 0 ≤ A := by positivity
  have hA₁ : 1 ≤ A := by linarith
  have hP₀ : 0 ≤ P := by unfold P; positivity
  have hQ₀ : 0 ≤ Q := by unfold Q; positivity
  have powD (u : ℕ) : ((a.dimension : ℝ) + 1) ^ u ≤ A ^ u :=
    pow_le_pow_left₀ (by positivity) hd _
  have hP : P ≤ A ^ t := by
    have h : a.directionBasis.length ≤ (a.dimension + 1) ^ (t / 2) :=
      homogeneousExponents_length_le _ _
    have h' : P ≤ ((a.dimension : ℝ) + 1) ^ (t / 2) := by
      unfold P
      exact_mod_cast h
    exact (h'.trans (powD _)).trans (pow_le_pow_right₀ hA₁ (by omega))
  have hQ : Q ≤ A ^ t := by
    have h : (homogeneousExponents a.dimension t).toFinset.card ≤ (a.dimension + 1) ^ t :=
      homogeneousExponents_card_le _ _
    have h' : Q ≤ ((a.dimension : ℝ) + 1) ^ t := by
      unfold Q
      exact_mod_cast h
    exact h'.trans (powD _)
  have hBt : B ^ (t / 2) ≤ A ^ t := by
    have h := pow_le_pow_left₀ hB₀ hB (t / 2)
    rw [← pow_mul] at h
    exact h.trans (pow_le_pow_right₀ hA₁ (by omega))
  have hB₂t : B ^ (2 * t) ≤ A ^ (4 * t) := by
    have h := pow_le_pow_left₀ hB₀ hB (2 * t)
    rw [← pow_mul, show 2 * (2 * t) = 4 * t by omega] at h
    exact h
  have grow {u v : ℕ} (h : u ≤ v) : δ * A ^ u ≤ δ * A ^ v :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ h) hδ
  let R := δ * A ^ ((C₀ + 6) * t)
  have hGram : δ * P * G * (P * B ^ (t / 2)) ^ 2 ≤ R := by
    unfold R
    calc
      _ ≤ δ * A ^ t * A ^ (C₀ * t) * (A ^ t * A ^ t) ^ 2 := by
        change G ≤ A ^ (C₀ * t) at hG
        gcongr
      _ = δ * A ^ ((C₀ + 5) * t) := by
        rw [Nat.add_mul, pow_add, Nat.mul_comm 5 t, pow_mul]
        ring
      _ ≤ _ := grow (Nat.mul_le_mul_right _ (by omega))
  have hRow : δ * Q * (B ^ (2 * t) + 1) ≤ R := by
    unfold R
    have hPow : (1 : ℝ) ≤ A ^ (4 * t) := one_le_pow₀ hA₁
    calc
      _ ≤ δ * A ^ t * (A ^ (4 * t) + A ^ (4 * t)) := by gcongr
      _ ≤ δ * A ^ t * (A * A ^ (4 * t)) := by
        rw [← two_mul]
        gcongr
      _ = δ * A ^ (5 * t + 1) := by rw [pow_add, pow_one, pow_mul]; ring
      _ ≤ _ := grow (by
        rw [Nat.add_mul]
        have ht' : 1 ≤ t := ht
        omega)
  change m * (δ * P * G * (P * B ^ (t / 2)) ^ 2 + δ * Q * (B ^ (2 * t) + 1)) ≤
    δ * A ^ ((C₀ + 8) * t)
  have hR₀ : 0 ≤ R := by unfold R; positivity
  have hSum : δ * P * G * (P * B ^ (t / 2)) ^ 2 + δ * Q * (B ^ (2 * t) + 1) ≤ 2 * R := by
    linarith only [hGram, hRow]
  calc
    _ ≤ m * (2 * R) := mul_le_mul_of_nonneg_left hSum hm₀
    _ ≤ A * (A * R) := mul_le_mul hm (mul_le_mul_of_nonneg_right hA hR₀) (by positivity) hA₀
    _ = δ * A ^ ((C₀ + 6) * t + 2) := by unfold R; rw [pow_add, pow_two]; ring
    _ ≤ _ := grow (by rw [Nat.add_mul, Nat.add_mul]; have ht' : 1 ≤ t := ht; omega)

private def termDegree (n : ℕ) (e : List ℕ) : ℕ := ∑ i : Fin n, e.getD i 0

private def termsDegreeLE (n d : ℕ) (p : RawPoly) : Prop :=
  ∀ t ∈ p, termDegree n t.1 ≤ d

private theorem termDegree_addE (n : ℕ) (e f : List ℕ) :
    termDegree n (SoS.Solver.Poly.addE n e f) = termDegree n e + termDegree n f := by
  unfold termDegree
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [SoS.Solver.Poly.addE, List.getD_eq_getElem?_getD, i.isLt]

private theorem termDegree_eq_sum {n : ℕ} {e : List ℕ} (h : e.length = n) :
    termDegree n e = e.sum := by
  unfold termDegree
  rw [← Mono.sum_getD_eq_sum]
  exact Fintype.sum_equiv (finCongr h.symm) _ _ fun _ => rfl

private theorem termsDegree_constant (n : ℕ) (c : ℚ) : termsDegreeLE n 0 (constant n c) := by
  intro t ht
  unfold constant at ht
  simp only [List.mem_singleton] at ht
  subst t
  rw [termDegree_eq_sum (by simp)]
  simp

private theorem termsDegree_indeterminate (n i : ℕ) :
    termsDegreeLE n 1 (indeterminate n i) := by
  intro t ht
  unfold indeterminate at ht
  simp only [List.mem_singleton] at ht
  subst t
  rw [termDegree_eq_sum (by simp)]
  rw [scoreSum_map_range]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · simp
    · intro j _ hj
      simp only [ite_eq_right (fun h => hj (Fin.ext h))]
    · simp
  · have h (j : Fin n) : (j : ℕ) ≠ i := fun h => hi (h ▸ j.isLt)
    simp [h]

private theorem termsDegree_scale {n d : ℕ} {p : RawPoly} (h : termsDegreeLE n d p) (c : ℚ) :
    termsDegreeLE n d (scale c p) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu

private theorem termsDegree_sub {n d : ℕ} {p q : RawPoly}
    (hp : termsDegreeLE n d p) (hq : termsDegreeLE n d q) :
    termsDegreeLE n d (sub p q) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hp t ht
  · exact termsDegree_scale hq (-1) t ht

private theorem termsDegree_mul {n d e : ℕ} {p q : RawPoly}
    (hp : termsDegreeLE n d p) (hq : termsDegreeLE n e q) :
    termsDegreeLE n (d + e) (mul n p q) := by
  intro t ht
  unfold mul Coords.mulRaw at ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  rw [termDegree_addE]
  exact Nat.add_le_add (hp u hu) (hq v hv)

private theorem termsDegree_pow {n d : ℕ} {p : RawPoly} (hp : termsDegreeLE n d p) (t : ℕ) :
    termsDegreeLE n (d * t) (pow n p t) := by
  induction t with
  | zero => simpa only [pow, Nat.mul_zero] using termsDegree_constant n 1
  | succ k ih =>
    simpa only [pow, Nat.mul_succ, Nat.add_comm] using termsDegree_mul hp ih

private theorem termsDegree_flatMap {ι : Type*} {n d : ℕ} (I : List ι) (p : ι → RawPoly)
    (h : ∀ i ∈ I, termsDegreeLE n d (p i)) : termsDegreeLE n d (I.flatMap p) := by
  intro t ht
  obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
  exact h i hi t ht

private theorem termsDegree_mono {n d e : ℕ} {p : RawPoly}
    (h : termsDegreeLE n d p) (hde : d ≤ e) : termsDegreeLE n e p :=
  fun t ht => (h t ht).trans hde

private theorem termsDegree_totalDegree {n d : ℕ} {p : RawPoly}
    (h : termsDegreeLE n d p) : (p.toPoly n).totalDegree ≤ d := by
  rw [← SoS.Solver.Poly.degree_eq_totalDegree, SoS.Solver.Poly.degree,
    SoS.Solver.Poly.foldl_max_le_iff]
  refine ⟨Nat.zero_le _, fun e he => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have hh := h t (List.mem_filter.mp ht).1
  have hEq : (SoS.Solver.Poly.expo n t.1).sum = termDegree n t.1 := by
    unfold SoS.Solver.Poly.expo termDegree
    exact scoreSum_map_range _ _
  rwa [hEq]

private theorem scoreMomentResidual_termsDegree (a : Layout) (m cap G : ℚ) (ht : 2 ≤ a.order) :
    termsDegreeLE a.extendedSize (2 * a.order) (scoreMomentResidualRaw a m cap G) := by
  have hw := termsDegree_indeterminate a.extendedSize
  have hDir (i : ℕ) : termsDegreeLE a.extendedSize 2 (directionAt a i) := by
    unfold directionAt deviation
    apply termsDegree_flatMap
    intro j _
    exact termsDegree_mul (termsDegree_sub (hw _) (hw _)) (hw _)
  have hM : termsDegreeLE a.extendedSize (2 * a.order)
      ((List.range a.records).flatMap fun i => pow a.extendedSize (directionAt a i) a.order) :=
    termsDegree_flatMap _ _ (fun i _ => termsDegree_pow (hDir i) _)
  have hNorm : termsDegreeLE a.extendedSize (2 * a.order) (directionNormPower a) := by
    unfold directionNormPower
    refine termsDegree_mono (termsDegree_pow (d := 2) ?_ _) (by omega)
    apply termsDegree_flatMap
    intro j _
    exact termsDegree_pow (hw _) 2
  have hG : termsDegreeLE a.extendedSize (2 * a.order) (gramPolynomial a) := by
    unfold gramPolynomial
    apply termsDegree_flatMap
    intro i hi
    apply termsDegree_flatMap
    intro j hj
    apply termsDegree_flatMap
    intro u _ t' ht'
    unfold SoS.Solver.Poly.shift at ht'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht'
    rw [termDegree_addE]
    have hTerm := termsDegree_mul (hw (a.gram i u)) (hw (a.gram j u)) s hs
    have hLen : ∀ l < a.directionBasis.length, (a.directionBasis.getD l []).length = a.dimension ∧
        (a.directionBasis.getD l []).sum = a.order / 2 := by
      intro l hl
      apply mem_homogeneousExponents.mp
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl
    obtain ⟨hil, his⟩ := hLen i (List.mem_range.mp hi)
    obtain ⟨hjl, hjs⟩ := hLen j (List.mem_range.mp hj)
    have hDegree : termDegree a.extendedSize (List.replicate a.size 0 ++
        SoS.Solver.Poly.addE a.dimension (a.directionBasis.getD i []) (a.directionBasis.getD j [])) =
        a.order / 2 + a.order / 2 := by
      rw [termDegree_eq_sum (by simp [Layout.extendedSize]), List.sum_append, List.sum_replicate,
        smul_zero, zero_add, ← termDegree_eq_sum (SoS.Solver.Poly.length_addE _ _ _), termDegree_addE,
        termDegree_eq_sum hil, termDegree_eq_sum hjl, his, hjs]
    omega
  exact termsDegree_sub (termsDegree_sub (termsDegree_scale hNorm cap)
    (termsDegree_scale hM (1 / m))) (termsDegree_scale hG G)

/-- The actual moment rows have enough degree budget for the polynomial
residual direction when the certificate degree is at least six times the order. -/
theorem scoreMomentRow_degree (a : Layout) (m cap G : ℚ) (ht : 2 ≤ a.order)
    (g : RawPoly) (hg : g ∈ momentEquations a m cap G) : (g.toPoly a.size).totalDegree ≤ 2 * a.order := by
  rw [momentRows_eq] at hg
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
  apply termsDegree_totalDegree
  intro t' ht'
  unfold directionCoefficient at ht'
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht'
  have h := scoreMomentResidual_termsDegree a m cap G ht s (List.mem_filter.mp hs).1
  have hPrefix : termDegree a.size (s.1.take a.size) ≤ termDegree a.extendedSize s.1 := by
    unfold termDegree Layout.extendedSize
    rw [Fin.sum_univ_add]
    apply Nat.le_add_right_of_le
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt, Fin.val_castAdd]
  exact hPrefix.trans h

end ListDecoding.RawCertificate
