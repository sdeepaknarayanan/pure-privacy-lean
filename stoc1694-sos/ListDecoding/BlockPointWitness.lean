module

public import ListDecoding.BlockSolverIntegration

/-! Exact normalized point evaluations in the finite block moment program. -/

@[expose] public section

namespace ListDecoding

open SoS SoS.Solver MvPolynomial Matrix Finset RawCertificate
open scoped BigOperators

noncomputable section

def pointMomentVector (n D : ℕ) (z : Fin n → ℝ) : Fin (momentDimension n D) → ℝ :=
  fun j => eval z (monomial (Mono.toFinsupp n (momentExponents n D)[j.val]) 1)

private theorem point_basis_length {n D : ℕ} (r : Fin (momentDimension n D)) :
    (momentExponents n D)[r.val].length = n :=
  (Mono.mem_all.mp (List.mem_filter.mp (List.getElem_mem r.isLt)).1).1

private theorem point_basis_nonzero {n D : ℕ} (r : Fin (momentDimension n D)) :
    Mono.toFinsupp n (momentExponents n D)[r.val] ≠ 0 := by
  intro he
  have h0 : Mono.toFinsupp n (List.replicate n 0) = 0 := by ext i; simp
  have hh := Mono.toFinsupp_inj (point_basis_length r) (by simp) (he.trans h0.symm)
  have hm := List.getElem_mem (l := momentExponents n D) r.isLt
  have hn := (List.mem_filter.mp hm).2
  rw [bne_iff_ne] at hn
  exact hn hh

private theorem point_basis_injective (n D : ℕ) :
    Function.Injective (fun r : Fin (momentDimension n D) =>
      Mono.toFinsupp n (momentExponents n D)[r.val]) := by
  intro i j hij
  apply Fin.ext
  have hl : (momentExponents n D).Nodup := (Mono.nodup_all n D).filter _
  apply hl.getElem_inj_iff.mp
  exact Mono.toFinsupp_inj (point_basis_length i) (point_basis_length j) hij

private theorem point_basis_has {n D : ℕ} {e : Fin n →₀ ℕ} (he : e ≠ 0) (hD : e.degree ≤ D) :
    ∃ i : Fin (momentDimension n D), Mono.toFinsupp n (momentExponents n D)[i.val] = e := by
  have hlen : (List.ofFn e).length = n := by simp
  have hsum : (List.ofFn e).sum ≤ D := by rw [List.sum_ofFn, ← Finsupp.degree_eq_sum]; exact hD
  have hne : List.ofFn e ≠ List.replicate n 0 := by
    intro h
    apply he
    have h0 : Mono.toFinsupp n (List.replicate n 0) = 0 := by ext i; simp
    rw [← h0, ← h]
    exact (SoS.Solver.Poly.toFinsupp_ofFn e).symm
  have hm : List.ofFn e ∈ momentExponents n D := by
    simpa only [momentExponents, List.mem_filter, bne_iff_ne] using
      And.intro (Mono.mem_all.mpr ⟨hlen, hsum⟩) hne
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hm
  exact ⟨⟨i, hi⟩, by rw [h, SoS.Solver.Poly.toFinsupp_ofFn]⟩

private theorem normalizedMomentMap_point_monomial {n D : ℕ} (z : Fin n → ℝ)
    (e : Fin n →₀ ℕ) (c : ℝ) (hD : e.degree ≤ D) :
    normalizedMomentMap n D (pointMomentVector n D z) (monomial e c) = eval z (monomial e c) := by
  classical
  let m := fun r : Fin (momentDimension n D) => Mono.toFinsupp n (momentExponents n D)[r.val]
  by_cases he : e = 0
  · subst e
    rw [← C_apply]
    have hnorm : normalizedMomentMap n D (pointMomentVector n D z) (C c) = c := by
      have h := (normalizedMomentMap n D (pointMomentVector n D z)).map_smul c (1 : MvPolynomial (Fin n) ℝ)
      simpa only [smul_eq_C_mul, mul_one, normalizedMomentMap_one, RingHom.id_apply, smul_eq_mul] using h
    rw [hnorm, eval_C]
  · obtain ⟨j, hj⟩ := point_basis_has he hD
    change m j = e at hj
    have hne (i : Fin (momentDimension n D)) (hi : i ≠ j) : m i ≠ e :=
      fun h => hi (point_basis_injective n D (h.trans hj.symm))
    have h := (point_basis_injective n D)
    simp only [normalizedMomentMap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      MvPolynomial.lcoeff_apply, smul_eq_mul, coeff_monomial, he, ite_false, zero_add]
    rw [Finset.sum_eq_single j]
    · change eval z (monomial (m j) 1) * (if e = m j then c else 0) = _
      rw [hj, ite_eq_left rfl]
      have hs : monomial e c = C c * monomial e (1 : ℝ) := by rw [C_mul_monomial, mul_one]
      rw [hs, map_mul, eval_C, mul_comm]
    · intro i hi hji
      change pointMomentVector n D z i * (if e = m i then c else 0) = 0
      exact by rw [ite_eq_right (Ne.symm (hne i hji)), mul_zero]
    · simp

/-- The executable monomial enumeration represents exact point evaluation on
every polynomial of the prescribed degree. -/
theorem normalizedMomentMap_point {n D : ℕ} (z : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hD : p.totalDegree ≤ D) : normalizedMomentMap n D (pointMomentVector n D z) p = eval z p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  exact sum_congr rfl fun e he => normalizedMomentMap_point_monomial z e _ ((le_totalDegree he).trans hD)

/-- The raw localizing row is at least its diagonal slack when evaluated at a
point satisfying the associated polynomial inequality. -/
theorem blockPoint_local_row_margin {n D : ℕ} (z : Fin n → ℝ) (g : RawPoly) (slack : ℚ)
    (hg : (g.toPoly n).totalDegree ≤ D) (hEval : 0 ≤ eval z (g.toPoly n))
    (x : Fin (testDimension n D g) → ℝ) :
    (slack : ℝ) * (∑ i, (x i) ^ 2) ≤
      x ⬝ᵥ ((evalAffineBlock (localizingProgram n D g slack) (pointMomentVector n D z)) *ᵥ x) := by
  let t := (D - SoS.Solver.Poly.degree n g) / 2
  let m := fun i : Fin (testDimension n D g) => Mono.toFinsupp n (testExponent n D g i)
  let L := normalizedMomentMap n D (pointMomentVector n D z)
  have hL : evalAffineBlock (localizingProgram n D g slack) (pointMomentVector n D z) =
      localizingMatrix m L (g.toPoly n) + (slack : ℝ) • 1 :=
    localizingProgram_correct n D g slack _
  have hm (i : Fin (testDimension n D g)) : (m i).degree ≤ t := by
    have hh : testExponent n D g i ∈ Mono.all n t := List.getElem_mem i.isLt
    obtain ⟨hlen, hdeg⟩ := Mono.mem_all.mp hh
    dsimp [m]
    rw [Mono.degree_toFinsupp hlen]
    exact hdeg
  have hp : (basisPolynomial m x).totalDegree ≤ t := by
    unfold basisPolynomial
    apply totalDegree_finsetSum_le
    intro i hi
    exact (totalDegree_C_mul_le _ _).trans ((totalDegree_monomial_le _ _).trans (hm i))
  have hD' : (g.toPoly n * basisPolynomial m x ^ 2).totalDegree ≤ D := by
    have hP := totalDegree_pow_le_of_le 2 hp
    have hAdd := totalDegree_mul (g.toPoly n) (basisPolynomial m x ^ 2)
    have hG : (g.toPoly n).totalDegree + 2 * t ≤ D := by
      dsimp [t]
      rw [SoS.Solver.Poly.degree_eq_totalDegree]
      omega
    omega
  have hpEval := normalizedMomentMap_point z (g.toPoly n * basisPolynomial m x ^ 2) hD'
  have hnon : 0 ≤ L (g.toPoly n * basisPolynomial m x ^ 2) := by
    change 0 ≤ normalizedMomentMap n D (pointMomentVector n D z) _
    rw [hpEval, map_mul, map_pow]
    exact mul_nonneg hEval (sq_nonneg _)
  rw [hL, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    localizingMatrix_form, smul_eq_mul]
  have hx : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by simp [dotProduct, pow_two]
  rw [hx]
  linarith only [hnon]

/-- Point-mass construction of the strict feasible witness from the actual raw
constraints and a public moment-radius margin. -/
def blockIndicatorWitness_of_point (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ)
    (delta : ℚ) (I : Finset (Fin p.layout.records)) (z : Fin p.layout.size → ℝ)
    (hD : 1 ≤ p.degree)
    (hw : ∀ i : Fin p.layout.records, z ⟨i.val, p.layout.weight_lt_size i.isLt⟩ = decoderIndicator I i)
    (hlocal : ∀ g ∈ blockFixedPolynomials p observations,
      (g.toPoly p.layout.size).totalDegree ≤ p.degree ∧ 0 ≤ eval z (g.toPoly p.layout.size))
    (hRad : 0 < (p.momentRadius : ℝ) - (blockSearchSlack delta : ℝ))
    (hNorm : 1 + ∑ i, (pointMomentVector p.layout.size p.degree z i) ^ 2 ≤
      ((p.momentRadius : ℝ) - (blockSearchSlack delta : ℝ)) ^ 2) :
    BlockIndicatorWitness p observations delta I where
  moments := pointMomentVector p.layout.size p.degree z
  weights_eq i := by
    unfold blockWeightAt
    rw [rawAffine_value]
    have h : (indeterminate p.layout.size i.val).toPoly p.layout.size =
        X ⟨i.val, p.layout.weight_lt_size i.isLt⟩ :=
      RawCertificate.toPoly_indeterminate ⟨i.val, p.layout.weight_lt_size i.isLt⟩
    rw [h, normalizedMomentMap_point _ _ (by rw [totalDegree_X]; exact hD), eval_X, hw]
  fixed_margin A hA x := by
    rw [blockFixedRows_eq_cons_map] at hA
    rcases List.mem_cons.mp hA with rfl | ha
    · let y := pointMomentVector p.layout.size p.degree z
      let s := (blockSearchSlack delta : ℝ)
      let r := (p.momentRadius : ℝ) - s
      have hm : (arrowMatrix r r (Fin.cases 1 y)).PosSemidef := by
        apply (arrowMatrix_psd_iff _ _ _ hRad).mpr
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, one_pow]
        exact hNorm.trans_eq (by ring)
      change Fin (momentDimension p.layout.size p.degree + 2) → ℝ at x
      have h := hm.dotProduct_mulVec_nonneg x
      rw [star_trivial] at h
      let a := arrowBlock p.momentRadius p.momentRadius (Fin.cases ⟨1, 0⟩
        (fun i : Fin (momentDimension p.layout.size p.degree) => ⟨0, fun j => if i = j then 1 else 0⟩))
      have hEval : evalAffineBlock a y = arrowMatrix p.momentRadius p.momentRadius (Fin.cases 1 y) :=
        blockRadiusRow_eval p y
      change s * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock a y) *ᵥ x)
      rw [hEval]
      have hEq : r + s = (p.momentRadius : ℝ) := by dsimp [r]; ring
      rw [← hEq, arrowMatrix_form_shift]
      linarith
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      exact blockPoint_local_row_margin z g (blockSearchSlack delta) (hlocal g hg).1 (hlocal g hg).2 x

/-- The actual moment enumeration stays in a public ball when the point
coordinates are bounded, including all high-degree coordinates. -/
theorem pointMomentVector_normSq_le {n D : ℕ} (z : Fin n → ℝ) {R : ℝ}
    (hR : 1 ≤ R) (hZ : ∀ i, |z i| ≤ R) :
    (∑ i, (pointMomentVector n D z i) ^ 2) ≤ (momentDimension n D : ℝ) * R ^ (2 * D) := by
  have hn (i : Fin (momentDimension n D)) : |pointMomentVector n D z i| ≤ R ^ D := by
    let e := (momentExponents n D)[i.val]
    let f := Mono.toFinsupp n e
    have he : e ∈ Mono.all n D := (List.mem_filter.mp (List.getElem_mem i.isLt)).1
    have hD : f.degree ≤ D := by
      dsimp only [f]
      rw [Mono.degree_toFinsupp (Mono.mem_all.mp he).1]
      exact (Mono.mem_all.mp he).2
    change |eval z (monomial f (1 : ℝ))| ≤ _
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.abs_prod]
    calc
      _ ≤ ∏ j : Fin n, R ^ f j := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZ j) _
      _ = R ^ f.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ _ := pow_le_pow_right₀ hR hD
  calc
    _ ≤ ∑ _i : Fin (momentDimension n D), R ^ (2 * D) := by
      apply sum_le_sum
      intro i hi
      have h := pow_le_pow_left₀ (abs_nonneg _) (hn i) 2
      rw [sq_abs, ← pow_mul, mul_comm D 2] at h
      exact h
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A rational public radius larger than this coordinate bound supplies the
strict margin required by the actual lifted radius row. -/
def blockIndicatorWitness_of_point_public (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ)
    (delta : ℚ) (I : Finset (Fin p.layout.records)) (z : Fin p.layout.size → ℝ) (R : ℝ)
    (hD : 1 ≤ p.degree) (hδ : delta ≤ 1) (hR : 1 ≤ R) (hZ : ∀ i, |z i| ≤ R)
    (hlarge : 2 + (p.moments : ℝ) * R ^ (2 * p.degree) ≤ (p.momentRadius : ℝ))
    (hw : ∀ i : Fin p.layout.records, z ⟨i.val, p.layout.weight_lt_size i.isLt⟩ = decoderIndicator I i)
    (hlocal : ∀ g ∈ blockFixedPolynomials p observations,
      (g.toPoly p.layout.size).totalDegree ≤ p.degree ∧ 0 ≤ eval z (g.toPoly p.layout.size)) :
    BlockIndicatorWitness p observations delta I := by
  let M := (p.moments : ℝ) * R ^ (2 * p.degree)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hs : (blockSearchSlack delta : ℝ) ≤ 1 := by
    have hd : (delta : ℝ) ≤ 1 := by exact_mod_cast hδ
    unfold blockSearchSlack
    push_cast
    linarith only [hd, sq_nonneg (delta : ℝ)]
  have hRad : 1 + M ≤ (p.momentRadius : ℝ) - (blockSearchSlack delta : ℝ) := by
    change 2 + M ≤ (p.momentRadius : ℝ) at hlarge
    linarith only [hs, hlarge]
  refine blockIndicatorWitness_of_point p observations delta I z hD hw hlocal
    (by linarith only [hM, hRad]) ?_
  have h := pointMomentVector_normSq_le (D := p.degree) z hR hZ
  change (∑ i, pointMomentVector p.layout.size p.degree z i ^ 2) ≤ M at h
  calc
    _ ≤ 1 + M := by linarith only [h]
    _ ≤ (1 + M) ^ 2 := by nlinarith only [hM, sq_nonneg M]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hRad 2

/-- The moment vector fits the exact public expression used by the block
parameter builder when the inlier point lies in its variable ball. -/
theorem pointMomentVector_normSq_of_ball {n D : ℕ} (z : Fin n → ℝ) {A : ℝ}
    (hA : 1 ≤ A) (hNorm : (∑ i, (z i) ^ 2) ≤ A) :
    (∑ i, (pointMomentVector n D z i) ^ 2) ≤ (((n + 1 : ℕ) : ℝ) * A) ^ D := by
  let R := Real.sqrt A
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr hA
  have hZ (i : Fin n) : |z i| ≤ R := by
    have h := (Finset.single_le_sum (f := fun i : Fin n => (z i) ^ 2)
      (fun j _ => sq_nonneg (z j)) (mem_univ i)).trans hNorm
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg A)).mp
    rw [sq_abs, Real.sq_sqrt (by linarith only [hA])]
    exact h
  have h := pointMomentVector_normSq_le (D := D) z hR hZ
  have hN : momentDimension n D ≤ (n + 1) ^ D :=
    (List.length_filter_le _ _).trans (Mono.length_all_le n D)
  have hN' : (momentDimension n D : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ D) := by exact_mod_cast hN
  have hRpow : R ^ (2 * D) = A ^ D := by
    dsimp only [R]
    rw [pow_mul, Real.sq_sqrt (by linarith only [hA])]
  rw [hRpow] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hN' (pow_nonneg (by linarith only [hA]) _)).trans_eq
    (mul_pow _ _ _).symm)

/-- The exact radius in `chooseFiniteParameters` provides the point-mass
margin for even solver degree and the source tolerance. -/
def blockIndicatorWitness_of_point_exact_radius (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ)
    (delta : ℚ) (I : Finset (Fin p.layout.records)) (z : Fin p.layout.size → ℝ)
    (hD : 1 ≤ p.degree) (heven : Even p.degree) (hδ : delta ≤ 1 / 4)
    (hBall : (∑ i, (z i) ^ 2) ≤ 1 + (p.layout.records : ℝ) + (p.Rbar : ℝ) ^ 2)
    (hRadius : ((((p.layout.size + 1 : ℕ) : ℝ) * (1 + (p.layout.records : ℝ) + (p.Rbar : ℝ) ^ 2)) ^
      (p.degree / 2)) + 1 ≤ (p.momentRadius : ℝ))
    (hw : ∀ i : Fin p.layout.records, z ⟨i.val, p.layout.weight_lt_size i.isLt⟩ = decoderIndicator I i)
    (hlocal : ∀ g ∈ blockFixedPolynomials p observations,
      (g.toPoly p.layout.size).totalDegree ≤ p.degree ∧ 0 ≤ eval z (g.toPoly p.layout.size)) :
    BlockIndicatorWitness p observations delta I := by
  let A := 1 + (p.layout.records : ℝ) + (p.Rbar : ℝ) ^ 2
  let C₀ := ((p.layout.size + 1 : ℕ) : ℝ) * A
  let K := C₀ ^ (p.degree / 2)
  let s := (blockSearchSlack delta : ℝ)
  have hA : 1 ≤ A := by
    dsimp [A]
    linarith only [Nat.cast_nonneg (α := ℝ) p.layout.records, sq_nonneg (p.Rbar : ℝ)]
  have hC : 1 ≤ C₀ := by
    dsimp [C₀]
    have hN : (1 : ℝ) ≤ ((p.layout.size + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.layout.size
    exact (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul hN hA (by norm_num) (Nat.cast_nonneg _))
  have hK : 1 ≤ K := one_le_pow₀ hC
  have hs : s ≤ 1 / 4 := by
    have hd : (delta : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hδ
    dsimp only [s, blockSearchSlack]
    push_cast
    norm_num at hd
    linarith only [hd, sq_nonneg (delta : ℝ)]
  have hR : K + 3 / 4 ≤ (p.momentRadius : ℝ) - s := by
    change K + 1 ≤ (p.momentRadius : ℝ) at hRadius
    linarith only [hRadius, hs]
  refine blockIndicatorWitness_of_point p observations delta I z hD hw hlocal (by linarith only [hR, hK]) ?_
  have hV := pointMomentVector_normSq_of_ball (D := p.degree) z hA hBall
  have hEq : 2 * (p.degree / 2) = p.degree := by obtain ⟨j, hj⟩ := heven; omega
  have hKsq : K ^ 2 = C₀ ^ p.degree := by
    dsimp [K]
    rw [← pow_mul, mul_comm (p.degree / 2), hEq]
  change (∑ i, pointMomentVector p.layout.size p.degree z i ^ 2) ≤ C₀ ^ p.degree at hV
  rw [← hKsq] at hV
  calc
    _ ≤ 1 + K ^ 2 := add_le_add_right hV _
    _ ≤ (K + 3 / 4) ^ 2 := by nlinarith only [hK]
    _ ≤ _ := pow_le_pow_left₀ (by linarith only [hK]) hR 2

end

end ListDecoding
