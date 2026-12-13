module

public import ListDecoding.BlockInlierPoint
public import ListDecoding.CertificateRawMoment
public import ListDecoding.CertificateCovarianceRows
public import ListDecoding.MainInlierWitness

/-! The exact selection, latent records, mean, and Gram coordinates. -/

@[expose] public section

namespace ListDecoding

open SoS SoS.Solver MvPolynomial Matrix Finset RawCertificate
open scoped BigOperators

noncomputable section

def mainCovariancePairIndex (a : Layout) :
    Fin a.dimension × Fin a.dimension ≃ Fin (a.dimension ^ 2) :=
  finProdFinEquiv.trans (finCongr (pow_two _).symm)

def mainInlierCoordinates (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) :
    Fin (a.records + a.records * a.dimension + a.dimension + a.directionBasis.length ^ 2 + a.dimension ^ 2) → ℝ := by
  let y : Fin (a.records + a.records * a.dimension) → ℝ :=
    Fin.append (decoderIndicator I) (fun u => let ij := finProdFinEquiv.symm u; Y ij.1 ij.2)
  let m : Fin (a.records + a.records * a.dimension + a.dimension) → ℝ :=
    Fin.append y (fun j => μ j)
  let g : Fin (a.records + a.records * a.dimension + a.dimension + a.directionBasis.length ^ 2) → ℝ :=
    Fin.append m (fun j => let ij := (blockGramPairIndex a).symm j; Q ij.1 ij.2)
  exact Fin.append g (fun j => let ij := (mainCovariancePairIndex a).symm j; U ij.1 ij.2)

def mainInlierPoint (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) : Fin a.size → ℝ :=
  mainInlierCoordinates a I Y μ Q U

theorem mainInlierPoint_weight (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (i : Fin a.records) :
    mainInlierPoint a I Y μ Q U ⟨i.val, a.weight_lt_size i.isLt⟩ = decoderIndicator I i := by
  let j := Fin.castAdd (a.dimension ^ 2) (Fin.castAdd (a.directionBasis.length ^ 2)
    (Fin.castAdd a.dimension (Fin.castAdd (a.records * a.dimension) i)))
  have hj : (⟨i.val, a.weight_lt_size i.isLt⟩ : Fin a.size) = j := Fin.ext rfl
  rw [hj]
  simp only [mainInlierPoint, mainInlierCoordinates, j, Fin.append_left]

theorem mainInlierPoint_latent (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (i : Fin a.records) (j : Fin a.dimension) :
    mainInlierPoint a I Y μ Q U ⟨a.y i j, a.latent_lt_size i j⟩ = Y i j := by
  let ix := Fin.castAdd (a.dimension ^ 2) (Fin.castAdd (a.directionBasis.length ^ 2)
    (Fin.castAdd a.dimension (Fin.natAdd a.records (finProdFinEquiv (i, j)))))
  have hi : (⟨a.y i j, a.latent_lt_size i j⟩ : Fin a.size) = ix := by
    apply Fin.ext
    simp [ix, Layout.y, finProdFinEquiv, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]
  rw [hi]
  simp only [mainInlierPoint, mainInlierCoordinates, ix, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]

theorem mainInlierPoint_mean (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (j : Fin a.dimension) :
    mainInlierPoint a I Y μ Q U (decoderBlockMeanSite a j) = μ j := by
  let ix := Fin.castAdd (a.dimension ^ 2) (Fin.castAdd (a.directionBasis.length ^ 2)
    (Fin.natAdd (a.records + a.records * a.dimension) j))
  have hi : decoderBlockMeanSite a j = ix := Fin.ext rfl
  rw [hi]
  simp only [mainInlierPoint, mainInlierCoordinates, ix, Fin.append_left, Fin.append_right]

theorem mainInlierPoint_gram (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (i j : Fin a.directionBasis.length) :
    mainInlierPoint a I Y μ Q U (blockGramEntrySite a i j) = Q i j := by
  let ix := Fin.castAdd (a.dimension ^ 2) (Fin.natAdd (a.records + a.records * a.dimension + a.dimension)
    (blockGramPairIndex a (i, j)))
  have hi : blockGramEntrySite a i j = ix := by
    apply Fin.ext
    simp [blockGramEntrySite, Layout.gram, Layout.gramStart, Layout.mean, ix, blockGramPairIndex, finProdFinEquiv,
      Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hi]
  simp only [mainInlierPoint, mainInlierCoordinates, ix, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]

theorem mainInlierPoint_covariance (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (i j : Fin a.dimension) :
    mainInlierPoint a I Y μ Q U ⟨a.covariance i j, a.covariance_lt_size i j⟩ = U i j := by
  let ix := Fin.natAdd (a.records + a.records * a.dimension + a.dimension + a.directionBasis.length ^ 2)
    (mainCovariancePairIndex a (i, j))
  have hi : (⟨a.covariance i j, a.covariance_lt_size i j⟩ : Fin a.size) = ix := by
    apply Fin.ext
    simp [Layout.covariance, Layout.covarianceStart, Layout.gramStart, Layout.mean, ix,
      mainCovariancePairIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hi]
  simp only [mainInlierPoint, mainInlierCoordinates, ix, Fin.append_right, Equiv.symm_apply_apply]

theorem mainInlierPoint_normSq (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) :
    (∑ j, mainInlierPoint a I Y μ Q U j ^ 2) =
      (I.card : ℝ) + (∑ i, ‖Y i‖ ^ 2) + ‖μ‖ ^ 2 + (∑ i, ∑ j, (Q i j) ^ 2) + ∑ i, ∑ j, (U i j) ^ 2 := by
  change (∑ j, mainInlierCoordinates a I Y μ Q U j ^ 2) = _
  unfold mainInlierCoordinates
  dsimp only
  repeat rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hw : (∑ i : Fin a.records, decoderIndicator I i ^ 2) = (I.card : ℝ) := by
    simp only [decoderIndicator, ite_pow, one_pow, zero_pow two_ne_zero, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hw]
  simp only [EuclideanSpace.real_norm_sq_eq]
  have pairSum {k m z : ℕ} (e : Fin k × Fin m ≃ Fin z) (f : Fin k → Fin m → ℝ) :
      (∑ u, (f (e.symm u).1 (e.symm u).2) ^ 2) = ∑ i, ∑ j, (f i j) ^ 2 := by
    calc
      _ = ∑ ij : Fin k × Fin m, (f ij.1 ij.2) ^ 2 := Fintype.sum_equiv e.symm _ _ fun _ => rfl
      _ = _ := by rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [pairSum finProdFinEquiv (fun i j => Y i j), pairSum (blockGramPairIndex a) Q,
    pairSum (mainCovariancePairIndex a) U]


private theorem eval_directionMonomial_constant (a : Layout) (z : Fin a.size → ℝ)
    (r : Fin a.dimension → ℝ) (e : List ℕ) :
    eval z (directionMonomial a (fun j => C (r j)) e) =
      eval r (monomial (Mono.toFinsupp a.dimension e) 1) := by
  rw [directionMonomial, map_prod, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_pow, eval_C, Mono.toFinsupp_apply]

private theorem eval_mainGramColumn_inlier (a : Layout) (I : Finset (Fin a.records)) (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ)
    (r : Fin a.dimension → ℝ) (u : Fin a.directionBasis.length) :
    eval (mainInlierPoint a I Y μ Q U) (blockGramColumn a (fun j => C (r j)) u) =
      eval r (∑ i : Fin a.directionBasis.length, C (Q i u) *
        monomial (blockDirectionExponent a.dimension (a.order / 2) i) 1) := by
  rw [blockGramColumn, map_sum, map_sum]
  apply sum_congr rfl
  intro i hi
  simp only [map_mul, eval_X, eval_C, eval_directionMonomial_constant]
  have hw : mainInlierPoint a I Y μ Q U ⟨a.gram i u, a.gram_lt_size i.isLt u.isLt⟩ = Q i u :=
    mainInlierPoint_gram a I Y μ Q U i u
  rw [hw]
  have h : a.directionBasis.getD i [] = (homogeneousExponents a.dimension (a.order / 2))[i.val] :=
    List.getD_eq_getElem _ _ i.isLt
  rw [h]
  rfl

private theorem eval_mainDeviation (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (i : Fin a.records) (j : Fin a.dimension) :
    eval (mainInlierPoint a I Y μ Q U) (scoreDeviation a i j) = Y i j - μ j := by
  simp only [scoreDeviation, map_sub, eval_X]
  rw [mainInlierPoint_latent a I Y μ Q U i j]
  change Y i j - mainInlierPoint a I Y μ Q U (decoderBlockMeanSite a j) = Y i j - μ j
  rw [mainInlierPoint_mean]

private theorem eval_mainMomentGap_inlier (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (m bound : ℚ)
    (r : Fin a.dimension → ℝ) :
    eval (mainInlierPoint a I Y μ Q U) (scoreMomentGap a m bound (fun j => C (r j))) =
      eval r (C (bound : ℝ) * normPower a.dimension a.order -
        C ((1 / m : ℚ) : ℝ) * ∑ i : Fin a.records, direction (Y i - μ) ^ a.order) := by
  simp only [scoreMomentGap, normPower, direction, map_sum, map_pow, map_sub, map_mul, eval_C,
    eval_X, eval_mainDeviation]
  rfl

/-- The exact Gram fit implies each of the actual coefficientwise moment
equations at the inlier point. -/
theorem eval_mainMomentEquations_inlier (a : Layout) (I : Finset (Fin a.records)) (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (m bound gramScale : ℚ) (heven : Even a.order)
    (hQ : C (bound : ℝ) * normPower a.dimension a.order -
        C ((1 / m : ℚ) : ℝ) * ∑ i : Fin a.records, direction (Y i - μ) ^ a.order =
      C (gramScale : ℝ) * ∑ u : Fin a.directionBasis.length,
        (∑ i : Fin a.directionBasis.length, C (Q i u) *
          monomial (blockDirectionExponent a.dimension (a.order / 2) i) 1) ^ 2) :
    ∀ g ∈ momentEquations a m bound gramScale,
      eval (mainInlierPoint a I Y μ Q U) (g.toPoly a.size) = 0 := by
  let z := mainInlierPoint a I Y μ Q U
  let S := (homogeneousExponents a.dimension a.order).toFinset
  let f := fun e => directionCoefficient a e (scoreMomentResidualRaw a m bound gramScale)
  let P : Poly a.dimension := ∑ e ∈ S, C (eval z ((f e).toPoly a.size)) *
    monomial (Mono.toFinsupp a.dimension e) 1
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro r
    let v := fun j : Fin a.dimension => (C (r j) : MvPolynomial (Fin a.size) ℝ)
    have hrow := scoreMomentGap_eq_rows a m bound gramScale heven v
    have heval := congrArg (eval z) hrow
    simp only [map_add, map_sum, map_mul, map_pow, eval_C] at heval
    have hn (u : Fin a.directionBasis.length) := eval_mainGramColumn_inlier a I Y μ Q U r u
    change eval (mainInlierPoint a I Y μ Q U) (scoreMomentGap a m bound v) = _ at heval
    rw [eval_mainMomentGap_inlier a I Y μ Q U m bound r, hQ] at heval
    simp only [map_mul, map_pow, map_sum, eval_C] at heval
    have hTerm (u : Fin a.directionBasis.length) :
        eval z (blockGramColumn a v u) = ∑ i : Fin a.directionBasis.length,
          Q i u * eval r (monomial (blockDirectionExponent a.dimension (a.order / 2) i) 1) := by
      simpa only [map_sum, map_mul, eval_C] using hn u
    simp only [hTerm, ← Finset.mul_sum] at heval
    have hzero : (∑ e ∈ S, eval z ((f e).toPoly a.size) * eval z (directionMonomial a v e)) = 0 := by
      change _ = _ at heval
      linarith only [heval]
    dsimp only [v] at hzero
    simp only [eval_directionMonomial_constant] at hzero
    simpa only [P, map_sum, map_mul, eval_C, map_zero] using hzero
  intro g hg
  change g ∈ (homogeneousExponents a.dimension a.order).map f at hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  have hE : e ∈ S := List.mem_toFinset.mpr he
  have hlen := (mem_homogeneousExponents.mp he).1
  have hc := congrArg (fun p : Poly a.dimension => p.coeff (Mono.toFinsupp a.dimension e)) hP
  have hz : (0 : Poly a.dimension).coeff (Mono.toFinsupp a.dimension e) = 0 := by simp
  rw [hz] at hc
  simp only [P, coeff_sum, C_mul_monomial, mul_one, coeff_monomial] at hc
  rw [sum_eq_single e] at hc
  · simpa only [ite_true] using hc
  · intro e' he' hne
    have hlen' := (mem_homogeneousExponents.mp (List.mem_toFinset.mp he')).1
    have hh : Mono.toFinsupp a.dimension e' ≠ Mono.toFinsupp a.dimension e :=
      fun hu => hne (Mono.toFinsupp_inj hlen' hlen hu)
    rw [ite_eq_right hh]
  · exact False.elim ∘ (fun h => h hE)


end

end ListDecoding
