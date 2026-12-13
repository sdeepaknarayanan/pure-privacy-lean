module

public import ListDecoding.BlockPointWitness
public import ListDecoding.BlockGramFit
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-! The exact inlier assignment in the finite block solver layout. -/

@[expose] public section

namespace ListDecoding

open SoS SoS.Solver MvPolynomial Matrix Finset RawCertificate
open scoped BigOperators

noncomputable section

def blockGramPairIndex (a : Layout) :
    Fin a.directionBasis.length × Fin a.directionBasis.length ≃ Fin (a.directionBasis.length ^ 2) :=
  finProdFinEquiv.trans (finCongr (pow_two _).symm)

def blockGramEntrySite (a : Layout) (i j : Fin a.directionBasis.length) : Fin a.size :=
  ⟨a.gram i j, a.gram_lt_size i.isLt j.isLt⟩

def blockInlierCoordinates (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ) :
    Fin (a.records + a.records * a.dimension + a.dimension + a.directionBasis.length ^ 2 + a.dimension ^ 2) → ℝ := by
  let y : Fin (a.records + a.records * a.dimension) → ℝ :=
    Fin.append (decoderIndicator I) (fun _ => 0)
  let m : Fin (a.records + a.records * a.dimension + a.dimension) → ℝ :=
    Fin.append y (fun j => μ j)
  let g : Fin (a.records + a.records * a.dimension + a.dimension + a.directionBasis.length ^ 2) → ℝ :=
    Fin.append m (fun j => let ij := (blockGramPairIndex a).symm j; Q ij.1 ij.2)
  exact Fin.append g (fun _ => 0)

def blockInlierPoint (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ) : Fin a.size → ℝ :=
  blockInlierCoordinates a I μ Q

theorem blockInlierPoint_weight (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (i : Fin a.records) :
    blockInlierPoint a I μ Q ⟨i.val, a.weight_lt_size i.isLt⟩ = decoderIndicator I i := by
  let j := Fin.castAdd (a.dimension ^ 2) (Fin.castAdd (a.directionBasis.length ^ 2)
    (Fin.castAdd a.dimension (Fin.castAdd (a.records * a.dimension) i)))
  have hj : (⟨i.val, a.weight_lt_size i.isLt⟩ : Fin a.size) = j := Fin.ext rfl
  rw [hj]
  simp only [blockInlierPoint, blockInlierCoordinates, j, Fin.append_left]

theorem blockInlierPoint_mean (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (j : Fin a.dimension) :
    blockInlierPoint a I μ Q (decoderBlockMeanSite a j) = μ j := by
  let ix := Fin.castAdd (a.dimension ^ 2) (Fin.castAdd (a.directionBasis.length ^ 2)
    (Fin.natAdd (a.records + a.records * a.dimension) j))
  have hi : decoderBlockMeanSite a j = ix := Fin.ext rfl
  rw [hi]
  simp only [blockInlierPoint, blockInlierCoordinates, ix, Fin.append_left, Fin.append_right]

theorem blockInlierPoint_gram (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (i j : Fin a.directionBasis.length) :
    blockInlierPoint a I μ Q (blockGramEntrySite a i j) = Q i j := by
  let ix := Fin.castAdd (a.dimension ^ 2) (Fin.natAdd (a.records + a.records * a.dimension + a.dimension)
    (blockGramPairIndex a (i,j)))
  have hi : blockGramEntrySite a i j = ix := by
    apply Fin.ext
    simp [blockGramEntrySite, Layout.gram, Layout.gramStart, Layout.mean, ix, blockGramPairIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]
  rw [hi]
  simp only [blockInlierPoint, blockInlierCoordinates, ix, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]

theorem blockInlierPoint_normSq (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ) :
    (∑ j, blockInlierPoint a I μ Q j ^ 2) = (I.card : ℝ) + ‖μ‖ ^ 2 + ∑ i, ∑ j, (Q i j) ^ 2 := by
  let M := a.directionBasis.length
  let f := fun u : Fin (M ^ 2) =>
    Q ((blockGramPairIndex a).symm u).1 ((blockGramPairIndex a).symm u).2
  change (∑ j : Fin ((a.records + a.records * a.dimension + a.dimension) + M ^ 2 + a.dimension ^ 2),
    (Fin.append (Fin.append (Fin.append (Fin.append (decoderIndicator I)
       (fun _ : Fin (a.records * a.dimension) => (0 : ℝ))) (fun j => μ j)) f)
       (fun _ : Fin (a.dimension ^ 2) => (0 : ℝ)) j) ^ 2) = _
  repeat rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  rw [EuclideanSpace.real_norm_sq_eq]
  have hw : (∑ i : Fin a.records, decoderIndicator I i ^ 2) = (I.card : ℝ) := by
    simp only [decoderIndicator, ite_pow, one_pow, zero_pow two_ne_zero, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hg : (∑ i : Fin (M ^ 2), (f i) ^ 2) = ∑ i, ∑ j, (Q i j) ^ 2 := by
    calc
      _ = ∑ ij : Fin M × Fin M, (Q ij.1 ij.2) ^ 2 :=
        Fintype.sum_equiv (blockGramPairIndex a).symm _ _ fun i => rfl
      _ = _ := by rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hw, hg]

theorem blockInlierPoint_abs_le (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ) {R : ℝ}
    (hR : 1 ≤ R) (hμ : ‖μ‖ ≤ R) (hQ : ∑ i, ∑ j, (Q i j) ^ 2 ≤ 1) (i : Fin a.size) :
    |blockInlierPoint a I μ Q i| ≤ R := by
  let M := a.directionBasis.length
  let f := fun u : Fin (M ^ 2) =>
    Q ((blockGramPairIndex a).symm u).1 ((blockGramPairIndex a).symm u).2
  have hzero : |(0 : ℝ)| ≤ R := by rw [abs_zero]; linarith
  have hw (i : Fin a.records) : |decoderIndicator I i| ≤ R := by
    unfold decoderIndicator
    split
    · simpa only [abs_one] using hR
    · exact hzero
  have hm (j : Fin a.dimension) : |μ j| ≤ R := by
    have h := (single_le_sum (f := fun q : Fin a.dimension => (μ q) ^ 2)
      (fun q _ => sq_nonneg (μ q)) (mem_univ j))
    rw [← EuclideanSpace.real_norm_sq_eq] at h
    exact ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rwa [sq_abs])).trans hμ
  have hq (i j : Fin M) : |Q i j| ≤ R := by
    have hj := single_le_sum (f := fun u : Fin M => (Q i u) ^ 2)
      (fun u _ => sq_nonneg (Q i u)) (mem_univ j)
    have hi := single_le_sum (f := fun v : Fin M => ∑ u : Fin M, (Q v u) ^ 2)
      (fun v _ => sum_nonneg fun u _ => sq_nonneg (Q v u)) (mem_univ i)
    have h := hj.trans (hi.trans hQ)
    have hh : |Q i j| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa only [sq_abs, one_pow] using h)
    exact hh.trans hR
  change Fin ((a.records + a.records * a.dimension + a.dimension) + M ^ 2 + a.dimension ^ 2) at i
  change |Fin.append (Fin.append (Fin.append
    (Fin.append (decoderIndicator I) (fun _ : Fin (a.records * a.dimension) => (0 : ℝ))) (fun j => μ j)) f)
    (fun _ : Fin (a.dimension ^ 2) => (0 : ℝ)) i| ≤ R
  refine Fin.addCases ?_ (fun _ => by simpa only [Fin.append_right] using hzero) i
  intro j
  rw [Fin.append_left]
  refine Fin.addCases ?_ (fun u => ?_) j
  · intro k
    rw [Fin.append_left]
    refine Fin.addCases ?_ (fun j => ?_) k
    · intro u
      rw [Fin.append_left]
      refine Fin.addCases (fun r => ?_) (fun _ => ?_) u
      · simpa only [Fin.append_left] using hw r
      · simpa only [Fin.append_right] using hzero
    · simpa only [Fin.append_right] using hm j
  · simpa only [Fin.append_right, f] using
      hq ((blockGramPairIndex a).symm u).1 ((blockGramPairIndex a).symm u).2

private theorem eval_directionMonomial_constant (a : Layout) (z : Fin a.size → ℝ)
    (r : Fin a.dimension → ℝ) (e : List ℕ) :
    eval z (directionMonomial a (fun j => C (r j)) e) =
      eval r (monomial (Mono.toFinsupp a.dimension e) 1) := by
  rw [directionMonomial, map_prod, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_pow, eval_C, Mono.toFinsupp_apply]

private theorem eval_blockGramColumn_inlier (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (r : Fin a.dimension → ℝ) (u : Fin a.directionBasis.length) :
    eval (blockInlierPoint a I μ Q) (blockGramColumn a (fun j => C (r j)) u) =
      eval r (∑ i : Fin a.directionBasis.length, C (Q i u) *
        monomial (blockDirectionExponent a.dimension (a.order / 2) i) 1) := by
  rw [blockGramColumn, map_sum, map_sum]
  apply sum_congr rfl
  intro i hi
  simp only [map_mul, eval_X, eval_C, eval_directionMonomial_constant]
  have hw : blockInlierPoint a I μ Q ⟨a.gram i u, a.gram_lt_size i.isLt u.isLt⟩ = Q i u :=
    blockInlierPoint_gram a I μ Q i u
  rw [hw]
  have h : a.directionBasis.getD i [] = (homogeneousExponents a.dimension (a.order / 2))[i.val] :=
    List.getD_eq_getElem _ _ i.isLt
  rw [h]
  rfl

private theorem eval_blockChosenMomentGap_inlier (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (observations : ℕ → ℕ → ℚ) (bound : ℚ) (r : Fin a.dimension → ℝ) :
    eval (blockInlierPoint a I μ Q) (blockChosenMomentGap a I.card bound observations (fun j => C (r j))) =
      eval r (C (bound : ℝ) * normPower a.dimension a.order -
        empiricalMoment (decoderBlockData a observations) I μ a.order) := by
  let z := blockInlierPoint a I μ Q
  have hdir (i : Fin a.records) : eval z (blockDirectionValue a observations i (fun j => C (r j))) =
      eval r (direction (decoderBlockData a observations i - μ)) := by
    rw [blockDirectionValue, direction, map_sum, map_sum]
    apply sum_congr rfl
    intro j hj
    simp only [map_mul, map_sub, eval_X, eval_C]
    have hmean : z ⟨a.mean j, a.mean_lt_size j.isLt⟩ = μ j := blockInlierPoint_mean a I μ Q j
    rw [hmean]
    rfl
  have hw (i : Fin a.records) : z ⟨i.val, a.weight_lt_size i.isLt⟩ = decoderIndicator I i :=
    blockInlierPoint_weight a I μ Q i
  change eval z _ = _
  simp only [blockChosenMomentGap, normPower, empiricalMoment, map_sub, map_mul, map_pow,
    map_sum, eval_C, eval_X, hdir, hw, one_div, Rat.cast_inv, Rat.cast_natCast]
  simp only [decoderIndicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- The exact Gram fit implies each of the actual coefficientwise moment
equations at the inlier point. -/
theorem eval_blockMomentEquations_inlier (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (observations : ℕ → ℕ → ℚ) (bound gramScale : ℚ) (heven : Even a.order)
    (hQ : C (bound : ℝ) * normPower a.dimension a.order -
        empiricalMoment (decoderBlockData a observations) I μ a.order =
      C (gramScale : ℝ) * ∑ u : Fin a.directionBasis.length,
        (∑ i : Fin a.directionBasis.length, C (Q i u) *
          monomial (blockDirectionExponent a.dimension (a.order / 2) i) 1) ^ 2) :
    ∀ g ∈ blockMomentEquationsRaw a I.card bound gramScale observations,
      eval (blockInlierPoint a I μ Q) (g.toPoly a.size) = 0 := by
  let z := blockInlierPoint a I μ Q
  let S := (homogeneousExponents a.dimension a.order).toFinset
  let f := fun e => directionCoefficient a e (blockMomentResidualRaw a I.card bound gramScale observations)
  let P : Poly a.dimension := ∑ e ∈ S, C (eval z ((f e).toPoly a.size)) *
    monomial (Mono.toFinsupp a.dimension e) 1
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro r
    let v := fun j : Fin a.dimension => (C (r j) : MvPolynomial (Fin a.size) ℝ)
    have hrow := blockChosenMomentGap_eq_rows a I.card bound gramScale observations heven v
    have heval := congrArg (eval z) hrow
    simp only [map_add, map_sum, map_mul, map_pow, eval_C] at heval
    have hn (u : Fin a.directionBasis.length) := eval_blockGramColumn_inlier a I μ Q r u
    change eval (blockInlierPoint a I μ Q) (blockChosenMomentGap a I.card bound observations v) = _ at heval
    rw [eval_blockChosenMomentGap_inlier a I μ Q observations bound r, hQ] at heval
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
  rw [blockMomentEquationsRaw_eq] at hg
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

def blockMeanRow (a : Layout) (k : ℕ) (observations : ℕ → ℕ → ℚ) (j : Fin a.dimension) : RawPoly :=
  RawCertificate.sub ((List.range a.records).flatMap fun i => RawCertificate.scale (observations i j)
    (indeterminate a.size i)) (RawCertificate.scale (k : ℚ) (indeterminate a.size (a.mean j)))

theorem blockMeanEq_is_row (a : Layout) (k : ℕ) (observations : ℕ → ℕ → ℚ)
    {g : RawPoly} (hg : g ∈ blockMeanEquations a k observations) :
    ∃ j : Fin a.dimension, g = blockMeanRow a k observations j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact ⟨⟨j, List.mem_range.mp hj⟩, rfl⟩

theorem blockMeanRow_toPoly (a : Layout) (k : ℕ) (observations : ℕ → ℕ → ℚ) (j : Fin a.dimension) :
    (blockMeanRow a k observations j).toPoly a.size =
      (∑ i : Fin a.records, C (observations i j : ℝ) * decoderBlockWeight a i) -
        C (k : ℝ) * X (decoderBlockMeanSite a j) := by
  have hr (f : ℕ → MvPolynomial (Fin a.size) ℝ) : ((List.range a.records).map f).sum = ∑ i : Fin a.records, f i := by
    rw [Coords.sum_map_getElem]
    exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp
  rw [blockMeanRow, RawCertificate.toPoly_sub, RawCertificate.toPoly_scale, MaxCut.toPoly_flatMap, hr]
  have hj : (indeterminate a.size (a.mean j)).toPoly a.size = X (decoderBlockMeanSite a j) :=
    RawCertificate.toPoly_indeterminate ⟨a.mean j, a.mean_lt_size j.isLt⟩
  rw [hj, Rat.cast_natCast]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [RawCertificate.toPoly_scale]
  have hi' : (indeterminate a.size i.val).toPoly a.size = decoderBlockWeight a i :=
    RawCertificate.toPoly_indeterminate ⟨i.val, a.weight_lt_size i.isLt⟩
  rw [hi']

def blockGramFlatSite (a : Layout) (j : Fin (a.directionBasis.length ^ 2)) : Fin a.size :=
  ⟨a.gramStart + j.val, by
    have h := j.isLt
    simp only [Layout.size, Layout.covarianceStart]
    omega⟩

theorem blockGramFlatSite_pair (a : Layout) (i j : Fin a.directionBasis.length) :
    blockGramFlatSite a (blockGramPairIndex a (i,j)) = blockGramEntrySite a i j := by
  apply Fin.ext
  simp [blockGramFlatSite, blockGramEntrySite, Layout.gram, blockGramPairIndex, finProdFinEquiv, Nat.mul_comm,
    Nat.add_assoc, Nat.add_comm]

theorem blockGramRadius_toPoly (a : Layout) : (gramRadius a).toPoly a.size =
    (1 : MvPolynomial (Fin a.size) ℝ) - ∑ j : Fin (a.directionBasis.length ^ 2), X (blockGramFlatSite a j) ^ 2 := by
  have hr (f : ℕ → MvPolynomial (Fin a.size) ℝ) :
      ((List.range (a.directionBasis.length ^ 2)).map f).sum =
        ∑ i : Fin (a.directionBasis.length ^ 2), f i := by
    rw [Coords.sum_map_getElem]
    exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp
  rw [gramRadius, RawCertificate.toPoly_sub, RawCertificate.toPoly_constant, Rat.cast_one, map_one,
    MaxCut.toPoly_flatMap, hr]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [RawCertificate.toPoly_pow]
  have hj' : (indeterminate a.size (a.gramStart + j)).toPoly a.size = X (blockGramFlatSite a j) :=
    RawCertificate.toPoly_indeterminate (blockGramFlatSite a j)
  rw [hj']

private theorem eval_blockGramRadius_inlier (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (hQ : (∑ i, ∑ j, Q i j ^ 2) ≤ 1) : 0 ≤ eval (blockInlierPoint a I μ Q) ((gramRadius a).toPoly a.size) := by
  rw [blockGramRadius_toPoly, map_sub, map_one, map_sum]
  simp only [map_pow, eval_X]
  have hsum : (∑ j, blockInlierPoint a I μ Q (blockGramFlatSite a j) ^ 2) = ∑ i, ∑ j, Q i j ^ 2 := by
    calc
      _ = ∑ ij : Fin a.directionBasis.length × Fin a.directionBasis.length, Q ij.1 ij.2 ^ 2 := by
        refine Fintype.sum_equiv (blockGramPairIndex a).symm _ _ fun j => ?_
        have e := (blockGramPairIndex a).apply_symm_apply j
        conv_lhs => rw [← e]
        rw [blockGramFlatSite_pair, blockInlierPoint_gram]
      _ = _ := by rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum]
  exact sub_nonneg.mpr hQ

private theorem eval_blockMeanRow_inlier (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (observations : ℕ → ℕ → ℚ) (hMean : ∀ j : Fin a.dimension,
      (∑ i ∈ I, (observations i j : ℝ)) = (I.card : ℝ) * μ j) (j : Fin a.dimension) :
    eval (blockInlierPoint a I μ Q) ((blockMeanRow a I.card observations j).toPoly a.size) = 0 := by
  rw [blockMeanRow_toPoly, map_sub, map_sum]
  simp only [map_mul, eval_C, eval_X, blockInlierPoint_mean, decoderBlockWeight,
    blockInlierPoint_weight, decoderIndicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hMean, sub_self]

private theorem eval_blockCardinalRow_inlier (p : BlockSolverParams) (I : Finset (Fin p.layout.records))
    (μ : Vec p.layout.dimension) (Q : Matrix (Fin p.layout.directionBasis.length) (Fin p.layout.directionBasis.length) ℝ)
    (hK : p.inliers = I.card) :
    eval (blockInlierPoint p.layout I μ Q) ((blockCardinalRow p).toPoly p.layout.size) = 0 := by
  rw [blockCardinalRow_toPoly, map_sub, map_sum, eval_C]
  simp only [decoderBlockWeight, eval_X, blockInlierPoint_weight, decoderIndicator, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hK, sub_self]

private theorem eval_blockBooleanRow_inlier (a : Layout) (I : Finset (Fin a.records)) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ) (i : Fin a.records) :
    eval (blockInlierPoint a I μ Q) ((blockBooleanRow a i).toPoly a.size) = 0 := by
  rw [blockBooleanRow_toPoly, map_sub, map_pow]
  simp only [decoderBlockWeight, eval_X, blockInlierPoint_weight]
  unfold decoderIndicator
  split <;> norm_num

/-- The exact inlier assignment satisfies each fixed polynomial row of the
implemented decoder, including the auxiliary Gram bound and its product row. -/
theorem blockInlierPoint_fixed_polynomials (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ)
    (I : Finset (Fin p.layout.records)) (μ : Vec p.layout.dimension)
    (Q : Matrix (Fin p.layout.directionBasis.length) (Fin p.layout.directionBasis.length) ℝ)
    (hk : p.inliers = I.card) (ht : 2 ≤ p.layout.order) (heven : Even p.layout.order)
    (hD : 3 * (p.layout.order + 1) ≤ p.degree)
    (hMean : ∀ j : Fin p.layout.dimension,
      (∑ i ∈ I, (observations i j : ℝ)) = (I.card : ℝ) * μ j)
    (hμ : ‖μ‖ ≤ (p.Rbar : ℝ)) (hQ : (∑ i, ∑ j, Q i j ^ 2) ≤ 1)
    (hQeq : C (p.momentUpper : ℝ) * normPower p.layout.dimension p.layout.order -
        empiricalMoment (decoderBlockData p.layout observations) I μ p.layout.order =
      C (p.momentGramScale : ℝ) * ∑ u : Fin p.layout.directionBasis.length,
        (∑ i : Fin p.layout.directionBasis.length, C (Q i u) *
          monomial (blockDirectionExponent p.layout.dimension (p.layout.order / 2) i) 1) ^ 2) :
    ∀ g ∈ blockFixedPolynomials p observations,
      (g.toPoly p.layout.size).totalDegree ≤ p.degree ∧
        0 ≤ eval (blockInlierPoint p.layout I μ Q) (g.toPoly p.layout.size) := by
  let a := p.layout
  let z := blockInlierPoint a I μ Q
  have htA : 2 ≤ a.order := ht
  have hDA : 3 * (a.order + 1) ≤ p.degree := hD
  have hconst (x : ℝ) : (C x : MvPolynomial (Fin a.size) ℝ).totalDegree = 0 := totalDegree_C _
  have hsumSq {n : ℕ} (w : Fin n → Fin a.size) :
      (∑ j, (X (w j) : MvPolynomial (Fin a.size) ℝ) ^ 2).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro j hj
    exact totalDegree_pow_le_of_le 2 (totalDegree_X _).le
  have hBallD : ((blockSolverBall p).toPoly a.size).totalDegree ≤ 2 := by
    rw [blockSolverBall_toPoly, decoderBallPolynom]
    exact (totalDegree_sub _ _).trans (max_le (by simp only [hconst]; omega) (hsumSq id))
  have hGramD : ((gramRadius a).toPoly a.size).totalDegree ≤ 2 := by
    rw [blockGramRadius_toPoly]
    exact (totalDegree_sub _ _).trans (max_le (by simp) (hsumSq (blockGramFlatSite a)))
  have hBall : 0 ≤ eval z ((blockSolverBall p).toPoly a.size) := by
    rw [blockSolverBall_toPoly, decoderBallPolynom, map_sub, map_sum, eval_C]
    simp only [map_pow, eval_X, z]
    rw [blockInlierPoint_normSq a I μ Q]
    have hI : (I.card : ℝ) ≤ p.layout.records := by
      have hi := Finset.card_le_univ I
      rw [Fintype.card_fin] at hi
      exact_mod_cast hi
    have hμ' := pow_le_pow_left₀ (norm_nonneg _) hμ 2
    linarith only [hI, hμ', hQ]
  have hGram : 0 ≤ eval z ((gramRadius a).toPoly a.size) := eval_blockGramRadius_inlier a I μ Q hQ
  have hEq : ∀ g ∈ blockEqualities p observations,
      (g.toPoly a.size).totalDegree ≤ p.degree ∧ eval z (g.toPoly a.size) = 0 := by
    intro g hg
    simp only [blockEqualities, List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | (hb | hm) | hr
    · refine ⟨?_, eval_blockCardinalRow_inlier p I μ Q hk⟩
      rw [blockCardinalRow_toPoly]
      refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hconst]; omega))
      exact totalDegree_finsetSum_le fun i _ => by simp only [decoderBlockWeight, totalDegree_X]; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      let i' : Fin a.records := ⟨i, List.mem_range.mp hi⟩
      change ((blockBooleanRow a i').toPoly a.size).totalDegree ≤ p.degree ∧
        eval z ((blockBooleanRow a i').toPoly a.size) = 0
      refine ⟨?_, eval_blockBooleanRow_inlier a I μ Q i'⟩
      rw [blockBooleanRow_toPoly]
      have hd : (decoderBlockWeight a i').totalDegree ≤ 1 := by simp [decoderBlockWeight]
      have h := (totalDegree_sub _ _).trans
        (max_le (by simpa using totalDegree_pow_le_of_le 2 hd) (hd.trans (by decide)))
      exact h.trans (by omega)
    · obtain ⟨j, rfl⟩ := blockMeanEq_is_row a p.inliers observations hm
      refine ⟨?_, by rw [hk]; exact eval_blockMeanRow_inlier a I μ Q observations hMean j⟩
      rw [blockMeanRow_toPoly]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_finsetSum_le fun i _ => (totalDegree_C_mul_le _ _).trans ?_).trans (by omega)
        simp only [decoderBlockWeight, totalDegree_X]; omega
      · exact (totalDegree_C_mul_le _ _).trans (by rw [totalDegree_X]; omega)
    · refine ⟨(blockMomentEquationsRaw_degree_le a p.inliers p.momentUpper p.momentGramScale observations
        (by omega) g hr).trans (by omega), ?_⟩
      rw [hk] at hr
      exact eval_blockMomentEquations_inlier a I μ Q observations p.momentUpper p.momentGramScale heven hQeq g hr
  intro g hg
  rcases List.mem_append.mp hg with hb | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · rw [RawCertificate.toPoly_constant, Rat.cast_one, map_one, totalDegree_one, map_one]
      exact ⟨Nat.zero_le _, zero_le_one⟩
    · exact ⟨hBallD.trans (by omega), hBall⟩
    · exact ⟨hGramD.trans (by omega), hGram⟩
    · rw [RawCertificate.toPoly_mul]
      have hBallD' : ((blockSolverBall p).toPoly p.layout.size).totalDegree ≤ 2 := hBallD
      have hGramD' : ((gramRadius p.layout).toPoly p.layout.size).totalDegree ≤ 2 := hGramD
      exact ⟨(totalDegree_mul _ _).trans (by omega), by rw [map_mul]; exact mul_nonneg hBall hGram⟩
  · obtain ⟨q, hq, hh⟩ := List.mem_flatMap.mp he
    have hq' := hEq q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    obtain rfl | rfl := hh
    · exact ⟨hq'.1, hq'.2.ge⟩
    · rw [RawCertificate.toPoly_scale, Rat.cast_neg, Rat.cast_one, map_neg, map_one, neg_mul, one_mul,
        totalDegree_neg, map_neg, hq'.2, neg_zero]
      exact ⟨hq'.1, le_rfl⟩

/-- Certified empirical moments and the inlier mean provide the exact
indicator witness at the source scale and a sufficient public radius. -/
theorem blockIndicatorWitness_of_momentBound (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ)
    (delta : ℚ) (I : Finset (Fin p.layout.records)) (μ : Vec p.layout.dimension)
    (hk : p.inliers = I.card) (ht : 2 ≤ p.layout.order) (heven : Even p.layout.order)
    (hD : 3 * (p.layout.order + 1) ≤ p.degree) (hDegreeEven : Even p.degree) (hδ : delta ≤ 1 / 4)
    (hMean : ∀ j : Fin p.layout.dimension,
      (∑ i ∈ I, (observations i j : ℝ)) = (I.card : ℝ) * μ j)
    (hμ : ‖μ‖ ≤ (p.Rbar : ℝ))
    (hK : 0 ≤ p.momentUpper) (hGram : 0 < p.momentGramScale)
    (hScale : (p.momentUpper : ℝ) * (((p.layout.dimension + p.layout.order : ℕ) : ℝ) ^
      (p.layout.order / 2)) ≤ (p.momentGramScale : ℝ))
    (hcert : MomentBound (decoderBlockData p.layout observations) I μ p.layout.order p.momentUpper)
    (hRadius : ((((p.layout.size + 1 : ℕ) : ℝ) * (1 + (p.layout.records : ℝ) + (p.Rbar : ℝ) ^ 2)) ^
      (p.degree / 2)) + 1 ≤ (p.momentRadius : ℝ)) :
    Nonempty (BlockIndicatorWitness p observations delta I) := by
  let a := p.layout
  let s := a.order / 2
  have htEq : 2 * s = a.order := by
    change 2 * (p.layout.order / 2) = p.layout.order
    obtain ⟨u, hu⟩ := heven
    omega
  have hK' : (0 : ℝ) ≤ p.momentUpper := by exact_mod_cast hK
  have hGram' : (0 : ℝ) < p.momentGramScale := by exact_mod_cast hGram
  have hScale' : (p.momentUpper : ℝ) * ((a.dimension + 2 * s : ℕ) : ℝ) ^ s ≤ (p.momentGramScale : ℝ) := by
    rw [htEq]
    exact hScale
  have hcert' : MomentBound (decoderBlockData a observations) I μ (2 * s) p.momentUpper := by rw [htEq]; exact hcert
  obtain ⟨Q, heq, hQ⟩ := decoder_cleanMoment_gram_factor hK' hGram' hScale' hcert'
  have hQeq : C (p.momentUpper : ℝ) * normPower a.dimension a.order -
        empiricalMoment (decoderBlockData a observations) I μ a.order =
      C (p.momentGramScale : ℝ) * ∑ u : Fin a.directionBasis.length,
        (∑ i : Fin a.directionBasis.length, C (Q i u) *
          monomial (blockDirectionExponent a.dimension (a.order / 2) i) 1) ^ 2 := by
    rw [htEq] at heq
    exact heq
  refine ⟨blockIndicatorWitness_of_point_exact_radius p observations delta I (blockInlierPoint a I μ Q)
    (by omega) hDegreeEven hδ ?_ hRadius (blockInlierPoint_weight a I μ Q) ?_⟩
  · change (∑ j, blockInlierPoint a I μ Q j ^ 2) ≤ 1 + (a.records : ℝ) + (p.Rbar : ℝ) ^ 2
    rw [blockInlierPoint_normSq a I μ Q]
    have hcard : (I.card : ℝ) ≤ a.records := by
      exact_mod_cast (show I.card ≤ a.records by simpa only [Fintype.card_fin] using Finset.card_le_univ I)
    have hμsq := pow_le_pow_left₀ (norm_nonneg _) hμ 2
    calc
      _ ≤ (a.records : ℝ) + (p.Rbar : ℝ) ^ 2 + 1 := add_le_add (add_le_add hcard hμsq) hQ
      _ = _ := by ring
  · exact blockInlierPoint_fixed_polynomials p observations I μ Q hk ht heven hD hMean hμ hQ hQeq

/-- Certified blocks return rational moments and satisfy all three A.80
estimates at the actual public retention threshold. -/
theorem solveBlockMoments_certified_estimates {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (threshold : ℚ)
    (I : Finset (Fin p.layout.records)) (μ : Vec p.layout.dimension) (k : ℕ) {B : ℝ}
    (hI : I.Nonempty) (hk : p.inliers = I.card) (horder : p.layout.order = 2 * (k + 1))
    (hD : 3 * (p.layout.order + 1) ≤ p.degree) (hDegreeEven : Even p.degree)
    (hh : 0 < threshold) (hh' : threshold ≤ 1 / 4)
    (hB : 3 ≤ B) (hd : (p.layout.dimension : ℝ) ≤ B) (hm : (p.layout.records : ℝ) ≤ B)
    (ht : (p.layout.order : ℝ) ≤ B ^ 2)
    (hMean : ∀ j : Fin p.layout.dimension,
      (∑ i ∈ I, (observations i j : ℝ)) = (I.card : ℝ) * μ j)
    (hR : 0 ≤ p.Rbar) (hRB : (p.Rbar : ℝ) ≤ B) (hμ : ‖μ‖ ≤ (p.Rbar : ℝ))
    (hdata : ∀ i, ‖decoderBlockData p.layout observations i‖ ≤ (p.Rbar : ℝ))
    (hK : 0 ≤ p.momentUpper) (hGram : 0 < p.momentGramScale)
    (hb : (p.momentUpper : ℝ) ≤ B ^ (4 * p.layout.order))
    (hg : (p.momentGramScale : ℝ) ≤ B ^ (8 * p.layout.order))
    (hScale : (p.momentUpper : ℝ) * (((p.layout.dimension + p.layout.order : ℕ) : ℝ) ^
      (p.layout.order / 2)) ≤ (p.momentGramScale : ℝ))
    (hcert : MomentBound (decoderBlockData p.layout observations) I μ p.layout.order p.momentUpper)
    (hRadius : ((((p.layout.size + 1 : ℕ) : ℝ) * (1 + (p.layout.records : ℝ) + (p.Rbar : ℝ) ^ 2)) ^
      (p.degree / 2)) + 1 ≤ (p.momentRadius : ℝ))
    (hE : (threshold : ℝ) * B ^ (30 * p.layout.order) ≤ 1 / 100) :
    ∃ M : BlockMoments p.layout.records p.layout.dimension,
      solveBlockMoments solve p observations (threshold ^ 2) = some M ∧
      let J := blockReturnedRetained M threshold
      let E := (threshold : ℝ) * B ^ (30 * p.layout.order)
      J.Nonempty ∧
      |(∑ i ∈ J, (M.weight i : ℝ)) - (I.card : ℝ)| ≤ E ∧
      ((I.card : ℝ) / p.layout.records) * I.card - E ≤ ∑ i ∈ I ∩ J, (M.weight i : ℝ) ∧
      (∑ i ∈ I ∩ J, (M.weight i : ℝ) *
          ‖ofRat (fun j => M.numerator i j / M.weight i) - μ‖ ^ p.layout.order) ≤
        (I.card : ℝ) * ((2 : ℝ) ^ p.layout.order * p.momentUpper) + E := by
  let E := (threshold : ℝ) * B ^ (30 * p.layout.order)
  have hh₀ : (0 : ℝ) ≤ threshold := by exact_mod_cast hh.le
  have ht' : 2 ≤ p.layout.order := by omega
  have heven : Even p.layout.order := ⟨k + 1, by omega⟩
  have hRadius' : 0 < p.momentRadius := by
    have hr : (0 : ℝ) < p.momentRadius := lt_of_lt_of_le (by positivity) hRadius
    exact_mod_cast hr
  have hδ : 0 < threshold ^ 2 := by positivity
  have hδ' : threshold ^ 2 ≤ (1 : ℚ) := by
    simpa only [one_pow] using pow_le_pow_left₀ hh.le (show threshold ≤ 1 by linarith only [hh']) 2
  have hδquarter : threshold ^ 2 ≤ (1 / 4 : ℚ) :=
    (pow_le_pow_left₀ hh.le hh' 2).trans (by norm_num)
  obtain ⟨W⟩ := blockIndicatorWitness_of_momentBound p observations (threshold ^ 2) I μ hk ht' heven hD
    hDegreeEven hδquarter hMean hμ hK hGram hScale hcert hRadius
  have hNe : p.inliers ≠ 0 := by rw [hk]; exact hI.card_pos.ne'
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp
    (solveBlockMoments_some_of_witness hsolve p observations (threshold ^ 2) I W hRadius' hδ hδ' hNe)
  let J := blockReturnedRetained M threshold
  have hPosB : 0 ≤ B := by linarith only [hB]
  have hB1 : 1 ≤ B := by linarith only [hB]
  have h5 : (5 : ℝ) ≤ B ^ 2 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hB 2
    linarith only [hp]
  have hbudget : 5 * (p.layout.records : ℝ) * (threshold : ℝ) ≤ E := by
    have hm' := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 5)
    have h5m : 5 * (p.layout.records : ℝ) ≤ B ^ (30 * p.layout.order) := by
      calc
        _ ≤ 5 * B := hm'
        _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_right h5 hPosB
        _ = B ^ 3 := (pow_succ B 2).symm
        _ ≤ _ := pow_le_pow_right₀ hB1 (by omega)
    have h := mul_le_mul_of_nonneg_right h5m hh₀
    dsimp [E]
    nlinarith only [h]
  obtain ⟨hW, hOverlap⟩ := solveBlockMoments_firstTwo_at_threshold hsolve p observations threshold I W
    hI hk hRadius' hh hh' (by omega) hM
  have hNum := solveBlockMoments_third_at_threshold hsolve p observations threshold μ I k hI hk horder hcert
    hRadius'.le hh hh' hB hd hm ht hK hGram.le hb hg hR hRB hμ hdata hE hD hM
  have hW' : |(∑ i ∈ J, (M.weight i : ℝ)) - (I.card : ℝ)| ≤ E := by
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) p.layout.records) hh₀
    exact hW.trans (by nlinarith only [h, hbudget])
  have hJ : J.Nonempty := by
    by_contra h
    have h0 := Finset.not_nonempty_iff_eq_empty.mp h
    rw [h0, sum_empty] at hW'
    have hkR : (1 : ℝ) ≤ I.card := by exact_mod_cast hI.card_pos
    exact (by linarith only [(abs_le.mp hW').1, hkR, hE] : False)
  exact ⟨M, hM, hJ, hW', by linarith only [hOverlap, hbudget], hNum⟩

end

end ListDecoding
