module

public import ListDecoding.DecoderGramTrace
public import ListDecoding.DecoderRawMoment
public import ListDecoding.AffineFeasibility

/-! The exact homogeneous Gram factor for a certified block. -/

@[expose] public section

namespace ListDecoding

open SoS SoS.Solver MvPolynomial Matrix Finset RawCertificate
open scoped BigOperators

noncomputable section

def blockDirectionExponent (d s : ℕ) (i : Fin (homogeneousExponents d s).length) : Fin d →₀ ℕ :=
  Mono.toFinsupp d (homogeneousExponents d s)[i.val]

private theorem blockDirectionExponent_length {d s : ℕ}
    (i : Fin (homogeneousExponents d s).length) : ((homogeneousExponents d s)[i.val]).length = d :=
  (mem_homogeneousExponents.mp (List.getElem_mem i.isLt)).1

private theorem blockDirectionExponent_injective (d s : ℕ) :
    Function.Injective (blockDirectionExponent d s) := by
  intro i j hij
  apply Fin.ext
  apply (direction_exponent_sets_nodup d s).getElem_inj_iff.mp
  exact Mono.toFinsupp_inj (blockDirectionExponent_length i) (blockDirectionExponent_length j) hij

private theorem blockDirectionExponent_repr {d s : ℕ} (p : Poly d) (hp : p.IsHomogeneous s) :
    basisPolynomial (blockDirectionExponent d s) (fun i => p.coeff (blockDirectionExponent d s i)) = p := by
  classical
  let m := blockDirectionExponent d s
  have hinj := blockDirectionExponent_injective d s
  have hsub : p.support ⊆ Finset.univ.image m := by
    intro a ha
    have hd : a.degree = s := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp ha)
    have hsum : (List.ofFn a).sum = s := by rw [List.sum_ofFn, ← Finsupp.degree_eq_sum, hd]
    have hm : List.ofFn a ∈ homogeneousExponents d s := mem_homogeneousExponents.mpr ⟨by simp, hsum⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    apply Finset.mem_image.mpr
    refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    change Mono.toFinsupp d (homogeneousExponents d s)[i] = a
    rw [he, SoS.Solver.Poly.toFinsupp_ofFn]
  change basisPolynomial m (fun i => p.coeff (m i)) = p
  unfold basisPolynomial
  simp only [C_mul_monomial, mul_one]
  have hsum : (∑ a ∈ Finset.univ.image m, monomial a (p.coeff a)) =
      ∑ i, monomial (m i) (p.coeff (m i)) := Finset.sum_image hinj.injOn
  rw [← hsum]
  calc
    _ = ∑ a ∈ p.support, monomial a (p.coeff a) := by
      symm
      apply Finset.sum_subset hsub
      intro a _ ha
      rw [notMem_support_iff.mp ha, monomial_zero]
    _ = _ := (p.as_sum).symm

private theorem blockColumnSq_eq_kernel {σ ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : Matrix ι κ ℝ) (v : ι → MvPolynomial σ ℝ) :
    (∑ k, (∑ i, C (F i k) * v i) ^ 2) = ∑ i, ∑ j, C ((F * Fᵀ) i j) * (v i * v j) := by
  symm
  calc
    _ = ∑ i, ∑ j, ∑ k, C (F i k) * v i * (C (F j k) * v j) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      exact sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, map_mul]; ring
    _ = ∑ i, ∑ k, ∑ j, C (F i k) * v i * (C (F j k) * v j) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, C (F i k) * v i * (C (F j k) * v j) := sum_comm
    _ = _ := sum_congr rfl fun k _ => by rw [pow_two, Finset.sum_mul_sum]

/-- The exact factor used by the block solver has Frobenius square at most one
at the paper's Gram scale. -/
theorem decoder_cleanMoment_gram_factor {m d s : ℕ} {A : Data m d} {I : Finset (Fin m)}
    {μ : Vec d} {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ)
    (hScale : K * (((d + 2 * s : ℕ) : ℝ) ^ s) ≤ γ)
    (hcert : MomentBound A I μ (2 * s) K) :
    let n := (homogeneousExponents d s).length
    let p (i : Fin n) := (monomial (blockDirectionExponent d s i) 1 : Poly d)
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      C K * normPower d (2 * s) - empiricalMoment A I μ (2 * s) =
        C γ * ∑ k, (∑ i, C (Q i k) * p i) ^ 2 ∧
      (∑ i, ∑ j, (Q i j) ^ 2) ≤ 1 := by
  let n := (homogeneousExponents d s).length
  let p (i : Fin n) := (monomial (blockDirectionExponent d s i) 1 : Poly d)
  obtain ⟨l, hl, hhom, htrace⟩ := decoder_cleanMoment_gram_budget hK hcert
  let F : Matrix (Fin n) (Fin l.length) ℝ := fun i j => l[j.val].coeff (blockDirectionExponent d s i)
  let G := F * Fᵀ
  have hG : G.PosSemidef := by
    dsimp only [G]
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose F
  obtain ⟨U, hU⟩ := exists_psd_factor hG
  let q := Real.sqrt γ
  have hq : 0 < q := Real.sqrt_pos.mpr hγ
  have hq₂ : q ^ 2 = γ := Real.sq_sqrt hγ.le
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => U i j / q
  have hFU (j : Fin l.length) : (∑ i : Fin n, C (F i j) * p i) = l[j.val] :=
    blockDirectionExponent_repr _ (hhom _ (List.getElem_mem j.isLt))
  have hgap : C K * normPower d (2 * s) - empiricalMoment A I μ (2 * s) =
      ∑ k, (∑ i, C (U i k) * p i) ^ 2 := by
    rw [hl, ← Fin.sum_univ_fun_getElem l (fun q => q ^ 2)]
    simp_rw [← hFU]
    rw [blockColumnSq_eq_kernel, blockColumnSq_eq_kernel, hU]
  have hcol (j : Fin n) : (∑ i, C (U i j) * p i) = C q * ∑ i, C (Q i j) * p i := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← mul_assoc, ← map_mul]
    have h : q * Q i j = U i j := by dsimp [Q]; field_simp
    rw [h]
  have hgap' : C K * normPower d (2 * s) - empiricalMoment A I μ (2 * s) =
      C γ * ∑ k, (∑ i, C (Q i k) * p i) ^ 2 := by
    rw [hgap]
    simp_rw [hcol, mul_pow, ← map_pow, hq₂, ← Finset.mul_sum]
  refine ⟨Q, hgap', ?_⟩
  have hGtrace : Matrix.trace G = (l.map fun p => coeffNorm p ^ 2).sum := by
    rw [← Fin.sum_univ_fun_getElem l (fun p => coeffNorm p ^ 2)]
    unfold G Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have hn := coeffNorm_basisPolynomial (blockDirectionExponent d s)
      (blockDirectionExponent_injective d s) (fun i => F i j)
    change coeffNorm (∑ i : Fin n, C (F i j) * p i) ^ 2 = _ at hn
    rw [hFU] at hn
    simpa only [pow_two] using hn.symm
  have hUtrace := factor_sq_length U G hU
  have hQ : (∑ i, ∑ j, (Q i j) ^ 2) = (Matrix.trace G) / γ := by
    rw [← hUtrace, div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro j hj
    dsimp only [Q]
    rw [div_pow, hq₂, div_eq_mul_inv]
  rw [hQ, div_le_iff₀ hγ, one_mul, hGtrace]
  exact htrace.trans hScale

end

end ListDecoding
