module

public import ListDecoding.SpectralDecode
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stable nuclear recovery from a restricted isometry

Lemma 6.24 (`lem:stablerecovery`). The cone estimate tests the nuclear objective
against a block-diagonal contraction. It uses the signs of the reference matrix
on its chosen eigen-indices and the signs of the error on the complementary
subspace. The existing MaxCut spectral block bounds control the rest of the
error.
-/

@[expose] public section

open Matrix Finset MaxCut
open scoped BigOperators

namespace ListDecoding.StableRecovery

variable {d k : ℕ}

noncomputable def nuclear {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) : ℝ :=
  ∑ i, |hM.eigenvalues i|

noncomputable def nuclearTail {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (I : Finset (Fin d)) : ℝ := ∑ i ∈ Iᶜ, |hM.eigenvalues i|

theorem nuclearTail_nonneg {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (I : Finset (Fin d)) : 0 ≤ nuclearTail hM I :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A quadratic-form contraction, in the Euclidean norm. -/
def Contracting (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ x : Fin d → ℝ, |x ⬝ᵥ (Q *ᵥ x)| ≤ x ⬝ᵥ x

theorem specIdx_mul {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (a b : Fin d → ℝ) :
    specIdx hM a * specIdx hM b = specIdx hM (fun i => a i * b i) := by
  let U := eigU hM
  change (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) = U * diagonal _ * Uᵀ
  calc
    _ = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by noncomm_ring
    _ = _ := by
      rw [show Uᵀ * U = 1 from eigU_transpose_mul hM, mul_one, Matrix.mul_assoc U,
        diagonal_mul_diagonal]

private theorem specIdx_one {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    specIdx hM (fun _ => 1) = 1 := by
  rw [specIdx, Matrix.diagonal_one, mul_one, eigU_mul_transpose]

private theorem specIdx_contracting {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (a : Fin d → ℝ) (ha : ∀ i, |a i| ≤ 1) : Contracting (specIdx hM a) := by
  intro x
  rw [quad_specIdx, ← sum_eigCoord_sq hM]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (eigCoord hM x i))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha i) (sq_nonneg (eigCoord hM x i))

private noncomputable def signWeights (eigen : Fin d → ℝ) (I : Finset (Fin d)) : Fin d → ℝ :=
  fun i => if i ∈ I then (if 0 ≤ eigen i then 1 else -1) else 0

private theorem signWeights_contract (eigen : Fin d → ℝ) (I : Finset (Fin d)) :
    ∀ i, |signWeights eigen I i| ≤ 1 := by
  intro i
  unfold signWeights
  split_ifs <;> norm_num

private theorem frob_signWeights {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (I : Finset (Fin d)) :
    frob (specIdx hM (signWeights hM.eigenvalues I)) M = ∑ i ∈ I, |hM.eigenvalues i| := by
  conv_lhs => arg 2; rw [← specIdx_eigenvalues hM]
  have hsum : (∑ i ∈ I, |hM.eigenvalues i|) =
      ∑ i, if i ∈ I then |hM.eigenvalues i| else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [frob_specIdx, hsum]
  congr 1
  ext i
  unfold signWeights
  by_cases hI : i ∈ I
  · rcases le_or_gt 0 (hM.eigenvalues i) with h | h
    · simp [hI, h, abs_of_nonneg h]
    · simp [hI, h.not_ge, abs_of_neg h]
  · simp [hI]

private theorem frob_abs_le_nuclear {M Q : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hQ : Contracting Q) : |frob Q M| ≤ nuclear hM := by
  obtain ⟨G, H, hM', hcost⟩ := SpectralDecode.nuclearNorm_signed_factors hM
  have hPSD (V : Matrix (Fin d) (Fin d) ℝ) : IsPSD (V * Vᵀ) := by
    refine ⟨by rw [Matrix.IsSymm, transpose_mul, transpose_transpose], ?_⟩
    intro x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact dot_self_nonneg _
  have hG := abs_frob_psd_le_of_quad (by simpa [Contracting] using hQ) (hPSD G)
  have hH := abs_frob_psd_le_of_quad (by simpa [Contracting] using hQ) (hPSD H)
  rw [← frob_eq_trace_mul_transpose] at hG hH
  unfold nuclear
  rw [← hcost]
  conv_lhs => arg 1; arg 2; rw [hM']
  rw [frob_sub_right]
  exact (abs_sub _ _).trans (add_le_add hG hH)

private theorem frob_abs_specIdx_le {M Q : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hQ : Contracting Q) (a : Fin d → ℝ) : |frob Q (specIdx hM a)| ≤ ∑ i, |a i| := by
  let U := eigU hM
  let u (j : Fin d) : Fin d → ℝ := fun i => U i j
  have hunit (j : Fin d) : u j ⬝ᵥ u j = 1 := by
    have hu := congr_fun₂ (eigU_transpose_mul hM) j j
    simpa [U, u, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using hu
  have heq : frob Q (specIdx hM a) = ∑ j, a j * (u j ⬝ᵥ (Q *ᵥ u j)) := by
    unfold specIdx
    rw [frob_mul_transpose]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_diagonal, u, dotProduct, U, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h := hQ (u j)
  rw [hunit] at h
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (abs_nonneg (a j))

private theorem quad_sandwich (P A : Matrix (Fin d) (Fin d) ℝ) (hP : P.IsSymm)
    (x : Fin d → ℝ) : x ⬝ᵥ ((P * A * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hP.eq]

private theorem frob_sandwich (P A B : Matrix (Fin d) (Fin d) ℝ) (hP : P.IsSymm) :
    frob (P * A * P) B = frob A (P * B * P) := by
  rw [frob_eq_trace_mul_transpose', frob_eq_trace_mul_transpose', transpose_mul, transpose_mul, hP.eq]
  calc
    _ = trace (P * (A * (P * Bᵀ))) := by simp only [Matrix.mul_assoc]
    _ = trace ((A * (P * Bᵀ)) * P) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem quad_add_proj (P Q : Matrix (Fin d) (Fin d) ℝ)
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hPQ : P + Q = 1) (x : Fin d → ℝ) :
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) + (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
  have hp : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, Matrix.mulVec_mulVec, hPP,
      dotProduct_comm]
  have hq : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, Matrix.mulVec_mulVec, hQQ,
      dotProduct_comm]
  rw [hp, hq, ← dotProduct_add, ← Matrix.add_mulVec, hPQ, Matrix.one_mulVec]

theorem matrix_rank_add_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  refine (Submodule.finrank_mono (t := LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.mpr ⟨A.mulVecLin x, ⟨x, rfl⟩, B.mulVecLin x, ⟨x, rfl⟩,
    (Matrix.add_mulVec A B x).symm⟩

private theorem nuclear_le_rank {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    nuclear hM ≤ Real.sqrt M.rank * frobNorm M := by
  classical
  let I := Finset.univ.filter fun j => hM.eigenvalues j ≠ 0
  have hs : I.card ≤ M.rank := by
    have hd := Matrix.rank_diagonal hM.eigenvalues
    rw [Fintype.card_subtype] at hd
    change (Matrix.diagonal hM.eigenvalues).rank = I.card at hd
    have hdiag : Matrix.diagonal hM.eigenvalues = (eigU hM)ᵀ * M * eigU hM := by
      conv_rhs => arg 1; arg 2; rw [← specIdx_eigenvalues hM]
      rw [specIdx]
      calc
        _ = ((eigU hM)ᵀ * eigU hM) * Matrix.diagonal hM.eigenvalues *
            ((eigU hM)ᵀ * eigU hM) := by rw [eigU_transpose_mul, one_mul, mul_one]
        _ = _ := by noncomm_ring
    rw [← hd, hdiag]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hsym : (∑ i, hM.eigenvalues i * hM.eigenvalues i) = frob M M := by
    rw [← frob_specIdx hM, specIdx_eigenvalues]
  have hfilterA : (∑ i ∈ I, |hM.eigenvalues i|) = nuclear hM := by
    rw [nuclear, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : hM.eigenvalues i = 0 <;> simp [h]
  have hfilterB : (∑ i ∈ I, |hM.eigenvalues i| * |hM.eigenvalues i|) = frob M M := by
    rw [← hsym, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : hM.eigenvalues i = 0 <;> simp [h, ← sq, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => |hM.eigenvalues i|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  simp_rw [pow_two] at hcs
  rw [hfilterA, hfilterB] at hcs
  have h₀ : 0 ≤ nuclear hM := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (sq_le_sq₀ h₀ (by positivity [frobNorm_nonneg M])).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), frobNorm_sq, pow_two]
  refine hcs.trans ?_
  convert mul_le_mul_of_nonneg_right (show (I.card : ℝ) ≤ M.rank by exact_mod_cast hs) (frob_self_nonneg M)
    using 1; ring

private theorem nuclear_cone_split {M N : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hN : N.IsHermitian) (I : Finset (Fin d)) {δ : ℝ}
    (hobj : nuclear hN ≤ nuclear hM + δ) :
    ∃ J E : Matrix (Fin d) (Fin d) ℝ, ∃ (hJ : J.IsHermitian) (hE : E.IsHermitian),
      N - M = J + E ∧ J.rank ≤ 2 * I.card ∧
      (∀ a : Fin d → ℝ, (∀ i, hE.eigenvalues i = 0 → a i = 0) → frob J (specIdx hE a) = 0) ∧
      nuclear hE ≤ nuclear hJ + 2 * nuclearTail hM I + δ := by
  classical
  let a : Fin d → ℝ := fun i => if i ∈ I then 1 else 0
  let b : Fin d → ℝ := fun i => if i ∈ I then 0 else 1
  let P := specIdx hM a
  let Q := specIdx hM b
  let D := N - M
  let E := Q * D * Q
  let J := D - E
  have hP : P.IsSymm := specIdx_isSymm hM _
  have hQ : Q.IsSymm := specIdx_isSymm hM _
  have hD : D.IsSymm := (hN.sub hM).isSymm
  have hE : E.IsHermitian := by
    unfold E Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      hQ.eq, hD.eq, Matrix.mul_assoc]
  have hJ : J.IsHermitian := hN.sub hM |>.sub hE
  have hPP : P * P = P := by
    simp only [P, specIdx_mul]
    congr 1
    funext i
    by_cases hi : i ∈ I <;> simp [a, hi]
  have hQQ : Q * Q = Q := by
    simp only [Q, specIdx_mul]
    congr 1
    funext i
    by_cases hi : i ∈ I <;> simp [b, hi]
  have hpq : P + Q = 1 := by
    simp only [P, Q, specIdx_add, ← specIdx_one hM]
    congr 1
    funext i
    by_cases hi : i ∈ I <;> simp [a, b, hi]
  have hQP : Q * P = 0 := by
    simp only [P, Q, specIdx_mul]
    have hzero : (fun i => b i * a i) = (0 : Fin d → ℝ) := by
      funext i
      by_cases hi : i ∈ I <;> simp [a, b, hi]
    rw [hzero]
    simp [specIdx]
  have hPQ : P * Q = 0 := by
    simpa [Matrix.transpose_mul, hP.eq, hQ.eq] using congrArg Matrix.transpose hQP
  have hQE : Q * E = E := by
    unfold E
    rw [← Matrix.mul_assoc Q (Q * D) Q, ← Matrix.mul_assoc Q Q D, hQQ]
  have hEQ : E * Q = E := by unfold E; rw [Matrix.mul_assoc (Q * D), hQQ]
  have hQJQ : Q * J * Q = 0 := by
    unfold J
    rw [mul_sub, sub_mul, show Q * D * Q = E from rfl, hQE, hEQ, sub_self]
  have hDsplit : D = J + E := by unfold J; abel
  have hJform : J = P * D + Q * D * P := by
    calc
      J = (P + Q) * D - Q * D * Q := by rw [hpq, one_mul]
      _ = P * D + Q * D * (P + Q) - Q * D * Q := by
        conv_rhs => arg 1; arg 2; rw [hpq, mul_one]
        rw [add_mul]
      _ = _ := by rw [mul_add]; abel
  have hrankP : P.rank ≤ I.card := by
    refine (rank_specIdx_le hM a).trans (Finset.card_le_card ?_)
    intro i hi
    simpa [a, Finset.mem_filter] using hi
  have hrankJ : J.rank ≤ 2 * I.card := by
    rw [hJform]
    have h₁ := (Matrix.rank_mul_le_left P D).trans hrankP
    have h₂ := (Matrix.rank_mul_le_right (Q * D) P).trans hrankP
    exact (matrix_rank_add_le _ _).trans (by omega)
  have horth : ∀ w : Fin d → ℝ, (∀ i, hE.eigenvalues i = 0 → w i = 0) →
      frob J (specIdx hE w) = 0 := by
    intro w hw
    let c : Fin d → ℝ := fun i => w i / hE.eigenvalues i
    let A := specIdx hE w
    have ha₁ : E * specIdx hE c = A := by
      conv_lhs => arg 1; rw [← specIdx_eigenvalues hE]
      rw [specIdx_mul]
      change specIdx hE _ = specIdx hE w
      congr 1
      funext i
      by_cases hi : hE.eigenvalues i = 0
      · simp [c, hi, hw i hi]
      · change hE.eigenvalues i * (w i / hE.eigenvalues i) = w i
        field_simp
    have ha₂ : specIdx hE c * E = A := by
      conv_lhs => arg 2; rw [← specIdx_eigenvalues hE]
      rw [specIdx_mul]
      change specIdx hE _ = specIdx hE w
      congr 1
      funext i
      by_cases hi : hE.eigenvalues i = 0
      · simp [c, hi, hw i hi]
      · change (w i / hE.eigenvalues i) * hE.eigenvalues i = w i
        field_simp
    have hQA : Q * A = A := by
      conv_lhs => arg 2; rw [← ha₁]
      rw [← Matrix.mul_assoc, hQE, ha₁]
    have hAQ : A * Q = A := by
      conv_lhs => arg 1; rw [← ha₂]
      rw [Matrix.mul_assoc, hEQ, ha₂]
    change frob J A = 0
    calc
      frob J A = frob J (Q * A * Q) := by rw [hQA, hAQ]
      _ = frob (Q * J * Q) A := (frob_sandwich Q J A hQ).symm
      _ = 0 := by rw [hQJQ]; simp [frob]
  let S := specIdx hM (signWeights hM.eigenvalues I)
  let T := specIdx hE (signWeights hE.eigenvalues Finset.univ)
  let U := S + Q * T * Q
  have hPSP : P * S * P = S := by
    simp only [P, S, specIdx_mul]
    congr 1
    funext i
    by_cases hi : i ∈ I <;> simp [a, signWeights, hi]
  have hSsh : frob S M = ∑ i ∈ I, |hM.eigenvalues i| := frob_signWeights hM _
  have hTsh : frob T E = nuclear hE := frob_signWeights hE _
  have hSc : Contracting S := specIdx_contracting hM _ (signWeights_contract _ _)
  have hTc : Contracting T := specIdx_contracting hE _ (signWeights_contract _ _)
  have hUc : Contracting U := by
    intro x
    unfold U
    rw [Matrix.add_mulVec, dotProduct_add, quad_sandwich Q T hQ]
    have hSx : x ⬝ᵥ (S *ᵥ x) = (P *ᵥ x) ⬝ᵥ (S *ᵥ (P *ᵥ x)) := by
      rw [← quad_sandwich P S hP, hPSP]
    rw [hSx, ← quad_add_proj P Q hP hQ hPP hQQ hpq x]
    exact (abs_add_le _ _).trans (add_le_add (hSc _) (hTc _))
  have hQMQ : Q * M * Q = specIdx hM (fun i => if i ∈ I then 0 else hM.eigenvalues i) := by
    conv_lhs => arg 1; arg 2; rw [← specIdx_eigenvalues hM]
    simp only [Q, specIdx_mul]
    congr 1
    funext i
    by_cases hi : i ∈ I <;> simp [b, hi]
  have htail : |frob T (Q * M * Q)| ≤ nuclearTail hM I := by
    rw [hQMQ]
    refine (frob_abs_specIdx_le hM hTc _).trans_eq ?_
    have heq : Iᶜ = Finset.univ.filter fun i => i ∉ I := by ext; simp
    rw [nuclearTail, heq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I <;> simp [hi]
  have hsum : (∑ i ∈ I, |hM.eigenvalues i|) + nuclearTail hM I = nuclear hM := by
    exact Finset.sum_add_sum_compl _ _
  have hUM : nuclear hM - 2 * nuclearTail hM I ≤ frob U M := by
    unfold U
    rw [frob_add_left, hSsh, frob_sandwich Q T M hQ]
    linarith [neg_abs_le (frob T (Q * M * Q))]
  have hSE : frob S E = 0 := by
    conv_lhs => arg 1; rw [← hPSP]
    rw [frob_sandwich P S E hP]
    have h0 : P * E * P = 0 := by
      change P * (Q * D * Q) * P = 0
      simp only [← Matrix.mul_assoc, hPQ, zero_mul]
    rw [h0]
    simp [frob]
  have hUE : frob U E = nuclear hE := by
    unfold U
    rw [frob_add_left, hSE, zero_add, frob_sandwich Q T E hQ, hQE, hEQ, hTsh]
  have hUN : frob U N ≤ nuclear hN := (le_abs_self _).trans (frob_abs_le_nuclear hN hUc)
  have hUJ : -nuclear hJ ≤ frob U J := by
    linarith [neg_abs_le (frob U J), frob_abs_le_nuclear hJ hUc]
  have heq : N = M + J + E := calc
    N = M + (N - M) := by abel
    _ = _ := by
      have h : N - M = J + E := hDsplit
      rw [h, add_assoc]
  have hNpair : frob U N = frob U M + frob U J + frob U E := by
    conv_lhs => arg 2; rw [heq]
    rw [frob_add_right, frob_add_right]
  rw [hNpair, hUE] at hUN
  exact ⟨J, E, hJ, hE, hDsplit, hrankJ, horth, by linarith⟩

private theorem rank_smul_le (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (c • A).rank ≤ A.rank := by
  have h : c • A = (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * A := by
    rw [Matrix.smul_mul, one_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

private theorem frob_smul_right' (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frob A (c • B) = c * frob A B := by
  rw [frob_comm, frob_smul_left, frob_comm B A]

private theorem frobNorm_smul_add_sq (c e : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (h : frob A B = 0) :
    frobNorm (c • A + e • B) ^ 2 = c ^ 2 * frobNorm A ^ 2 + e ^ 2 * frobNorm B ^ 2 := by
  simp only [frobNorm_sq, frob_add_left, frob_add_right, frob_smul_left, frob_smul_right',
    frob_comm B A, h]
  ring

/-- Restricted orthogonality for arbitrary symmetric matrices whose ranks sum to at most
the order of the RIP bound. -/
theorem rip_orthogonal {Z : Fin k → Matrix (Fin d) (Fin d) ℝ} {R : ℕ} {ρ : ℝ}
    (hRIP : RIP Z R ρ) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : frob A B = 0) (hRK : A.rank + B.rank ≤ R) :
    |inner ℝ (sketch Z A) (sketch Z B)| ≤ ρ * frobNorm A * frobNorm B := by
  let a := frobNorm A
  let b := frobNorm B
  have ha : 0 ≤ a := frobNorm_nonneg A
  have hb : 0 ≤ b := frobNorm_nonneg B
  have hripA := hRIP A hA ((Nat.le_add_right _ _).trans hRK)
  have hripB := hRIP B hB ((Nat.le_add_left _ _).trans hRK)
  change |inner ℝ (sketch Z A) (sketch Z B)| ≤ ρ * a * b
  by_cases ha₀ : a = 0
  · rw [← frobNorm_sq] at hripA
    change _ ∧ ‖sketch Z A‖ ^ 2 ≤ (1 + ρ) * a ^ 2 at hripA
    have h := hripA.2
    rw [ha₀, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    have h0 : ‖sketch Z A‖ = 0 := by nlinarith only [h, norm_nonneg (sketch Z A)]
    simp [norm_eq_zero.mp h0, ha₀]
  by_cases hb₀ : b = 0
  · rw [← frobNorm_sq] at hripB
    change _ ∧ ‖sketch Z B‖ ^ 2 ≤ (1 + ρ) * b ^ 2 at hripB
    have h := hripB.2
    rw [hb₀, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    have h0 : ‖sketch Z B‖ = 0 := by nlinarith only [h, norm_nonneg (sketch Z B)]
    simp [norm_eq_zero.mp h0, hb₀]
  have hcalc (e : ℝ) (he : e ^ 2 = 1) :
      (1 - ρ) * (2 * a ^ 2 * b ^ 2) ≤ ‖b • sketch Z A + (e * a) • sketch Z B‖ ^ 2 ∧
      ‖b • sketch Z A + (e * a) • sketch Z B‖ ^ 2 ≤ (1 + ρ) * (2 * a ^ 2 * b ^ 2) := by
    let X := b • A + (e * a) • B
    have hx : X.IsSymm := by
      unfold X Matrix.IsSymm
      rw [transpose_add, transpose_smul, transpose_smul, hA.eq, hB.eq]
    have hrank : X.rank ≤ R := (matrix_rank_add_le _ _).trans
      ((add_le_add (rank_smul_le b A) (rank_smul_le (e * a) B)).trans hRK)
    have h := hRIP X hx hrank
    have heq : frob X X = 2 * a ^ 2 * b ^ 2 := by
      rw [← frobNorm_sq]
      unfold X
      rw [frobNorm_smul_add_sq b (e * a) A B hAB, mul_pow, he, one_mul]
      change b ^ 2 * a ^ 2 + a ^ 2 * b ^ 2 = _
      ring
    rw [heq] at h
    unfold X at h
    rw [sketch_add, sketch_smul, sketch_smul] at h
    exact h
  have hp := hcalc 1 (by norm_num)
  have hm := hcalc (-1) (by norm_num)
  have hexpand (e : ℝ) (he : e ^ 2 = 1) :
      ‖b • sketch Z A + (e * a) • sketch Z B‖ ^ 2 =
      b ^ 2 * ‖sketch Z A‖ ^ 2 + a ^ 2 * ‖sketch Z B‖ ^ 2 +
        e * (4 * (a * b) * inner ℝ (sketch Z A) (sketch Z B)) / 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, Real.norm_eq_abs, mul_pow, sq_abs, he]
    ring
  rw [hexpand 1 (by norm_num)] at hp
  rw [hexpand (-1) (by norm_num)] at hm
  have hab : 0 < 4 * (a * b) := mul_pos (by norm_num)
    (mul_pos (ha.lt_of_ne' ha₀) (hb.lt_of_ne' hb₀))
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hab
    nlinarith only [hp.1, hm.2]
  · apply le_of_mul_le_mul_left _ hab
    nlinarith only [hp.2, hm.1]

/-- Lemma 6.24 (`lem:stablerecovery`), with the nuclear tail expressed as a sum of
the discarded absolute eigenvalues. The estimate holds for each choice of at most
`s` retained eigen-indices, in particular the indices of greatest magnitude. -/
theorem stableRecovery {Z : Fin k → Matrix (Fin d) (Fin d) ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hRIP : RIP Z (4 * s) (1 / 10)) {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) (I : Finset (Fin d)) (hI : I.card ≤ s)
    (θ : EuclideanSpace ℝ (Fin k)) {η δ : ℝ} (hδ : 0 ≤ δ)
    (hMsk : ‖sketch Z M - θ‖ ≤ η) (hNsk : ‖sketch Z N - θ‖ ≤ η + δ)
    (hobj : nuclear hN ≤ nuclear hM + δ) :
    frobNorm (N - M) ≤ 6 * η + 4 * δ + 2 * nuclearTail hM I / Real.sqrt s := by
  classical
  obtain ⟨J, E, hJ, hE, hJEsplit, hJrank, horth, hcone⟩ := nuclear_cone_split hM hN I hobj
  let m := 2 * s
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsqrt : (1 : ℝ) ≤ Real.sqrt s :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt hsR
  let γ := hE.eigenvalues
  let D : ℕ → Matrix (Fin d) (Fin d) ℝ := fun b => specIdx hE (blockW γ m b)
  let H := J + D 0
  let a := frobNorm H
  let σ := nuclearTail hM I + δ / 2
  have hσ : 0 ≤ σ := by unfold σ; linarith [nuclearTail_nonneg hM I]
  let T := ∑ b ∈ Finset.range (d / m), frobNorm (D (b + 1))
  have hT₀ : 0 ≤ T := Finset.sum_nonneg fun _ _ => frobNorm_nonneg _
  have ha : 0 ≤ a := frobNorm_nonneg _
  have hDsum : E = ∑ b ∈ Finset.range (d / m + 1), D b := by
    unfold D
    rw [specIdx_sum, sum_blockW γ m hm, specIdx_eigenvalues]
  have hsplit : N - M = H + ∑ b ∈ Finset.range (d / m), D (b + 1) := by
    rw [hJEsplit, hDsum, Finset.sum_range_succ']
    unfold H
    abel
  have hDrank (b : ℕ) : (D b).rank ≤ m := by
    refine (rank_specIdx_le hE _).trans ((Finset.card_le_card ?_).trans
      (card_block_le γ m hm b))
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hh
    exact (Finset.mem_filter.mp hi).2 (by simp [blockW, hh])
  have hJorth (b : ℕ) : frob J (D b) = 0 := by
    apply horth
    intro i hi
    simp [blockW, γ, hi]
  have hDorth (b : ℕ) : frob (D 0) (D (b + 1)) = 0 := by
    unfold D
    rw [frob_specIdx]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : blk γ m i = 0
    · have hnot : blk γ m i ≠ b + 1 := by omega
      simp [blockW, hnot]
    · simp [blockW, hi]
  have hHnorm : a ^ 2 = frobNorm J ^ 2 + frobNorm (D 0) ^ 2 := by
    unfold a H
    simp only [frobNorm_sq, frob_add_left, frob_add_right, frob_comm (D 0) J, hJorth, add_zero, zero_add]
  have hJa : frobNorm J ≤ a := by
    apply (sq_le_sq₀ (frobNorm_nonneg _) ha).mp
    nlinarith only [hHnorm, sq_nonneg (frobNorm (D 0))]
  have hJplus : frobNorm J + frobNorm (D 0) ≤ (3 / 2) * a := by
    apply (sq_le_sq₀ (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) (by positivity)).mp
    nlinarith only [hHnorm, sq_nonneg (frobNorm J - frobNorm (D 0)), sq_nonneg a]
  have htailRaw : T ≤ nuclear hE / Real.sqrt m := by
    have hB (b : ℕ) : frobNorm (D (b + 1)) ≤ blockNuc γ m b / Real.sqrt m := by
      unfold frobNorm D
      rw [frob_specIdx, blockW_sq_sum]
      have hB₀ : 0 ≤ blockNuc γ m b := Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc
        _ ≤ Real.sqrt (blockNuc γ m b ^ 2 / m) := Real.sqrt_le_sqrt (block_tail_le γ m hm b)
        _ = _ := by rw [Real.sqrt_div' _ hmR.le, Real.sqrt_sq hB₀]
    calc
      T ≤ ∑ b ∈ Finset.range (d / m), blockNuc γ m b / Real.sqrt m :=
        Finset.sum_le_sum fun b _ => hB b
      _ ≤ ∑ b ∈ Finset.range (d / m + 1), blockNuc γ m b / Real.sqrt m := by
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Real.sqrt_nonneg _))
      _ = _ := by rw [← Finset.sum_div, sum_blockNuc γ m hm]; rfl
  have htail : T ≤ a + (10 / 7) * (σ / Real.sqrt s) := by
    have hJrank' : J.rank ≤ m := hJrank.trans (Nat.mul_le_mul_left 2 hI)
    have hNucJ : nuclear hJ ≤ a * Real.sqrt m := by
      refine (nuclear_le_rank hJ).trans ?_
      rw [mul_comm a]
      exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hJrank')) hJa
        (frobNorm_nonneg _) (Real.sqrt_nonneg _)
    have hC : nuclear hE ≤ a * Real.sqrt m + 2 * σ := by
      unfold σ
      linarith [hcone, hNucJ]
    have hmroot : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
    have hroot : (7 / 5 : ℝ) * Real.sqrt s ≤ Real.sqrt m := by
      have he : (m : ℝ) = 2 * (s : ℝ) := by push_cast [m]; rfl
      rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
        (Real.sqrt_nonneg _)
    calc
      T ≤ (a * Real.sqrt m + 2 * σ) / Real.sqrt m :=
        htailRaw.trans (div_le_div_of_nonneg_right hC hmroot.le)
      _ = a + 2 * σ / Real.sqrt m := by rw [add_div, mul_div_cancel_right₀ _ hmroot.ne']
      _ ≤ a + 2 * σ / ((7 / 5) * Real.sqrt s) := by
        exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hroot) _
      _ = _ := by ring
  have hHsym : H.IsSymm := hJ.isSymm.add (specIdx_isSymm hE _)
  have hHrank : H.rank ≤ 4 * s := (matrix_rank_add_le _ _).trans (by
    have h := hJrank.trans (Nat.mul_le_mul_left 2 hI)
    have h' := hDrank 0
    omega)
  have horthB (b : ℕ) :
      |inner ℝ (sketch Z H) (sketch Z (D (b + 1)))| ≤ 3 / 20 * a * frobNorm (D (b + 1)) := by
    have hBrank := hDrank (b + 1)
    have hJrank' := hJrank.trans (Nat.mul_le_mul_left 2 hI)
    have hD0rank := hDrank 0
    have h₁ := rip_orthogonal (B := D (b + 1)) hRIP hJ.isSymm (specIdx_isSymm hE _)
      (hJorth (b + 1)) (by omega)
    have h₂ := rip_orthogonal (A := D 0) (B := D (b + 1)) hRIP
      (specIdx_isSymm hE _) (specIdx_isSymm hE _)
      (hDorth b) (by omega)
    unfold H
    rw [sketch_add, inner_add_left]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have h := mul_le_mul_of_nonneg_right hJplus (frobNorm_nonneg (D (b + 1)))
    linarith
  have hskD : ‖sketch Z (N - M)‖ ≤ 2 * η + δ := by
    rw [sketch_sub, show sketch Z N - sketch Z M = (sketch Z N - θ) - (sketch Z M - θ) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hHRIP := hRIP H hHsym hHrank
  rw [← frobNorm_sq] at hHRIP
  have hskH : ‖sketch Z H‖ ≤ (21 / 20) * a := by
    change _ ∧ ‖sketch Z H‖ ^ 2 ≤ (1 + 1 / 10) * a ^ 2 at hHRIP
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [hHRIP.2, sq_nonneg a]
  have hhead : 9 / 10 * a ≤ (21 / 20) * (2 * η + δ) + (3 / 20) * T := by
    have hlower : 9 / 10 * a ^ 2 ≤ ‖sketch Z H‖ ^ 2 := by
      have hb := hHRIP.1
      change (1 - 1 / 10) * a ^ 2 ≤ _ at hb
      linarith
    have hinner : ‖sketch Z H‖ ^ 2 =
        inner ℝ (sketch Z H) (sketch Z (N - M)) -
          ∑ b ∈ Finset.range (d / m), inner ℝ (sketch Z H) (sketch Z (D (b + 1))) := by
      have he : sketch Z (N - M) =
          sketch Z H + ∑ b ∈ Finset.range (d / m), sketch Z (D (b + 1)) := by
        rw [hsplit, sketch_add Z H, sketch_sum]
      rw [he, inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
      ring
    have hnext : ‖sketch Z H‖ ^ 2 ≤ (21 / 20) * a * (2 * η + δ) + (3 / 20) * a * T := by
      rw [hinner]
      have hmain := (real_inner_le_norm (sketch Z H) (sketch Z (N - M))).trans
        (mul_le_mul hskH hskD (norm_nonneg _) (by positivity))
      have htailSum : -(∑ b ∈ Finset.range (d / m), inner ℝ (sketch Z H) (sketch Z (D (b + 1)))) ≤
          (3 / 20) * a * T := by
        rw [← Finset.sum_neg_distrib]
        unfold T
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ => (neg_le_abs _).trans (horthB b)
      linarith
    rcases ha.eq_or_lt with h₀ | hpos
    · have hηδ : 0 ≤ 2 * η + δ := (norm_nonneg _).trans hskD
      linarith
    · apply le_of_mul_le_mul_left _ hpos
      nlinarith only [hlower.trans hnext]
  have hη : 0 ≤ η := (norm_nonneg _).trans hMsk
  have haFinal : a ≤ (14 / 5) * η + (7 / 5) * δ + (2 / 7) * (σ / Real.sqrt s) := by
    linarith only [hhead, htail]
  have hF : frobNorm (N - M) ≤ a + T := by
    rw [hsplit]
    exact (frobNorm_add_le _ _).trans (add_le_add_right (frobNorm_sum_le _ _) _)
  have hδroot : δ / Real.sqrt s ≤ δ := div_le_self hδ hsqrt
  have hσEq : 2 * (σ / Real.sqrt s) =
      2 * nuclearTail hM I / Real.sqrt s + δ / Real.sqrt s := by
    unfold σ
    ring
  linarith only [hF, htail, haFinal, hη, hδ, hδroot, hσEq]

end ListDecoding.StableRecovery
