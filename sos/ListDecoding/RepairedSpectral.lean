module

public import ListDecoding.PSDRepair
public import ListDecoding.StableRecovery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral bounds after the certificate repair

The rank and dimension-free trace statements combine with PSD domination to
bound the ordered spectrum and the nuclear tail of the certificate moment
matrix. These are the matrix steps behind the variance estimate in A65.
-/

@[expose] public section

open Matrix Finset MaxCut
open scoped BigOperators

namespace ListDecoding.RepairedSpectral

open ListDecoding.PSDRepair
open ListDecoding.StableRecovery

variable {d n : ℕ}

private noncomputable def eigenColumn {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) (A : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) : Fin d → ℝ :=
  fun j => (A * eigU hT) j i

private theorem trace_congr_specIdx {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    (A : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℝ) :
    Matrix.trace (A * specIdx hT w * Aᵀ) =
      ∑ i, w i * (eigenColumn hT A i ⬝ᵥ eigenColumn hT A i) := by
  let B := A * eigU hT
  have hMat : A * specIdx hT w * Aᵀ = B * Matrix.diagonal w * Bᵀ := by
    unfold B specIdx
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hMat]
  have hDiag (j : Fin d) : (B * Matrix.diagonal w * Bᵀ) j j =
      ∑ i, (B j i * w i) * B j i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  change Matrix.trace (B * Matrix.diagonal w * Bᵀ) =
    ∑ i, w i * ((fun j => B j i) ⬝ᵥ (fun j => B j i))
  simp only [Matrix.trace, Matrix.diag_apply, hDiag, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem quad_congr_specIdx {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    (A : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℝ) (u : Fin d → ℝ) :
    quad (A * specIdx hT w * Aᵀ) u =
      ∑ i, w i * (eigenColumn hT A i ⬝ᵥ u) ^ 2 := by
  rw [quad_congr, quad, quad_specIdx]
  have h : eigCoord hT (Aᵀ *ᵥ u) = (A * eigU hT)ᵀ *ᵥ u := by
    rw [eigCoord, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  rw [h]
  rfl

private theorem specIdx_const_one {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian) :
    specIdx hT (fun _ => 1) = 1 := by
  rw [specIdx, Matrix.diagonal_one, Matrix.mul_one, eigU_mul_transpose]

private theorem quad_bound_of_order {H : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hH : IsPSD (c • (1 : Matrix (Fin d) (Fin d) ℝ) - H)) (u : Fin d → ℝ) :
    quad H u ≤ c * (u ⬝ᵥ u) := by
  have h := hH.2 u
  change 0 ≤ quad (c • (1 : Matrix (Fin d) (Fin d) ℝ) - H) u at h
  rw [quad_sub, quad_smul] at h
  change 0 ≤ c * (u ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u)) - quad H u at h
  rw [Matrix.one_mulVec] at h
  exact sub_nonneg.mp h

private theorem eigenvalue_le_one {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsPSD T) (hUpper : IsPSD (1 - T)) (i : Fin n) :
    hT.isHermitian.eigenvalues i ≤ 1 := by
  have h : IsPSD ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - T) := by simpa using hUpper
  exact (eig_weighted_bounds hT.isHermitian (a := 0)
    (fun x => by rw [zero_mul]; exact hT.2 x) (quad_bound_of_order h) i).2

/-- Low/high spectral decomposition of the concrete matrix `A T Aᵀ`.
This combines `RepairedSpectral` and `PSDRepair` with arbitrary trace
and covariance caps. -/
theorem lowHighSplit (A : Matrix (Fin d) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsPSD T) (hUpper : IsPSD (1 - T)) {b c τ : ℝ}
    (hTr : Matrix.trace T ≤ b) (hc : 0 ≤ c)
    (hCov : IsPSD (c • (1 : Matrix (Fin d) (Fin d) ℝ) - A * (1 - T) * Aᵀ))
    (hτ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ L H : Matrix (Fin d) (Fin d) ℝ,
      IsPSD L ∧ IsPSD H ∧ A * T * Aᵀ = L + H ∧
        (H.rank : ℝ) ≤ b / τ ∧ Matrix.trace L ≤ (c / (1 - τ)) * b := by
  classical
  let hS := hT.isHermitian
  let values := hS.eigenvalues
  let lo (i : Fin n) : ℝ := if values i ≤ τ then values i else 0
  let hi (i : Fin n) : ℝ := if τ < values i then values i else 0
  let L := A * specIdx hS lo * Aᵀ
  let H := A * specIdx hS hi * Aᵀ
  have hVal₀ (i : Fin n) : 0 ≤ values i := hT.eigenvalue_nonneg i
  have hVal₁ (i : Fin n) : values i ≤ 1 := eigenvalue_le_one hT hUpper i
  have hTrace : ∑ i, values i = Matrix.trace T := by
    rw [← trace_specIdx' hS, specIdx_eigenvalues]
  have hlo (i : Fin n) : 0 ≤ lo i := by
    unfold lo
    split_ifs <;> simp [hVal₀]
  have hhi (i : Fin n) : 0 ≤ hi i := by
    unfold hi
    split_ifs <;> simp [hVal₀]
  have hL : IsPSD L := psd_congr A (psd_specIdx hS lo hlo)
  have hH : IsPSD H := psd_congr A (psd_specIdx hS hi hhi)
  have hsplit : A * T * Aᵀ = L + H := by
    have he : lo + hi = values := by
      funext i
      by_cases hii : τ < values i
      · simp [lo, hi, hii, not_le_of_gt hii]
      · simp [lo, hi, hii, le_of_not_gt hii]
    have hm : specIdx hS lo + specIdx hS hi = T := by
      rw [specIdx_add, he, specIdx_eigenvalues]
    unfold L H
    conv_lhs => arg 1; arg 2; rw [← hm]
    rw [Matrix.mul_add, Matrix.add_mul]
  let F := Finset.univ.filter fun i => τ < values i
  have hRankH : H.rank ≤ F.card := by
    have hh : (specIdx hS hi).rank ≤ F.card := by
      refine (rank_specIdx_le hS hi).trans (Finset.card_le_card ?_)
      intro i ii
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hneg
      exact (Finset.mem_filter.mp ii).2 (by simp [hi, hneg])
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hh)
  have hRank : (H.rank : ℝ) ≤ b / τ := by
    apply (le_div_iff₀ hτ).mpr
    have hh : (F.card : ℝ) * τ = ∑ _ ∈ F, τ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (F.card : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hRankH) hτ.le
      _ = _ := hh
      _ ≤ ∑ i ∈ F, values i := Finset.sum_le_sum fun i ii => (Finset.mem_filter.mp ii).2.le
      _ ≤ ∑ i, values i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hVal₀ i
      _ ≤ b := hTrace.trans_le hTr
  have hTsub : (1 : Matrix (Fin n) (Fin n) ℝ) - T =
      specIdx hS (fun i => 1 - values i) := by
    have hh := specIdx_const_one hS
    conv_lhs => arg 1; rw [← hh]
    conv_lhs => arg 2; rw [← specIdx_eigenvalues hS]
    exact specIdx_sub hS _ _
  have hProj (u : Fin d → ℝ) :
      (∑ i, (1 - values i) * (eigenColumn hS A i ⬝ᵥ u) ^ 2) ≤ c * (u ⬝ᵥ u) := by
    have hh := quad_bound_of_order hCov u
    rwa [hTsub, quad_congr_specIdx] at hh
  have hCol (i : Fin n) (ii : values i ≤ τ) :
      eigenColumn hS A i ⬝ᵥ eigenColumn hS A i ≤ c / (1 - τ) := by
    let a := eigenColumn hS A i
    let x := a ⬝ᵥ a
    have hx : 0 ≤ x := dot_self_nonneg _
    rcases hx.eq_or_lt with hr0 | hr
    · change x ≤ _
      rw [← hr0]
      positivity
    have hPart : (1 - values i) * x ^ 2 ≤ c * x := by
      refine (Finset.single_le_sum (f := fun j => (1 - values j) * (eigenColumn hS A j ⬝ᵥ a) ^ 2)
        (fun j _ => mul_nonneg (sub_nonneg.mpr (hVal₁ j)) (sq_nonneg _)) (Finset.mem_univ i)).trans
        (hProj a)
    have hmul : (1 - values i) * x ≤ c := by
      apply le_of_mul_le_mul_right _ hr
      nlinarith only [hPart]
    change x ≤ _
    apply (le_div_iff₀ (sub_pos.mpr hτ₁)).mpr
    have hbelow := mul_le_mul_of_nonneg_right (sub_le_sub_left ii 1) hx
    nlinarith only [hmul, hbelow]
  have hLtrace : Matrix.trace L ≤ (c / (1 - τ)) * b := by
    unfold L
    rw [trace_congr_specIdx]
    calc
      _ ≤ ∑ i, (c / (1 - τ)) * values i := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hlow : values i ≤ τ
        · change lo i * _ ≤ _
          rw [show lo i = values i by simp [lo, hlow]]
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hCol i hlow) (hVal₀ i)
        · simp only [lo, ite_eq_right hlow, zero_mul]
          exact mul_nonneg (div_nonneg hc (sub_nonneg.mpr hτ₁.le)) (hVal₀ i)
      _ = (c / (1 - τ)) * Matrix.trace T := by rw [← Finset.mul_sum, hTrace]
      _ ≤ _ := mul_le_mul_of_nonneg_left hTr (div_nonneg hc (sub_nonneg.mpr hτ₁.le))
  exact ⟨L, H, hL, hH, hsplit, hRank, hLtrace⟩

private theorem frob_specIdx_right {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    frob A (specIdx hM w) = ∑ i, w i * quad A (fun j => eigU hM j i) := by
  unfold specIdx
  rw [frob_mul_transpose]
  simp only [Matrix.mul_diagonal, quad, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem frob_one (M : Matrix (Fin d) (Fin d) ℝ) : frob M 1 = Matrix.trace M := by
  rw [frob_eq_trace_mul_transpose', Matrix.transpose_one, Matrix.mul_one]

private theorem rank_eigenvalues {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    M.rank = (Finset.univ.filter fun i => hM.eigenvalues i ≠ 0).card := by
  classical
  apply le_antisymm
  · conv_lhs => arg 1; rw [← specIdx_eigenvalues hM]
    exact rank_specIdx_le hM _
  · have hrank := Matrix.rank_diagonal hM.eigenvalues
    rw [Fintype.card_subtype] at hrank
    rw [← hrank]
    have heq : diagonal hM.eigenvalues = (eigU hM)ᵀ * M * eigU hM := by
      conv_rhs => arg 1; arg 2; rw [← specIdx_eigenvalues hM]
      unfold specIdx
      calc
        _ = (((eigU hM)ᵀ * eigU hM) * diagonal hM.eigenvalues) *
            ((eigU hM)ᵀ * eigU hM) := by rw [eigU_transpose_mul, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [heq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The order which indexes `eigenvalues₀` in the ambient eigenbasis. -/
noncomputable def eigenOrder (d : ℕ) : Fin (Fintype.card (Fin d)) ≃ Fin d :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

/-- The eigen-indices retained by leading spectral truncation. -/
noncomputable def leadingIndices (d cut : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => ((eigenOrder d).symm i).val < cut

theorem mem_leadingIndices {i : Fin d} {cut : ℕ} :
    i ∈ leadingIndices d cut ↔ ((eigenOrder d).symm i).val < cut := by
  simp [leadingIndices]

theorem leadingIndices_card (d cut : ℕ) : (leadingIndices d cut).card = min cut d := by
  classical
  let m := min cut d
  let e := eigenOrder d
  have hm : m ≤ Fintype.card (Fin d) := by simp [m]
  let f : Fin m ↪ Fin d :=
    ⟨fun i => e ⟨i.val, i.isLt.trans_le hm⟩,
      fun a b h => Fin.ext (congrArg (fun j : Fin (Fintype.card (Fin d)) => j.val) (e.injective h))⟩
  have h : Finset.univ.map f = leadingIndices d cut := by
    ext i
    rw [Finset.mem_map, mem_leadingIndices]
    constructor
    · rintro ⟨j, _, rfl⟩
      change (e.symm (e ⟨j.val, j.isLt.trans_le hm⟩)).val < cut
      rw [e.symm_apply_apply]
      exact j.isLt.trans_le (Nat.min_le_left _ _)
    · intro hi
      have him : (e.symm i).val < m := by
        apply Nat.lt_min.mpr ⟨hi, ?_⟩
        simpa using (e.symm i).isLt
      refine ⟨⟨(e.symm i).val, him⟩, Finset.mem_univ _, ?_⟩
      change e ⟨(e.symm i).val, _⟩ = i
      exact e.apply_symm_apply _
  rw [← h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem eigOrdered {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    ∀ i j : Fin d, (eigenOrder d).symm i ≤ (eigenOrder d).symm j →
      hM.eigenvalues j ≤ hM.eigenvalues i := by
  intro i j hij
  exact hM.eigenvalues₀_antitone hij

/-- The ordered eigenvalue controls every Rayleigh form on the orthogonal
complement of its leading eigenspace. -/
theorem ordered_rayleigh_le {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {r : ℕ} (hr : r < Fintype.card (Fin d)) (x : Fin d → ℝ)
    (hx : ∀ i ∈ leadingIndices d r, eigCoord hM x i = 0) :
    quad M x ≤ hM.eigenvalues₀ ⟨r, hr⟩ * (x ⬝ᵥ x) := by
  unfold quad
  rw [quad_eq_sum hM, ← sum_eigCoord_sq hM, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ leadingIndices d r
  · simp [hx i hi]
  · have hrle : r ≤ ((eigenOrder d).symm i).val :=
      Nat.le_of_not_gt (fun h => hi (mem_leadingIndices.mpr h))
    have hord : (⟨r, hr⟩ : Fin (Fintype.card (Fin d))) ≤ (eigenOrder d).symm i := hrle
    exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone hord) (sq_nonneg _)

private theorem projected_frob_bounds {H L M : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsPSD H) (hL : IsPSD L) (hDom : IsPSD (L + H - M)) :
    ∃ P : Matrix (Fin d) (Fin d) ℝ, IsPSD P ∧ IsPSD (1 - P) ∧
      Matrix.trace P = (d : ℝ) - H.rank ∧ frob P M ≤ Matrix.trace L := by
  classical
  let hS := hH.isHermitian
  let u (i : Fin d) : ℝ := if hS.eigenvalues i = 0 then 1 else 0
  let P := specIdx hS u
  have hnon (i : Fin d) : 0 ≤ u i := by unfold u; split_ifs <;> norm_num
  have hle (i : Fin d) : u i ≤ 1 := by unfold u; split_ifs <;> norm_num
  have hP : IsPSD P := psd_specIdx hS u hnon
  have hP₁ : IsPSD (1 - P) := by
    change IsPSD (1 - specIdx hS u)
    rw [← specIdx_const_one hS, specIdx_sub]
    exact psd_specIdx hS (fun i => 1 - u i) (fun i => sub_nonneg.mpr (hle i))
  have hTrace : Matrix.trace P = (d : ℝ) - H.rank := by
    have hC : (Finset.univ.filter fun i => hS.eigenvalues i = 0).card + H.rank = d := by
      rw [rank_eigenvalues hS]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
          (fun i => hS.eigenvalues i = 0))
    unfold P
    rw [trace_specIdx']
    have heq : (∑ i, u i) = ((Finset.univ.filter fun i => hS.eigenvalues i = 0).card : ℝ) := by
      unfold u
      simp
    rw [heq]
    have hh := congrArg (fun a : ℕ => (a : ℝ)) hC
    push_cast at hh
    linarith
  have hPH : frob P H = 0 := by
    conv_lhs => arg 2; rw [← specIdx_eigenvalues hS]
    unfold P
    rw [frob_specIdx]
    exact Finset.sum_eq_zero fun i _ => by unfold u; split_ifs with h <;> simp [h]
  have hPos : 0 ≤ frob P (L + H - M) := by
    unfold P
    rw [frob_comm, frob_specIdx_right hS]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hnon i) (hDom.2 _)
  have hPL : frob P L ≤ Matrix.trace L := by
    unfold P
    rw [frob_comm, frob_specIdx_right hS, ← frob_one L, ← specIdx_const_one hS, frob_specIdx_right hS]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (hL.2 _)
  rw [frob_sub_right, frob_add_right, hPH, add_zero] at hPos
  exact ⟨P, hP, hP₁, hTrace, by linarith⟩

private theorem ordered_tail_base {M L H : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hL : IsPSD L) (hH : IsPSD H)
    (w : Fin d → ℝ)
    (horder : Antitone (w ∘ eigenOrder d))
    (hDom : IsPSD (L + H - specIdx hM w)) :
    ∑ i ∈ (leadingIndices d H.rank)ᶜ, w i ≤ Matrix.trace L := by
  classical
  by_cases hFull : d ≤ H.rank
  · have hcard : (leadingIndices d H.rank).card = Fintype.card (Fin d) := by
      rw [leadingIndices_card, Nat.min_eq_right hFull, Fintype.card_fin]
    rw [Finset.eq_univ_of_card _ hcard, compl_univ, Finset.sum_empty]
    unfold Matrix.trace
    apply Finset.sum_nonneg
    intro i _
    simpa [quad, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, mul_ite] using hL.2 (Pi.single i 1)
  have hHr : H.rank < d := lt_of_not_ge hFull
  obtain ⟨P, hP, hP₁, hTrace, hUpper⟩ := projected_frob_bounds hH hL hDom
  let F := (leadingIndices d H.rank)ᶜ
  let a (i : Fin d) : ℝ := quad P (fun j => eigU hM j i)
  let cut := eigenOrder d ⟨H.rank, by simpa using hHr⟩
  have hId (i : Fin d) : (fun j => eigU hM j i) ⬝ᵥ (fun j => eigU hM j i) = 1 := by
    simpa [dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using
      congr_fun₂ (eigU_transpose_mul hM) i i
  have hA (i : Fin d) : 0 ≤ a i ∧ a i ≤ 1 := by
    refine ⟨hP.2 _, ?_⟩
    have hh := hP₁.2 (fun j => eigU hM j i)
    change 0 ≤ quad (1 - P) (fun j => eigU hM j i) at hh
    rw [quad_sub] at hh
    change 0 ≤ (fun j => eigU hM j i) ⬝ᵥ
      ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (fun j => eigU hM j i)) - a i at hh
    rw [Matrix.one_mulVec, hId] at hh
    exact sub_nonneg.mp hh
  have hASum : ∑ i, a i = (F.card : ℝ) := by
    have h := frob_specIdx_right hM P (fun _ => 1)
    rw [specIdx_const_one, frob_one] at h
    simp only [one_mul] at h
    have hf : F.card = d - H.rank := by
      unfold F
      rw [Finset.card_compl, Fintype.card_fin, leadingIndices_card, Nat.min_eq_left hHr.le]
    rw [hf, Nat.cast_sub hHr.le]
    exact h.symm.trans hTrace
  have hlo (i : Fin d) (ii : i ∈ F) : -w cut ≤ -w i := by
    have hi : H.rank ≤ ((eigenOrder d).symm i).val := by
      simpa [F, mem_leadingIndices] using ii
    have hh := horder (show (eigenOrder d).symm cut ≤ (eigenOrder d).symm i by
      unfold cut
      rw [Equiv.symm_apply_apply]
      exact hi)
    simpa [Function.comp_def] using neg_le_neg hh
  have hhi (i : Fin d) (ii : i ∉ F) : -w i ≤ -w cut := by
    have hi : ((eigenOrder d).symm i).val < H.rank := by
      simpa [F, mem_leadingIndices] using ii
    have hh := horder (show (eigenOrder d).symm i ≤ (eigenOrder d).symm cut by
      unfold cut
      rw [Equiv.symm_apply_apply]
      exact hi.le)
    simpa [Function.comp_def] using neg_le_neg hh
  have hCompare := SpectralDecode.weighted_diagonal_le F a (fun i => -w i) (-w cut) hA hASum hlo hhi
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hCompare
  have hPair := frob_specIdx_right hM P w
  change frob P (specIdx hM w) = ∑ i, w i * a i at hPair
  have hPair' : (∑ i, a i * w i) = frob P (specIdx hM w) := by
    rw [hPair]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact hCompare.trans (hPair'.trans_le hUpper)

/-- A PSD low-rank part can remove at most its rank from the leading spectrum.
Any later ordered tail is bounded by the trace of the PSD residual. -/
theorem ordered_tail_le {M L H : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hL : IsPSD L) (hH : IsPSD H)
    (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (horder : Antitone (w ∘ eigenOrder d))
    (hDom : IsPSD (L + H - specIdx hM w)) {s : ℕ} (hs : H.rank ≤ s) :
    ∑ i ∈ (leadingIndices d s)ᶜ, w i ≤ Matrix.trace L := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)).trans
    (ordered_tail_base hM hL hH w horder hDom)
  intro i hi
  simp only [Finset.mem_compl, mem_leadingIndices, not_lt] at hi ⊢
  exact hs.trans hi

/-- Ordered eigenvalue bound from the same domination and low-rank hypothesis. -/
theorem ordered_value_le {M L H : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hL : IsPSD L) (hH : IsPSD H)
    (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (horder : Antitone (w ∘ eigenOrder d))
    (hDom : IsPSD (L + H - specIdx hM w))
    {r : ℕ} (hr : r < Fintype.card (Fin d)) (hHr : H.rank ≤ r) :
    ((r : ℝ) + 1 - H.rank) * w (eigenOrder d ⟨r, hr⟩) ≤ Matrix.trace L := by
  classical
  let e := eigenOrder d
  let N := r + 1 - H.rank
  let j := e ⟨r, hr⟩
  let f : Fin N ↪ Fin d :=
    ⟨fun i => e ⟨H.rank + i.val, by have := i.isLt; dsimp [N] at this; omega⟩,
      fun a b h => Fin.ext (by have hh := congrArg Fin.val (e.injective h); exact Nat.add_left_cancel hh)⟩
  let F : Finset (Fin d) := Finset.univ.map f
  have hFC : F.card = N := by simp [F]
  have hF (i : Fin d) (hi : i ∈ F) : H.rank ≤ (e.symm i).val ∧ (e.symm i).val ≤ r := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    change H.rank ≤ (e.symm (e ⟨H.rank + a.val, _⟩)).val ∧
      (e.symm (e ⟨H.rank + a.val, _⟩)).val ≤ r
    rw [e.symm_apply_apply]
    change H.rank ≤ H.rank + a.val ∧ H.rank + a.val ≤ r
    have hh := a.isLt
    dsimp [N] at hh
    constructor <;> omega
  have hs : F ⊆ (leadingIndices d H.rank)ᶜ := by
    intro i hi
    simpa [mem_leadingIndices, e] using (hF i hi).1
  have hb (i : Fin d) (hi : i ∈ F) : w j ≤ w i := by
    have hh := horder (show e.symm i ≤ e.symm j by
      unfold j
      rw [e.symm_apply_apply]
      exact (hF i hi).2)
    simpa [Function.comp_def, e] using hh
  calc
    _ = (F.card : ℝ) * w j := by rw [hFC, show (N : ℝ) = (r : ℝ) + 1 - H.rank by
          unfold N; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]]
    _ = ∑ _ ∈ F, w j := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ F, w i := Finset.sum_le_sum hb
    _ ≤ ∑ i ∈ (leadingIndices d H.rank)ᶜ, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hw i
    _ ≤ _ := ordered_tail_base hM hL hH w horder hDom

theorem psd_add {A B : Matrix (Fin d) (Fin d) ℝ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A + B) := by
  refine ⟨hA.1.add hB.1, ?_⟩
  intro x
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (hA.2 x) (hB.2 x)

theorem psd_smul {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsPSD A) {c : ℝ}
    (hc : 0 ≤ c) : IsPSD (c • A) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_smul, hA.1.eq]
  · intro x
    change 0 ≤ quad (c • A) x
    rw [quad_smul]
    exact mul_nonneg hc (hA.2 _)

private theorem psd_one : IsPSD (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    exact Matrix.transpose_one
  · intro x
    rw [Matrix.one_mulVec]
    exact dot_self_nonneg _

private theorem rank_smul_le (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (c • A).rank ≤ A.rank := by
  have h : c • A = (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * A := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

/-- P0 permits replacing the raw quadratic form by the repaired positive form in
the certificate's variance domination. -/
theorem replace_dominated_term {A B Graw G : Matrix (Fin d) (Fin d) ℝ}
    (hRaw : IsPSD (A + (2 : ℝ) • Graw - B)) (hP₀ : IsPSD (G - Graw)) :
    IsPSD (A + (2 : ℝ) • G - B) := by
  have hh := psd_add hRaw (psd_smul hP₀ (by norm_num : (0 : ℝ) ≤ 2))
  have heq : A + (2 : ℝ) • G - B = (A + (2 : ℝ) • Graw - B) + (2 : ℝ) • (G - Graw) := by
    rw [smul_sub]
    abel
  rwa [heq]

/-- The trace/rank splitting used in the approximate variance bound. The term
`6 d e` includes both the shift in the covariance trace and the identity slack
in the certificate domination. -/
theorem momentDecomposition (A : Matrix (Fin d) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsPSD T) (hUpper : IsPSD (1 - T)) {b c : ℝ}
    (hTr : Matrix.trace T ≤ b) (hc : 0 ≤ c)
    (hCov : IsPSD (c • (1 : Matrix (Fin d) (Fin d) ℝ) - A * (1 - T) * Aᵀ))
    {M Xi : Matrix (Fin d) (Fin d) ℝ} {e μ χ : ℝ} (he : 0 ≤ e) (hχ : 4 / 5 ≤ χ)
    (hM : IsPSD (M + e • (1 : Matrix (Fin d) (Fin d) ℝ))) (hXi : IsPSD Xi)
    (hXiTrace : Matrix.trace Xi ≤ μ + 2 * (d : ℝ) * e)
    (hDom : IsPSD ((2 : ℝ) • Xi + (2 : ℝ) • (A * T * Aᵀ) + (2 * e) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      χ • (M + e • (1 : Matrix (Fin d) (Fin d) ℝ)))) :
    ∃ L H : Matrix (Fin d) (Fin d) ℝ, IsPSD L ∧ IsPSD H ∧
      IsPSD (L + H - (M + e • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      (H.rank : ℝ) ≤ 2 * b ∧ Matrix.trace L ≤ (5 / 4) * (2 * μ + 4 * c * b + 6 * (d : ℝ) * e) := by
  obtain ⟨L₀, H₀, hL₀, hH₀, hSplit, hHrank, hLtrace⟩ :=
    lowHighSplit A hT hUpper hTr hc hCov (τ := 1 / 2) (by norm_num) (by norm_num)
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  let L := (5 / 4 : ℝ) • ((2 : ℝ) • Xi + (2 : ℝ) • L₀ + (2 * e) • I)
  let H := (5 / 4 : ℝ) • ((2 : ℝ) • H₀)
  have hL : IsPSD L := psd_smul
    (psd_add (psd_add (psd_smul hXi (by norm_num)) (psd_smul hL₀ (by norm_num)))
      (psd_smul psd_one (by positivity))) (by norm_num)
  have hH : IsPSD H := psd_smul (psd_smul hH₀ (by norm_num)) (by norm_num)
  have hD : IsPSD (L + H - (M + e • I)) := by
    have hh := psd_add (psd_smul hDom (show (0 : ℝ) ≤ 5 / 4 by norm_num))
      (psd_smul hM (show 0 ≤ (5 / 4 : ℝ) * χ - 1 by linarith only [hχ]))
    have heq : L + H - (M + e • I) =
        (5 / 4 : ℝ) • ((2 : ℝ) • Xi + (2 : ℝ) • (A * T * Aᵀ) + (2 * e) • I - χ • (M + e • I)) +
          ((5 / 4 : ℝ) * χ - 1) • (M + e • I) := by
      have hTotal : L + H = (5 / 4 : ℝ) • ((2 : ℝ) • Xi + (2 : ℝ) • (A * T * Aᵀ) + (2 * e) • I) := by
        unfold L H
        rw [hSplit]
        simp only [smul_add, smul_smul]
        abel
      rw [hTotal, smul_sub, smul_smul, sub_smul, one_smul]
      abel
    rw [heq]
    exact hh
  have hRank : (H.rank : ℝ) ≤ 2 * b := by
    have hh : H.rank ≤ H₀.rank := (rank_smul_le _ _).trans (rank_smul_le _ _)
    rw [show b / (1 / 2 : ℝ) = 2 * b by ring] at hHrank
    exact (show (H.rank : ℝ) ≤ H₀.rank by exact_mod_cast hh).trans hHrank
  have hTrace : Matrix.trace L ≤ (5 / 4) * (2 * μ + 4 * c * b + 6 * (d : ℝ) * e) := by
    have h1 : Matrix.trace I = (d : ℝ) := by simp [I]
    unfold L
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, h1]
    simp only [smul_eq_mul]
    norm_num at hLtrace
    linarith only [hXiTrace, hLtrace]
  exact ⟨L, H, hL, hH, hD, hRank, hTrace⟩

private theorem shifted_specIdx {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (e : ℝ) :
    specIdx hM (fun i => hM.eigenvalues i + e) = M + e • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hconst : specIdx hM (fun _ => e) = e • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hw : (fun _ : Fin d => e) = e • (fun _ : Fin d => (1 : ℝ)) := by
      funext i
      simp
    unfold specIdx
    rw [hw, Matrix.diagonal_smul, Matrix.diagonal_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, eigU_mul_transpose]
  have hAdd : (fun i => hM.eigenvalues i + e) =
      hM.eigenvalues + (fun _ : Fin d => e) := by
    funext i
    simp only [Pi.add_apply]
  rw [hAdd, ← specIdx_add, specIdx_eigenvalues, hconst]

private theorem eigenweights_nonneg {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (w : Fin d → ℝ) (hW : IsPSD (specIdx hM w)) (i : Fin d) : 0 ≤ w i := by
  let x := eigU hM *ᵥ Pi.single i (1 : ℝ)
  have h := hW.2 x
  have hx : eigCoord hM x = Pi.single i 1 := by
    unfold eigCoord x
    rw [Matrix.mulVec_mulVec, eigU_transpose_mul, Matrix.one_mulVec]
  rw [quad_specIdx, hx] at h
  simpa [Pi.single_apply, mul_ite] using h

private theorem trace_budget {α μ b c e : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hμ : 2 ≤ μ) (hb : 0 ≤ b) (hb' : b ≤ (23 / 20) / α)
    (hcμ : c ≤ μ + 1 / 50) (he : (d : ℝ) * e ≤ 1 / 10000) :
    (5 / 4 : ℝ) * (2 * μ + 4 * c * b + 6 * (d : ℝ) * e) ≤ 9 * μ / α := by
  have hX : (0 : ℝ) ≤ μ / α := by positivity
  have h₁ : μ ≤ μ / α := le_div_self (by positivity) hα hα₁
  have h₂ : c ≤ (101 / 100) * μ := by linarith only [hcμ, hμ]
  have h₃ : c * b ≤ (101 / 100) * (23 / 20) * (μ / α) := by
    calc
      _ ≤ ((101 / 100) * μ) * ((23 / 20) / α) := mul_le_mul h₂ hb' hb (by positivity)
      _ = _ := by ring
  rw [mul_div_assoc]
  linarith only [h₁, h₃, he, hμ, hX]

/-- The approximate certificate's sorted eigenvalue and nuclear-tail estimates.
Set `Q = 9, μ = t, c = 2 + 1/50` for additive contamination, and
`Q = 14, μ = κ, c = κ + 1/50` for strong contamination. The rank thresholds
are then respectively `12 α^(-2+2/t)` and `17 α^(-2+2/t)`. -/
theorem approxVariance_spectrum (A : Matrix (Fin d) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsPSD T) (hUpper : IsPSD (1 - T))
    {M Xi : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {α k e c μ Q : ℝ} {t : ℕ} (hα : 0 < α) (hα₁ : α ≤ 1) (ht : 2 ≤ t)
    (hmass : 0 < α * (n : ℝ)) (hk : (9 / 10) * (α * (n : ℝ)) ≤ k)
    (he : 0 ≤ e) (her : Real.sqrt e / α ≤ 1 / 100) (hed : (d : ℝ) * e ≤ 1 / 10000)
    (hc : 0 ≤ c) (hcμ : c ≤ μ + 1 / 50) (hμ : 2 ≤ μ) (hQ : 9 ≤ Q)
    (hTr : Matrix.trace T ≤ (n : ℝ) / k + 2 * Real.sqrt e / α)
    (hCov : IsPSD (c • (1 : Matrix (Fin d) (Fin d) ℝ) - A * (1 - T) * Aᵀ))
    (hMpos : IsPSD (M + e • (1 : Matrix (Fin d) (Fin d) ℝ))) (hXi : IsPSD Xi)
    (hXiTrace : Matrix.trace Xi ≤ μ + 2 * (d : ℝ) * e)
    (hDom : IsPSD ((2 : ℝ) • Xi + (2 : ℝ) • (A * T * Aᵀ) + (2 * e) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      ((k / (α * (n : ℝ))) ^ 2) • (M + e • (1 : Matrix (Fin d) (Fin d) ℝ)))) :
    (∀ r (hr : r < Fintype.card (Fin d)), (Q + 3) * α ^ (-2 + 2 / (t : ℝ)) ≤ (r : ℝ) →
      hM.eigenvalues₀ ⟨r, hr⟩ ≤ μ * α ^ (1 - 2 / (t : ℝ))) ∧
      ∀ s : ℕ, 3 / α ≤ (s : ℝ) →
        nuclearTail hM (leadingIndices d s) ≤ Q * μ / α + (d : ℝ) * e := by
  have hk₀ : 0 < k := (mul_pos (by norm_num) hmass).trans_le hk
  have hχ : (4 / 5 : ℝ) ≤ (k / (α * (n : ℝ))) ^ 2 := by
    have hr : (9 / 10 : ℝ) ≤ k / (α * (n : ℝ)) := (le_div_iff₀ hmass).mpr hk
    exact (by norm_num : (4 / 5 : ℝ) ≤ (9 / 10 : ℝ) ^ 2).trans
      ((sq_le_sq₀ (by norm_num) (by positivity)).mpr hr)
  let b := (n : ℝ) / k + 2 * Real.sqrt e / α
  have hb : 0 ≤ b := by unfold b; positivity
  have hnk : (n : ℝ) / k ≤ 10 / (9 * α) := by
    apply (div_le_div_iff₀ hk₀ (by positivity)).mpr
    nlinarith only [hk]
  have hb' : b ≤ (23 / 20) / α := by
    apply (le_div_iff₀ hα).mpr
    unfold b
    have h1 := mul_le_mul_of_nonneg_right hnk hα.le
    have heq : 10 / (9 * α) * α = (10 / 9 : ℝ) := by field_simp
    rw [heq] at h1
    have h2 := (div_le_iff₀ hα).mp her
    rw [add_mul, div_mul_cancel₀ _ hα.ne']
    linarith only [h1, h2, hα₁]
  obtain ⟨L, H, hL, hH, hD, hRank, hLTrace⟩ :=
    momentDecomposition A hT hUpper hTr hc hCov he hχ hMpos hXi hXiTrace hDom
  have hBudget₉ := hLTrace.trans (trace_budget hα hα₁ hμ hb hb' hcμ hed)
  have hBudget : Matrix.trace L ≤ Q * μ / α := hBudget₉.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (by positivity)) hα.le)
  let w : Fin d → ℝ := fun i => hM.eigenvalues i + e
  have hw : ∀ i, 0 ≤ w i := eigenweights_nonneg hM w (by
    change IsPSD (specIdx hM (fun i => hM.eigenvalues i + e))
    rw [shifted_specIdx]
    exact hMpos)
  have horder : Antitone (w ∘ eigenOrder d) := by
    intro i j hij
    change hM.eigenvalues (eigenOrder d j) + e ≤ hM.eigenvalues (eigenOrder d i) + e
    exact add_le_add (eigOrdered hM _ _ (by simpa only [Equiv.symm_apply_apply] using hij)) le_rfl
  have hDom' : IsPSD (L + H - specIdx hM w) := by
    change IsPSD (L + H - specIdx hM (fun i => hM.eigenvalues i + e))
    rw [shifted_specIdx]
    exact hD
  have hRank' : (H.rank : ℝ) ≤ (3 : ℝ) / α := by
    refine hRank.trans ?_
    have h := mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 2)
    have hh : (2 : ℝ) * ((23 / 20) / α) ≤ 3 / α := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hα.le
    exact h.trans hh
  constructor
  · intro r hr hR
    let a := α ^ (-2 + 2 / (t : ℝ))
    let p := α ^ (1 - 2 / (t : ℝ))
    have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hInva : 1 / α ≤ a := by
      rw [one_div, ← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_ge hα hα₁
      have hh := (div_le_iff₀ (show (0 : ℝ) < t by linarith)).mpr (by linarith : (2 : ℝ) ≤ 1 * t)
      linarith
    have ha : 0 < a := by unfold a; positivity
    have hRanka : (H.rank : ℝ) ≤ 3 * a := by
      refine hRank'.trans ?_
      calc
        3 / α = 3 * (1 / α) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hInva (by norm_num)
    have hQ₀ : 0 < Q := by linarith
    have hGap : Q * a ≤ (r : ℝ) + 1 - H.rank := by
      change (Q + 3) * a ≤ (r : ℝ) at hR
      nlinarith only [hR, hRanka]
    have hRk : H.rank ≤ r := by
      have hh : (H.rank : ℝ) ≤ r := by
        change (Q + 3) * a ≤ (r : ℝ) at hR
        nlinarith only [hR, hRanka, mul_nonneg hQ₀.le ha.le]
      exact_mod_cast hh
    let j := eigenOrder d ⟨r, hr⟩
    have hValue := ordered_value_le hM hL hH w hw horder hDom' hr hRk
    change ((r : ℝ) + 1 - H.rank) * w j ≤ Matrix.trace L at hValue
    have hSmall := (mul_le_mul_of_nonneg_right hGap (hw j)).trans (hValue.trans hBudget)
    have hap : a * p = 1 / α := by
      unfold a p
      rw [← Real.rpow_add hα, show -2 + 2 / (t : ℝ) + (1 - 2 / (t : ℝ)) = -1 by ring,
        Real.rpow_neg_one, one_div]
    have hTop : w j ≤ μ * p := by
      apply le_of_mul_le_mul_left _ (mul_pos hQ₀ ha)
      calc
        (Q * a) * w j ≤ Q * μ / α := hSmall
        _ = (Q * a) * (μ * p) := by
          calc
            _ = (Q * μ) * (a * p) := by rw [hap]; ring
            _ = _ := by ring
    have hEj : hM.eigenvalues j = hM.eigenvalues₀ ⟨r, hr⟩ := by
      change hM.eigenvalues₀ ((eigenOrder d).symm j) = _
      rw [show (eigenOrder d).symm j = ⟨r, hr⟩ from Equiv.symm_apply_apply _ _]
    change hM.eigenvalues₀ ⟨r, hr⟩ ≤ μ * p
    calc
      _ = hM.eigenvalues j := hEj.symm
      _ ≤ w j := by unfold w; linarith only [he]
      _ ≤ _ := hTop
  · intro s hs
    have hRs : H.rank ≤ s := by exact_mod_cast hRank'.trans hs
    have htSum := (ordered_tail_le hM hL hH w hw horder hDom' hRs).trans hBudget
    let F := (leadingIndices d s)ᶜ
    have hCard : F.card ≤ d := by simpa using Finset.card_le_univ F
    have hF : (F.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hCard
    unfold nuclearTail
    calc
      _ ≤ ∑ i ∈ F, (w i + e) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hw i
        unfold w at h ⊢
        exact abs_le.mpr ⟨by linarith only [h], by linarith only [he]⟩
      _ = (∑ i ∈ F, w i) + (F.card : ℝ) * e := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add htSum (mul_le_mul_of_nonneg_right hF he)

end ListDecoding.RepairedSpectral
