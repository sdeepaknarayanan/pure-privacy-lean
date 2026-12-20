import Solutions.KSSDPGeometry

/-! Existence of an actual optimizer of the uncapped penalized SDP. -/

open scoped BigOperators Matrix
open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry

namespace KS1694SDPExistence

/-- PSD is closed in the finite real matrix space, by the defining quadratic
inequalities and the closed Hermitian equality. -/
theorem isClosed_posSemidef {n : ℕ} :
    IsClosed {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef} := by
  have heq : {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef} =
      {X | X.conjTranspose = X} ∩ ⋂ v : Fin n → ℝ, {X | 0 ≤ v ⬝ᵥ (X *ᵥ v)} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, star_trivial]
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    unfold dotProduct Matrix.mulVec
    fun_prop

theorem traceOnePSD_closed {n : ℕ} :
    IsClosed (traceOnePSD : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  apply isClosed_posSemidef.inter
  apply isClosed_eq _ continuous_const
  unfold Matrix.trace Matrix.diag
  fun_prop

/-- The entries of a PSD trace-one matrix lie in the fixed compact box `[-1,1]`. -/
theorem traceOnePSD_entry_bound {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X ∈ traceOnePSD) (i j : Fin n) : |X i j| ≤ 1 := by
  apply abs_entry_le_diagonal_cap X hX.1 1 _ i j
  intro k
  calc
    X k k ≤ ∑ i, X i i := Finset.single_le_sum (f := fun i : Fin n => X i i)
      (fun i _ => hX.1.diag_nonneg (i := i)) (Finset.mem_univ k)
    _ = 1 := hX.2

theorem traceOnePSD_compact {n : ℕ} :
    IsCompact (traceOnePSD : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ _ : Fin n => (-1 : ℝ)) (fun _ _ : Fin n => (1 : ℝ)))).of_isClosed_subset
    traceOnePSD_closed
  intro X hX
  constructor
  · intro i j
    exact (abs_le.mp (traceOnePSD_entry_bound X hX i j)).1
  · intro i j
    exact (abs_le.mp (traceOnePSD_entry_bound X hX i j)).2

theorem traceOnePSD_nonempty {n : ℕ} (hn : 0 < n) :
    (traceOnePSD : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty := by
  refine ⟨Matrix.diagonal (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)), ?_⟩
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · simp

theorem penalizedScore_continuous {n : ℕ} (η : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (penalizedScore η Q) := by
  unfold penalizedScore matrixPairing
  fun_prop

/-- Existence is proved by compactness and continuity; it is not an optimizer
oracle or an assumption in the final geometric argument. -/
theorem exists_uncapped_optimizer {n : ℕ} (hn : 0 < n)
    (η : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ X ∈ traceOnePSD, ∀ Y ∈ traceOnePSD, penalizedScore η Q Y ≤ penalizedScore η Q X := by
  exact traceOnePSD_compact.exists_isMaxOn (traceOnePSD_nonempty hn)
    (penalizedScore_continuous η Q).continuousOn

end KS1694SDPExistence
