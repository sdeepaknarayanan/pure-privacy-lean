import Solutions.KSScoreSensitivity
import Solutions.SBMSpectral
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Penalized SDP geometry for the KS certificate

Submitted paper 1694, printed pp. 63–64, equation (8.5). This file works with
actual real matrices, the exact diagonal penalty, and actual optimization over
PSD trace-one matrices. No first-order optimality conclusion is an assumption.
-/

open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity

namespace KS1694SDPGeometry

/-- The uncapped domain used at the start of the paper's geometry argument. -/
def traceOnePSD {n : ℕ} : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ X.trace = 1}

/-- The actual gradient of the penalized SDP score. -/
noncomputable def gradient {n : ℕ} (η : ℝ) (Q X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Q - (η * n / 2) • Matrix.diagonal (fun i => X i i)

theorem pairing_sub_right {ι : Type*} [Fintype ι] (A X Y : Matrix ι ι ℝ) :
    matrixPairing A (X - Y) = matrixPairing A X - matrixPairing A Y := by
  simp [matrixPairing, mul_sub, Finset.sum_sub_distrib]

theorem pairing_sub_left {ι : Type*} [Fintype ι] (A B X : Matrix ι ι ℝ) :
    matrixPairing (A - B) X = matrixPairing A X - matrixPairing B X := by
  simp [matrixPairing, sub_mul, Finset.sum_sub_distrib]

theorem pairing_smul_right {ι : Type*} [Fintype ι] (a : ℝ) (A X : Matrix ι ι ℝ) :
    matrixPairing A (a • X) = a * matrixPairing A X := by
  simp [matrixPairing, Finset.mul_sum, mul_left_comm]

theorem pairing_smul_left {ι : Type*} [Fintype ι] (a : ℝ) (A X : Matrix ι ι ℝ) :
    matrixPairing (a • A) X = a * matrixPairing A X := by
  simp [matrixPairing, Finset.mul_sum, mul_assoc]

theorem pairing_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (X : Matrix ι ι ℝ) :
    matrixPairing (Matrix.diagonal d) X = ∑ i, d i * X i i := by
  simp [matrixPairing, Matrix.diagonal_apply]

theorem gradient_pairing {n : ℕ} (η : ℝ) (Q X Y : Matrix (Fin n) (Fin n) ℝ) :
    matrixPairing (gradient η Q X) Y =
      matrixPairing Q Y - (η * n / 2) * ∑ i, X i i * Y i i := by
  rw [gradient, pairing_sub_left, pairing_smul_left, pairing_diagonal]

/-- The exact quadratic penalty expansion, valid without feasibility assumptions. -/
theorem penalty_expansion {n : ℕ} (η : ℝ) (Q X Y : Matrix (Fin n) (Fin n) ℝ) :
    penalizedScore η Q Y - penalizedScore η Q X =
      matrixPairing (gradient η Q X) (Y - X) -
        (η * n / 4) * ∑ i, (Y i i - X i i) ^ 2 := by
  have hsq : (∑ i, (Y i i - X i i) ^ 2) =
      (∑ i, Y i i ^ 2) - (∑ i, X i i ^ 2) - 2 * ∑ i, X i i * (Y i i - X i i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [gradient_pairing, pairing_sub_right, hsq]
  simp only [Matrix.sub_apply, penalizedScore]
  ring

/-- Convexity of the actual uncapped PSD trace-one feasible set. -/
theorem traceOnePSD_convex_combination {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ traceOnePSD) (hY : Y ∈ traceOnePSD)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • X + t • Y ∈ traceOnePSD := by
  constructor
  · exact (hX.1.smul (sub_nonneg.mpr ht1)).add (hY.1.smul ht)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2]
    simp

/-- A scalar first-order argument obtained by testing a short feasible segment. -/
theorem linear_term_nonpositive (D C : ℝ) (hC : 0 ≤ C)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * D ≤ t ^ 2 * C) : D ≤ 0 := by
  by_contra hnot
  have hD : 0 < D := lt_of_not_ge hnot
  have hden : 0 < C + D := by linarith
  let t := D / (C + D)
  have ht : 0 < t := div_pos hD hden
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hmul : t * (C + D) = D := by dsimp [t]; field_simp
  have hh := hseg t ht.le ht1
  have hDC : D ≤ t * C := by nlinarith
  nlinarith [mul_pos ht hD]

/-- First-order optimality is derived from global optimality of the penalized
score, not assumed. The conclusion is linear optimization for the actual gradient. -/
theorem optimizer_maximizes_gradient {n : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (Q X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ traceOnePSD)
    (hopt : ∀ Y ∈ traceOnePSD, penalizedScore η Q Y ≤ penalizedScore η Q X) :
    ∀ Y ∈ traceOnePSD, matrixPairing (gradient η Q X) Y ≤ matrixPairing (gradient η Q X) X := by
  intro Y hY
  let D := matrixPairing (gradient η Q X) (Y - X)
  let C := (η * n / 4) * ∑ i, (Y i i - X i i) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : D ≤ 0 := linear_term_nonpositive D C hC (by
    intro t ht ht1
    let Z := (1 - t) • X + t • Y
    have hZ := traceOnePSD_convex_combination X Y hX hY t ht ht1
    have hscore := hopt Z hZ
    have hexp := penalty_expansion η Q X Z
    have hdiff : Z - X = t • (Y - X) := by ext i j; simp [Z]; ring
    have hdiag (i : Fin n) : Z i i - X i i = t * (Y i i - X i i) := by
      simp [Z]; ring
    rw [hdiff, pairing_smul_right] at hexp
    simp only [hdiag, mul_pow, ← Finset.mul_sum] at hexp
    dsimp [D, C]
    nlinarith)
  dsimp [D] at hD
  rw [pairing_sub_right] at hD
  linarith

/-- The gradient is Hermitian for every Hermitian certificate matrix. -/
theorem gradient_isHermitian {n : ℕ} (η : ℝ) (Q X : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsHermitian) : (gradient η Q X).IsHermitian := by
  apply hQ.sub
  apply Matrix.IsHermitian.smul
  · exact Matrix.isHermitian_diagonal (fun i => X i i)
  · simp [IsSelfAdjoint]

/-- The gradient is below the certificate matrix in Loewner order. -/
theorem gradient_below_certificate {n : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (Q X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef) :
    (Q - gradient η Q X).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => X i i)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => hX.diag_nonneg)
  simpa [gradient] using hd.smul (show 0 ≤ η * (n : ℝ) / 2 by positivity)

/-- Rank-one trace pairing equals the actual quadratic form. -/
theorem pairing_rankOne {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (v : ι → ℝ) :
    matrixPairing Q (Matrix.vecMulVec v v) = v ⬝ᵥ (Q *ᵥ v) := by
  simp only [matrixPairing, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For a flat planted vector, the gradient loses exactly `η/2` in its Rayleigh
quadratic form. This establishes the paper's positive-gradient witness. -/
theorem gradient_flat_quadratic {n : ℕ} (hn : 0 < n) (η : ℝ)
    (Q X : Matrix (Fin n) (Fin n) ℝ) (htrace : X.trace = 1)
    (v : Fin n → ℝ) (hflat : ∀ i, (v i) ^ 2 = 1 / (n : ℝ)) :
    v ⬝ᵥ (gradient η Q X *ᵥ v) = v ⬝ᵥ (Q *ᵥ v) - η / 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← pairing_rankOne, gradient_pairing, pairing_rankOne]
  have hd : (∑ i, X i i * (Matrix.vecMulVec v v) i i) = 1 / (n : ℝ) := by
    simp only [Matrix.vecMulVec_apply, ← pow_two, hflat, ← Finset.sum_mul]
    change X.trace * (1 / (n : ℝ)) = _
    rw [htrace, one_mul]
  rw [hd]
  field_simp

theorem gradient_planted_lower {n : ℕ} (hn : 0 < n) (η : ℝ)
    (Q X : Matrix (Fin n) (Fin n) ℝ) (htrace : X.trace = 1)
    (v : Fin n → ℝ) (hflat : ∀ i, (v i) ^ 2 = 1 / (n : ℝ))
    (hplanted : η ≤ v ⬝ᵥ (Q *ᵥ v)) : η / 2 ≤ v ⬝ᵥ (gradient η Q X *ᵥ v) := by
  rw [gradient_flat_quadratic hn η Q X htrace v hflat]
  linarith

/-- At a largest coordinate of the eigenvector, the row-sum bound controls the
penalized gradient eigenvalue and forces a strict diagonal cap. -/
theorem rankOne_gradient_diagonal_cap {n : ℕ} (hn : 0 < n)
    (η K μ : ℝ) (hη : 0 < η) (hμ : 0 < μ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (hunit : ∑ i, w i ^ 2 = 1) (hrow : ∀ i, ∑ j, |Q i j| ≤ K)
    (heig : gradient η Q (Matrix.vecMulVec w w) *ᵥ w = μ • w) :
    μ ≤ K ∧ ∀ i, (n : ℝ) * w i ^ 2 < 2 * K / η := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|) Finset.univ_nonempty
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hnone
    have hz : ∀ j, w j = 0 := by simpa only [not_exists, not_not] using hnone
    simp [hz] at hunit
  have hkpos : 0 < |w k| := (abs_pos.mpr hj).trans_le (hkmax j (Finset.mem_univ j))
  have hmul : |(Q *ᵥ w) k| ≤ K * |w k| := by
    calc
      _ ≤ ∑ j, |Q k j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |Q k j| * |w j| := by simp only [abs_mul]
      _ ≤ ∑ j, |Q k j| * |w k| := Finset.sum_le_sum
        (fun j _ => mul_le_mul_of_nonneg_left (hkmax j (Finset.mem_univ j)) (abs_nonneg _))
      _ = (∑ j, |Q k j|) * |w k| := (Finset.sum_mul _ _ _).symm
      _ ≤ K * |w k| := mul_le_mul_of_nonneg_right (hrow k) hkpos.le
  have heq := congrFun heig k
  simp only [gradient, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] at heq
  have heq' : (Q *ᵥ w) k = (μ + η * n / 2 * w k ^ 2) * w k := by nlinarith
  have hcoeff : 0 ≤ μ + η * n / 2 * w k ^ 2 := by positivity
  rw [heq', abs_mul, abs_of_nonneg hcoeff] at hmul
  have hbound : μ + η * n / 2 * w k ^ 2 ≤ K := by nlinarith
  have hc : 0 ≤ η * (n : ℝ) / 2 := by positivity
  constructor
  · nlinarith [mul_nonneg hc (sq_nonneg (w k))]
  · intro i
    have hisq : w i ^ 2 ≤ w k ^ 2 := by
      have hi := hkmax i (Finset.mem_univ i)
      nlinarith [sq_abs (w i), sq_abs (w k), abs_nonneg (w i), abs_nonneg (w k)]
    have hscaled := mul_le_mul_of_nonneg_left hisq hc
    apply (lt_div_iff₀ hη).mpr
    nlinarith

/-- A rank-one positive gradient eigenvector obtained from the uncapped problem
lies strictly inside the source's diagonal cap `Γ=2+4K/η`. -/
theorem rankOne_gradient_feasible {n : ℕ} (hn : 0 < n)
    (η K μ : ℝ) (hη : 0 < η) (hμ : 0 < μ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (hunit : ∑ i, w i ^ 2 = 1) (hrow : ∀ i, ∑ j, |Q i j| ≤ K)
    (heig : gradient η Q (Matrix.vecMulVec w w) *ᵥ w = μ • w) :
    Matrix.vecMulVec w w ∈ feasibleSet (2 + 4 * K / η) := by
  have hcap := rankOne_gradient_diagonal_cap hn η K μ hη hμ Q w hunit hrow heig
  have hK : 0 < K := hμ.trans_le hcap.1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · simpa using Matrix.posSemidef_vecMulVec_self_star w
  · simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, pow_two] using hunit
  · intro i
    change w i * w i ≤ (2 + 4 * K / η) / (n : ℝ)
    apply (le_div_iff₀ hnR).mpr
    have hi := hcap.2 i
    have htwo : 2 * K / η ≤ 4 * K / η :=
      div_le_div_of_nonneg_right (by linarith) hη.le
    have hi' := hi.trans_le htwo
    nlinarith

end KS1694SDPGeometry
