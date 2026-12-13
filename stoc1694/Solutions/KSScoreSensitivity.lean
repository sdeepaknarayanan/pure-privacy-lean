import Solutions.KSCertifiedDepth
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Actual KS matrix-score sensitivity

This file proves the global score-sensitivity calculation used in Section 8.2.1
(printed p. 72) and Lemma A.25 (printed p. 231) of submitted paper 1694.
PSD Cauchy–Schwarz is proved for matrix entries, rather than assuming an entry
bound. The score uses the exact common diagonal penalty. The graph-matrix
construction's every-neighbor entrywise-L1 bound remains an explicit input;
no typical-graph event is used in any sensitivity statement.
-/

open scoped BigOperators Matrix

namespace PurePrivacy1694KSScoreSensitivity

/-- PSD Cauchy–Schwarz for individual entries, including singular PSD matrices. -/
theorem psd_entry_cauchy_schwarz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (i j : ι) :
    (X i j) ^ 2 ≤ X i i * X j j := by
  have hsym : X j i = X i j := by simpa using hX.isHermitian.apply i j
  have hquad (t : ℝ) : 0 ≤ X i i * (t * t) + (2 * X i j) * t + X j j := by
    have hc (k : ι) : (X *ᵥ (Pi.single i t + Pi.single j 1)) k = X k i * t + X k j := by
      simp [Matrix.mulVec, dotProduct_add, dotProduct_single]
    have hp := hX.dotProduct_mulVec_nonneg (Pi.single i t + Pi.single j 1)
    simp only [star_trivial, add_dotProduct, single_dotProduct, one_mul] at hp
    rw [hc i, hc j, hsym] at hp
    nlinarith
  have hd := discrim_le_zero hquad
  dsimp [discrim] at hd
  nlinarith

/-- A uniform PSD diagonal cap controls every matrix entry. -/
theorem abs_entry_le_diagonal_cap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (c : ℝ)
    (hcap : ∀ i, X i i ≤ c) (i j : ι) : |X i j| ≤ c := by
  have hii : 0 ≤ X i i := hX.diag_nonneg
  have hjj : 0 ≤ X j j := hX.diag_nonneg
  have hc : 0 ≤ c := hii.trans (hcap i)
  have hp : X i i * X j j ≤ c * c := mul_le_mul (hcap i) (hcap j) hjj hc
  have hcs := psd_entry_cauchy_schwarz X hX i j
  nlinarith [sq_abs (X i j), abs_nonneg (X i j)]

/-- The paper's real Frobenius pairing, with its trace identity proved below. -/
def matrixPairing {ι : Type*} [Fintype ι] (Q X : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, Q i j * X i j

/-- The concrete entry formula equals the usual matrix trace pairing. -/
theorem matrixPairing_eq_trace {ι : Type*} [Fintype ι]
    (Q X : Matrix ι ι ℝ) : matrixPairing Q X = (Q.transpose * X).trace := by
  simp only [matrixPairing, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Entrywise L1 norm, as defined on printed p. 66. -/
def entrywiseL1 {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, |Q i j|

/-- Exactly `s_G(X) = <Q_G,X> - η n/4 ∑ᵢ Xᵢᵢ²`. -/
noncomputable def penalizedScore {n : ℕ} (η : ℝ) (Q X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  matrixPairing Q X - η * n / 4 * ∑ i, (X i i) ^ 2

/-- The common diagonal penalty cancels for every fixed feasible matrix. -/
theorem penalizedScore_sub {n : ℕ} (η : ℝ)
    (Q Q' X : Matrix (Fin n) (Fin n) ℝ) :
    penalizedScore η Q X - penalizedScore η Q' X =
      ∑ i, ∑ j, (Q i j - Q' i j) * X i j := by
  simp only [penalizedScore, matrixPairing, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The actual global score bound `Γ L/n`, derived from PSD and the diagonal cap. -/
theorem penalizedScore_sensitivity {n : ℕ} (hn : 0 < n)
    (Γ L η : ℝ) (hΓ : 0 ≤ Γ)
    (Q Q' X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef)
    (hcap : ∀ i, X i i ≤ Γ / n) (hQ : entrywiseL1 (Q - Q') ≤ L) :
    |penalizedScore η Q X - penalizedScore η Q' X| ≤ Γ * L / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ Γ / (n : ℝ) := div_nonneg hΓ hnR.le
  have hentry := abs_entry_le_diagonal_cap X hX (Γ / n) hcap
  rw [penalizedScore_sub]
  calc
    _ ≤ ∑ i, |∑ j, (Q i j - Q' i j) * X i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(Q i j - Q' i j) * X i j| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∑ j, |(Q - Q') i j| * |X i j| := by simp only [abs_mul, Matrix.sub_apply]
    _ ≤ ∑ i, ∑ j, |(Q - Q') i j| * (Γ / n) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hentry i j) (abs_nonneg _)
    _ = entrywiseL1 (Q - Q') * (Γ / n) := by simp only [entrywiseL1, Finset.sum_mul]
    _ ≤ L * (Γ / n) := mul_le_mul_of_nonneg_right hQ hc
    _ = Γ * L / n := by ring

/-- The actual trace-one PSD feasible set in (8.4)/(A.23). -/
def feasibleSet {n : ℕ} (Γ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ X.trace = 1 ∧ ∀ i, X i i ≤ Γ / n}

/-- The second feasible set in (8.20)/(A.23), with its Loewner cap expressed
as positive semidefiniteness of `(1-ν) I-X`. Both sets are graph-independent. -/
def cappedFeasibleSet {n : ℕ} (Γ ν : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X ∈ feasibleSet Γ ∧ ((1 - ν) • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef}

/-- Any graph-independent restriction of the feasible set retains the same
optimum sensitivity, provided its stated values are actual attained maxima. -/
theorem optimum_sensitivity_on_subset {n : ℕ} (hn : 0 < n)
    (Γ L η : ℝ) (hΓ : 0 ≤ Γ)
    (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : entrywiseL1 (Q - Q') ≤ L)
    (S : Set (Matrix (Fin n) (Fin n) ℝ)) (hS : S ⊆ feasibleSet Γ)
    (V V' : ℝ)
    (hV : IsGreatest (penalizedScore η Q '' S) V)
    (hV' : IsGreatest (penalizedScore η Q' '' S) V') :
    |V - V'| ≤ Γ * L / n := by
  apply PurePrivacy1694KSCertifiedDepth.optimum_sensitivity_of_common_feasible
    S (penalizedScore η Q) (penalizedScore η Q') V V' _ hV hV'
  intro X hX
  have hfeas := hS hX
  exact penalizedScore_sensitivity hn Γ L η hΓ Q Q' X hfeas.1 hfeas.2.2 hQ

/-- Both concrete optima in (A.23) have sensitivity `Δ/n`, with `Δ=ΓL`. -/
theorem both_optima_sensitivity {n : ℕ} (hn : 0 < n)
    (Γ L η ν : ℝ) (hΓ : 0 ≤ Γ)
    (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : entrywiseL1 (Q - Q') ≤ L)
    (V W V' W' : ℝ)
    (hV : IsGreatest (penalizedScore η Q '' feasibleSet Γ) V)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ ν) W)
    (hV' : IsGreatest (penalizedScore η Q' '' feasibleSet Γ) V')
    (hW' : IsGreatest (penalizedScore η Q' '' cappedFeasibleSet Γ ν) W') :
    |V - V'| ≤ Γ * L / n ∧ |W - W'| ≤ Γ * L / n := by
  constructor
  · exact optimum_sensitivity_on_subset hn Γ L η hΓ Q Q' hQ
      (feasibleSet Γ) (fun _ hx => hx) V V' hV hV'
  · exact optimum_sensitivity_on_subset hn Γ L η hΓ Q Q' hQ
      (cappedFeasibleSet Γ ν) (fun _ hx => hx.1) W W' hW hW'

/-- The whole deterministic sensitivity chain: neighboring graph matrices,
actual SDP maxima, certified rational lower values, and the implemented depth.
The only neighboring-input bound is the global entrywise-L1 matrix bound. -/
theorem certified_depth_sensitivity_from_matrices {n : ℕ} (hn : 0 < n)
    (Γ L h a b c d : ℚ) (hΓ : 0 < Γ) (hL : 0 < L) (η ν : ℝ)
    (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : entrywiseL1 (Q - Q') ≤ (L : ℝ))
    (V W V' W' : ℝ)
    (hV : IsGreatest (penalizedScore η Q '' feasibleSet (Γ : ℝ)) V)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet (Γ : ℝ) ν) W)
    (hV' : IsGreatest (penalizedScore η Q' '' feasibleSet (Γ : ℝ)) V')
    (hW' : IsGreatest (penalizedScore η Q' '' cappedFeasibleSet (Γ : ℝ) ν) W')
    (ha : PurePrivacy1694KSCertifiedDepth.CertifiedLower V a
      (PurePrivacy1694KSCertifiedDepth.certificateTolerance n (Γ * L) h))
    (hb : PurePrivacy1694KSCertifiedDepth.CertifiedLower W b
      (PurePrivacy1694KSCertifiedDepth.certificateTolerance n (Γ * L) h))
    (hc : PurePrivacy1694KSCertifiedDepth.CertifiedLower V' c
      (PurePrivacy1694KSCertifiedDepth.certificateTolerance n (Γ * L) h))
    (hd : PurePrivacy1694KSCertifiedDepth.CertifiedLower W' d
      (PurePrivacy1694KSCertifiedDepth.certificateTolerance n (Γ * L) h)) :
    |PurePrivacy1694KSCertifiedDepth.numericalDepth n (Γ * L) h a b -
      PurePrivacy1694KSCertifiedDepth.numericalDepth n (Γ * L) h c d| ≤ 1 := by
  have hΓR : (0 : ℝ) ≤ Γ := by exact_mod_cast hΓ.le
  have hs := both_optima_sensitivity hn (Γ : ℝ) (L : ℝ) η ν hΓR Q Q' hQ
    V W V' W' hV hW hV' hW'
  apply PurePrivacy1694KSCertifiedDepth.numericalDepth_sensitivity
    n (Γ * L) h a b c d V W V' W' hn (mul_pos hΓ hL) ha hb hc hd
  · simpa [PurePrivacy1694KSCertifiedDepth.guard] using hs.1
  · simpa [PurePrivacy1694KSCertifiedDepth.guard] using hs.2

end PurePrivacy1694KSScoreSensitivity
