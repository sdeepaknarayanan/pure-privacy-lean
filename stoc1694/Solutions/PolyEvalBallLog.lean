import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Solutions.KSLogIntegral
import Solutions.PolyEliminationBackSub
import Solutions.PolyEvalArithmetic

set_option autoImplicit false

namespace PurePrivacy1694.PolyEval

open MeasureTheory Metric
open scoped ENNReal
open PolyComputable PolyRational

/-- Formula for the ball normalization of the even-dimensional lift in Lemma A.28. -/
theorem log_volume_closedBall_even (k : ℕ) (hk : 0 < k) :
    Real.log (volume (closedBall (0 : Cited.E (2 * k)) 1)).toReal =
      k * Real.log Real.pi - Real.log ((k.factorial : ℕ) : ℝ) := by
  have hdim : Module.finrank ℝ (Cited.E (2 * k)) = 2 * k := finrank_euclideanSpace_fin
  have : Nontrivial (Cited.E (2 * k)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  rw [InnerProductSpace.volume_closedBall_of_dim_even hdim]
  have hd : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hq : 0 ≤ Real.pi ^ k / (k.factorial : ℝ) := by positivity
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal hq, Real.log_div (by positivity) hd.ne', Real.log_pow]

/-- Decompose the logarithm of a factorial into logs of positive integer inputs. -/
theorem log_factorial_sum (k : ℕ) :
    Real.log ((k.factorial : ℕ) : ℝ) =
      ∑ i : Fin k, Real.log ((i : ℝ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log ((i : ℝ) + 1))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast
      (Nat.factorial_pos k).ne'), Finset.sum_range_succ, ih, Nat.cast_succ, add_comm]

/-- Given the estimates of `log π` and the individual factorial terms, form the ball-volume log. -/
def logBallEvenOfCenters (a : ℚ) (terms : List ℚ) : ℚ :=
  (terms.length : ℚ) * a - terms.sum

/-- Forming the ball-volume log uses polynomial bit time in the supplied estimates. -/
theorem poly_logBallEvenOfCenters :
    PolyComputable (citedCodec.prod (Codec.list citedCodec)) citedCodec
      (fun p => logBallEvenOfCenters p.1 p.2) := by
  have terms : PolyComputable (citedCodec.prod (Codec.list citedCodec))
      (Codec.list citedCodec) Prod.snd := snd
  have hn := poly_natRat.comp (list_length.comp terms)
  have hm := poly_rat_mul.comp (hn.pair fst)
  exact poly_rat_sub.comp (hm.pair (PolyElimination.poly_list_sumRat.comp terms))

/-- The signed sum of errors is bounded by the number of factors times the log errors. -/
theorem logBallEvenOfCenters_error (k : ℕ) (hk : 0 < k) (a : ℚ) (b : Fin k → ℚ)
    {eπ eb : ℝ} (hπ : |(a : ℝ) - Real.log Real.pi| ≤ eπ)
    (hb : ∀ i, |(b i : ℝ) - Real.log ((i : ℝ) + 1)| ≤ eb) :
    |(logBallEvenOfCenters a (List.ofFn b) : ℝ) -
        Real.log (volume (closedBall (0 : Cited.E (2 * k)) 1)).toReal| ≤
      (k : ℝ) * (eπ + eb) := by
  have hsum : |(∑ i : Fin k, (b i : ℝ)) - ∑ i : Fin k, Real.log ((i : ℝ) + 1)| ≤
      (k : ℝ) * eb := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin k, |(b i : ℝ) - Real.log ((i : ℝ) + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, eb := Finset.sum_le_sum (fun i _ => hb i)
      _ = _ := by simp [nsmul_eq_mul]
  rw [log_volume_closedBall_even k hk, log_factorial_sum, logBallEvenOfCenters,
    List.length_ofFn, List.sum_ofFn]
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum]
  have heq : (k : ℝ) * (a : ℝ) - (∑ i : Fin k, (b i : ℝ)) -
        ((k : ℝ) * Real.log Real.pi - ∑ i : Fin k, Real.log ((i : ℝ) + 1)) =
      (k : ℝ) * ((a : ℝ) - Real.log Real.pi) -
        ((∑ i : Fin k, (b i : ℝ)) - ∑ i : Fin k, Real.log ((i : ℝ) + 1)) := by ring
  rw [heq]
  calc
    _ ≤ |(k : ℝ) * ((a : ℝ) - Real.log Real.pi)| +
          |(∑ i : Fin k, (b i : ℝ)) - ∑ i : Fin k, Real.log ((i : ℝ) + 1)| :=
      abs_sub _ _
    _ ≤ (k : ℝ) * eπ + (k : ℝ) * eb := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ))]
      exact add_le_add (mul_le_mul_of_nonneg_left hπ (by positivity)) hsum
    _ = _ := (mul_add _ _ _).symm

end PurePrivacy1694.PolyEval
