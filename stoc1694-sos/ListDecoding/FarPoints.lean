module

public import ListDecoding.FiniteParameters
public import ListDecoding.SubsampleCertificates

/-!
# The recordwise replacement of far points

Evaluating the degree-t certificate in the direction of one of its own records
gives the dimension-free bound used by Appendix A.6.1.
-/

@[expose] public section

open Finset MvPolynomial
open scoped RealInnerProductSpace

namespace ListDecoding

theorem momentBound_record_pow_le {n d k : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} {i : Fin n} (hi : i ∈ I) (hB : 0 ≤ B) (hk : 0 < k)
    (h : MomentBound X I μ (2 * k) B) :
    ‖X i - μ‖ ^ (2 * k) ≤ (I.card : ℝ) * B := by
  let v := X i - μ
  obtain ⟨_, _, hcert⟩ := h
  have hEval := (hcert.isSumSq_of_empty.map (eval (fun j => v j))).nonneg
  have hv : eval (fun j => v j) (normPower d (2 * k)) = ‖v‖ ^ (2 * k) := by
    unfold normPower
    rw [show 2 * k / 2 = k by omega]
    simp only [map_pow, map_sum, eval_X, ← EuclideanSpace.real_norm_sq_eq, ← pow_mul]
  have hf (x : Vec d) : eval (fun j => v j) (direction x) = ⟪v, x⟫ := by
    simp only [direction, map_sum, map_mul, eval_C, eval_X, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
  have hM : eval (fun j => v j) (empiricalMoment X I μ (2 * k)) =
      (I.card : ℝ)⁻¹ * ∑ j ∈ I, ⟪v, X j - μ⟫ ^ (2 * k) := by
    simp only [empiricalMoment, map_mul, map_sum, eval_C, map_pow, hf]
  rw [map_sub, map_mul, eval_C, hv, hM] at hEval
  have hIc : (0 : ℝ) < I.card := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩)
  have hle : (∑ j ∈ I, ⟪v, X j - μ⟫ ^ (2 * k)) ≤ (I.card : ℝ) * (B * ‖v‖ ^ (2 * k)) := by
    rw [← div_le_iff₀' hIc, div_eq_inv_mul]
    exact sub_nonneg.mp hEval
  have hterm : ⟪v, X i - μ⟫ ^ (2 * k) ≤ ∑ j ∈ I, ⟪v, X j - μ⟫ ^ (2 * k) :=
    Finset.single_le_sum (f := fun j => ⟪v, X j - μ⟫ ^ (2 * k))
      (fun j _ => (even_two_mul k).pow_nonneg ⟪v, X j - μ⟫) hi
  by_cases hzero : ‖v‖ = 0
  · have hzero' : ‖X i - μ‖ = 0 := hzero
    rw [hzero', zero_pow (show 2 * k ≠ 0 by omega)]
    exact mul_nonneg (Nat.cast_nonneg _) hB
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    change ⟪v, v⟫ ^ (2 * k) ≤ _ at hterm
    rw [real_inner_self_eq_norm_sq, ← pow_mul,
      show 2 * (2 * k) = (2 * k) * 2 by omega, pow_mul, pow_two] at hterm
    change ‖v‖ ^ (2 * k) ≤ (I.card : ℝ) * B
    apply (mul_le_mul_iff_left₀ (pow_pos hpos (2 * k))).mp
    simpa only [mul_assoc] using hterm.trans hle

theorem clipPoint_eq_of_norm_le {d : ℕ} {R : ℚ} (x : QPoint d)
    (hx : ‖ofRat x‖ ≤ (R : ℝ)) : clipPoint R x = x := by
  apply ite_eq_left
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have he : (rationalNormSq x : ℝ) = ‖ofRat x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, rationalNormSq, List.sum_ofFn]
    push_cast
    rfl
  rw [← he] at hsq
  exact_mod_cast hsq

theorem empiricalMoment_eq_of_agreement {n d t : ℕ} {X Y : Data n d}
    {I : Finset (Fin n)} {μ : Vec d}
    (h : ∀ i ∈ I, X i = Y i) : empiricalMoment X I μ t = empiricalMoment Y I μ t := by
  unfold empiricalMoment
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

/-- Inlier records lie within the exact clipping radius chosen before running the sketch. -/
theorem record_norm_le_finiteFarBound {n d : ℕ} (p : Parameters) (hn : 0 < n)
    (ht : 2 ≤ p.t) (heven : Even p.t) {X : Data n d} {I : Finset (Fin n)} {μ : Vec d}
    {i : Fin n} (hi : i ∈ I) (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (h : MomentBound X I μ p.t ((p.t : ℝ) ^ (p.t / 2))) :
    ‖X i‖ ≤ (finiteFarBound p n : ℝ) := by
  have htp : 0 < p.t := by omega
  obtain ⟨k, hk⟩ := heven
  have htk : p.t = 2 * k := by omega
  have hk0 : 0 < k := by omega
  have hpow : ‖X i - μ‖ ^ p.t ≤ (I.card : ℝ) * (p.t : ℝ) ^ (p.t / 2) := by
    rw [htk]
    exact momentBound_record_pow_le hi (by positivity) hk0 (by simpa only [htk] using h)
  let r := ceilPowerRoot 2 (p.t : ℚ)
  let s := ceilPowerRoot p.t (n : ℚ)
  have hr : ((p.t : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
    exact_mod_cast (ceilPowerRoot_spec (by decide : 0 < 2)
      (show (0 : ℚ) < p.t by exact_mod_cast htp)).1
  have hs : (n : ℝ) ≤ (s : ℝ) ^ p.t := by
    exact_mod_cast (ceilPowerRoot_spec htp (show (0 : ℚ) < n by exact_mod_cast hn)).1
  have hic : (I.card : ℝ) ≤ n := by
    exact_mod_cast (show I.card ≤ n from by simpa using Finset.card_le_univ I)
  have hnpow : (p.t : ℝ) ^ (p.t / 2) ≤ (r : ℝ) ^ p.t := by
    rw [show p.t / 2 = k by omega, htk, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by simpa only [htk] using hr) _
  have hdist : ‖X i - μ‖ ≤ (r : ℝ) * s := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) htp.ne').mp
    rw [mul_pow]
    calc
      _ ≤ (I.card : ℝ) * (p.t : ℝ) ^ (p.t / 2) := hpow
      _ ≤ (s : ℝ) ^ p.t * (r : ℝ) ^ p.t := by
        exact mul_le_mul (hic.trans hs) hnpow (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  calc
    ‖X i‖ ≤ ‖X i - μ‖ + ‖μ‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub (X i) μ 0
    _ ≤ (r : ℝ) * s + p.R := add_le_add hdist hμ
    _ = _ := by
      unfold finiteFarBound
      push_cast
      exact add_comm _ _

set_option maxHeartbeats 1000000 in
/-- Clipping discards no inlier in either contamination model. -/
theorem inputMoments_clip_finiteFarBound {n d : ℕ} (p : Parameters) (hn : 0 < n)
    (ht : 2 ≤ p.t) (heven : Even p.t) {X : QData n d} {μ : Vec d}
    (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (h : InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ) :
    InputMoments p.model (inlierCount p.α n) p.t
      (fun i => ofRat (clipPoint (finiteFarBound p n) (X i))) μ := by
  cases hModel : p.model <;> simp only [InputMoments, hModel] at h ⊢
  · obtain ⟨I, hI, hcert⟩ := h
    have hkeep : ∀ i ∈ I, clipPoint (finiteFarBound p n) (X i) = X i := by
      intro i hi
      have hnorm := record_norm_le_finiteFarBound p hn ht heven
        (X := fun j => ofRat (X j)) (I := I) (i := i) hi hμ (hcert p.t (by simp))
      exact clipPoint_eq_of_norm_le _ hnorm
    refine ⟨I, hI, fun s hs => ?_⟩
    have he := empiricalMoment_eq_of_agreement (I := I) (μ := μ) (t := s)
      (X := fun j => ofRat (clipPoint (finiteFarBound p n) (X j)))
      (Y := fun j => ofRat (X j)) (fun i hi => congrArg ofRat (hkeep i hi))
    unfold MomentBound
    rw [he]
    exact hcert s hs
  · obtain ⟨Y, ⟨I, hI, hXY⟩, hcert⟩ := h
    refine ⟨Y, ⟨I, hI, ?_⟩, hcert⟩
    intro i hi
    have hy : ‖Y i‖ ≤ (finiteFarBound p n : ℝ) :=
      record_norm_le_finiteFarBound p hn ht heven (Finset.mem_univ i) hμ (hcert p.t (by simp))
    have he : ofRat (X i) = Y i := hXY i hi
    have hx : ‖ofRat (X i)‖ ≤ (finiteFarBound p n : ℝ) := he.symm ▸ hy
    change ofRat (clipPoint (finiteFarBound p n) (X i)) = Y i
    rw [clipPoint_eq_of_norm_le _ hx]
    exact he

end ListDecoding
