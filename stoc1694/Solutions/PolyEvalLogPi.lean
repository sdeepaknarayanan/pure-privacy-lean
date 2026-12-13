import Solutions.PolyEvalLogCost
import Solutions.PolyEvalTrig

set_option autoImplicit false

/-! Logarithm of π for the two public normalizing factors in A.28. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational PolyEvalTrig

private theorem log_lipschitz_above_one {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| := by
  have step {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) :
      Real.log a - Real.log b ≤ a - b := by
    have hb0 : 0 < b := by linarith
    have ha0 := hb0.trans_le hab
    rw [← Real.log_div ha0.ne' hb0.ne']
    calc
      _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      _ = (a - b) / b := by field_simp
      _ ≤ _ := div_le_self (sub_nonneg.mpr hab) hb
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) h))]
    exact step hy h
  · rw [abs_sub_comm (Real.log x) (Real.log y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) h))]
    exact step hx h

/-- The logarithm of π, with a positive rational argument supplied to the log evaluator. -/
def logPiCenter (k : ℕ) : ℚ := (logBounds (k + 1) (max 1 (piApprox (k + 1)))).1

theorem logPiCenter_error (k : ℕ) :
    |(logPiCenter k : ℝ) - Real.log Real.pi| ≤ 1 / (2 : ℝ) ^ k := by
  let p := piApprox (k + 1)
  let u := max 1 p
  have hu : 1 ≤ u := le_max_left _ _
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hp : |(p : ℝ) - Real.pi| ≤ 1 / (2 : ℝ) ^ (k + 1) := by
    have e := (piApprox_spec (k + 1)).trans
      (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (Nat.le_succ _))
    simpa only [p, div_pow, one_pow] using e
  have hclip : |(u : ℝ) - Real.pi| ≤ |(p : ℝ) - Real.pi| := by
    simp only [u, Rat.cast_max, Rat.cast_one]
    rcases le_or_gt (p : ℝ) 1 with h | h
    · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr hπ),
        abs_of_nonpos (sub_nonpos.mpr (h.trans hπ))]
      linarith
    · rw [max_eq_right h.le]
  have hlog := (log_lipschitz_above_one (show (1 : ℝ) ≤ u by exact_mod_cast hu) hπ).trans
    (hclip.trans hp)
  have hcenter := logBounds_lower_error (k + 1) (show 0 < u by linarith)
  have e := (abs_sub_le (logPiCenter k : ℝ) (Real.log (u : ℝ)) (Real.log Real.pi)).trans
    (add_le_add hcenter hlog)
  have hsum : 1 / (2 : ℝ) ^ (k + 1) + 1 / (2 : ℝ) ^ (k + 1) = 1 / (2 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  rwa [hsum] at e

private theorem poly_maxOne : PolyComputable citedCodec citedCodec (fun x => max 1 x) := by
  have one : PolyComputable citedCodec citedCodec (fun _ => (1 : ℚ)) := const 1
  have cmp : PolyComputable citedCodec Codec.bool (fun x => decide ((1 : ℚ) ≤ x)) :=
    poly_rat_le.comp (one.pair id)
  exact (cond cmp id one).congr fun x => by
    by_cases h : (1 : ℚ) ≤ x
    · simp only [h, decide_true, cond_true, max_eq_right h]
    · simp only [h, decide_false, cond_false, max_eq_left (le_of_not_ge h)]

theorem poly_logPiCenter : PolyComputable Codec.bits citedCodec (fun w => logPiCenter w.length) := by
  obtain ⟨P, hP, eP⟩ := poly_piApprox
  obtain ⟨M, hM, eM⟩ := poly_maxOne
  obtain ⟨L, hL, eL⟩ := poly_logBounds
  refine ⟨fun w => bitFst (L (bitPair (true :: w) (M (P (true :: w))))),
    PolyBit.comp PolyBit.fst (PolyBit.comp hL (PolyBit.pair (PolyBit.cons true)
      (PolyBit.comp hM (PolyBit.comp hP (PolyBit.cons true))))), ?_⟩
  intro w
  change bitFst (L (bitPair (true :: w) (M (P (true :: w))))) =
    citedCodec.encode (logPiCenter w.length)
  have e := eP (true :: w)
  change P (true :: w) = citedCodec.encode (piApprox (w.length + 1)) at e
  rw [e, eM]
  let a := max 1 (piApprox (w.length + 1))
  have el := eL (true :: w, a)
  change L (bitPair (true :: w) (citedCodec.encode a)) =
    bitPair (citedCodec.encode (logBounds (w.length + 1) a).1)
      (citedCodec.encode (logBounds (w.length + 1) a).2) at el
  change bitFst (L (bitPair (true :: w) (citedCodec.encode a))) = _
  rw [el, bitFst_bitPair]
  all_goals rfl

end PurePrivacy1694.PolyEval
