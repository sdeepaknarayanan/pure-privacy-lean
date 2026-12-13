import Solutions.PolyRationalEncoding
import Solutions.PolyEliminationBounds

set_option autoImplicit false

namespace PurePrivacy1694.PolyEvalRoot

open PolyComputable PolyRational Polynomial

private def fuelStep {α : Type} (f : α → α) (p : List Bool × α) : List Bool × α :=
  bif p.1.isEmpty then p else (p.1.tail, f p.2)

private theorem fuelStep_trace {α : Type} (f : α → α) (w : List Bool) (a : α) (j : ℕ) :
    (fuelStep f)^[j] (w, a) = (w.drop j, f^[min j w.length] a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : j < w.length
    · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), Function.iterate_succ_apply']
      have he : (w.drop j).isEmpty = false := congrArg List.isEmpty (List.drop_eq_getElem_cons h)
      simp [fuelStep, he, List.tail_drop]
    · have h' : w.length ≤ j := by omega
      rw [min_eq_right h', min_eq_right (h'.trans (Nat.le_succ _)),
        List.drop_eq_nil_iff.mpr h', List.drop_eq_nil_iff.mpr (h'.trans (Nat.le_succ _))]
      simp [fuelStep]

/-- Iterate a map a unary number of times when all prefix outputs fit a given polynomial
encoding bound. -/
theorem poly_fuelRun {α : Type} {c : Codec α} {f : α → α}
    (hf : PolyComputable c c f) (q : Polynomial ℕ)
    (hbound : ∀ (w : List Bool) (a : α) (j : ℕ), j ≤ w.length →
      (c.encode (f^[j] a)).length ≤ q.eval ((Codec.bits.prod c).encode (w, a)).length) :
    PolyComputable (Codec.bits.prod c) c (fun p => f^[p.1.length] p.2) := by
  let C := Codec.bits.prod c
  have hs : PolyComputable C C (fuelStep f) :=
    cond (bits_isEmpty.comp fst) id ((bits_tail.comp fst).pair (hf.comp snd))
  have hrun : PolyComputable C C (fun p => ([], f^[p.1.length] p.2)) :=
    iterate_fixed hs X (2 * X + q + 1) (fun ⟨w, a⟩ => by
      have hw : w.length ≤ (C.encode (w, a)).length := by
        simp only [C, Codec.prod_encode_length, Codec.bits_encode]
        omega
      refine ⟨w.length, by simpa using hw, ?_, rfl, ?_⟩
      · simp [fuelStep_trace]
      · intro j hj
        have hb := hbound w a j hj
        have hd : (w.drop j).length ≤ w.length := by simp [List.length_drop]
        rw [fuelStep_trace, min_eq_left hj]
        simp only [C, Codec.prod_encode_length, Codec.bits_encode] at *
        simp only [eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
        omega)
  exact snd.comp hrun

/-- Binary size of reduced rational powers grows linearly in the exponent. -/
theorem ratHeight_pow (a : ℚ) (d : ℕ) :
    Elim.ratHeight (a ^ d) ≤ Elim.ratHeight a * d + 1 := by
  induction d with
  | zero => norm_num [Elim.ratHeight]
  | succ d ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Elim.ratHeight_mul _ _).trans (by omega)

private abbrev powerCodec := citedCodec.prod citedCodec

private def powerStep (p : ℚ × ℚ) : ℚ × ℚ := (p.1, p.2 * p.1)

private theorem poly_powerStep : PolyComputable powerCodec powerCodec powerStep :=
  fst.pair (poly_rat_mul.comp (snd.pair fst))

private theorem powerStep_trace (b a : ℚ) (j : ℕ) :
    powerStep^[j] (b, a) = (b, a * b ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    exact congrArg (Prod.mk b) (mul_assoc a (b ^ j) b)

private theorem powerLength (w : List Bool) (a : ℚ × ℚ) (j : ℕ) (hj : j ≤ w.length) :
    (powerCodec.encode (powerStep^[j] a)).length ≤
      (10 + 6 * X + 4 * X ^ 2 : Polynomial ℕ).eval
        ((Codec.bits.prod powerCodec).encode (w, a)).length := by
  obtain ⟨b, a⟩ := a
  let L := ((Codec.bits.prod powerCodec).encode (w, b, a)).length
  have hL : 2 * w.length + 1 + (2 * (citedCodec.encode b).length + 1 +
      (citedCodec.encode a).length) = L := by
    simp only [L, powerCodec, Codec.prod_encode_length, Codec.bits_encode]
  have ha : Elim.ratHeight a ≤ L := by
    apply (Elim.ratHeight_le_ratSize a).trans
    simp only [PolyRational.citedCodec_length] at hL
    dsimp only [Elim.ratSize]
    omega
  have hb : Elim.ratHeight b ≤ L := by
    apply (Elim.ratHeight_le_ratSize b).trans
    simp only [PolyRational.citedCodec_length] at hL
    dsimp only [Elim.ratSize]
    omega
  have hjL : j ≤ L := by omega
  have hp := (Elim.ratHeight_mul a (b ^ j)).trans
    (Nat.add_le_add ha ((ratHeight_pow b j).trans
      (Nat.add_le_add_right (Nat.mul_le_mul hb hjL) 1)))
  have hq := (Elim.ratSize_le_two_ratHeight (a * b ^ j)).trans (Nat.mul_le_mul_left 2 hp)
  have hlen : (citedCodec.encode (a * b ^ j)).length ≤ 3 + 4 * (L + (L * L + 1)) := by
    rw [PolyRational.citedCodec_length]
    unfold Elim.ratSize at hq
    omega
  rw [powerStep_trace]
  change (powerCodec.encode (b, a * b ^ j)).length ≤ _
  simp only [Codec.prod_encode_length, Codec.bits_encode, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  rw [hL]
  rw [pow_two]
  omega

/-- Exact rational exponentiation with exponent supplied as a unary word. -/
theorem poly_ratPowUnary :
    PolyComputable (Codec.bits.prod citedCodec) citedCodec
      (fun p : List Bool × ℚ => p.2 ^ p.1.length) := by
  have h := poly_fuelRun poly_powerStep (10 + 6 * X + 4 * X ^ 2) powerLength
  exact (snd.comp (h.comp (fst.pair (snd.pair (const (1 : ℚ)))))).congr fun p => by
    change (powerStep^[p.1.length] (p.2, 1)).2 = _
    rw [powerStep_trace, one_mul]

end PurePrivacy1694.PolyEvalRoot
