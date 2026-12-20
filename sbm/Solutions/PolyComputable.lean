import Mathlib
import Solutions.PolyBit

set_option autoImplicit false

/-!
# Polynomial bit-time computation on typed data

This file is the first layer of a library for proving that concrete finite-bit algorithms are
polynomial bit-time in the sense of `PolyBit` (`Solutions/PolyBit.lean`). The second layer,
`Solutions/PolyNat.lean`, adds binary natural numbers and lists.

## Contents

* `PolyBit.length_le`: every `PolyBit` function has polynomially bounded output length.
* `PolyBit.unaryAppend`, `PolyBit.unaryMul`, `PolyBit.unaryPoly`: unary arithmetic; the value
  of any polynomial at the input length can be written in unary.
* `PolyBit.iterBounded`: bounded iteration that needs the length bound only along the
  trajectory of the actual input, not on every string as `PolyBit.iter` does.
* `Codec` and `PolyComputable`: typed functions computed on encodings by `PolyBit` functions,
  closed under identity, composition, constants, pairs, projections and Boolean case
  distinction (`PolyComputable.cond`).
* Typed iteration: `PolyComputable.iterate` (a polynomial number of rounds),
  `PolyComputable.iterate_until` (a step that is the identity once a done flag holds), and
  `PolyComputable.iterate_fixed` (run to a fixed point).
* `Codec.bool`, `Codec.bits` and their basic operations.

## Design

Compiled functions are ordinary Lean functions built from the base functions of `PolyBit`
(with `bitBranch` for `PolyBit.cases`), and their input-output behaviour is proved in separate
lemmas. Every iteration takes its number of rounds from the length of the iterated string,
and every step is a no-op once its work is done, so extra rounds are harmless.

`PolyBit.iter` requires the length bound for every input string, including strings that are
not encodings, where a compiled typed step is unspecified and may blow up. This is handled
once, in `PolyBit.iterBounded`, by a counter and a clamp. The iterated state is
`bitPair C (bitPair B x)`, with a unary counter `C` of `p(|w|)` bits, a unary budget `B` of
`q(|w|)` bits, and the current string `x`. A round with a nonempty counter removes one counter
bit and replaces `x` by `step x`, or by `[]` if `step x` is longer than `B`. A round with an
empty counter does nothing. On every string `s`, every iterate has length at most `5|s| + 2`,
so `PolyBit.iter` applies; along a trajectory obeying the bound, the clamp never fires.

Nested tuples must be right-associated, `α × (β × γ)`, since `bitPair x y` has length
`2|x| + 1 + |y|`; nesting in the first component doubles lengths.
-/

namespace PurePrivacy1694

open Polynomial

/-! ## Polynomials over `ℕ` and lengths -/

/-- Evaluation of a polynomial with natural coefficients is monotone. -/
theorem polyEval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [eval_add]; exact Nat.add_le_add hp hq
  | monomial n c _ =>
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- The two projections of a bit string together are no longer than the string. -/
theorem bitFst_bitSnd_length (w : List Bool) :
    2 * (bitFst w).length + (bitSnd w).length ≤ w.length := by
  simp only [bitFst, bitSnd, List.length_take, List.length_drop]
  omega

/-- The first projection is no longer than the string. -/
theorem bitFst_length_le (w : List Bool) : (bitFst w).length ≤ w.length := by
  have := bitFst_bitSnd_length w; omega

/-- The second projection is no longer than the string. -/
theorem bitSnd_length_le (w : List Bool) : (bitSnd w).length ≤ w.length := by
  have := bitFst_bitSnd_length w; omega

/-- Every polynomial bit-time function has polynomially bounded output length. -/
theorem PolyBit.length_le {f : List Bool → List Bool} (h : PolyBit f) :
    ∃ p : Polynomial ℕ, ∀ w, (f w).length ≤ p.eval w.length := by
  induction h with
  | id => exact ⟨X, fun w => by simp⟩
  | const c => exact ⟨C c.length, fun w => by simp⟩
  | cons b => exact ⟨X + 1, fun w => by simp⟩
  | tail => exact ⟨X, fun w => by simp⟩
  | fst => exact ⟨X, fun w => by simpa using bitFst_length_le w⟩
  | snd => exact ⟨X, fun w => by simpa using bitSnd_length_le w⟩
  | pair _ _ ihf ihg =>
    obtain ⟨pf, hpf⟩ := ihf
    obtain ⟨pg, hpg⟩ := ihg
    refine ⟨2 * pf + 1 + pg, fun w => ?_⟩
    have h1 := hpf w
    have h2 := hpg w
    simp only [bitPair_length, eval_add, eval_mul, eval_one, eval_ofNat]
    omega
  | @comp f g _ _ ihf ihg =>
    obtain ⟨pf, hpf⟩ := ihf
    obtain ⟨pg, hpg⟩ := ihg
    exact ⟨pf.comp pg, fun w => by
      rw [eval_comp]; exact (hpf (g w)).trans (polyEval_mono pf (hpg w))⟩
  | @cases c f₀ f₁ f₂ _ _ _ _ _ ih₀ ih₁ ih₂ =>
    obtain ⟨p₀, hp₀⟩ := ih₀
    obtain ⟨p₁, hp₁⟩ := ih₁
    obtain ⟨p₂, hp₂⟩ := ih₂
    refine ⟨p₀ + p₁ + p₂, fun w => ?_⟩
    have h0 := hp₀ w
    have h1 := hp₁ w
    have h2 := hp₂ w
    simp only [eval_add]
    split <;> omega
  | iter p q _ hb _ => exact ⟨q, fun w => hb w _ le_rfl⟩

/-! ## Untyped helpers -/

/-- `PolyBit` is invariant under pointwise equality of functions. -/
theorem PolyBit.congr {f g : List Bool → List Bool} (hf : PolyBit f) (h : ∀ w, f w = g w) :
    PolyBit g := by
  have : f = g := funext h
  exact this ▸ hf

/-- Three-way case distinction on the head of `c w`, in the shape of `PolyBit.cases`. -/
def bitBranch (c f₀ f₁ f₂ : List Bool → List Bool) (w : List Bool) : List Bool :=
  match c w with
  | [] => f₀ w
  | false :: _ => f₁ w
  | true :: _ => f₂ w

/-- `bitBranch` preserves polynomial bit-time. -/
theorem PolyBit.bitBranch {c f₀ f₁ f₂ : List Bool → List Bool} (hc : PolyBit c)
    (h₀ : PolyBit f₀) (h₁ : PolyBit f₁) (h₂ : PolyBit f₂) :
    PolyBit (PurePrivacy1694.bitBranch c f₀ f₁ f₂) :=
  PolyBit.cases hc h₀ h₁ h₂

/-- `bitBranch` with equal second and third branches on a nonempty test string. -/
theorem bitBranch_same {c f₀ f : List Bool → List Bool} {w : List Bool} (h : c w ≠ []) :
    bitBranch c f₀ f f w = f w := by
  unfold bitBranch
  split <;> simp_all

/-- `bitBranch` on an empty test string. -/
theorem bitBranch_nil {c f₀ f₁ f₂ : List Bool → List Bool} {w : List Bool} (h : c w = []) :
    bitBranch c f₀ f₁ f₂ w = f₀ w := by
  simp [bitBranch, h]

/-- `bitBranch` on a test string starting with `false`. -/
theorem bitBranch_false {c f₀ f₁ f₂ : List Bool → List Bool} {w l : List Bool}
    (h : c w = false :: l) : bitBranch c f₀ f₁ f₂ w = f₁ w := by
  simp [bitBranch, h]

/-- `bitBranch` on a test string starting with `true`. -/
theorem bitBranch_true {c f₀ f₁ f₂ : List Bool → List Bool} {w l : List Bool}
    (h : c w = true :: l) : bitBranch c f₀ f₁ f₂ w = f₂ w := by
  simp [bitBranch, h]

/-- A quantity that never increases under a step never increases under its iterates. -/
theorem iterate_potential_le {α : Type*} {step : α → α} (Φ : α → ℕ)
    (hΦ : ∀ t, Φ (step t) ≤ Φ t) (k : ℕ) (w : α) : Φ (step^[k] w) ≤ Φ w := by
  induction k generalizing w with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (hΦ w)

/-- Iteration for as many rounds as the length of the input, when a potential that
dominates the length never increases and is polynomial in the length. -/
private theorem PolyBit.iterLen_potential {step : List Bool → List Bool} (hs : PolyBit step)
    (r : Polynomial ℕ) (Φ : List Bool → ℕ) (h1 : ∀ t, t.length ≤ Φ t)
    (h2 : ∀ t, Φ (step t) ≤ Φ t) (h3 : ∀ t, Φ t ≤ r.eval t.length) :
    PolyBit (fun w => step^[w.length] w) := by
  have h := PolyBit.iter X r hs (fun w k _ =>
    (h1 _).trans ((iterate_potential_le Φ h2 k w).trans (h3 w)))
  exact h.congr (fun w => by simp)

/-- Iteration for as many rounds as the length of the input, for a step that never
increases the length. -/
private theorem PolyBit.iterLen {step : List Bool → List Bool} (hs : PolyBit step)
    (h : ∀ t, (step t).length ≤ t.length) : PolyBit (fun w => step^[w.length] w) :=
  hs.iterLen_potential X List.length (fun _ => le_rfl) h (fun _ => by simp)

/-- Once a fixed point is reached, further rounds change nothing. -/
theorem iterate_eq_of_fixed {α : Type*} {f : α → α} {x y : α} {n m : ℕ} (hn : n ≤ m)
    (hx : f^[n] x = y) (hy : f y = y) : f^[m] x = y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Function.iterate_add_apply, hx, Function.iterate_fixed hy]

/-! ### Unary append -/

private def mvStep : List Bool → List Bool :=
  bitBranch bitFst (fun t => t) (fun t => bitPair (bitFst t).tail (true :: bitSnd t))
    (fun t => bitPair (bitFst t).tail (true :: bitSnd t))

private theorem mvStep_polyBit : PolyBit mvStep :=
  PolyBit.bitBranch PolyBit.fst PolyBit.id
    (PolyBit.pair (PolyBit.comp PolyBit.tail PolyBit.fst)
      (PolyBit.comp (PolyBit.cons true) PolyBit.snd))
    (PolyBit.pair (PolyBit.comp PolyBit.tail PolyBit.fst)
      (PolyBit.comp (PolyBit.cons true) PolyBit.snd))

private theorem mvStep_length (t : List Bool) : (mvStep t).length ≤ t.length := by
  have hk := bitFst_bitSnd_length t
  unfold mvStep
  rcases h : bitFst t with _ | ⟨b, l⟩
  · rw [bitBranch_nil h]
  · cases b
    · rw [bitBranch_false h]; simp only [bitPair_length, List.length_tail, List.length_cons, h] at hk ⊢
      omega
    · rw [bitBranch_true h]; simp only [bitPair_length, List.length_tail, List.length_cons, h] at hk ⊢
      omega

private theorem mvStep_cons (b : Bool) (u v : List Bool) :
    mvStep (bitPair (b :: u) v) = bitPair u (true :: v) := by
  unfold mvStep
  cases b
  · rw [bitBranch_false (bitFst_bitPair _ _)]; simp
  · rw [bitBranch_true (bitFst_bitPair _ _)]; simp

private theorem mvStep_nil (v : List Bool) : mvStep (bitPair [] v) = bitPair [] v := by
  unfold mvStep
  rw [bitBranch_nil (bitFst_bitPair _ _)]

private theorem mvStep_iterate (u v : List Bool) :
    mvStep^[u.length] (bitPair u v) = bitPair [] (List.replicate u.length true ++ v) := by
  induction u generalizing v with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons, Function.iterate_succ_apply, mvStep_cons, ih]
    simp [List.replicate_succ']

private def mvIter (w : List Bool) : List Bool := mvStep^[w.length] w

private theorem mvIter_polyBit : PolyBit mvIter :=
  PolyBit.iterLen mvStep_polyBit mvStep_length

private theorem mvIter_bitPair (u v : List Bool) :
    mvIter (bitPair u v) = bitPair [] (List.replicate u.length true ++ v) :=
  iterate_eq_of_fixed (by rw [bitPair_length]; omega) (mvStep_iterate u v) (mvStep_nil _)

/-- Unary append: the length of `f w` in unary, followed by `g w`. -/
theorem PolyBit.unaryAppend {f g : List Bool → List Bool} (hf : PolyBit f) (hg : PolyBit g) :
    PolyBit (fun w => List.replicate (f w).length true ++ g w) :=
  (PolyBit.comp PolyBit.snd (PolyBit.comp mvIter_polyBit (PolyBit.pair hf hg))).congr
    (fun w => by simp [mvIter_bitPair])

/-! ### Unary multiplication -/

private def umStep : List Bool → List Bool :=
  bitBranch bitFst (fun t => t)
    (fun t => bitPair (bitFst t).tail (bitPair (bitFst (bitSnd t))
      (List.replicate (bitFst (bitSnd t)).length true ++ bitSnd (bitSnd t))))
    (fun t => bitPair (bitFst t).tail (bitPair (bitFst (bitSnd t))
      (List.replicate (bitFst (bitSnd t)).length true ++ bitSnd (bitSnd t))))

private theorem umStep_polyBit : PolyBit umStep := by
  have hw : PolyBit (fun t => bitPair (bitFst t).tail (bitPair (bitFst (bitSnd t))
      (List.replicate (bitFst (bitSnd t)).length true ++ bitSnd (bitSnd t)))) :=
    PolyBit.pair (PolyBit.comp PolyBit.tail PolyBit.fst)
      (PolyBit.pair (PolyBit.comp PolyBit.fst PolyBit.snd)
        (PolyBit.unaryAppend (PolyBit.comp PolyBit.fst PolyBit.snd)
          (PolyBit.comp PolyBit.snd PolyBit.snd)))
  exact PolyBit.bitBranch PolyBit.fst PolyBit.id hw hw

private def umPot (t : List Bool) : ℕ := t.length + (bitFst t).length * (bitFst (bitSnd t)).length

private theorem umStep_pot (t : List Bool) : umPot (umStep t) ≤ umPot t := by
  have hk := bitFst_bitSnd_length t
  have hk' := bitFst_bitSnd_length (bitSnd t)
  unfold umStep
  rcases h : bitFst t with _ | ⟨b, l⟩
  · rw [bitBranch_nil h]
  · have key : umPot (bitPair (bitFst t).tail (bitPair (bitFst (bitSnd t))
        (List.replicate (bitFst (bitSnd t)).length true ++ bitSnd (bitSnd t)))) ≤ umPot t := by
      simp only [umPot, bitFst_bitPair, bitSnd_bitPair, bitPair_length, List.length_append,
        List.length_replicate, List.length_tail, h, List.length_cons, Nat.add_sub_cancel,
        add_one_mul] at hk ⊢
      omega
    cases b
    · rw [bitBranch_false h]; exact key
    · rw [bitBranch_true h]; exact key

private theorem umPot_le (t : List Bool) : umPot t ≤ (X + X ^ 2 : Polynomial ℕ).eval t.length := by
  have h1 := bitFst_length_le t
  have h2 := (bitFst_length_le (bitSnd t)).trans (bitSnd_length_le t)
  simp only [umPot, eval_add, eval_X, eval_pow]
  nlinarith

private theorem umStep_iterate (u v a : List Bool) :
    umStep^[u.length] (bitPair u (bitPair v a)) =
      bitPair [] (bitPair v (List.replicate (u.length * v.length) true ++ a)) := by
  induction u generalizing a with
  | nil => simp
  | cons b u ih =>
    have hs : umStep (bitPair (b :: u) (bitPair v a)) =
        bitPair u (bitPair v (List.replicate v.length true ++ a)) := by
      unfold umStep
      cases b
      · rw [bitBranch_false (bitFst_bitPair _ _)]; simp
      · rw [bitBranch_true (bitFst_bitPair _ _)]; simp
    rw [List.length_cons, Function.iterate_succ_apply, hs, ih, ← List.append_assoc,
      List.replicate_append_replicate, add_one_mul]

private def umIter (w : List Bool) : List Bool := umStep^[w.length] w

private theorem umIter_polyBit : PolyBit umIter :=
  umStep_polyBit.iterLen_potential _ umPot (fun t => by simp [umPot]) umStep_pot umPot_le

private theorem umIter_bitPair (u v : List Bool) :
    umIter (bitPair u (bitPair v [])) =
      bitPair [] (bitPair v (List.replicate (u.length * v.length) true)) := by
  have := iterate_eq_of_fixed (f := umStep) (m := (bitPair u (bitPair v [])).length)
    (by rw [bitPair_length]; omega) (umStep_iterate u v [])
    (by unfold umStep; rw [bitBranch_nil (bitFst_bitPair _ _)])
  simpa only [umIter, List.append_nil] using this

/-- Unary multiplication of the lengths of `f w` and `g w`. -/
theorem PolyBit.unaryMul {f g : List Bool → List Bool} (hf : PolyBit f) (hg : PolyBit g) :
    PolyBit (fun w => List.replicate ((f w).length * (g w).length) true) :=
  (PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd (PolyBit.comp umIter_polyBit
    (PolyBit.pair hf (PolyBit.pair hg (PolyBit.const [])))))).congr
    (fun w => by simp [umIter_bitPair])

/-- The value of a polynomial at the input length, written in unary, is polynomial bit-time. -/
theorem PolyBit.unaryPoly (p : Polynomial ℕ) :
    PolyBit (fun w => List.replicate (p.eval w.length) true) := by
  induction p using Polynomial.induction_on with
  | C a => exact (PolyBit.const (List.replicate a true)).congr (fun w => by simp)
  | add p q hp hq =>
    exact (PolyBit.unaryAppend hp hq).congr (fun w => by simp)
  | monomial n a ih =>
    exact (PolyBit.unaryMul ih PolyBit.id).congr (fun w => by
      simp [pow_succ, mul_assoc])

/-! ### Length comparison and clamping -/

private def cmpWork (t : List Bool) : List Bool := bitPair (bitFst t).tail (bitSnd t).tail

private def cmpStep : List Bool → List Bool :=
  bitBranch bitFst (fun t => t) (bitBranch bitSnd (fun t => t) cmpWork cmpWork)
    (bitBranch bitSnd (fun t => t) cmpWork cmpWork)

private theorem cmpStep_polyBit : PolyBit cmpStep := by
  have hw : PolyBit cmpWork :=
    PolyBit.pair (PolyBit.comp PolyBit.tail PolyBit.fst) (PolyBit.comp PolyBit.tail PolyBit.snd)
  have hi : PolyBit (bitBranch bitSnd (fun t => t) cmpWork cmpWork) :=
    PolyBit.bitBranch PolyBit.snd PolyBit.id hw hw
  exact PolyBit.bitBranch PolyBit.fst PolyBit.id hi hi

private theorem cmpStep_eq (t : List Bool) :
    cmpStep t = if bitFst t = [] ∨ bitSnd t = [] then t else cmpWork t := by
  unfold cmpStep
  by_cases h1 : bitFst t = []
  · rw [bitBranch_nil h1, if_pos (Or.inl h1)]
  · rw [bitBranch_same h1]
    by_cases h2 : bitSnd t = []
    · rw [bitBranch_nil h2, if_pos (Or.inr h2)]
    · rw [bitBranch_same h2, if_neg (by tauto)]

private theorem cmpStep_length (t : List Bool) : (cmpStep t).length ≤ t.length := by
  rw [cmpStep_eq]
  split_ifs with h
  · exact le_rfl
  · simp only [not_or] at h
    have hk := bitFst_bitSnd_length t
    have h1 := List.length_pos_iff.mpr h.1
    have h2 := List.length_pos_iff.mpr h.2
    simp only [cmpWork, bitPair_length, List.length_tail]
    omega

private theorem cmpStep_iterate (B y : List Bool) (n : ℕ) (hn : B.length ≤ n) :
    bitSnd (cmpStep^[n] (bitPair B y)) = y.drop B.length := by
  induction B generalizing y n with
  | nil =>
    rw [Function.iterate_fixed (by rw [cmpStep_eq, if_pos (by simp)])]
    simp
  | cons b B ih =>
    cases y with
    | nil =>
      rw [Function.iterate_fixed (by rw [cmpStep_eq, if_pos (by simp)])]
      simp
    | cons c y =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [Function.iterate_succ_apply, cmpStep_eq, if_neg (by simp)]
      simp only [cmpWork, bitFst_bitPair, bitSnd_bitPair, List.tail_cons]
      rw [ih y m (by simpa using hn)]
      simp

private def cmpIter (w : List Bool) : List Bool := cmpStep^[w.length] w

private theorem cmpIter_polyBit : PolyBit cmpIter := PolyBit.iterLen cmpStep_polyBit cmpStep_length

private theorem cmpIter_snd (B y : List Bool) :
    bitSnd (cmpIter (bitPair B y)) = y.drop B.length :=
  cmpStep_iterate B y _ (by rw [bitPair_length]; omega)

private def cmpTest (F G : List Bool → List Bool) (w : List Bool) : List Bool :=
  bitSnd (cmpIter (bitPair (F w) (G w)))

/-- `clampWith F G w` is `G w` when `G w` is no longer than `F w`, and short otherwise. -/
private def clampWith (F G : List Bool → List Bool) : List Bool → List Bool :=
  bitBranch (cmpTest F G) G (fun _ => []) (fun _ => [])

private theorem clampWith_polyBit {F G : List Bool → List Bool} (hF : PolyBit F)
    (hG : PolyBit G) : PolyBit (clampWith F G) := by
  have ht : PolyBit (cmpTest F G) := by
    unfold cmpTest
    exact PolyBit.comp PolyBit.snd (PolyBit.comp cmpIter_polyBit (PolyBit.pair hF hG))
  exact PolyBit.bitBranch ht hG (PolyBit.const []) (PolyBit.const [])

private theorem clampWith_eq {F G : List Bool → List Bool} {w : List Bool}
    (h : (G w).length ≤ (F w).length) : clampWith F G w = G w := by
  unfold clampWith
  rw [bitBranch_nil]
  rw [cmpTest, cmpIter_snd]
  exact List.drop_eq_nil_of_le h

private theorem clampWith_length (F G : List Bool → List Bool) (w : List Bool) :
    (clampWith F G w).length ≤ (F w).length := by
  unfold clampWith
  rcases hc : cmpTest F G w with _ | ⟨b, l⟩
  · rw [bitBranch_nil hc]
    rw [cmpTest, cmpIter_snd] at hc
    exact List.drop_eq_nil_iff.mp hc
  · cases b
    · rw [bitBranch_false hc]; simp
    · rw [bitBranch_true hc]; simp

/-! ### Bounded iteration with a counter and a clamp

The state is `bitPair C (bitPair B x)`. The counter `C` is a unary string that loses one bit
per round, the budget `B` is a fixed unary string, and `x` is the current string. A round with
a nonempty counter replaces `x` by the step applied to `x`, clamped to the length of `B`.
A round with an empty counter does nothing. -/

private def mainWork (step : List Bool → List Bool) (t : List Bool) : List Bool :=
  bitPair (bitFst t).tail (bitPair (bitFst (bitSnd t))
    (clampWith (fun t => bitFst (bitSnd t)) (fun t => step (bitSnd (bitSnd t))) t))

private def mainStep (step : List Bool → List Bool) : List Bool → List Bool :=
  bitBranch bitFst (fun t => t) (fun t => t) (mainWork step)

private theorem mainStep_polyBit {step : List Bool → List Bool} (hs : PolyBit step) :
    PolyBit (mainStep step) :=
  PolyBit.bitBranch PolyBit.fst PolyBit.id PolyBit.id
    (PolyBit.pair (PolyBit.comp PolyBit.tail PolyBit.fst)
      (PolyBit.pair (PolyBit.comp PolyBit.fst PolyBit.snd)
        (clampWith_polyBit (PolyBit.comp PolyBit.fst PolyBit.snd)
          (PolyBit.comp hs (PolyBit.comp PolyBit.snd PolyBit.snd)))))

private def mainPot (t : List Bool) : ℕ :=
  max t.length (2 * (bitFst t).length + 3 * (bitFst (bitSnd t)).length + 2)

private theorem mainStep_pot (step : List Bool → List Bool) (t : List Bool) :
    mainPot (mainStep step t) ≤ mainPot t := by
  unfold mainStep
  rcases h : bitFst t with _ | ⟨b, l⟩
  · rw [bitBranch_nil h]
  · cases b
    · rw [bitBranch_false h]
    · rw [bitBranch_true h]
      have hc := clampWith_length (fun t => bitFst (bitSnd t))
        (fun t => step (bitSnd (bitSnd t))) t
      simp only [mainPot, mainWork, bitFst_bitPair, bitSnd_bitPair, bitPair_length, h,
        List.length_tail, List.length_cons] at hc ⊢
      omega

private theorem mainPot_le (t : List Bool) :
    mainPot t ≤ (5 * X + 2 : Polynomial ℕ).eval t.length := by
  have h1 := bitFst_length_le t
  have h2 := (bitFst_length_le (bitSnd t)).trans (bitSnd_length_le t)
  simp only [mainPot, eval_add, eval_mul, eval_X, eval_ofNat]
  omega

private def mainIter (step : List Bool → List Bool) (w : List Bool) : List Bool :=
  (mainStep step)^[w.length] w

private theorem mainIter_polyBit {step : List Bool → List Bool} (hs : PolyBit step) :
    PolyBit (mainIter step) :=
  (mainStep_polyBit hs).iterLen_potential _ mainPot (fun _ => le_max_left _ _)
    (mainStep_pot step) mainPot_le

/-- Bounded iteration that needs the length bound only along the trajectory of the given
input. This removes the requirement of `PolyBit.iter` that the bound hold for every string. -/
theorem PolyBit.iterBounded {step : List Bool → List Bool} (hs : PolyBit step)
    (p q : Polynomial ℕ) :
    ∃ F : List Bool → List Bool, PolyBit F ∧ ∀ w,
      (∀ k ≤ p.eval w.length, (step^[k] w).length ≤ q.eval w.length) →
        F w = step^[p.eval w.length] w := by
  refine ⟨fun w => bitSnd (bitSnd (mainIter step (bitPair (List.replicate (p.eval w.length) true)
    (bitPair (List.replicate (q.eval w.length) true) w)))), ?_, ?_⟩
  · exact PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd (PolyBit.comp (mainIter_polyBit hs)
      (PolyBit.pair (PolyBit.unaryPoly p) (PolyBit.pair (PolyBit.unaryPoly q) PolyBit.id))))
  · intro w hw
    beta_reduce
    generalize hP : p.eval w.length = P at hw ⊢
    generalize hQ : q.eval w.length = Q at hw ⊢
    have key : ∀ k ≤ P, (mainStep step)^[k]
        (bitPair (List.replicate P true) (bitPair (List.replicate Q true) w)) =
        bitPair (List.replicate (P - k) true) (bitPair (List.replicate Q true) (step^[k] w)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (by omega)]
        obtain ⟨m, hm⟩ : ∃ m, P - k = m + 1 := ⟨P - k - 1, by omega⟩
        rw [hm, List.replicate_succ]
        unfold mainStep
        rw [bitBranch_true (bitFst_bitPair _ _)]
        simp only [mainWork, bitFst_bitPair, bitSnd_bitPair, List.tail_cons]
        rw [clampWith_eq]
        · simp only [bitSnd_bitPair]
          rw [show P - (k + 1) = m by omega, Function.iterate_succ_apply']
        · simp only [bitFst_bitPair, bitSnd_bitPair, List.length_replicate]
          rw [← Function.iterate_succ_apply' step]
          exact hw (k + 1) hk
    have hfix : mainStep step (bitPair [] (bitPair (List.replicate Q true) (step^[P] w))) =
        bitPair [] (bitPair (List.replicate Q true) (step^[P] w)) := by
      unfold mainStep
      rw [bitBranch_nil (bitFst_bitPair _ _)]
    have hP := key P le_rfl
    rw [Nat.sub_self, List.replicate_zero] at hP
    unfold mainIter
    rw [iterate_eq_of_fixed _ hP hfix]
    · simp
    · simp only [bitPair_length, List.length_replicate]
      omega

/-! ### Checks on small inputs -/

#guard mvIter (bitPair [true, false] [true]) = bitPair [] [true, true, true]
#guard umIter (bitPair [true, true] (bitPair [false, false, true] [])) =
  bitPair [] (bitPair [false, false, true] (List.replicate 6 true))
#guard bitSnd (cmpIter (bitPair [true, true] [false, true, true])) = [true]
#guard clampWith bitFst bitSnd (bitPair [true] [false, true]) = []
#guard clampWith bitFst bitSnd (bitPair [true, true] [false, true]) = [false, true]
-- three counted rounds of `cons true` within a budget of four bits
#guard bitSnd (bitSnd (mainIter (fun w => true :: w)
  (bitPair (List.replicate 3 true) (bitPair (List.replicate 4 true) [false])))) =
  [true, true, true, false]
-- with a budget of two bits the clamp fires in the second round
#guard bitSnd (bitSnd (mainIter (fun w => true :: w)
  (bitPair (List.replicate 3 true) (bitPair (List.replicate 2 true) [false])))) = [true]

/-! ## The typed layer -/

/-- A binary encoding of a type, together with a decoder that inverts it. -/
structure Codec (α : Type*) where
  /-- The encoding of a value as a bit string. -/
  encode : α → List Bool
  /-- A decoder, defined on every bit string. -/
  decode : List Bool → α
  /-- Decoding inverts encoding. -/
  decode_encode : ∀ a, decode (encode a) = a

/-- `f` is computed on encodings by a polynomial bit-time function. -/
def PolyComputable {α β : Type*} (cα : Codec α) (cβ : Codec β) (f : α → β) : Prop :=
  ∃ g : List Bool → List Bool, PolyBit g ∧ ∀ a, g (cα.encode a) = cβ.encode (f a)

namespace Codec

variable {α β : Type*}

/-- The product codec, encoding `(a, b)` as `bitPair (encode a) (encode b)`. Tuples should be
nested to the right, since the first component is written twice in length. -/
def prod (cα : Codec α) (cβ : Codec β) : Codec (α × β) where
  encode x := bitPair (cα.encode x.1) (cβ.encode x.2)
  decode w := (cα.decode (bitFst w), cβ.decode (bitSnd w))
  decode_encode x := by simp [cα.decode_encode, cβ.decode_encode]

/-- Encoding of a pair. -/
@[simp] theorem prod_encode (cα : Codec α) (cβ : Codec β) (x : α × β) :
    (cα.prod cβ).encode x = bitPair (cα.encode x.1) (cβ.encode x.2) := rfl

/-- Length of the encoding of a pair. -/
theorem prod_encode_length (cα : Codec α) (cβ : Codec β) (x : α × β) :
    ((cα.prod cβ).encode x).length = 2 * (cα.encode x.1).length + 1 + (cβ.encode x.2).length :=
  bitPair_length _ _

/-- Booleans, encoded as one bit. -/
def bool : Codec Bool where
  encode b := [b]
  decode w := w.headD false
  decode_encode _ := rfl

/-- Encoding of a Boolean. -/
@[simp] theorem bool_encode (b : Bool) : bool.encode b = [b] := rfl

/-- Raw bit strings, encoded as themselves. -/
def bits : Codec (List Bool) where
  encode w := w
  decode w := w
  decode_encode _ := rfl

/-- Encoding of a raw bit string. -/
@[simp] theorem bits_encode (w : List Bool) : bits.encode w = w := rfl

end Codec

namespace PolyComputable

variable {α β γ α' β' : Type*} {cα : Codec α} {cβ : Codec β} {cγ : Codec γ}
  {cα' : Codec α'} {cβ' : Codec β'}

/-- `PolyComputable` is invariant under pointwise equality of functions. -/
theorem congr {f g : α → β} (hf : PolyComputable cα cβ f) (h : ∀ a, f a = g a) :
    PolyComputable cα cβ g := by
  have : f = g := funext h
  exact this ▸ hf

/-- The identity is polynomial bit-time. -/
theorem id : PolyComputable cα cα (fun a => a) := ⟨fun w => w, PolyBit.id, fun _ => rfl⟩

/-- Composition. -/
theorem comp {f : β → γ} {g : α → β} (hf : PolyComputable cβ cγ f)
    (hg : PolyComputable cα cβ g) : PolyComputable cα cγ (fun a => f (g a)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨fun w => F (G w), PolyBit.comp hF hG, fun a => by simp [eG, eF]⟩

/-- Constant functions. -/
theorem const (b : β) : PolyComputable cα cβ (fun _ => b) :=
  ⟨fun _ => cβ.encode b, PolyBit.const _, fun _ => rfl⟩

/-- First projection. -/
theorem fst : PolyComputable (cα.prod cβ) cα Prod.fst :=
  ⟨bitFst, PolyBit.fst, fun _ => bitFst_bitPair _ _⟩

/-- Second projection. -/
theorem snd : PolyComputable (cα.prod cβ) cβ Prod.snd :=
  ⟨bitSnd, PolyBit.snd, fun _ => bitSnd_bitPair _ _⟩

/-- Pairing. -/
theorem pair {f : α → β} {g : α → γ} (hf : PolyComputable cα cβ f)
    (hg : PolyComputable cα cγ g) : PolyComputable cα (cβ.prod cγ) (fun a => (f a, g a)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨fun w => bitPair (F w) (G w), PolyBit.pair hF hG, fun a => by simp [eF, eG]⟩

/-- Transport along maps that do not change encodings. -/
theorem encode_congr {f : α → β} {f' : α' → β'} (h : PolyComputable cα cβ f) (φ : α' → α)
    (hφ : ∀ a, cα.encode (φ a) = cα'.encode a)
    (hf : ∀ a, cβ.encode (f (φ a)) = cβ'.encode (f' a)) : PolyComputable cα' cβ' f' := by
  obtain ⟨g, hg, eg⟩ := h
  exact ⟨g, hg, fun a => by rw [← hφ, eg, hf]⟩

/-- Case distinction on a computed Boolean. -/
theorem cond {c : α → Bool} {f g : α → β} (hc : PolyComputable cα Codec.bool c)
    (hf : PolyComputable cα cβ f) (hg : PolyComputable cα cβ g) :
    PolyComputable cα cβ (fun a => bif c a then f a else g a) := by
  obtain ⟨C, hC, eC⟩ := hc
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨bitBranch C G G F, PolyBit.bitBranch hC hG hG hF, fun a => ?_⟩
  cases h : c a
  · rw [bitBranch_false (l := []) (by rw [eC, h]; rfl), eG]
    simp [h]
  · rw [bitBranch_true (l := []) (by rw [eC, h]; rfl), eF]
    simp [h]

/-- Bounded iteration. The number of rounds is a polynomial in the length of the encoding of
the iterated value, and the length bound is required only along the trajectories of
encodings. The compiled step may misbehave on strings that are not encodings; this is
handled by `PolyBit.iterBounded`, which clamps every intermediate string to a unary budget
and counts rounds with a unary counter. -/
theorem iterate {step : α → α} (hs : PolyComputable cα cα step) (p q : Polynomial ℕ)
    (hb : ∀ a, ∀ k ≤ p.eval (cα.encode a).length,
      (cα.encode (step^[k] a)).length ≤ q.eval (cα.encode a).length) :
    PolyComputable cα cα (fun a => step^[p.eval (cα.encode a).length] a) := by
  obtain ⟨g, hg, eg⟩ := hs
  have it : ∀ k a, g^[k] (cα.encode a) = cα.encode (step^[k] a) := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih => intro a; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, eg, ih]
  obtain ⟨F, hF, eF⟩ := PolyBit.iterBounded hg p q
  refine ⟨F, hF, fun a => ?_⟩
  rw [eF _ (fun k hk => by rw [it]; exact hb a k hk), it]

/-- Iteration with a done flag: a step that is the identity on finished values, run for a
polynomial number of rounds, when every value finishes within that many rounds. -/
theorem iterate_until {step : α → α} (done : α → Prop) (hs : PolyComputable cα cα step)
    (p q : Polynomial ℕ) (hdone : ∀ a, done a → step a = a)
    (h : ∀ a, ∃ n ≤ p.eval (cα.encode a).length, done (step^[n] a) ∧
      ∀ k ≤ n, (cα.encode (step^[k] a)).length ≤ q.eval (cα.encode a).length) :
    PolyComputable cα cα (fun a => step^[p.eval (cα.encode a).length] a) := by
  refine hs.iterate p q (fun a k _ => ?_)
  obtain ⟨n, _, hd, hb⟩ := h a
  by_cases hkn : k ≤ n
  · exact hb k hkn
  · rw [iterate_eq_of_fixed (le_of_not_ge hkn) rfl (hdone _ hd)]
    exact hb n le_rfl

/-- Iteration to a fixed point: `r a` is reached from `a` within a polynomial number of
rounds and is fixed by the step. -/
theorem iterate_fixed {step r : α → α} (hs : PolyComputable cα cα step) (p q : Polynomial ℕ)
    (h : ∀ a, ∃ n ≤ p.eval (cα.encode a).length, step^[n] a = r a ∧ step (r a) = r a ∧
      ∀ k ≤ n, (cα.encode (step^[k] a)).length ≤ q.eval (cα.encode a).length) :
    PolyComputable cα cα r := by
  refine (hs.iterate_until (fun b => step b = b) p q (fun _ hb => hb) (fun a => ?_)).congr
    (fun a => ?_)
  · obtain ⟨n, hn, hr, hfix, hb⟩ := h a
    exact ⟨n, hn, by rw [hr]; exact hfix, hb⟩
  · obtain ⟨n, hn, hr, hfix, _⟩ := h a
    exact iterate_eq_of_fixed hn hr hfix

/-- Iteration to a fixed point for a step that never lengthens encodings. -/
theorem iterate_fixed_of_le {step r : α → α} (hs : PolyComputable cα cα step)
    (p : Polynomial ℕ) (hle : ∀ a, (cα.encode (step a)).length ≤ (cα.encode a).length)
    (h : ∀ a, ∃ n ≤ p.eval (cα.encode a).length, step^[n] a = r a ∧ step (r a) = r a) :
    PolyComputable cα cα r :=
  hs.iterate_fixed p X (fun a => by
    obtain ⟨n, hn, hr, hfix⟩ := h a
    exact ⟨n, hn, hr, hfix, fun k _ => by
      simpa using iterate_potential_le (fun b => (cα.encode b).length) hle k a⟩)

/-- Iteration to a fixed point, with lengths controlled by a potential that never increases,
is at most the encoding length, and bounds the encoding length polynomially. -/
theorem iterate_fixed_of_potential {step r : α → α} (hs : PolyComputable cα cα step)
    (p q : Polynomial ℕ) (Φ : α → ℕ) (hΦ : ∀ a, Φ (step a) ≤ Φ a)
    (h1 : ∀ a, (cα.encode a).length ≤ q.eval (Φ a)) (h2 : ∀ a, Φ a ≤ (cα.encode a).length)
    (h : ∀ a, ∃ n ≤ p.eval (cα.encode a).length, step^[n] a = r a ∧ step (r a) = r a) :
    PolyComputable cα cα r :=
  hs.iterate_fixed p q (fun a => by
    obtain ⟨n, hn, hr, hfix⟩ := h a
    exact ⟨n, hn, hr, hfix, fun k _ => (h1 _).trans
      (polyEval_mono q ((iterate_potential_le Φ hΦ k a).trans (h2 a)))⟩)

/-! ### Booleans and raw bit strings -/

/-- Every function of a Boolean. -/
theorem bool_fun (δ : Bool → β) : PolyComputable Codec.bool cβ δ :=
  (cond id (const (δ true)) (const (δ false))).congr (fun b => by cases b <;> rfl)

/-- Every function of two Booleans. -/
theorem bool_fun₂ (δ : Bool → Bool → β) :
    PolyComputable (Codec.bool.prod Codec.bool) cβ (fun t => δ t.1 t.2) :=
  (cond fst ((bool_fun (δ true)).comp snd) ((bool_fun (δ false)).comp snd)).congr
    (fun t => by cases t.1 <;> rfl)

/-- Every function of three Booleans. -/
theorem bool_fun₃ (δ : Bool → Bool → Bool → β) :
    PolyComputable (Codec.bool.prod (Codec.bool.prod Codec.bool)) cβ
      (fun t => δ t.1 t.2.1 t.2.2) :=
  (cond fst ((bool_fun₂ (δ true)).comp snd) ((bool_fun₂ (δ false)).comp snd)).congr
    (fun t => by cases t.1 <;> rfl)

/-- Removing the first bit. -/
theorem bits_tail : PolyComputable Codec.bits Codec.bits List.tail :=
  ⟨List.tail, PolyBit.tail, fun _ => rfl⟩

/-- Prepending a fixed bit. -/
theorem bits_consConst (b : Bool) : PolyComputable Codec.bits Codec.bits (fun w => b :: w) :=
  ⟨fun w => b :: w, PolyBit.cons b, fun _ => rfl⟩

/-- Prepending a computed bit to a computed bit string. -/
theorem bits_cons {f : α → Bool} {g : α → List Bool} (hf : PolyComputable cα Codec.bool f)
    (hg : PolyComputable cα Codec.bits g) :
    PolyComputable cα Codec.bits (fun a => f a :: g a) :=
  (cond hf ((bits_consConst true).comp hg) ((bits_consConst false).comp hg)).congr
    (fun a => by cases f a <;> rfl)

/-- The first bit, with default `d` on the empty string. -/
theorem bits_headD (d : Bool) :
    PolyComputable Codec.bits Codec.bool (fun l => l.headD d) :=
  ⟨bitBranch (fun w => w) (fun _ => [d]) (fun _ => [false]) (fun _ => [true]),
    PolyBit.bitBranch PolyBit.id (PolyBit.const _) (PolyBit.const _) (PolyBit.const _),
    fun l => by
      rcases l with _ | ⟨_ | _, l⟩
      · exact bitBranch_nil rfl
      · exact bitBranch_false rfl
      · exact bitBranch_true rfl⟩

/-- The emptiness test. -/
theorem bits_isEmpty : PolyComputable Codec.bits Codec.bool List.isEmpty :=
  ⟨bitBranch (fun w => w) (fun _ => [true]) (fun _ => [false]) (fun _ => [false]),
    PolyBit.bitBranch PolyBit.id (PolyBit.const _) (PolyBit.const _) (PolyBit.const _),
    fun l => by
      rcases l with _ | ⟨_ | _, l⟩
      · exact bitBranch_nil rfl
      · exact bitBranch_false rfl
      · exact bitBranch_true rfl⟩

end PolyComputable

#guard (Codec.bits.prod Codec.bool).encode ([true], false) = bitPair [true] [false]
#guard (Codec.bits.prod Codec.bool).decode (bitPair [true] [false]) = ([true], false)

end PurePrivacy1694
