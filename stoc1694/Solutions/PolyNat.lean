import Solutions.PolyComputable

set_option autoImplicit false

/-!
# Polynomial bit-time arithmetic on binary natural numbers, and list operations

This file is the second layer of the library started in `Solutions/PolyComputable.lean`.

## Codecs

* `Codec.nat`: binary, least significant bit first, without trailing zeros. It is
  `Nat.bits`, so the encoding of `n` has length `Nat.size n`. Its decoder `ofBits` reads any
  bit string, trailing zeros included.
* `Codec.list cα`: self-delimiting and right-associated, `[]` is `[false]` and `a :: l` is
  `true :: bitPair (encode a) (encode l)`.

## Operations

Exact arithmetic, never truncated: `Nat.succ`, addition, `≤`, truncated subtraction,
multiplication, halving and parity on `Codec.nat`; `List.length`, `List.reverse` and append on
`Codec.list cα`. The workhorse is one loop for binary operations with a carry (`zipStep`),
used for addition and subtraction; it reads both inputs from the least significant end and
pushes output bits onto an accumulator, which is then reversed and stripped of trailing
zeros. Multiplication is shift-and-add, with lengths controlled by a potential. Every loop is
run through `PolyComputable.iterate_fixed_of_le` or `PolyComputable.iterate_fixed_of_potential`,
with the number of rounds equal to the encoding length of the iterated state.
-/

namespace PurePrivacy1694

open Polynomial

/-! ## Binary natural numbers -/

/-- The value of a bit string in binary, least significant bit first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * ofBits l

/-- `ofBits` of the empty string. -/
@[simp] theorem ofBits_nil : ofBits [] = 0 := rfl

/-- `ofBits` of a nonempty string. -/
@[simp] theorem ofBits_cons (b : Bool) (l : List Bool) :
    ofBits (b :: l) = b.toNat + 2 * ofBits l := rfl

/-- `ofBits` through the head and the tail, also for the empty string. -/
theorem ofBits_eq_head_tail (l : List Bool) :
    ofBits l = (l.headD false).toNat + 2 * ofBits l.tail := by
  cases l <;> simp

/-- `ofBits` of a concatenation. -/
theorem ofBits_append (l m : List Bool) :
    ofBits (l ++ m) = ofBits l + 2 ^ l.length * ofBits m := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.cons_append, ofBits_cons, ih, List.length_cons, pow_succ]; ring

/-- A bit string of length `L` has value below `2 ^ L`. -/
theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [ofBits_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Reading the binary expansion gives back the number. -/
theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, ofBits_cons, ih, Nat.bit_val]; ring

/-- The binary expansion is empty exactly for zero. -/
theorem bits_eq_nil_iff (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← Nat.size_eq_bits_len, h] at this
    simp at this
  · rintro rfl
    simp

/-- Removes leading `false` bits. -/
def dropFalse : List Bool → List Bool
  | [] => []
  | false :: l => dropFalse l
  | true :: l => true :: l

private theorem dropFalse_append (m k : List Bool) :
    dropFalse (m ++ k) = if dropFalse m = [] then dropFalse k else dropFalse m ++ k := by
  induction m with
  | nil => simp [dropFalse]
  | cons b m ih =>
    cases b
    · exact ih
    · simp [dropFalse]

private theorem bits_ofBits_cons (b : Bool) (l : List Bool) :
    (ofBits (b :: l)).bits = if b = false ∧ ofBits l = 0 then [] else b :: (ofBits l).bits := by
  have hv : ofBits (b :: l) = Nat.bit b (ofBits l) := by rw [ofBits_cons, Nat.bit_val]; ring
  split_ifs with h
  · obtain ⟨rfl, h0⟩ := h
    rw [hv, h0]
    simp [Nat.bit_val]
  · rw [hv, Nat.bits_append_bit]
    intro h0
    cases b
    · exact absurd ⟨rfl, h0⟩ h
    · rfl

/-- The binary expansion of the value of a bit string is the string without trailing zeros. -/
theorem bits_ofBits (l : List Bool) : (ofBits l).bits = (dropFalse l.reverse).reverse := by
  induction l with
  | nil => simp [dropFalse]
  | cons b l ih =>
    rw [bits_ofBits_cons, List.reverse_cons, dropFalse_append]
    have e : dropFalse l.reverse = [] ↔ ofBits l = 0 := by
      rw [← bits_eq_nil_iff, ih, List.reverse_eq_nil_iff]
    by_cases h0 : ofBits l = 0
    · rw [if_pos (e.mpr h0)]
      cases b <;> simp [h0, dropFalse]
    · rw [if_neg (fun h => h0 (e.mp h)), List.reverse_append, ← ih]
      simp [h0]

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]
  omega

private theorem size_ofBits_le (l : List Bool) : (ofBits l).size ≤ l.length :=
  Nat.size_le.mpr (ofBits_lt l)

/-- Natural numbers in binary, least significant bit first, without trailing zeros. -/
def Codec.nat : Codec ℕ where
  encode := Nat.bits
  decode := ofBits
  decode_encode := ofBits_bits

/-- Encoding of a natural number. -/
@[simp] theorem Codec.nat_encode (n : ℕ) : Codec.nat.encode n = n.bits := rfl

/-- The encoding of `n` has length `Nat.size n`. -/
theorem Codec.nat_encode_length (n : ℕ) : (Codec.nat.encode n).length = n.size :=
  Nat.size_eq_bits_len n

/-! ## Loops on raw bit strings -/

private def dropStep (l : List Bool) : List Bool := bif l.headD true then l else l.tail

private theorem dropStep_iterate (l : List Bool) : dropStep^[l.length] l = dropFalse l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · rw [List.length_cons, Function.iterate_succ_apply]
      exact ih
    · exact Function.iterate_fixed rfl _

private theorem dropStep_fixed (l : List Bool) : dropStep (dropFalse l) = dropFalse l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b; exacts [ih, rfl]

private def revStep (s : List Bool × List Bool) : List Bool × List Bool :=
  bif s.1.isEmpty then s else (s.1.tail, s.1.headD false :: s.2)

private theorem revStep_iterate (l acc : List Bool) :
    revStep^[l.length] (l, acc) = ([], l.reverse ++ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    show revStep^[l.length] (l, b :: acc) = _
    rw [ih]
    simp

namespace PolyComputable

/-- The binary expansion as a raw bit string. -/
theorem nat_toBits : PolyComputable Codec.nat Codec.bits Nat.bits :=
  ⟨fun w => w, PolyBit.id, fun _ => rfl⟩

/-- Removing leading `false` bits. -/
theorem bits_dropFalse : PolyComputable Codec.bits Codec.bits dropFalse :=
  ((cond (bits_headD true) id bits_tail).congr (fun _ => rfl) :
      PolyComputable Codec.bits Codec.bits dropStep).iterate_fixed_of_le X
    (fun l => by
      rcases l with _ | ⟨_ | _, l⟩ <;> simp [dropStep])
    (fun l => ⟨l.length, by simp, dropStep_iterate l, dropStep_fixed l⟩)

/-- Reversal of a raw bit string. -/
theorem bits_reverse : PolyComputable Codec.bits Codec.bits List.reverse := by
  have hs : PolyComputable (Codec.bits.prod Codec.bits) (Codec.bits.prod Codec.bits) revStep :=
    (cond (bits_isEmpty.comp fst) id
      (pair (bits_tail.comp fst) (bits_cons ((bits_headD false).comp fst) snd))).congr
      (fun _ => rfl)
  have h : PolyComputable (Codec.bits.prod Codec.bits) (Codec.bits.prod Codec.bits)
      (fun s => (([] : List Bool), s.1.reverse ++ s.2)) :=
    hs.iterate_fixed_of_le X
      (fun s => by
        rcases s with ⟨_ | ⟨b, l⟩, acc⟩
        · simp [revStep]
        · simp [revStep, bitPair_length]; omega)
      (fun s => ⟨s.1.length, by simp [bitPair_length]; omega, revStep_iterate s.1 s.2, rfl⟩)
  exact (snd.comp (h.comp (pair id (const [])))).congr (fun l => by simp)

/-- Reading a raw bit string as a natural number. -/
theorem nat_ofBits : PolyComputable Codec.bits Codec.nat ofBits :=
  (bits_reverse.comp (bits_dropFalse.comp bits_reverse)).encode_congr (fun l => l)
    (fun _ => rfl) (fun l => (bits_ofBits l).symm)

end PolyComputable

/-! ## One loop for binary operations with a carry -/

private abbrev ZipState := List Bool × (List Bool × (Bool × List Bool))

private abbrev zipCodec : Codec ZipState :=
  Codec.bits.prod (Codec.bits.prod (Codec.bool.prod Codec.bits))

/-- Output bits and final carry of a binary operation with carry over `n` positions. -/
private def zipRun (δ : Bool → Bool → Bool → Bool × Bool) :
    ℕ → List Bool → List Bool → Bool → List Bool × Bool
  | 0, _, _, c => ([], c)
  | n + 1, x, y, c =>
    ((δ (x.headD false) (y.headD false) c).1 ::
        (zipRun δ n x.tail y.tail (δ (x.headD false) (y.headD false) c).2).1,
      (zipRun δ n x.tail y.tail (δ (x.headD false) (y.headD false) c).2).2)

private theorem zipRun_length (δ : Bool → Bool → Bool → Bool × Bool) (n : ℕ) (x y : List Bool)
    (c : Bool) : (zipRun δ n x y c).1.length = n := by
  induction n generalizing x y c with
  | zero => rfl
  | succ n ih => simp [zipRun, ih]

/-- One round: consume one bit of each input, update the carry, push one output bit. -/
private def zipStep (δ : Bool → Bool → Bool → Bool × Bool) (s : ZipState) : ZipState :=
  bif s.1.isEmpty && s.2.1.isEmpty then s else
    (s.1.tail, s.2.1.tail, (δ (s.1.headD false) (s.2.1.headD false) s.2.2.1).2,
      (δ (s.1.headD false) (s.2.1.headD false) s.2.2.1).1 :: s.2.2.2)

open PolyComputable in
private theorem zipStep_pc (δ : Bool → Bool → Bool → Bool × Bool) :
    PolyComputable zipCodec zipCodec (zipStep δ) := by
  have hx : PolyComputable zipCodec Codec.bits (fun s : ZipState => s.1) := fst
  have hy : PolyComputable zipCodec Codec.bits (fun s : ZipState => s.2.1) := fst.comp snd
  have hc : PolyComputable zipCodec Codec.bool (fun s : ZipState => s.2.2.1) :=
    fst.comp (snd.comp snd)
  have hacc : PolyComputable zipCodec Codec.bits (fun s : ZipState => s.2.2.2) :=
    snd.comp (snd.comp snd)
  have ht : PolyComputable zipCodec (Codec.bool.prod (Codec.bool.prod Codec.bool))
      (fun s : ZipState => (s.1.headD false, s.2.1.headD false, s.2.2.1)) :=
    pair ((bits_headD false).comp hx) (pair ((bits_headD false).comp hy) hc)
  have h1 := (bool_fun₃ (fun a b c => (δ a b c).1) (cβ := Codec.bool)).comp ht
  have h2 := (bool_fun₃ (fun a b c => (δ a b c).2) (cβ := Codec.bool)).comp ht
  have he : PolyComputable zipCodec Codec.bool
      (fun s : ZipState => s.1.isEmpty && s.2.1.isEmpty) :=
    ((bool_fun₂ (fun a b => a && b)).comp
      (pair (bits_isEmpty.comp hx) (bits_isEmpty.comp hy))).congr (fun _ => rfl)
  exact (cond he id (pair (bits_tail.comp hx) (pair (bits_tail.comp hy)
    (pair h2 (bits_cons h1 hacc))))).congr (fun _ => rfl)

private theorem zipStep_length (δ : Bool → Bool → Bool → Bool × Bool) (s : ZipState) :
    (zipCodec.encode (zipStep δ s)).length ≤ (zipCodec.encode s).length := by
  obtain ⟨x, y, c, acc⟩ := s
  rcases x with _ | ⟨a, x⟩ <;> rcases y with _ | ⟨b, y⟩ <;>
    simp [zipStep, bitPair_length] <;> omega

private theorem zipStep_iterate (δ : Bool → Bool → Bool → Bool × Bool) :
    ∀ (n : ℕ) (x y : List Bool) (c : Bool) (acc : List Bool), max x.length y.length = n →
      (zipStep δ)^[n] (x, y, c, acc) =
        ([], [], (zipRun δ n x y c).2, (zipRun δ n x y c).1.reverse ++ acc)
  | 0, x, y, c, acc, h => by
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst hx hy
    rfl
  | n + 1, x, y, c, acc, h => by
    have hne : (x.isEmpty && y.isEmpty) = false := by
      rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all
    rw [Function.iterate_succ_apply]
    have hs : zipStep δ (x, y, c, acc) = (x.tail, y.tail,
        (δ (x.headD false) (y.headD false) c).2, (δ (x.headD false) (y.headD false) c).1 :: acc) := by
      simp only [zipStep, hne, cond_false]
    rw [hs, zipStep_iterate δ n _ _ _ _ (by simp only [List.length_tail]; omega)]
    simp [zipRun]

/-- The state after the loop has run to completion. -/
private def zipFinal (δ : Bool → Bool → Bool → Bool × Bool) (s : ZipState) : ZipState :=
  ([], [], (zipRun δ (max s.1.length s.2.1.length) s.1 s.2.1 s.2.2.1).2,
    (zipRun δ (max s.1.length s.2.1.length) s.1 s.2.1 s.2.2.1).1.reverse ++ s.2.2.2)

private theorem zipFinal_pc (δ : Bool → Bool → Bool → Bool × Bool) :
    PolyComputable zipCodec zipCodec (zipFinal δ) :=
  (zipStep_pc δ).iterate_fixed_of_le X (zipStep_length δ) (fun s => by
    obtain ⟨x, y, c, acc⟩ := s
    refine ⟨max x.length y.length, ?_, zipStep_iterate δ _ x y c acc rfl, rfl⟩
    simp [bitPair_length]
    omega)

private theorem zipInit_pc : PolyComputable (Codec.bits.prod Codec.bits) zipCodec
    (fun x => (x.1, x.2, false, [])) :=
  PolyComputable.pair PolyComputable.fst (PolyComputable.pair PolyComputable.snd
    (PolyComputable.pair (PolyComputable.const false) (PolyComputable.const [])))

/-- Full adder: sum bit and carry. -/
private def addδ (a b c : Bool) : Bool × Bool := (xor a (xor b c), (a && b) || (c && xor a b))

/-- Full subtractor: difference bit and borrow. -/
private def subδ (a b c : Bool) : Bool × Bool :=
  (xor a (xor b c), (!a && (b || c)) || (a && b && c))

private theorem zipRun_add (n : ℕ) (x y : List Bool) (c : Bool) (hx : x.length ≤ n)
    (hy : y.length ≤ n) : ofBits x + ofBits y + c.toNat =
      ofBits (zipRun addδ n x y c).1 + 2 ^ n * (zipRun addδ n x y c).2.toNat := by
  induction n generalizing x y c with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : x.length = 0),
      List.length_eq_zero_iff.mp (by omega : y.length = 0)]
    simp [zipRun]
  | succ n ih =>
    have hih := ih x.tail y.tail (addδ (x.headD false) (y.headD false) c).2
      (by simp; omega) (by simp; omega)
    rw [ofBits_eq_head_tail x, ofBits_eq_head_tail y]
    simp only [zipRun, ofBits_cons]
    rw [show ∀ t : ℕ, 2 ^ (n + 1) * t = 2 * (2 ^ n * t) from fun t => by ring]
    generalize x.headD false = a at hih ⊢
    generalize y.headD false = b at hih ⊢
    generalize zipRun addδ n x.tail y.tail (addδ a b c).2 = r at hih ⊢
    generalize 2 ^ n * r.2.toNat = T at hih ⊢
    cases a <;> cases b <;> cases c <;> simp [addδ] at hih ⊢ <;> omega

private theorem zipRun_sub (n : ℕ) (x y : List Bool) (c : Bool) (hx : x.length ≤ n)
    (hy : y.length ≤ n) : ofBits x + 2 ^ n * (zipRun subδ n x y c).2.toNat =
      ofBits y + c.toNat + ofBits (zipRun subδ n x y c).1 := by
  induction n generalizing x y c with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : x.length = 0),
      List.length_eq_zero_iff.mp (by omega : y.length = 0)]
    simp [zipRun]
  | succ n ih =>
    have hih := ih x.tail y.tail (subδ (x.headD false) (y.headD false) c).2
      (by simp; omega) (by simp; omega)
    rw [ofBits_eq_head_tail x, ofBits_eq_head_tail y]
    simp only [zipRun, ofBits_cons]
    rw [show ∀ t : ℕ, 2 ^ (n + 1) * t = 2 * (2 ^ n * t) from fun t => by ring]
    generalize x.headD false = a at hih ⊢
    generalize y.headD false = b at hih ⊢
    generalize zipRun subδ n x.tail y.tail (subδ a b c).2 = r at hih ⊢
    generalize 2 ^ n * r.2.toNat = T at hih ⊢
    cases a <;> cases b <;> cases c <;> simp [subδ] at hih ⊢ <;> omega

namespace PolyComputable

/-- Addition of two raw bit strings read in binary. -/
theorem bits_add : PolyComputable (Codec.bits.prod Codec.bits) Codec.nat
    (fun x => ofBits x.1 + ofBits x.2) := by
  have hout : PolyComputable zipCodec Codec.nat
      (fun s : ZipState => ofBits (s.2.2.1 :: s.2.2.2).reverse) :=
    nat_ofBits.comp (bits_reverse.comp (bits_cons (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd))))
  refine (hout.comp ((zipFinal_pc addδ).comp zipInit_pc)).congr (fun x => ?_)
  simp only [zipFinal, List.append_nil, List.reverse_cons, List.reverse_reverse]
  have h := zipRun_add (max x.1.length x.2.length) x.1 x.2 false (le_max_left _ _)
    (le_max_right _ _)
  rw [ofBits_append, zipRun_length]
  simp only [Bool.toNat_false, Nat.add_zero] at h
  simp only [ofBits_cons, ofBits_nil, Nat.mul_zero, Nat.add_zero]
  omega

/-- Truncated subtraction of two raw bit strings read in binary. -/
theorem bits_sub : PolyComputable (Codec.bits.prod Codec.bits) Codec.nat
    (fun x => ofBits x.1 - ofBits x.2) := by
  have hout : PolyComputable zipCodec Codec.nat
      (fun s : ZipState => bif s.2.2.1 then 0 else ofBits s.2.2.2.reverse) :=
    cond (fst.comp (snd.comp snd)) (const 0)
      (nat_ofBits.comp (bits_reverse.comp (snd.comp (snd.comp snd))))
  refine (hout.comp ((zipFinal_pc subδ).comp zipInit_pc)).congr (fun x => ?_)
  simp only [zipFinal, List.append_nil, List.reverse_reverse]
  have h := zipRun_sub (max x.1.length x.2.length) x.1 x.2 false (le_max_left _ _)
    (le_max_right _ _)
  have hlt := ofBits_lt (zipRun subδ (max x.1.length x.2.length) x.1 x.2 false).1
  rw [zipRun_length] at hlt
  generalize zipRun subδ (max x.1.length x.2.length) x.1 x.2 false = r at h hlt ⊢
  rcases r with ⟨out, bf⟩
  cases bf <;> simp at h hlt ⊢ <;> omega

/-- Addition. -/
theorem nat_add : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat (fun x => x.1 + x.2) :=
  bits_add.encode_congr (fun x => (x.1.bits, x.2.bits)) (fun _ => rfl)
    (fun x => by simp [ofBits_bits])

/-- Addition of a raw bit string and a natural number. -/
theorem bits_nat_add : PolyComputable (Codec.bits.prod Codec.nat) Codec.nat
    (fun x => ofBits x.1 + x.2) :=
  bits_add.encode_congr (fun x => (x.1, x.2.bits)) (fun _ => rfl)
    (fun x => by simp [ofBits_bits])

/-- Truncated subtraction. -/
theorem nat_sub : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat (fun x => x.1 - x.2) :=
  bits_sub.encode_congr (fun x => (x.1.bits, x.2.bits)) (fun _ => rfl)
    (fun x => by simp [ofBits_bits])

/-- Successor. -/
theorem nat_succ : PolyComputable Codec.nat Codec.nat Nat.succ :=
  (nat_add.comp (pair id (const 1))).congr (fun _ => rfl)

/-- The zero test. -/
theorem nat_isZero : PolyComputable Codec.nat Codec.bool (fun n => decide (n = 0)) :=
  (bits_isEmpty.comp nat_toBits).congr (fun n => by
    by_cases h : n = 0
    · subst h; rfl
    · have hb : n.bits ≠ [] := fun hb => h ((bits_eq_nil_iff n).mp hb)
      simp [h, hb])

/-- The order test. -/
theorem nat_le : PolyComputable (Codec.nat.prod Codec.nat) Codec.bool
    (fun x => decide (x.1 ≤ x.2)) :=
  (nat_isZero.comp nat_sub).congr (fun x => by simp [Nat.sub_eq_zero_iff_le])

/-- Halving, rounding down. -/
theorem nat_div2 : PolyComputable Codec.nat Codec.nat (fun n => n / 2) :=
  ⟨List.tail, PolyBit.tail, fun n => by
    simp only [Codec.nat_encode]
    rw [← Nat.div2_bits_eq_tail, Nat.div2_val]⟩

/-- Parity. -/
theorem nat_mod2 : PolyComputable Codec.nat Codec.bool (fun n => decide (n % 2 = 1)) :=
  ((bits_headD false).comp nat_toBits).congr (fun n => by
    have h1 := Nat.bodd_eq_bits_head n
    have h2 := Nat.mod_two_of_bodd n
    have h3 : n.bits.headD false = n.bits.headI := by cases n.bits <;> rfl
    show n.bits.headD false = decide (n % 2 = 1)
    rw [h3, ← h1, h2]
    cases n.bodd <;> rfl)

end PolyComputable

/-! ## Multiplication by shift and add -/

private abbrev MulState := List Bool × (List Bool × ℕ)

private abbrev mulCodec : Codec MulState := Codec.bits.prod (Codec.bits.prod Codec.nat)

/-- One round: if the next bit of the multiplier is set, add the shifted multiplicand. -/
private def mulStep (s : MulState) : MulState :=
  bif s.1.isEmpty then s else
    (s.1.tail, false :: s.2.1, bif s.1.headD false then ofBits s.2.1 + s.2.2 else s.2.2)

open PolyComputable in
private theorem mulStep_pc : PolyComputable mulCodec mulCodec mulStep := by
  have hx : PolyComputable mulCodec Codec.bits (fun s : MulState => s.1) := fst
  have hy : PolyComputable mulCodec Codec.bits (fun s : MulState => s.2.1) := fst.comp snd
  have hz : PolyComputable mulCodec Codec.nat (fun s : MulState => s.2.2) := snd.comp snd
  exact (cond (bits_isEmpty.comp hx) id (pair (bits_tail.comp hx)
    (pair (bits_cons (const false) hy)
      (cond ((bits_headD false).comp hx) (bits_nat_add.comp (pair hy hz)) hz)))).congr
    (fun _ => rfl)

private theorem mulStep_iterate (x ys : List Bool) (acc : ℕ) :
    mulStep^[x.length] (x, ys, acc) =
      ([], List.replicate x.length false ++ ys, acc + ofBits x * ofBits ys) := by
  induction x generalizing ys acc with
  | nil => simp
  | cons b x ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    show mulStep^[x.length] (x, false :: ys, bif b then ofBits ys + acc else acc) = _
    rw [ih]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [List.replicate_succ']
    · cases b <;> simp <;> ring

/-- A potential for the multiplication loop: remaining multiplier bits plus the larger of
the accumulator size and the shifted multiplicand length. -/
private def mulPot (s : MulState) : ℕ := s.1.length + max s.2.2.size s.2.1.length

private theorem mulStep_pot (s : MulState) : mulPot (mulStep s) ≤ mulPot s := by
  obtain ⟨x, ys, acc⟩ := s
  rcases x with _ | ⟨b, x⟩
  · exact le_rfl
  · have h1 := size_add_le (ofBits ys) acc
    have h2 := size_ofBits_le ys
    have h3 : (bif b then ofBits ys + acc else acc).size ≤ (ofBits ys + acc).size :=
      Nat.size_le_size (by cases b <;> simp)
    simp only [mulPot, mulStep, List.isEmpty_cons, cond_false, List.tail_cons, List.length_cons,
      List.headD_cons]
    omega

private def mulFinal (s : MulState) : MulState :=
  ([], List.replicate s.1.length false ++ s.2.1, s.2.2 + ofBits s.1 * ofBits s.2.1)

private theorem mulFinal_pc : PolyComputable mulCodec mulCodec mulFinal :=
  mulStep_pc.iterate_fixed_of_potential X (3 * X + 2) mulPot mulStep_pot
    (fun s => by
      obtain ⟨x, ys, acc⟩ := s
      simp only [mulCodec, Codec.prod_encode, Codec.bits_encode, Codec.nat_encode,
        bitPair_length, Nat.size_eq_bits_len, mulPot, eval_add, eval_mul, eval_X, eval_ofNat]
      omega)
    (fun s => by
      obtain ⟨x, ys, acc⟩ := s
      simp only [mulCodec, Codec.prod_encode, Codec.bits_encode, Codec.nat_encode,
        bitPair_length, Nat.size_eq_bits_len, mulPot]
      omega)
    (fun s => ⟨s.1.length, by simp [bitPair_length]; omega, mulStep_iterate s.1 s.2.1 s.2.2,
      rfl⟩)

namespace PolyComputable

/-- Multiplication. -/
theorem nat_mul : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat (fun x => x.1 * x.2) := by
  have hinit : PolyComputable (Codec.nat.prod Codec.nat) mulCodec
      (fun x => (x.1.bits, x.2.bits, 0)) :=
    pair (nat_toBits.comp fst) (pair (nat_toBits.comp snd) (const 0))
  exact ((snd.comp snd).comp (mulFinal_pc.comp hinit)).congr
    (fun x => by simp [mulFinal, ofBits_bits])

end PolyComputable

/-! ## Lists -/

/-- Encoding of lists: `[]` is `[false]` and `a :: l` is `true :: bitPair (encode a) (encode l)`. -/
def listEncode {α : Type*} (cα : Codec α) : List α → List Bool
  | [] => [false]
  | a :: l => true :: bitPair (cα.encode a) (listEncode cα l)

/-- Decoding of lists, defined on every bit string. -/
def listDecode {α : Type*} (cα : Codec α) : List Bool → List α
  | [] => []
  | false :: _ => []
  | true :: r => cα.decode (bitFst r) :: listDecode cα (bitSnd r)
termination_by w => w.length
decreasing_by
  have := bitSnd_length_le r
  simp only [List.length_cons]
  omega

/-- Lists, encoded self-delimitingly and right-associated. -/
def Codec.list {α : Type*} (cα : Codec α) : Codec (List α) where
  encode := listEncode cα
  decode := listDecode cα
  decode_encode l := by
    induction l with
    | nil => simp [listEncode, listDecode]
    | cons a l ih => simp [listEncode, listDecode, cα.decode_encode, ih]

/-- Encoding of the empty list. -/
@[simp] theorem Codec.list_encode_nil {α : Type*} (cα : Codec α) :
    (Codec.list cα).encode [] = [false] := rfl

/-- Encoding of a nonempty list. -/
@[simp] theorem Codec.list_encode_cons {α : Type*} (cα : Codec α) (a : α) (l : List α) :
    (Codec.list cα).encode (a :: l) = true :: bitPair (cα.encode a) ((Codec.list cα).encode l) :=
  rfl

/-- The encoding of a list has at least two bits per element. -/
theorem Codec.list_encode_length {α : Type*} (cα : Codec α) (l : List α) :
    2 * l.length + 1 ≤ ((Codec.list cα).encode l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [list_encode_cons, List.length_cons, bitPair_length]; omega

private def lenStep {α : Type*} (s : List α × ℕ) : List α × ℕ :=
  bif s.1.isEmpty then s else (s.1.tail, s.2 + 1)

private theorem lenStep_iterate {α : Type*} (l : List α) (k : ℕ) :
    lenStep^[l.length] (l, k) = ([], k + l.length) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    show lenStep^[l.length] (l, k + 1) = _
    rw [ih]
    simp [Nat.add_assoc, Nat.add_comm 1]

private def moveStep {α : Type*} (s : List α × List α) : List α × List α :=
  match s.1 with
  | [] => s
  | a :: t => (t, a :: s.2)

/-- The compiled form of `moveStep` on encodings of pairs of lists. -/
private def moveBits : List Bool → List Bool :=
  bitBranch bitFst (fun w => w) (fun w => w)
    (fun w => bitPair (bitSnd (bitFst w).tail) (true :: bitPair (bitFst (bitFst w).tail) (bitSnd w)))

private theorem moveStep_iterate {α : Type*} (l acc : List α) :
    moveStep^[l.length] (l, acc) = ([], l.reverse ++ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    show moveStep^[l.length] (l, a :: acc) = _
    rw [ih]
    simp

namespace PolyComputable

variable {α : Type*} {cα : Codec α}

/-- Removing the first element of a list. -/
theorem list_tail : PolyComputable (Codec.list cα) (Codec.list cα) List.tail :=
  ⟨bitBranch (fun w => w) (fun w => w) (fun w => w) (fun w => bitSnd w.tail),
    PolyBit.bitBranch PolyBit.id PolyBit.id PolyBit.id (PolyBit.comp PolyBit.snd PolyBit.tail),
    fun l => by
      cases l with
      | nil => exact bitBranch_false (l := []) rfl
      | cons a l =>
        rw [Codec.list_encode_cons, bitBranch_true (c := fun w => w) rfl]
        simp⟩

/-- The emptiness test for lists. -/
theorem list_isEmpty : PolyComputable (Codec.list cα) Codec.bool List.isEmpty :=
  ⟨bitBranch (fun w => w) (fun _ => [true]) (fun _ => [true]) (fun _ => [false]),
    PolyBit.bitBranch PolyBit.id (PolyBit.const _) (PolyBit.const _) (PolyBit.const _),
    fun l => by
      cases l with
      | nil => exact bitBranch_false (l := []) rfl
      | cons a l => rw [Codec.list_encode_cons, bitBranch_true (c := fun w => w) rfl]; rfl⟩

/-- The length of a list. -/
theorem list_length : PolyComputable (Codec.list cα) Codec.nat List.length := by
  have hs : PolyComputable ((Codec.list cα).prod Codec.nat) ((Codec.list cα).prod Codec.nat)
      lenStep :=
    (cond (list_isEmpty.comp fst) id (pair (list_tail.comp fst) (nat_succ.comp snd))).congr
      (fun _ => rfl)
  have h : PolyComputable ((Codec.list cα).prod Codec.nat) ((Codec.list cα).prod Codec.nat)
      (fun s => (([] : List α), s.2 + s.1.length)) :=
    hs.iterate_fixed_of_le X
      (fun s => by
        obtain ⟨l, k⟩ := s
        cases l with
        | nil => exact le_rfl
        | cons a l =>
          have h1 := size_add_le k 1
          simp only [lenStep, List.isEmpty_cons, cond_false, List.tail_cons, Codec.prod_encode,
            Codec.list_encode_cons, Codec.nat_encode, bitPair_length, List.length_cons,
            Nat.size_eq_bits_len] at h1 ⊢
          simp only [Nat.size_one] at h1
          omega)
      (fun s => ⟨s.1.length, by
        have := Codec.list_encode_length cα s.1
        simp [bitPair_length]
        omega, lenStep_iterate s.1 s.2, rfl⟩)
  exact (snd.comp (h.comp (pair id (const 0)))).congr (fun l => by simp)

private theorem move_pc :
    PolyComputable ((Codec.list cα).prod (Codec.list cα)) ((Codec.list cα).prod (Codec.list cα))
      (fun s => (([] : List α), s.1.reverse ++ s.2)) := by
  have hs : PolyComputable ((Codec.list cα).prod (Codec.list cα))
      ((Codec.list cα).prod (Codec.list cα)) moveStep :=
    ⟨moveBits, PolyBit.bitBranch PolyBit.fst PolyBit.id PolyBit.id
      (PolyBit.pair (PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.tail PolyBit.fst))
        (PolyBit.comp (PolyBit.cons true) (PolyBit.pair
          (PolyBit.comp PolyBit.fst (PolyBit.comp PolyBit.tail PolyBit.fst)) PolyBit.snd))),
      fun s => by
        obtain ⟨l, acc⟩ := s
        cases l with
        | nil =>
          have hc : bitFst (((Codec.list cα).prod (Codec.list cα)).encode ([], acc)) =
              [false] := by simp
          unfold moveBits
          rw [bitBranch_false hc]
          rfl
        | cons a t =>
          have hc : bitFst (((Codec.list cα).prod (Codec.list cα)).encode (a :: t, acc)) =
              true :: bitPair (cα.encode a) ((Codec.list cα).encode t) := by simp
          unfold moveBits
          rw [bitBranch_true hc]
          simp [moveStep]⟩
  exact hs.iterate_fixed_of_le X
    (fun s => by
      obtain ⟨l, acc⟩ := s
      cases l with
      | nil => exact le_rfl
      | cons a t =>
        simp only [moveStep, Codec.prod_encode, Codec.list_encode_cons, bitPair_length,
          List.length_cons]
        omega)
    (fun s => ⟨s.1.length, by
      have := Codec.list_encode_length cα s.1
      simp [bitPair_length]
      omega, moveStep_iterate s.1 s.2, rfl⟩)

/-- Reversal of a list. -/
theorem list_reverse : PolyComputable (Codec.list cα) (Codec.list cα) List.reverse :=
  (snd.comp (move_pc.comp (pair id (const [])))).congr (fun l => by simp)

/-- Concatenation of two lists. -/
theorem list_append : PolyComputable ((Codec.list cα).prod (Codec.list cα)) (Codec.list cα)
    (fun x => x.1 ++ x.2) :=
  (snd.comp (move_pc.comp (pair (list_reverse.comp fst) snd))).congr (fun x => by simp)

end PolyComputable

/-! ## Checks on small inputs -/

#guard Codec.nat.encode 6 = [false, true, true]
#guard (Codec.nat.encode 37).length = Nat.size 37
#guard ofBits [true, false, true, false, false] = 5
#guard (dropFalse [true, false, true, false, false].reverse).reverse = Nat.bits 5
#guard (zipFinal addδ (Nat.bits 13, Nat.bits 29, false, [])).2.2.1 = true
#guard ofBits (zipFinal addδ (Nat.bits 13, Nat.bits 29, false, [])).2.2.2.reverse = 10
#guard ofBits ((zipFinal addδ (Nat.bits 13, Nat.bits 29, false, [])).2.2.1 ::
  (zipFinal addδ (Nat.bits 13, Nat.bits 29, false, [])).2.2.2).reverse = 42
#guard (zipStep addδ)^[5] (Nat.bits 13, Nat.bits 29, false, []) =
  zipFinal addδ (Nat.bits 13, Nat.bits 29, false, [])
#guard ofBits (zipFinal subδ (Nat.bits 29, Nat.bits 13, false, [])).2.2.2.reverse = 16
#guard (zipFinal subδ (Nat.bits 13, Nat.bits 29, false, [])).2.2.1 = true
#guard (mulStep^[3] (Nat.bits 6, Nat.bits 7, 0)).2.2 = 42
#guard mulFinal (Nat.bits 6, Nat.bits 7, 0) = mulStep^[3] (Nat.bits 6, Nat.bits 7, 0)
#guard (revStep^[3] ([true, true, false], [])).2 = [false, true, true]
#guard dropStep^[4] [false, false, true, false] = [true, false]
#guard (Codec.list Codec.nat).encode [1, 0] =
  true :: bitPair [true] (true :: bitPair [] [false])
#guard (Codec.list Codec.nat).decode ((Codec.list Codec.nat).encode [3, 0, 5]) = [3, 0, 5]
#guard moveBits (((Codec.list Codec.nat).prod (Codec.list Codec.nat)).encode ([1, 2], [3])) =
  ((Codec.list Codec.nat).prod (Codec.list Codec.nat)).encode ([2], [1, 3])
#guard moveBits (((Codec.list Codec.nat).prod (Codec.list Codec.nat)).encode ([], [3])) =
  ((Codec.list Codec.nat).prod (Codec.list Codec.nat)).encode ([], [3])
#guard lenStep^[3] ([7, 8, 9], 0) = ([], 3)

end PurePrivacy1694
