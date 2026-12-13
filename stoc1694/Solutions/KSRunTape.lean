import Solutions.KSTheorem81

set_option autoImplicit false

/-!
# Algorithm A.37 as one bit algorithm, stage 1: codecs, tape and control (layer [C])

Source: STOC 2027 submission 1694, Algorithm A.37 (Finite-bit private weak recovery above KS),
printed p.250, and the running-time part of "Proof of Proposition A.23 and Theorem 8.1",
printed p.251: every step of Algorithm A.37 reads a polynomial number of fair bits from one
tape (blocks of public sizes, a lazily filled cache of tape blocks indexed by grid keys) and
performs a polynomial number of exact operations on numbers of polynomial bit length.

This file is the first of three that are to discharge `KST81.ContractRun` (KSTheorem81). It is
the tape and control layer only: it is independent of the formats of the evaluator and oracle
contracts (`RatEvaluators.Computable`, `A28Outputs.Computable`) and uses no rational
arithmetic beyond the codec of `Cited.encRat`. The arithmetic (Codex, package A) and the walk
are stages 2 and 3.

## Contents

1. **Rational codec.** `ratCodec`, whose encoder is `Cited.encRat` (the encoder of Codex's
   `PolyRational.citedCodec`, so `PolyComputable` statements about the two codecs are the same
   propositions), with the decoder `ratDecode`.
2. **Unary naturals** (`unaryCodec`, the format `KST81.unary` of the contracts): zero test,
   predecessor, successor, addition, multiplication, conversion to binary (`pc_unaryToNat`).
3. **Control on lists** (`Codec.list`): case distinction (`pc_listCases`), left folds with an
   environment and an explicit polynomial bound on the accumulator (`pc_foldl`), maps with an
   environment (`pc_map`), equality in any codec (`pc_bitsEq`, `pc_eq`), Boolean connectives,
   and memo-table lookup on association lists (`lookupD`, `pc_lookupD`; insertion is
   `pc_listCons`), with the encoding-length bounds they need.
4. **Bounded iteration with an explicit counter**: `pc_unaryIter` (unary counter) and
   `pc_natIter` (binary counter at most the length of the iterated state), each from a
   polynomial bound on the encoding of `j` steps in terms of `|state| + j`.
5. **Tape operations**: `takeBlock` with a unary block size, as a list (`takeList`,
   `pc_takeList`); dropping a prefix (`pc_drop`); reading a block at a position (`pc_readAt`);
   the value of a block as a binary natural (`pc_blockVal`, `blockEquivFin_val`); splitting a
   tape into chunks (`chunks`, `pc_chunks`).
6. **Interpreters** (layer [F] facts for stages 2 and 3): `BitProg.run` on reads, coded reads,
   maps and coins (`bitProg_run_map`, `coinProg_run`); the prefix property
   `bitProg_run_takeList` (a program that fits in `T` bits gives the same result on the padded
   first `T` bits of a tape, the form in which `ContractRun` passes the tape to `a37Run`); the
   decoding of `BitCodec` blocks as list operations (`bitCodec_prod_symm`, `bitCodec_pi_symm`,
   `bitCodec_pow2_symm`, `bitCodec_bool_symm`); `CacheProg.runMemo` on reads and queries; the
   simulation of CPS-iterated cache programs by a state machine (`runMemo_cacheCpsIter`,
   `stepsProg_eq_cacheCpsIter` for the walk of A.37); and the lazy-cache query on a list memo
   table (`cacheQuery`, `runMemo_query_cacheQuery`, `pc_cacheQuery`).

## Caveat on cost

`PolyBit` (Solutions/PolyBit.lean) is an inductive class of bit-string maps. Its equivalence with
polynomial-time Turing machines is the standard simulation argument and is NOT formalized
(Mathlib's `TM2ComputableInPolyTime.comp` is `proof_wanted`). Every cost statement here is a
statement in the `PolyBit`/`RandAlg` model.
-/

namespace PurePrivacy1694.KST81

open Polynomial PurePrivacy1694.KSA37

/-! ## 1. The rational codec and the arithmetic contract -/

section RatCodec

/-- `Cited.encNat k` followed by `l` is the pair of the binary expansion of `k` with `l`. -/
theorem encNat_append (k : ℕ) (l : List Bool) : Cited.encNat k ++ l = bitPair k.bits l := by
  simp [Cited.encNat, bitPair]

/-- `Cited.encRat` as nested pairs: sign bit, then `bitPair |num| (bitPair den [])`. -/
theorem encRat_eq (q : ℚ) : Cited.encRat q =
    decide (q.num < 0) :: bitPair q.num.natAbs.bits (bitPair q.den.bits []) := by
  rw [Cited.encRat, encNat_append, ← encNat_append q.den [], List.append_nil]

/-- The decoder of `Cited.encRat`: sign bit, numerator magnitude and denominator. -/
def ratDecode (w : List Bool) : ℚ :=
  (bif w.headD false then -1 else 1) * (ofBits (bitFst w.tail) : ℚ) /
    (ofBits (bitFst (bitSnd w.tail)) : ℚ)

/-- `ratDecode` inverts `Cited.encRat`. -/
theorem ratDecode_encRat (q : ℚ) : ratDecode (Cited.encRat q) = q := by
  rw [encRat_eq]
  simp only [ratDecode, List.headD_cons, List.tail_cons, bitFst_bitPair, bitSnd_bitPair,
    ofBits_bits]
  have hnum : ((bif decide (q.num < 0) then -1 else 1 : ℚ) *
      ((q.num.natAbs : ℕ) : ℚ)) = (q.num : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    by_cases h : q.num < 0
    · have h' : (q.num : ℚ) < 0 := by exact_mod_cast h
      simp only [h, decide_true, cond_true, abs_of_neg h']
      ring
    · have h' : (0 : ℚ) ≤ (q.num : ℚ) := by exact_mod_cast not_lt.mp h
      simp only [h, decide_false, cond_false, abs_of_nonneg h']
      ring
  rw [hnum]
  exact Rat.num_div_den q

/-- Rationals in the format `Cited.encRat` (the encoder of Codex's `PolyRational.citedCodec`). -/
def ratCodec : Codec ℚ where
  encode := Cited.encRat
  decode := ratDecode
  decode_encode := ratDecode_encRat

/-- The encoder of `ratCodec`. -/
@[simp] theorem ratCodec_encode (q : ℚ) : ratCodec.encode q = Cited.encRat q := rfl

end RatCodec

/-! ## 2. Unary naturals and bit-string equality -/

section Unary

/-- Natural numbers in unary, in the format `KST81.unary` of the contracts. -/
def unaryCodec : Codec ℕ where
  encode := unary
  decode := List.length
  decode_encode _ := List.length_replicate

/-- The encoder of `unaryCodec`. -/
@[simp] theorem unaryCodec_encode (n : ℕ) : unaryCodec.encode n = List.replicate n true := rfl

/-- The length of a unary natural. -/
theorem unaryCodec_length (n : ℕ) : (unaryCodec.encode n).length = n := List.length_replicate

/-- The zero test in unary. -/
theorem pc_unaryIsZero : PolyComputable unaryCodec Codec.bool (fun n => decide (n = 0)) :=
  PolyComputable.bits_isEmpty.encode_congr unary (fun _ => rfl)
    (fun n => by cases n <;> rfl)

/-- The predecessor in unary. -/
theorem pc_unaryPred : PolyComputable unaryCodec unaryCodec (fun n => n - 1) :=
  PolyComputable.bits_tail.encode_congr unary (fun _ => rfl)
    (fun n => by cases n <;> simp [unary, List.replicate_succ])

/-- The successor in unary. -/
theorem pc_unarySucc : PolyComputable unaryCodec unaryCodec (fun n => n + 1) :=
  (PolyComputable.bits_consConst true).encode_congr unary (fun _ => rfl)
    (fun n => by simp [unary, List.replicate_succ])

/-- Unary addition. -/
theorem pc_unaryAdd : PolyComputable (unaryCodec.prod unaryCodec) unaryCodec
    (fun x => x.1 + x.2) :=
  ⟨_, PolyBit.unaryAppend PolyBit.fst PolyBit.snd, fun x => by
    show List.replicate (bitFst (bitPair (unary x.1) (unary x.2))).length true ++
      bitSnd (bitPair (unary x.1) (unary x.2)) = unary (x.1 + x.2)
    rw [bitFst_bitPair, bitSnd_bitPair]
    simp only [unary, List.length_replicate, List.replicate_append_replicate]⟩

/-- Unary multiplication. -/
theorem pc_unaryMul : PolyComputable (unaryCodec.prod unaryCodec) unaryCodec
    (fun x => x.1 * x.2) :=
  ⟨_, PolyBit.unaryMul PolyBit.fst PolyBit.snd, fun x => by simp⟩

end Unary

/-! ## 3. Control combinators on lists -/

section ListControl

variable {α β γ ε σ : Type*} {cα : Codec α} {cβ : Codec β} {cγ : Codec γ} {cε : Codec ε}
  {cσ : Codec σ}

/-- Prepending to a list. -/
theorem pc_listCons : PolyComputable (cβ.prod (Codec.list cβ)) (Codec.list cβ)
    (fun x => x.1 :: x.2) :=
  ⟨fun w => true :: w, PolyBit.cons true, fun _ => rfl⟩

/-- **Case distinction on a computed list**: `fnil` on the empty list, `fcons` on the input,
the head and the tail otherwise. -/
theorem pc_listCases {l : α → List β} {fnil : α → γ} {fcons : α × (β × List β) → γ}
    (hl : PolyComputable cα (Codec.list cβ) l) (hnil : PolyComputable cα cγ fnil)
    (hcons : PolyComputable (cα.prod (cβ.prod (Codec.list cβ))) cγ fcons) :
    PolyComputable cα cγ (fun x => match l x with
      | [] => fnil x
      | b :: t => fcons (x, b, t)) := by
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨N, hN, eN⟩ := hnil
  obtain ⟨C, hC, eC⟩ := hcons
  refine ⟨bitBranch L N N (fun w => C (bitPair w (L w).tail)),
    PolyBit.bitBranch hL hN hN
      (PolyBit.comp hC (PolyBit.pair PolyBit.id (PolyBit.comp PolyBit.tail hL))), fun x => ?_⟩
  rcases h : l x with _ | ⟨b, t⟩
  · rw [bitBranch_false (l := []) (by rw [eL, h]; rfl), eN]
    simp only [h]
  · rw [bitBranch_true (by rw [eL, h]; rfl), eL, h, Codec.list_encode_cons, List.tail_cons]
    simp only [h]
    exact eC (x, b, t)

/-- The encoding of an element of a list is no longer than the encoding of the list. -/
theorem list_encode_mem_le (c : Codec β) {l : List β} {b : β} (hb : b ∈ l) :
    (c.encode b).length ≤ ((Codec.list c).encode l).length := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    rw [Codec.list_encode_cons, List.length_cons, bitPair_length]
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := ih hb; omega

/-- Dropping a prefix does not lengthen the encoding of a list. -/
theorem list_encode_drop_le (c : Codec β) : ∀ (k : ℕ) (l : List β),
    ((Codec.list c).encode (l.drop k)).length ≤ ((Codec.list c).encode l).length
  | 0, _ => le_rfl
  | _ + 1, [] => le_rfl
  | k + 1, a :: t => by
    rw [List.drop_succ_cons, Codec.list_encode_cons, List.length_cons, bitPair_length]
    have := list_encode_drop_le c k t; omega

/-- An upper bound for the encoding of a list whose elements have bounded encodings. -/
theorem list_encode_length_le (c : Codec β) (l : List β) (B : ℕ)
    (h : ∀ b ∈ l, (c.encode b).length ≤ B) :
    ((Codec.list c).encode l).length ≤ 1 + l.length * (2 * B + 2) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Codec.list_encode_cons, List.length_cons, bitPair_length]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    rw [List.length_cons, add_mul, one_mul]
    omega

/-- The length of a list encoding as a sum over the elements. -/
theorem list_encode_length_eq (c : Codec β) (l : List β) :
    ((Codec.list c).encode l).length = 1 + (l.map fun b => 2 * (c.encode b).length + 2).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Codec.list_encode_cons, List.length_cons, bitPair_length, ih, List.map_cons,
      List.sum_cons]
    omega

/-- The length of the list encoding is unchanged by reversal. -/
theorem list_encode_reverse_length (c : Codec β) (l : List β) :
    ((Codec.list c).encode l.reverse).length = ((Codec.list c).encode l).length := by
  rw [list_encode_length_eq, list_encode_length_eq, List.map_reverse, List.sum_reverse]

/-- The length of the encoding of a concatenation. -/
theorem list_encode_append_length (c : Codec β) (l m : List β) :
    ((Codec.list c).encode (l ++ m)).length + 1 =
      ((Codec.list c).encode l).length + ((Codec.list c).encode m).length := by
  rw [list_encode_length_eq, list_encode_length_eq, list_encode_length_eq, List.map_append,
    List.sum_append]
  omega

/-- One step of a left fold with an environment `e`: consume the head of the list. -/
def foldStep (f : ε → σ → α → σ) : ε × σ × List α → ε × σ × List α
  | (e, s, []) => (e, s, [])
  | (e, s, a :: l) => (e, f e s a, l)

/-- The iterates of `foldStep`: fold over the first `k` elements. -/
theorem foldStep_iterate (f : ε → σ → α → σ) (e : ε) : ∀ (k : ℕ) (s : σ) (l : List α),
    (foldStep f)^[k] (e, s, l) = (e, (l.take k).foldl (f e) s, l.drop k)
  | 0, s, l => by simp
  | k + 1, s, [] => by
    rw [Function.iterate_succ_apply]
    show (foldStep f)^[k] (e, s, []) = _
    rw [foldStep_iterate f e k s []]
    simp
  | k + 1, s, a :: l => by
    rw [Function.iterate_succ_apply]
    show (foldStep f)^[k] (e, f e s a, l) = _
    rw [foldStep_iterate f e k]
    simp

/-- One fold step is polynomial bit-time. -/
theorem pc_foldStep {f : ε → σ → α → σ}
    (hf : PolyComputable (cε.prod (cσ.prod cα)) cσ (fun x => f x.1 x.2.1 x.2.2)) :
    PolyComputable (cε.prod (cσ.prod (Codec.list cα))) (cε.prod (cσ.prod (Codec.list cα)))
      (foldStep f) := by
  have h := pc_listCases (cα := cε.prod (cσ.prod (Codec.list cα))) (cγ := cε.prod (cσ.prod
      (Codec.list cα))) (l := fun x => x.2.2)
    (PolyComputable.snd.comp PolyComputable.snd) PolyComputable.id
    (PolyComputable.pair (PolyComputable.fst.comp PolyComputable.fst)
      (PolyComputable.pair
        (hf.comp (PolyComputable.pair (PolyComputable.fst.comp PolyComputable.fst)
          (PolyComputable.pair (PolyComputable.fst.comp (PolyComputable.snd.comp
            PolyComputable.fst)) (PolyComputable.fst.comp PolyComputable.snd))))
        (PolyComputable.snd.comp PolyComputable.snd)))
  refine h.congr ?_
  rintro ⟨e, s, l⟩
  cases l <;> rfl

/-- **Left fold with an environment**, given a polynomial bound `q` on the encodings of the
partial results in terms of the encoding of the input. -/
theorem pc_foldl {f : ε → σ → α → σ}
    (hf : PolyComputable (cε.prod (cσ.prod cα)) cσ (fun x => f x.1 x.2.1 x.2.2))
    (q : Polynomial ℕ)
    (hb : ∀ (e : ε) (s : σ) (l : List α), ∀ k ≤ l.length,
      (cσ.encode ((l.take k).foldl (f e) s)).length ≤
        q.eval ((cε.prod (cσ.prod (Codec.list cα))).encode (e, s, l)).length) :
    PolyComputable (cε.prod (cσ.prod (Codec.list cα))) cσ (fun x => x.2.2.foldl (f x.1) x.2.1) := by
  have hr : PolyComputable (cε.prod (cσ.prod (Codec.list cα))) (cε.prod (cσ.prod (Codec.list cα)))
      (fun x => (x.1, x.2.2.foldl (f x.1) x.2.1, ([] : List α))) := by
    refine (pc_foldStep hf).iterate_fixed X (3 * X + 2 * q + 2) (fun x => ?_)
    obtain ⟨e, s, l⟩ := x
    have hlen := Codec.list_encode_length cα l
    refine ⟨l.length, ?_, ?_, rfl, ?_⟩
    · simp only [eval_X, Codec.prod_encode, bitPair_length]
      omega
    · rw [foldStep_iterate]
      simp
    · intro k hk
      rw [foldStep_iterate]
      have h1 := hb e s l k hk
      have h2 := list_encode_drop_le cα k l
      simp only [Codec.prod_encode, bitPair_length, eval_add, eval_mul, eval_X, eval_ofNat]
        at h1 h2 ⊢
      omega
  exact (PolyComputable.fst.comp (PolyComputable.snd.comp hr)).congr (fun _ => rfl)

/-- The fold that pushes `g e a` onto an accumulator reverses the map. -/
theorem foldl_push_eq (g : ε → α → β) (e : ε) : ∀ (l : List α) (acc : List β),
    l.foldl (fun acc a => g e a :: acc) acc = (l.map (g e)).reverse ++ acc
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_push_eq g e l]
    simp

/-- **Map with an environment.** -/
theorem pc_map {g : ε → α → β} (hg : PolyComputable (cε.prod cα) cβ (fun x => g x.1 x.2)) :
    PolyComputable (cε.prod (Codec.list cα)) (Codec.list cβ) (fun x => x.2.map (g x.1)) := by
  obtain ⟨G, hG, eG⟩ := id hg
  obtain ⟨P, hP⟩ := hG.length_le
  have hgE : ∀ e a, (cβ.encode (g e a)).length ≤ P.eval ((cε.encode e).length * 2 + 1 +
      (cα.encode a).length) := by
    intro e a
    have := hP ((cε.prod cα).encode (e, a))
    rw [eG] at this
    simpa [bitPair_length, Nat.mul_comm] using this
  have hf : PolyComputable (cε.prod ((Codec.list cβ).prod cα)) (Codec.list cβ)
      (fun x => g x.1 x.2.2 :: x.2.1) :=
    pc_listCons.comp (PolyComputable.pair
      (hg.comp
        (PolyComputable.pair PolyComputable.fst (PolyComputable.snd.comp PolyComputable.snd)))
      (PolyComputable.fst.comp PolyComputable.snd))
  have hfold := pc_foldl (f := fun e acc a => g e a :: acc) hf
    (X + 1 + X * (2 * P.comp (3 * X) + 2)) (fun e s l k hk => ?_)
  · have hinit : PolyComputable (cε.prod (Codec.list cα))
        (cε.prod ((Codec.list cβ).prod (Codec.list cα))) (fun x => (x.1, ([] : List β), x.2)) :=
      PolyComputable.pair PolyComputable.fst
        (PolyComputable.pair (PolyComputable.const []) PolyComputable.snd)
    refine (PolyComputable.list_reverse.comp (hfold.comp hinit)).congr (fun x => ?_)
    simp only [foldl_push_eq, List.append_nil, List.reverse_reverse]
  · -- the accumulator after `k` steps
    set L := ((cε.prod ((Codec.list cβ).prod (Codec.list cα))).encode (e, s, l)).length with hL
    have hLe : (cε.encode e).length * 2 + 1 + ((Codec.list cα).encode l).length ≤ 3 * L := by
      simp only [hL, Codec.prod_encode, bitPair_length]; omega
    have hlL : ((Codec.list cα).encode l).length ≤ L := by
      simp only [hL, Codec.prod_encode, bitPair_length]; omega
    have hs : ((Codec.list cβ).encode s).length ≤ L := by
      simp only [hL, Codec.prod_encode, bitPair_length]; omega
    have hm : ∀ b ∈ ((l.take k).map (g e)).reverse, (cβ.encode b).length ≤ P.eval (3 * L) := by
      intro b hb
      rw [List.mem_reverse, List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      have ha' := list_encode_mem_le cα (List.mem_of_mem_take ha)
      exact (hgE e a).trans (polyEval_mono P (by omega))
    have h1 := list_encode_length_le cβ _ _ hm
    have h2 := list_encode_append_length cβ ((l.take k).map (g e)).reverse s
    have hk' : (((l.take k).map (g e)).reverse).length ≤ L := by
      simp only [List.length_reverse, List.length_map, List.length_take]
      have := Codec.list_encode_length cα l
      omega
    have h3 := Nat.mul_le_mul_right (2 * P.eval (3 * L) + 2) hk'
    rw [foldl_push_eq]
    simp only [eval_add, eval_mul, eval_X, eval_one, eval_comp, eval_ofNat]
    omega

end ListControl

/-! ### Equality and memo lookup -/

section Lookup

variable {α β ε : Type*} {cα : Codec α} {cβ : Codec β} {cε : Codec ε}

/-- Appending a `true` bit, the binary value determines a bit string. -/
theorem bits_ofBits_append_true (u : List Bool) : (ofBits (u ++ [true])).bits = u ++ [true] := by
  rw [bits_ofBits, List.reverse_append]
  simp [dropFalse]

/-- **Equality of bit strings.** -/
theorem pc_bitsEq : PolyComputable (Codec.bits.prod Codec.bits) Codec.bool
    (fun x => decide (x.1 = x.2)) := by
  have hv : PolyComputable Codec.bits Codec.nat (fun u => ofBits (u ++ [true])) :=
    (PolyComputable.nat_ofBits.comp (PolyComputable.bits_reverse.comp
      ((PolyComputable.bits_consConst true).comp PolyComputable.bits_reverse))).congr
      (fun u => by simp)
  have hle1 := PolyComputable.nat_le.comp
    (PolyComputable.pair (hv.comp PolyComputable.fst) (hv.comp PolyComputable.snd))
  have hle2 := PolyComputable.nat_le.comp
    (PolyComputable.pair (hv.comp PolyComputable.snd) (hv.comp PolyComputable.fst))
  refine (PolyComputable.cond hle1 hle2 (PolyComputable.const false)).congr (fun x => ?_)
  have key : x.1 = x.2 ↔ ofBits (x.1 ++ [true]) = ofBits (x.2 ++ [true]) :=
    ⟨fun h => by rw [h], fun h => by
      have := congrArg Nat.bits h
      rw [bits_ofBits_append_true, bits_ofBits_append_true] at this
      exact List.append_cancel_right this⟩
  by_cases h : x.1 = x.2
  · simp [h]
  · have h' : ofBits (x.1 ++ [true]) ≠ ofBits (x.2 ++ [true]) := fun e => h (key.mpr e)
    rcases Nat.lt_or_gt_of_ne h' with hlt | hgt
    · simp [h, hlt.le, not_le.mpr hlt]
    · simp [h, not_le.mpr hgt]

/-- Encodings are injective. -/
theorem codec_encode_injective (c : Codec α) : Function.Injective c.encode := by
  intro a b h
  rw [← c.decode_encode a, h, c.decode_encode]

/-- **Equality in any codec**: compare the encodings. -/
theorem pc_eq [DecidableEq α] (c : Codec α) : PolyComputable (c.prod c) Codec.bool (fun x => decide (x.1 = x.2)) := by
  obtain ⟨E, hE, eE⟩ := pc_bitsEq
  refine ⟨E, hE, fun x => ?_⟩
  have h := eE (c.encode x.1, c.encode x.2)
  rw [show (c.prod c).encode x = (Codec.bits.prod Codec.bits).encode (c.encode x.1, c.encode x.2)
    from rfl, h]
  show [decide (c.encode x.1 = c.encode x.2)] = [decide (x.1 = x.2)]
  congr 1
  exact decide_eq_decide.mpr (codec_encode_injective c).eq_iff

/-- Boolean conjunction of two computed Booleans. -/
theorem pc_and {f g : α → Bool} (hf : PolyComputable cα Codec.bool f)
    (hg : PolyComputable cα Codec.bool g) : PolyComputable cα Codec.bool (fun a => f a && g a) :=
  (PolyComputable.cond hf hg (PolyComputable.const false)).congr
    (fun a => by cases f a <;> rfl)

/-- Boolean negation of a computed Boolean. -/
theorem pc_not {f : α → Bool} (hf : PolyComputable cα Codec.bool f) :
    PolyComputable cα Codec.bool (fun a => !f a) :=
  (PolyComputable.cond hf (PolyComputable.const false) (PolyComputable.const true)).congr
    (fun a => by cases f a <;> rfl)

/-- Lookup in an association list with a default: the value stored at the first entry with the
given key, flagged `true`, or the default flagged `false` (the memo table of
`CacheProg.runMemo`). -/
def lookupD {α β : Type} [DecidableEq α] (d : β) (L : List (α × β)) (k : α) : Bool × β :=
  match LazyCache.memoLookup L k with
  | some v => (true, v)
  | none => (false, d)

/-- One step of the lookup fold. -/
private def lookStep {α β : Type} [DecidableEq α] (k : α) (acc : Bool × β) (p : α × β) : Bool × β :=
  bif acc.1 then acc else bif decide (k = p.1) then (true, p.2) else acc

private theorem foldl_lookStep_true {α β : Type} [DecidableEq α] (k : α) (v : β) :
    ∀ L : List (α × β), L.foldl (lookStep k) (true, v) = (true, v)
  | [] => rfl
  | _ :: L => foldl_lookStep_true k v L

private theorem foldl_lookStep {α β : Type} [DecidableEq α] (d : β) (k : α) :
    ∀ L : List (α × β), L.foldl (lookStep k) (false, d) = lookupD d L k
  | [] => rfl
  | (k', v') :: L => by
    rw [List.foldl_cons]
    by_cases h : k = k'
    · subst h
      simp [lookStep, lookupD, LazyCache.memoLookup, foldl_lookStep_true]
    · have e : lookStep k (false, d) (k', v') = (false, d) := by simp [lookStep, h]
      rw [e, foldl_lookStep d k L]
      simp only [lookupD, LazyCache.memoLookup, if_neg h]

private theorem foldl_lookStep_le {α β : Type} {cα : Codec α} {cβ : Codec β} [DecidableEq α]
    (k : α) :
    ∀ (L : List (α × β)) (acc : Bool × β), (cβ.encode (L.foldl (lookStep k) acc).2).length ≤
      max (cβ.encode acc.2).length ((Codec.list (cα.prod cβ)).encode L).length
  | [], acc => le_max_left _ _
  | p :: L, acc => by
    rw [List.foldl_cons]
    refine (foldl_lookStep_le (cα := cα) k L _).trans ?_
    have hp : (cβ.encode p.2).length ≤ ((Codec.list (cα.prod cβ)).encode (p :: L)).length := by
      rw [Codec.list_encode_cons, List.length_cons, bitPair_length]
      simp only [Codec.prod_encode, bitPair_length]; omega
    have hL : ((Codec.list (cα.prod cβ)).encode L).length ≤
        ((Codec.list (cα.prod cβ)).encode (p :: L)).length := by
      rw [Codec.list_encode_cons, List.length_cons, bitPair_length]; omega
    have hs : (cβ.encode (lookStep k acc p).2).length ≤
        max (cβ.encode acc.2).length (cβ.encode p.2).length := by
      unfold lookStep
      cases acc.1 <;> by_cases h : k = p.1 <;> simp [h]
    omega

/-- Taking a prefix does not lengthen the encoding of a list. -/
theorem list_encode_take_le (c : Codec α) : ∀ (k : ℕ) (l : List α),
    ((Codec.list c).encode (l.take k)).length ≤ ((Codec.list c).encode l).length
  | 0, l => by
    have := Codec.list_encode_length c l
    simp only [List.take_zero, Codec.list_encode_nil, List.length_singleton]; omega
  | _ + 1, [] => le_rfl
  | k + 1, a :: t => by
    rw [List.take_succ_cons, Codec.list_encode_cons, Codec.list_encode_cons, List.length_cons,
      List.length_cons, bitPair_length, bitPair_length]
    have := list_encode_take_le c k t; omega

/-- **Memo-table lookup** on association lists. -/
theorem pc_lookupD {α β : Type} {cα : Codec α} {cβ : Codec β} [DecidableEq α] (d : β) :
    PolyComputable ((Codec.list (cα.prod cβ)).prod cα) (Codec.bool.prod cβ)
      (fun x => lookupD d x.1 x.2) := by
  have hstep : PolyComputable (cα.prod ((Codec.bool.prod cβ).prod (cα.prod cβ)))
      (Codec.bool.prod cβ) (fun x => lookStep x.1 x.2.1 x.2.2) := by
    refine (PolyComputable.cond (PolyComputable.fst.comp (PolyComputable.fst.comp
      PolyComputable.snd)) (PolyComputable.fst.comp PolyComputable.snd)
      (PolyComputable.cond ((pc_eq cα).comp (PolyComputable.pair PolyComputable.fst
        (PolyComputable.fst.comp (PolyComputable.snd.comp PolyComputable.snd))))
        (PolyComputable.pair (PolyComputable.const true)
          (PolyComputable.snd.comp (PolyComputable.snd.comp PolyComputable.snd)))
        (PolyComputable.fst.comp PolyComputable.snd))).congr (fun _ => rfl)
  have hfold := pc_foldl (cε := cα) (cσ := Codec.bool.prod cβ) (cα := cα.prod cβ)
    (f := lookStep) hstep (X + 3) (fun e s l k _ => by
      have h1 := foldl_lookStep_le (cα := cα) (cβ := cβ) e (l.take k) s
      have h2 := list_encode_take_le (cα.prod cβ) k l
      simp only [Codec.prod_encode, bitPair_length, Codec.bool_encode, List.length_singleton,
        eval_add, eval_X, eval_ofNat] at h1 h2 ⊢
      omega)
  refine (hfold.comp (PolyComputable.pair PolyComputable.snd (PolyComputable.pair
    (PolyComputable.const (false, d)) PolyComputable.fst))).congr (fun x => ?_)
  exact foldl_lookStep d x.2 x.1

end Lookup

/-! ## 4. Bounded iteration with an explicit counter -/

section Counter

variable {σ : Type*} {cσ : Codec σ}

/-- One counted round: stop at zero, otherwise decrement the counter and step. -/
def countStep (step : σ → σ) (x : ℕ × σ) : ℕ × σ :=
  bif decide (x.1 = 0) then x else (x.1 - 1, step x.2)

/-- The iterates of `countStep`. -/
theorem countStep_iterate (step : σ → σ) : ∀ (j k : ℕ) (s : σ),
    (countStep step)^[j] (k, s) = (k - j, step^[min j k] s)
  | 0, k, s => by simp
  | j + 1, 0, s => by
    rw [Function.iterate_succ_apply]
    have e : countStep step (0, s) = (0, s) := by simp [countStep]
    rw [e, countStep_iterate step j 0 s]
    simp
  | j + 1, k + 1, s => by
    rw [Function.iterate_succ_apply]
    have e : countStep step (k + 1, s) = (k, step s) := by simp [countStep]
    rw [e, countStep_iterate step j k (step s), Nat.add_sub_add_right, Nat.add_min_add_right,
      Function.iterate_succ_apply]

/-- `(a + j)` has at most `size a + j` binary digits. -/
theorem size_add_le (a j : ℕ) : (a + j).size ≤ a.size + j := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self a
  have h2 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h3 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith

/-- **Iteration with a unary counter**: `step^[k] s` from `(k, s)`, given a polynomial bound
on the encodings of `j` steps from `s` in terms of `|s| + j`. -/
theorem pc_unaryIter {step : σ → σ} (hs : PolyComputable cσ cσ step) (q : Polynomial ℕ)
    (hb : ∀ (s : σ) (j : ℕ), (cσ.encode (step^[j] s)).length ≤ q.eval ((cσ.encode s).length + j)) :
    PolyComputable (unaryCodec.prod cσ) cσ (fun x => step^[x.1] x.2) := by
  have hc : PolyComputable (unaryCodec.prod cσ) (unaryCodec.prod cσ) (countStep step) :=
    (PolyComputable.cond (pc_unaryIsZero.comp PolyComputable.fst) PolyComputable.id
      (PolyComputable.pair (pc_unaryPred.comp PolyComputable.fst)
        (hs.comp PolyComputable.snd))).congr (fun _ => rfl)
  have hr : PolyComputable (unaryCodec.prod cσ) (unaryCodec.prod cσ)
      (fun x => (0, step^[x.1] x.2)) := by
    refine hc.iterate_fixed X (X + q.comp (2 * X)) (fun x => ?_)
    obtain ⟨k, s⟩ := x
    refine ⟨k, ?_, ?_, ?_, ?_⟩
    · simp only [eval_X, Codec.prod_encode, bitPair_length, unaryCodec_length]
      omega
    · rw [countStep_iterate]
      simp
    · simp [countStep]
    · intro j hj
      rw [countStep_iterate]
      have h1 := hb s (min j k)
      have h2 : (cσ.encode s).length + min j k ≤
          2 * ((unaryCodec.prod cσ).encode (k, s)).length := by
        simp only [Codec.prod_encode, bitPair_length, unaryCodec_length]
        omega
      have h3 := polyEval_mono q h2
      simp only [Codec.prod_encode, bitPair_length, unaryCodec_length, eval_add, eval_X,
        eval_comp, eval_mul, eval_ofNat] at h1 h3 ⊢
      omega
  exact (PolyComputable.snd.comp hr).congr (fun _ => rfl)

/-- **Iteration with a binary counter** that is at most the length of the iterated state:
`step^[k] s` from `(k, s)` whenever `k ≤ |s|`. -/
theorem pc_natIter {step : σ → σ} (hs : PolyComputable cσ cσ step) (q : Polynomial ℕ)
    (hb : ∀ (s : σ) (j : ℕ), (cσ.encode (step^[j] s)).length ≤ q.eval ((cσ.encode s).length + j)) :
    ∃ F : ℕ × σ → σ, PolyComputable (Codec.nat.prod cσ) cσ F ∧
      ∀ (k : ℕ) (s : σ), k ≤ (cσ.encode s).length → F (k, s) = step^[k] s := by
  have hc : PolyComputable (Codec.nat.prod cσ) (Codec.nat.prod cσ) (countStep step) :=
    (PolyComputable.cond (PolyComputable.nat_isZero.comp PolyComputable.fst) PolyComputable.id
      (PolyComputable.pair (PolyComputable.nat_sub.comp (PolyComputable.pair PolyComputable.fst
        (PolyComputable.const 1))) (hs.comp PolyComputable.snd))).congr (fun _ => rfl)
  have hit := hc.iterate X (X + q.comp (2 * X)) (fun x j hj => by
    obtain ⟨k, s⟩ := x
    rw [countStep_iterate]
    have h1 := hb s (min j k)
    have h0 : (k - j).size ≤ k.size := Nat.size_le_size (Nat.sub_le k j)
    simp only [eval_X] at hj
    have h2 : (cσ.encode s).length + min j k ≤
        2 * ((Codec.nat.prod cσ).encode (k, s)).length := by
      simp only [Codec.prod_encode, bitPair_length] at hj ⊢
      omega
    have h3 := polyEval_mono q h2
    simp only [Codec.prod_encode, bitPair_length, Codec.nat_encode_length, eval_add, eval_X,
      eval_comp, eval_mul, eval_ofNat] at h1 h3 ⊢
    omega)
  refine ⟨_, PolyComputable.snd.comp hit, fun k s hk => ?_⟩
  simp only [eval_X]
  rw [countStep_iterate]
  have : k ≤ ((Codec.nat.prod cσ).encode (k, s)).length := by
    simp only [Codec.prod_encode, bitPair_length]; omega
  rw [min_eq_right this]

/-- Unary to binary. -/
theorem pc_unaryToNat : PolyComputable unaryCodec Codec.nat (fun n => n) := by
  have h := pc_unaryIter (cσ := Codec.nat) PolyComputable.nat_succ X (fun a j => by
    rw [Nat.succ_iterate]
    simp only [Codec.nat_encode_length, eval_X]
    exact size_add_le a j)
  refine (h.comp (PolyComputable.pair PolyComputable.id (PolyComputable.const 0))).congr
    (fun n => ?_)
  simp [Nat.succ_iterate]

end Counter

/-! ## 5. Tape operations -/

section Tape

/-- The first `k` bits of a list, padded with `false`: `takeBlock k l` as a list. -/
def takeList (k : ℕ) (l : List Bool) : List Bool := List.ofFn (takeBlock k l)

/-- `takeList` has `k` bits. -/
@[simp] theorem takeList_length (k : ℕ) (l : List Bool) : (takeList k l).length = k :=
  List.length_ofFn

/-- `takeList` is `takeBlock` read back. -/
theorem takeBlock_eq_get (k : ℕ) (l : List Bool) (i : Fin k) :
    takeBlock k l i = (takeList k l)[i.1]'(by simp) := by
  simp [takeList]

/-- One more bit of `takeList`. -/
theorem takeList_succ (k : ℕ) (l : List Bool) :
    takeList (k + 1) l = l.headD false :: takeList k l.tail := by
  unfold takeList
  rw [List.ofFn_succ]
  congr 1
  · cases l <;> simp [takeBlock]
  · congr 1
    funext i
    cases l <;> simp [takeBlock]

/-- `takeList` of a long enough list is `List.take`. -/
theorem takeList_of_le {k : ℕ} {l : List Bool} (h : k ≤ l.length) : takeList k l = l.take k := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [takeList, List.getElem_ofFn, takeBlock, List.getElem_take]
  rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

/-- Dropping one more bit. -/
theorem drop_succ_eq_tail_drop (j : ℕ) (l : List Bool) : l.drop (j + 1) = l.tail.drop j := by
  cases l <;> simp

/-- Iterated `tail` is `drop`. -/
theorem tail_iterate (j : ℕ) : ∀ l : List Bool, List.tail^[j] l = l.drop j := by
  induction j with
  | zero => intro l; rfl
  | succ j ih => intro l; rw [Function.iterate_succ_apply, ih, drop_succ_eq_tail_drop]

/-- **Dropping a prefix of unary length.** -/
theorem pc_drop : PolyComputable (unaryCodec.prod Codec.bits) Codec.bits
    (fun x => x.2.drop x.1) := by
  refine (pc_unaryIter (cσ := Codec.bits) PolyComputable.bits_tail X (fun l j => ?_)).congr
    (fun x => tail_iterate x.1 x.2)
  rw [tail_iterate]
  simp only [Codec.bits_encode, List.length_drop, eval_X]
  omega

/-- One step of `takeList`: move the head (or a padding `false`) to the accumulator. -/
private def takeStep (x : List Bool × List Bool) : List Bool × List Bool :=
  (x.1.tail, x.1.headD false :: x.2)

private theorem takeStep_iterate : ∀ (j : ℕ) (l acc : List Bool),
    takeStep^[j] (l, acc) = (l.drop j, (takeList j l).reverse ++ acc)
  | 0, l, acc => by simp [takeList]
  | j + 1, l, acc => by
    rw [Function.iterate_succ_apply]
    show takeStep^[j] (l.tail, l.headD false :: acc) = _
    rw [takeStep_iterate j, takeList_succ, drop_succ_eq_tail_drop]
    simp

/-- **`takeBlock` with a unary block size**, as a list of bits. -/
theorem pc_takeList : PolyComputable (unaryCodec.prod Codec.bits) Codec.bits
    (fun x => takeList x.1 x.2) := by
  have hs : PolyComputable (Codec.bits.prod Codec.bits) (Codec.bits.prod Codec.bits) takeStep :=
    PolyComputable.pair (PolyComputable.bits_tail.comp PolyComputable.fst)
      (PolyComputable.bits_cons ((PolyComputable.bits_headD false).comp PolyComputable.fst)
        PolyComputable.snd)
  have h := pc_unaryIter hs X (fun x j => by
    obtain ⟨l, acc⟩ := x
    rw [takeStep_iterate]
    simp only [Codec.prod_encode, Codec.bits_encode, bitPair_length, List.length_drop,
      List.length_append, List.length_reverse, takeList_length, eval_X]
    omega)
  refine (PolyComputable.bits_reverse.comp (PolyComputable.snd.comp (h.comp
    (PolyComputable.pair PolyComputable.fst (PolyComputable.pair PolyComputable.snd
      (PolyComputable.const ([] : List Bool))))))).congr (fun x => ?_)
  simp [takeStep_iterate]

/-- **Reading a block of `k` bits at position `pos`** (both unary). -/
theorem pc_readAt : PolyComputable (unaryCodec.prod (unaryCodec.prod Codec.bits)) Codec.bits
    (fun x => takeList x.2.1 (x.2.2.drop x.1)) :=
  pc_takeList.comp (PolyComputable.pair (PolyComputable.fst.comp PolyComputable.snd)
    (pc_drop.comp (PolyComputable.pair PolyComputable.fst
      (PolyComputable.snd.comp PolyComputable.snd))))

/-- The value of a block of bits, little-endian. -/
theorem ofBits_ofFn : ∀ {k : ℕ} (b : Fin k → Bool),
    ofBits (List.ofFn b) = ∑ i : Fin k, (b i).toNat * 2 ^ (i : ℕ)
  | 0, b => by simp
  | k + 1, b => by
    rw [List.ofFn_succ, ofBits_cons, ofBits_ofFn (fun i => b i.succ), Fin.sum_univ_succ,
      Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The `k`-bit integer read by `blockEquivFin` (and `BitCodec.pow2`) is the binary value of
the block. -/
theorem blockEquivFin_val (k : ℕ) (b : Fin k → Bool) :
    ((SBM1694FiniteWalk.blockEquivFin k b : Fin (2 ^ k)) : ℕ) = ofBits (List.ofFn b) := by
  rw [ofBits_ofFn]
  simp only [SBM1694FiniteWalk.blockEquivFin, Equiv.trans_apply, finFunctionFinEquiv_apply,
    Equiv.piCongrRight_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((finTwoEquiv.symm (b i) : Fin 2) : ℕ) * 2 ^ (i : ℕ) = (b i).toNat * 2 ^ (i : ℕ)
  cases b i <;> rfl

/-- **The value of a block of `k` bits read from a tape**, as a binary natural. -/
theorem pc_blockVal : PolyComputable (unaryCodec.prod Codec.bits) Codec.nat
    (fun x => ofBits (takeList x.1 x.2)) :=
  PolyComputable.nat_ofBits.comp pc_takeList

/-- Splitting a tape into `p` consecutive chunks of `b` bits. -/
def chunks (b : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | p + 1, l => takeList b l :: chunks b p (l.drop b)

/-- The number of chunks. -/
@[simp] theorem chunks_length (b : ℕ) : ∀ (p : ℕ) (l : List Bool), (chunks b p l).length = p
  | 0, _ => rfl
  | p + 1, l => by simp [chunks, chunks_length b p]

/-- The chunks are the blocks at positions `j b`. -/
theorem chunks_getElem (b : ℕ) : ∀ (p : ℕ) (l : List Bool) (j : ℕ) (hj : j < (chunks b p l).length),
    (chunks b p l)[j] = takeList b (l.drop (j * b))
  | 0, _, _, hj => by simp at hj
  | p + 1, l, 0, _ => by simp [chunks]
  | p + 1, l, j + 1, hj => by
    simp only [chunks, List.getElem_cons_succ]
    rw [chunks_getElem b p (l.drop b) j (by simpa [chunks] using hj), List.drop_drop]
    congr 2
    ring

private def chunkStep (x : ℕ × List Bool × List (List Bool)) : ℕ × List Bool × List (List Bool) :=
  (x.1, x.2.1.drop x.1, takeList x.1 x.2.1 :: x.2.2)

private theorem chunkStep_iterate (b : ℕ) : ∀ (j : ℕ) (l : List Bool) (acc : List (List Bool)),
    chunkStep^[j] (b, l, acc) = (b, l.drop (j * b), (chunks b j l).reverse ++ acc)
  | 0, l, acc => by simp [chunks]
  | j + 1, l, acc => by
    rw [Function.iterate_succ_apply]
    show chunkStep^[j] (b, l.drop b, takeList b l :: acc) = _
    rw [chunkStep_iterate b j, List.drop_drop]
    simp only [chunks, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    ring_nf

/-- **Splitting a tape into chunks** (chunk size and number of chunks in unary). -/
theorem pc_chunks : PolyComputable (unaryCodec.prod (unaryCodec.prod Codec.bits))
    (Codec.list Codec.bits) (fun x => chunks x.1 x.2.1 x.2.2) := by
  have hs : PolyComputable (unaryCodec.prod (Codec.bits.prod (Codec.list Codec.bits)))
      (unaryCodec.prod (Codec.bits.prod (Codec.list Codec.bits))) chunkStep :=
    PolyComputable.pair PolyComputable.fst (PolyComputable.pair
      (pc_drop.comp (PolyComputable.pair PolyComputable.fst
        (PolyComputable.fst.comp PolyComputable.snd)))
      (pc_listCons.comp (PolyComputable.pair (pc_takeList.comp (PolyComputable.pair
        PolyComputable.fst (PolyComputable.fst.comp PolyComputable.snd)))
        (PolyComputable.snd.comp PolyComputable.snd))))
  have h := pc_unaryIter hs (X * X + 3 * X) (fun x j => by
    obtain ⟨b, l, acc⟩ := x
    rw [chunkStep_iterate]
    have h1 := list_encode_append_length Codec.bits (chunks b j l).reverse acc
    have h2 := list_encode_length_le Codec.bits (chunks b j l).reverse b (fun c hc => by
      rw [List.mem_reverse] at hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      rw [chunks_getElem]
      simp)
    have h3 : (chunks b j l).reverse.length = j := by simp
    rw [h3] at h2
    simp only [Codec.prod_encode, Codec.bits_encode, bitPair_length, unaryCodec_length,
      List.length_drop, eval_add, eval_mul, eval_X, eval_ofNat] at h1 h2 ⊢
    have h5 : l.length - j * b ≤ l.length := Nat.sub_le _ _
    have h4 : j * (2 * b + 2) ≤ (2 * b + 1 + (2 * l.length + 1 +
        ((Codec.list Codec.bits).encode acc).length) + j) * (2 * b + 1 + (2 * l.length + 1 +
        ((Codec.list Codec.bits).encode acc).length) + j) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega)
  refine (PolyComputable.list_reverse.comp (PolyComputable.snd.comp (PolyComputable.snd.comp
    (h.comp (PolyComputable.pair (PolyComputable.fst.comp PolyComputable.snd)
      (PolyComputable.pair PolyComputable.fst (PolyComputable.pair
        (PolyComputable.snd.comp PolyComputable.snd)
        (PolyComputable.const ([] : List (List Bool)))))))))).congr (fun x => ?_)
  simp [chunkStep_iterate]

end Tape

/-! ## 6. The interpreters (layer [F] facts for stages 2 and 3) -/

section Interpreter

/-- Reading inside the first `T` bits of `takeList T l` reads the bits of `l`. -/
theorem takeBlock_takeList {k T : ℕ} (h : k ≤ T) (l : List Bool) :
    takeBlock k (takeList T l) = takeBlock k l := by
  funext i
  have hi : (i : ℕ) < T := lt_of_lt_of_le i.2 h
  simp only [takeBlock, takeList]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  rfl

/-- Dropping a prefix of a padded block. -/
theorem takeList_drop (k T : ℕ) (l : List Bool) :
    (takeList T l).drop k = takeList (T - k) (l.drop k) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_drop, takeList, List.getElem_ofFn, takeBlock,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `takeBlock` of the padded list of a block returns the block. -/
theorem takeBlock_ofFn {k : ℕ} (b : Fin k → Bool) : takeBlock k (List.ofFn b) = b := by
  simpa using takeBlock_ofFn_append b []

/-- `takeBlock k (takeList k l) = takeBlock k l`. -/
theorem takeBlock_takeList_self (k : ℕ) (l : List Bool) :
    takeBlock k (takeList k l) = takeBlock k l :=
  takeBlock_ofFn _

section BitProgRun

variable {α β X : Type}

/-- Running `ret`. -/
@[simp] theorem bitProg_run_ret (a : α) (l : List Bool) : (BitProg.ret a).run l = a := rfl

/-- Running `read`. -/
@[simp] theorem bitProg_run_read (k : ℕ) (c : (Fin k → Bool) → BitProg α) (l : List Bool) :
    (BitProg.read k c).run l = (c (takeBlock k l)).run (l.drop k) := rfl

/-- Running a coded read. -/
theorem bitProg_run_readU (c : BitCodec X) (k : X → BitProg α) (l : List Bool) :
    (BitProg.readU c k).run l = (k (c.equiv.symm (takeBlock c.bits l))).run (l.drop c.bits) :=
  rfl

/-- Running a post-composition. -/
theorem bitProg_run_map (f : α → β) : ∀ (p : BitProg α) (l : List Bool),
    (p.map f).run l = f (p.run l)
  | .ret _, _ => rfl
  | .read k c, l => by
    show ((c (takeBlock k l)).map f).run (l.drop k) = _
    rw [bitProg_run_map f (c (takeBlock k l))]
    rfl

/-- **The prefix property of the tape reader**: a program that reads at most `T` bits on every
path gives the same result on the first `T` bits of a tape (padded with `false`), the format in
which `ContractRun` hands the tape to `a37Run`. -/
theorem bitProg_run_takeList : ∀ (p : BitProg α) {T : ℕ} (l : List Bool), p.Fits T →
    p.run (takeList T l) = p.run l
  | .ret _, _, _, _ => rfl
  | .read k c, T, l, h => by
    rw [bitProg_run_read, bitProg_run_read, takeBlock_takeList h.1, takeList_drop]
    exact bitProg_run_takeList (c (takeBlock k l)) (l.drop k) (h.2 _)

/-- The tape of `ContractRun`: the first `T` bits of a longer fair tape, read back as a list. -/
theorem ofFn_takeBlock_ofFn {T M : ℕ} (h : T ≤ M) (tape : Fin M → Bool) :
    List.ofFn (takeBlock T (List.ofFn tape)) = (List.ofFn tape).take T :=
  takeList_of_le (by simpa using h)

/-- A dyadic coin read from `b` bits: `true` when the `b`-bit value is below `num`. -/
theorem coinProg_run (b num : ℕ) (k : Bool → BitProg α) (l : List Bool) :
    (coinProg b num k).run l = (k (decide (ofBits (takeList b l) < num))).run (l.drop b) := by
  unfold coinProg
  rw [bitProg_run_read, blockEquivFin_val]
  rfl

/-- Uniform canonical labels: the next `n − 1` bits. -/
theorem readUC_run (n : ℕ) (l : List Bool) : (readUC n).run l = takeBlock (n - 1) l := rfl

/-- One coded bit is the head of the tape. -/
theorem bitCodec_bool_symm (l : List Bool) :
    BitCodec.bool.equiv.symm (takeBlock BitCodec.bool.bits l) = l.headD false := by
  cases l <;> rfl

/-- **Decoding a pair**: the first component from the first block, the second from the rest. -/
theorem bitCodec_prod_symm {Y : Type} (a : BitCodec X) (b : BitCodec Y) (l : List Bool) :
    (BitCodec.prod a b).equiv.symm (takeBlock (BitCodec.prod a b).bits l) =
      (a.equiv.symm (takeBlock a.bits l), b.equiv.symm (takeBlock b.bits (l.drop a.bits))) := by
  show (a.equiv.symm (fun i => takeBlock (a.bits + b.bits) l (Fin.castAdd b.bits i)),
      b.equiv.symm (fun i => takeBlock (a.bits + b.bits) l (Fin.natAdd a.bits i))) = _
  refine Prod.ext rfl ?_
  show b.equiv.symm _ = b.equiv.symm _
  congr 1
  funext i
  simp only [takeBlock, Fin.val_natAdd, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **Decoding a tuple**: component `j` from the block at position `j · a.bits`. -/
theorem bitCodec_pi_symm (p : ℕ) (a : BitCodec X) (l : List Bool) (j : Fin p) :
    (BitCodec.pi p a).equiv.symm (takeBlock (BitCodec.pi p a).bits l) j =
      a.equiv.symm (takeBlock a.bits (l.drop (j * a.bits))) := by
  show a.equiv.symm (fun i => takeBlock (p * a.bits) l (finProdFinEquiv (j, i))) = _
  congr 1
  funext i
  simp only [takeBlock, finProdFinEquiv_apply_val, List.getD_eq_getElem?_getD,
    List.getElem?_drop]
  congr 2
  ring

/-- **Decoding a `k`-bit integer**: its value is the binary value of the block. -/
theorem bitCodec_pow2_symm (k : ℕ) (l : List Bool) :
    (((BitCodec.pow2 k).equiv.symm (takeBlock (BitCodec.pow2 k).bits l) : Fin (2 ^ k)) : ℕ) =
      ofBits (takeList k l) := by
  simp only [BitCodec.pow2, Equiv.symm_symm]
  exact blockEquivFin_val k _

end BitProgRun

section CacheProgRun

variable {K τ α X : Type} [DecidableEq K]

/-- Running `ret` with a memo table. -/
@[simp] theorem runMemo_ret (m : ℕ) (dec : (Fin m → Bool) → τ) (a : α) (L : List (K × τ))
    (l : List Bool) : CacheProg.runMemo m dec (.ret a) L l = a := rfl

/-- Running `read` with a memo table. -/
@[simp] theorem runMemo_read (m : ℕ) (dec : (Fin m → Bool) → τ) (k : ℕ)
    (c : (Fin k → Bool) → CacheProg K τ α) (L : List (K × τ)) (l : List Bool) :
    CacheProg.runMemo m dec (.read k c) L l = CacheProg.runMemo m dec (c (takeBlock k l)) L (l.drop k) :=
  rfl

/-- Running a coded read with a memo table. -/
theorem runMemo_readU (m : ℕ) (dec : (Fin m → Bool) → τ) (c : BitCodec X)
    (k : X → CacheProg K τ α) (L : List (K × τ)) (l : List Bool) :
    CacheProg.runMemo m dec (CacheProg.readU c k) L l =
      CacheProg.runMemo m dec (k (c.equiv.symm (takeBlock c.bits l))) L (l.drop c.bits) := rfl

/-- A query of a stored key reads nothing. -/
theorem runMemo_query_some (m : ℕ) (dec : (Fin m → Bool) → τ) (x : K)
    (c : τ → CacheProg K τ α) {L : List (K × τ)} {t : τ}
    (h : LazyCache.memoLookup L x = some t)
    (l : List Bool) :
    CacheProg.runMemo m dec (.query x c) L l = CacheProg.runMemo m dec (c t) L l := by
  simp only [CacheProg.runMemo, h]

/-- A query of a new key reads and stores a fresh block. -/
theorem runMemo_query_none (m : ℕ) (dec : (Fin m → Bool) → τ) (x : K)
    (c : τ → CacheProg K τ α) {L : List (K × τ)} (h : LazyCache.memoLookup L x = none)
    (l : List Bool) :
    CacheProg.runMemo m dec (.query x c) L l =
      CacheProg.runMemo m dec (c (dec (takeBlock m l))) ((x, dec (takeBlock m l)) :: L)
        (l.drop m) := by
  simp only [CacheProg.runMemo, h]

/-- CPS iteration of a step of cache programs: `j` steps from `x`, then the continuation. -/
def cacheCpsIter (stepP : X → (X → CacheProg K τ α) → CacheProg K τ α) :
    ℕ → X → (X → CacheProg K τ α) → CacheProg K τ α
  | 0, x, k => k x
  | j + 1, x, k => cacheCpsIter stepP j x fun x' => stepP x' k

/-- **Simulation of CPS-iterated cache programs by a state machine.** If every configuration
`c = (x, memo, tape)` related to a machine state `s` runs one program step like some
configuration related to `δ s`, then `j` program steps run like a configuration related to
`δ^[j] s`. -/
theorem runMemo_cacheCpsIter {S : Type} (m : ℕ) (dec : (Fin m → Bool) → τ)
    (stepP : X → (X → CacheProg K τ α) → CacheProg K τ α) (δ : S → S)
    (rel : S → X × List (K × τ) × List Bool → Prop)
    (h : ∀ s c, rel s c → ∀ k : X → CacheProg K τ α, ∃ c', rel (δ s) c' ∧
      CacheProg.runMemo m dec (stepP c.1 k) c.2.1 c.2.2 =
        CacheProg.runMemo m dec (k c'.1) c'.2.1 c'.2.2) :
    ∀ (j : ℕ) (s : S) (c : X × List (K × τ) × List Bool), rel s c →
      ∀ k : X → CacheProg K τ α, ∃ c', rel (δ^[j] s) c' ∧
        CacheProg.runMemo m dec (cacheCpsIter stepP j c.1 k) c.2.1 c.2.2 =
          CacheProg.runMemo m dec (k c'.1) c'.2.1 c'.2.2
  | 0, _, c, hc, _ => ⟨c, hc, rfl⟩
  | j + 1, s, c, hc, k => by
    obtain ⟨c₁, h₁, e₁⟩ := runMemo_cacheCpsIter m dec stepP δ rel h j s c hc
      (fun x' => stepP x' k)
    obtain ⟨c₂, h₂, e₂⟩ := h _ c₁ h₁ k
    refine ⟨c₂, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact h₂
    · exact e₁.trans e₂

/-- The walk of Algorithm A.37 is a CPS iteration of its step program. -/
theorem stepsProg_eq_cacheCpsIter {n : ℕ} {Sk Tp : Type} {I : A37Inputs n Sk Tp}
    (F : A37Finite I) [Nonempty Tp] (G : KSMain.Graph n) (T : Sk) {β : Type} :
    ∀ (j : ℕ) (y : Cited.E n) (k : Cited.E n → WalkProg n Tp β),
      F.stepsProg G T j y k = cacheCpsIter (fun y k => F.stepProg G T y k) j y k
  | 0, _, _ => rfl
  | j + 1, y, k => by
    show F.stepsProg G T j y (fun y' => F.stepProg G T y' k) = _
    rw [stepsProg_eq_cacheCpsIter F G T j]
    rfl

end CacheProgRun

/-! ### The lazy cache on a list memo table -/

section CacheQuery

variable {K α : Type} [DecidableEq K]

/-- **One lazy-cache query on a list memo table** (blocks stored as lists of bits): the stored
block of key `x`, or a fresh block of `m` bits read from the tape and stored in front. Returns
the block, the new table and the rest of the tape. -/
def cacheQuery (m : ℕ) (L : List (K × List Bool)) (x : K) (l : List Bool) :
    List Bool × List (K × List Bool) × List Bool :=
  match LazyCache.memoLookup L x with
  | some t => (t, L, l)
  | none => (takeList m l, (x, takeList m l) :: L, l.drop m)

/-- A memo table of blocks as a memo table of lists of bits. -/
def memoList {m : ℕ} (L : List (K × (Fin m → Bool))) : List (K × List Bool) :=
  L.map fun p => (p.1, List.ofFn p.2)

/-- The memo table of `CacheProg.runMemo` after a query (blocks decoded by `id`). -/
def memoAfter (m : ℕ) (L : List (K × (Fin m → Bool))) (x : K) (l : List Bool) :
    List (K × (Fin m → Bool)) :=
  match LazyCache.memoLookup L x with
  | some _ => L
  | none => (x, takeBlock m l) :: L

private theorem memoLookup_memoList {m : ℕ} (x : K) : ∀ L : List (K × (Fin m → Bool)),
    LazyCache.memoLookup (memoList L) x = (LazyCache.memoLookup L x).map List.ofFn
  | [] => rfl
  | (k', t) :: L => by
    simp only [memoList, List.map_cons, LazyCache.memoLookup] at *
    split_ifs
    · rfl
    · exact memoLookup_memoList x L

/-- **A query of the walk's cache as a list operation**: running `query x c` from the memo table
`L` is running `c` on the block returned by `cacheQuery` on `memoList L` (decoded by
`takeBlock`), from the table `memoAfter` and the rest of the tape returned by `cacheQuery`; and the
table returned by `cacheQuery` is `memoList` of `memoAfter`. -/
theorem runMemo_query_cacheQuery (m : ℕ) (x : K)
    (c : (Fin m → Bool) → CacheProg K (Fin m → Bool) α) (L : List (K × (Fin m → Bool)))
    (l : List Bool) :
    CacheProg.runMemo m id (.query x c) L l =
        CacheProg.runMemo m id (c (takeBlock m (cacheQuery m (memoList L) x l).1))
          (memoAfter m L x l) (cacheQuery m (memoList L) x l).2.2 ∧
      (cacheQuery m (memoList L) x l).2.1 = memoList (memoAfter m L x l) := by
  have e := memoLookup_memoList (m := m) x L
  cases h : LazyCache.memoLookup L x with
  | some t =>
    rw [h, Option.map_some] at e
    simp only [cacheQuery, memoAfter, e, h, takeBlock_ofFn]
    exact ⟨runMemo_query_some m id x c h l, trivial⟩
  | none =>
    rw [h, Option.map_none] at e
    simp only [cacheQuery, memoAfter, e, h, takeBlock_takeList_self]
    exact ⟨runMemo_query_none m id x c h l, rfl⟩

/-- **The lazy-cache query is polynomial bit-time** (block size in unary). -/
theorem pc_cacheQuery {cK : Codec K} :
    PolyComputable (unaryCodec.prod ((Codec.list (cK.prod Codec.bits)).prod (cK.prod Codec.bits)))
      (Codec.bits.prod ((Codec.list (cK.prod Codec.bits)).prod Codec.bits))
      (fun x => cacheQuery x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hlook : PolyComputable
      (unaryCodec.prod ((Codec.list (cK.prod Codec.bits)).prod (cK.prod Codec.bits)))
      (Codec.bool.prod Codec.bits) (fun x => lookupD [] x.2.1 x.2.2.1) :=
    (pc_lookupD (cα := cK) (cβ := Codec.bits) []).comp (PolyComputable.pair
      (PolyComputable.fst.comp PolyComputable.snd)
      (PolyComputable.fst.comp (PolyComputable.snd.comp PolyComputable.snd)))
  have hblk : PolyComputable
      (unaryCodec.prod ((Codec.list (cK.prod Codec.bits)).prod (cK.prod Codec.bits)))
      Codec.bits (fun x => takeList x.1 x.2.2.2) :=
    pc_takeList.comp (PolyComputable.pair PolyComputable.fst
      (PolyComputable.snd.comp (PolyComputable.snd.comp PolyComputable.snd)))
  have hfresh : PolyComputable
      (unaryCodec.prod ((Codec.list (cK.prod Codec.bits)).prod (cK.prod Codec.bits)))
      (Codec.bits.prod ((Codec.list (cK.prod Codec.bits)).prod Codec.bits))
      (fun x => (takeList x.1 x.2.2.2, (x.2.2.1, takeList x.1 x.2.2.2) :: x.2.1,
        x.2.2.2.drop x.1)) :=
    PolyComputable.pair hblk (PolyComputable.pair
      (pc_listCons.comp (PolyComputable.pair (PolyComputable.pair
        (PolyComputable.fst.comp (PolyComputable.snd.comp PolyComputable.snd)) hblk)
        (PolyComputable.fst.comp PolyComputable.snd)))
      (pc_drop.comp (PolyComputable.pair PolyComputable.fst
        (PolyComputable.snd.comp (PolyComputable.snd.comp PolyComputable.snd)))))
  have hstored : PolyComputable
      (unaryCodec.prod ((Codec.list (cK.prod Codec.bits)).prod (cK.prod Codec.bits)))
      (Codec.bits.prod ((Codec.list (cK.prod Codec.bits)).prod Codec.bits))
      (fun x => ((lookupD [] x.2.1 x.2.2.1).2, x.2.1, x.2.2.2)) :=
    PolyComputable.pair (PolyComputable.snd.comp hlook) (PolyComputable.pair
      (PolyComputable.fst.comp PolyComputable.snd)
      (PolyComputable.snd.comp (PolyComputable.snd.comp PolyComputable.snd)))
  refine (PolyComputable.cond (PolyComputable.fst.comp hlook) hstored hfresh).congr
    (fun x => ?_)
  obtain ⟨m, L, k, l⟩ := x
  simp only [lookupD, cacheQuery]
  cases LazyCache.memoLookup L k <;> rfl

end CacheQuery

end Interpreter

end PurePrivacy1694.KST81
