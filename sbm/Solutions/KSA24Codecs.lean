import Solutions.KSRunWalk

set_option autoImplicit false

/-! Polynomial recoding of the counted rational lists used by the GLS interface. -/

namespace PurePrivacy1694.KST81.A24

open Polynomial PolyComputable

section CountedVectors

private theorem citedRat_append (q : ℚ) (w : List Bool) :
    Cited.encRat q ++ w =
      decide (q.num < 0) :: bitPair q.num.natAbs.bits (bitPair q.den.bits w) := by
  rw [Cited.encRat, List.cons_append, List.append_assoc, encNat_append q.den,
    encNat_append q.num.natAbs]

private theorem ratDecode_citedRat_append (q : ℚ) (w : List Bool) :
    ratDecode (Cited.encRat q ++ w) = q := by
  have h := ratDecode_encRat q
  rw [encRat_eq q] at h
  rw [citedRat_append]
  simpa only [ratDecode, List.headD_cons, List.tail_cons, bitFst_bitPair, bitSnd_bitPair] using h

private def citedRatRest (w : List Bool) : List Bool := bitSnd (bitSnd w.tail)

private theorem citedRatRest_append (q : ℚ) (w : List Bool) :
    citedRatRest (Cited.encRat q ++ w) = w := by
  simp only [citedRat_append, citedRatRest, List.tail_cons, bitSnd_bitPair]

private abbrev ratParseCodec := Codec.bits.prod runVecCodec

private def ratParseStep (s : List Bool × List ℚ) : List Bool × List ℚ :=
  bif s.1.isEmpty then s else (citedRatRest s.1, ratDecode s.1 :: s.2)

private theorem pc_ratParseStep : PolyComputable ratParseCodec ratParseCodec ratParseStep := by
  have hrest : PolyComputable Codec.bits Codec.bits citedRatRest :=
    (pc_runBits PolyBit.snd).comp ((pc_runBits PolyBit.snd).comp bits_tail)
  exact cond (bits_isEmpty.comp fst) id
    ((hrest.comp fst).pair (pc_listCons.comp ((pc_runRatDecode.comp fst).pair snd)))

private theorem ratParseStep_rest (s : List Bool × List ℚ) :
    (ratParseStep s).1.length ≤ s.1.length := by
  rcases s with ⟨_ | ⟨b, w⟩, _⟩
  · rfl
  · simp only [ratParseStep, citedRatRest, List.isEmpty_cons, cond_false, List.tail_cons,
      List.length_cons]
    exact (bitSnd_length_le _).trans ((bitSnd_length_le _).trans (Nat.le_succ _))

private theorem ratParseStep_output (p : Polynomial ℕ)
    (hp : ∀ w : List Bool, (ratCodec.encode (ratDecode w)).length ≤ p.eval w.length)
    (s : List Bool × List ℚ) :
    (runVecCodec.encode (ratParseStep s).2).length ≤
      (runVecCodec.encode s.2).length + (2 * p.eval s.1.length + 2) := by
  rcases s with ⟨_ | ⟨b, w⟩, a⟩
  · exact Nat.le_add_right _ _
  · have h := hp (b :: w)
    simp only [ratParseStep, List.isEmpty_cons, cond_false, runVecCodec, Codec.list_encode_cons,
      List.length_cons, bitPair_length] at h ⊢
    omega

private theorem ratParse_output (p : Polynomial ℕ)
    (hp : ∀ w : List Bool, (ratCodec.encode (ratDecode w)).length ≤ p.eval w.length)
    (s : List Bool × List ℚ) (j : ℕ) :
    (runVecCodec.encode (ratParseStep^[j] s).2).length ≤
      (runVecCodec.encode s.2).length + j * (2 * p.eval s.1.length + 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hs := ratParseStep_output p hp (ratParseStep^[j] s)
    have hr := iterate_potential_le (step := ratParseStep) (fun s => s.1.length) ratParseStep_rest j s
    have hm := polyEval_mono p hr
    simp only [Nat.add_mul, Nat.one_mul]
    omega

private def readRatBody (w : List Bool) : List ℚ :=
  (ratParseStep^[w.length] (w, [])).2.reverse

private theorem pc_readRatBody : PolyComputable Codec.bits runVecCodec readRatBody := by
  obtain ⟨F, hF, eF⟩ := pc_runRatDecode
  obtain ⟨p, hp⟩ := hF.length_le
  have hp' : ∀ w : List Bool, (ratCodec.encode (ratDecode w)).length ≤ p.eval w.length := by
    intro w
    rw [← eF w]
    exact hp w
  let q : Polynomial ℕ := 3 * X + 1 + X * (2 * p + 2)
  have hi := pc_unaryIter pc_ratParseStep q (by
    intro s j
    have hrest := iterate_potential_le (step := ratParseStep)
      (fun s => s.1.length) ratParseStep_rest j s
    have hacc := ratParse_output p hp' s j
    let L := (ratParseCodec.encode s).length + j
    have hw : s.1.length ≤ L := by
      simp only [L, ratParseCodec, Codec.prod_encode_length, Codec.bits_encode]
      omega
    have hj : j ≤ L := by omega
    have hmul := Nat.mul_le_mul hj
      (show 2 * p.eval s.1.length + 2 ≤ 2 * p.eval L + 2 from by
        have h := polyEval_mono p hw
        omega)
    simp only [q, eval_add, eval_mul, eval_X, eval_ofNat, ratParseCodec, runVecCodec,
      Codec.prod_encode_length, Codec.bits_encode]
    simp only [L, ratParseCodec, runVecCodec, Codec.prod_encode_length, Codec.bits_encode] at hmul
    simp only [runVecCodec] at hacc
    omega)
  have hseed : PolyComputable Codec.bits (unaryCodec.prod ratParseCodec)
      (fun w => (w.length, w, [])) := pc_runBitsToUnary.pair (id.pair (const []))
  exact list_reverse.comp (snd.comp (hi.comp hseed))

private theorem ratParse_body (l : List ℚ) (a : List ℚ) :
    ratParseStep^[l.length] (l.flatMap Cited.encRat, a) = ([], l.reverse ++ a) := by
  induction l generalizing a with
  | nil => rfl
  | cons q l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    have h : (Cited.encRat q ++ l.flatMap Cited.encRat).isEmpty = false := by
      simp [Cited.encRat]
    rw [show ratParseStep (Cited.encRat q ++ l.flatMap Cited.encRat, a) =
        (l.flatMap Cited.encRat, q :: a) by
      simp only [ratParseStep, h, cond_false, citedRatRest_append, ratDecode_citedRat_append]]
    rw [ih]
    simp

private theorem readRatBody_flatMap (l : List ℚ) : readRatBody (l.flatMap Cited.encRat) = l := by
  have hlen : l.length ≤ (l.flatMap Cited.encRat).length := by
    induction l with
    | nil => simp
    | cons q l ih =>
      have h : 1 ≤ (Cited.encRat q).length := by simp [Cited.encRat]
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  have h := iterate_eq_of_fixed hlen (ratParse_body l [])
    (show ratParseStep ([], l.reverse ++ []) = ([], l.reverse ++ []) from rfl)
  unfold readRatBody
  rw [h]
  simp

private theorem encRatList_eq (l : List ℚ) :
    Cited.encRatList l = bitPair l.length.bits (l.flatMap Cited.encRat) :=
  encNat_append _ _

/-- Read a counted rational list. The number of parsed entries must match its header. -/
def readCitedVec (w : List Bool) : List ℚ :=
  let l := readRatBody (bitSnd w)
  bif decide (l.length = ofBits (bitFst w)) then l else []

theorem pc_readCitedVec : PolyComputable Codec.bits runVecCodec readCitedVec := by
  have hl := pc_readRatBody.comp (pc_runBits PolyBit.snd)
  have hn := nat_ofBits.comp (pc_runBits PolyBit.fst)
  have hsame := (pc_eq Codec.nat).comp ((list_length.comp hl).pair hn)
  exact cond hsame hl (const [])

@[simp] theorem readCitedVec_encRatList (l : List ℚ) : readCitedVec (Cited.encRatList l) = l := by
  simp only [readCitedVec, encRatList_eq, bitSnd_bitPair, bitFst_bitPair,
    readRatBody_flatMap, ofBits_bits, decide_true, cond_true]

@[simp] theorem readCitedVec_encVec {n : ℕ} (v : Fin n → ℚ) :
    readCitedVec (Cited.encVec v) = List.ofFn v :=
  readCitedVec_encRatList _

end CountedVectors

section CitedEncoding

private theorem pc_prependCitedRat :
    PolyComputable (ratCodec.prod Codec.bits) Codec.bits
      (fun s => Cited.encRat s.1 ++ s.2) := by
  let src := ratCodec.prod Codec.bits
  have hq : PolyComputable src Codec.bits (fun x => ratCodec.encode x.1) :=
    (pc_runEncode ratCodec).comp fst
  have hs : PolyComputable src Codec.bits (fun x => x.2) := snd
  have ht := bits_tail.comp hq
  have hNum := (pc_runBits PolyBit.fst).comp ht
  have hDen := (pc_runBits PolyBit.fst).comp ((pc_runBits PolyBit.snd).comp ht)
  have hpack := pc_runEncode (Codec.bits.prod Codec.bits)
  have hbody := hpack.comp (hNum.pair (hpack.comp (hDen.pair hs)))
  refine (bits_cons ((bits_headD false).comp hq) hbody).congr ?_
  intro s
  change (ratCodec.encode s.1).headD false ::
      bitPair (bitFst (ratCodec.encode s.1).tail)
        (bitPair (bitFst (bitSnd (ratCodec.encode s.1).tail)) s.2) =
    Cited.encRat s.1 ++ s.2
  rw [citedRat_append, ratCodec_encode, encRat_eq]
  simp only [List.headD_cons, List.tail_cons, bitFst_bitPair, bitSnd_bitPair]

private def prependRat (_ : Bool) (acc : List Bool) (q : ℚ) : List Bool :=
  Cited.encRat q ++ acc

private theorem prependRat_fold (xs : List ℚ) (acc : List Bool) :
    xs.foldl (prependRat false) acc = xs.reverse.flatMap Cited.encRat ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons q xs ih =>
    rw [List.foldl_cons, ih]
    simp [prependRat, List.append_assoc]

private theorem citedRatBody_length (l : List ℚ) :
    (l.flatMap Cited.encRat).length ≤ (runVecCodec.encode l).length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.flatMap_cons, List.length_append, runVecCodec, Codec.list_encode_cons,
      List.length_cons, bitPair_length, ratCodec_encode] at ih ⊢
    omega

private theorem pc_encRatBody :
    PolyComputable runVecCodec Codec.bits (fun l => l.flatMap Cited.encRat) := by
  let src := Codec.bool.prod (Codec.bits.prod runVecCodec)
  have hf : PolyComputable (Codec.bool.prod (Codec.bits.prod ratCodec)) Codec.bits
      (fun s => prependRat s.1 s.2.1 s.2.2) :=
    pc_prependCitedRat.comp ((snd.comp snd).pair (fst.comp snd))
  have hfold := pc_foldl hf X (by
    intro b a l k hk
    have hfold' : (l.take k).foldl (prependRat b) a =
        (l.take k).reverse.flatMap Cited.encRat ++ a := prependRat_fold _ _
    have h1 := citedRatBody_length (l.take k).reverse
    rw [list_encode_reverse_length ratCodec] at h1
    have h2 := list_encode_take_le ratCodec k l
    simp only [hfold', List.length_append, Codec.prod_encode_length, Codec.bits_encode, eval_X]
    omega)
  have hin : PolyComputable runVecCodec src (fun l => (false, [], l.reverse)) :=
    (const false).pair ((const []).pair list_reverse)
  refine (hfold.comp hin).congr fun l => ?_
  change l.reverse.foldl (prependRat false) [] = l.flatMap Cited.encRat
  rw [prependRat_fold, List.reverse_reverse, List.append_nil]

/-- Emit the length header followed by the concatenated rational codes. -/
theorem pc_encCitedVec : PolyComputable runVecCodec Codec.bits Cited.encRatList := by
  have hhead := nat_toBits.comp (list_length (cα := ratCodec))
  exact ((pc_runEncode (Codec.bits.prod Codec.bits)).comp (hhead.pair pc_encRatBody)).congr
    fun l => (encRatList_eq l).symm

/-- The optional vector answer with a separate presence bit and coordinate list. -/
def encCitedOptVec (a : Bool × List ℚ) : List Bool :=
  bif a.1 then true :: Cited.encRatList a.2 else [false]

theorem pc_encCitedOptVec :
    PolyComputable (Codec.bool.prod runVecCodec) Codec.bits encCitedOptVec :=
  cond fst ((bits_consConst true).comp (pc_encCitedVec.comp snd)) (const [false])

theorem encCitedOptVec_eq {n : ℕ} (a : Option (Fin n → ℚ)) :
    encCitedOptVec (a.isSome, (a.map List.ofFn).getD []) = Cited.encOptVec a := by
  cases a <;> rfl

@[simp] theorem encCitedOptVec_none (v : List ℚ) :
    encCitedOptVec (false, v) = [false] := rfl

@[simp] theorem encCitedOptVec_some {n : ℕ} (v : Fin n → ℚ) :
    encCitedOptVec (true, List.ofFn v) = Cited.encOptVec (some v) := rfl

/-- Parse the answer tag and counted payload, with a total default on malformed input. -/
def readCitedOptVec (w : List Bool) : Bool × List ℚ :=
  (w.headD false, readCitedVec w.tail)

theorem pc_readCitedOptVec :
    PolyComputable Codec.bits (Codec.bool.prod runVecCodec) readCitedOptVec :=
  (bits_headD false).pair (pc_readCitedVec.comp bits_tail)

@[simp] theorem readCitedOptVec_none {n : ℕ} :
    readCitedOptVec (Cited.encOptVec (n := n) none) = (false, []) := rfl

@[simp] theorem readCitedOptVec_some {n : ℕ} (v : Fin n → ℚ) :
    readCitedOptVec (Cited.encOptVec (some v)) = (true, List.ofFn v) := by
  simp only [readCitedOptVec, Cited.encOptVec, List.headD_cons, List.tail_cons,
    readCitedVec_encVec]

theorem readCitedOptVec_encOptVec {n : ℕ} (a : Option (Fin n → ℚ)) :
    readCitedOptVec (Cited.encOptVec a) = (a.isSome, (a.map List.ofFn).getD []) := by
  cases a <;> simp

end CitedEncoding

/-- The rational matrix representation of the certificate and oracle outputs. -/
abbrev runGridCodec : Codec (List (List ℚ)) := Codec.list runVecCodec

def readGrid : List Bool → List (List ℚ) := runGridCodec.decode

theorem pc_readGrid : PolyComputable Codec.bits runGridCodec readGrid :=
  pc_runListDecode runVecCodec pc_runVecDecode

@[simp] theorem runGridCodec_ofFn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    runGridCodec.encode (List.ofFn fun i => List.ofFn (Q i)) = encQMat Q := by
  change (Codec.list (Codec.list ratCodec)).encode (List.ofFn fun i => List.ofFn (Q i)) =
    encList (encList Cited.encRat) (List.ofFn fun i => List.ofFn (Q i))
  rw [listEncode_eq_encList]
  have h : (Codec.list ratCodec).encode = encList Cited.encRat :=
    funext (listEncode_eq_encList ratCodec)
  rw [h]

@[simp] theorem readGrid_encQMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    readGrid (encQMat Q) = List.ofFn fun i => List.ofFn (Q i) := by
  change runGridCodec.decode (encQMat Q) = _
  rw [← runGridCodec_ofFn, Codec.decode_encode]

private theorem consIter_eq {α : Type} (a : α) (j : ℕ) (xs : List α) :
    (fun xs => a :: xs)^[j] xs = List.replicate j a ++ xs := by
  induction j with
  | zero => simp
  | succ j ih => simp [Function.iterate_succ_apply', ih, List.replicate_succ]

/-- Replication from a unary count uses at most linearly many bits for fixed payloads. -/
theorem pc_a24Replicate {α : Type} (c : Codec α) (a : α) :
    PolyComputable unaryCodec (Codec.list c) (fun n => List.replicate n a) := by
  let d : ℕ := 2 * (c.encode a).length + 2
  have hs : PolyComputable (Codec.list c) (Codec.list c) (fun xs => a :: xs) :=
    pc_listCons.comp ((const a).pair id)
  have hi := pc_unaryIter hs (X + C d * X) (fun xs j => by
    have ha := list_encode_append_length c (List.replicate j a) xs
    have hb : ((Codec.list c).encode (List.replicate j a)).length = 1 + j * d := by
      rw [list_encode_length_eq]
      simp [List.sum_replicate, d]
    have hc : ((Codec.list c).encode (List.replicate j a ++ xs)).length =
        ((Codec.list c).encode xs).length + j * d := by omega
    rw [consIter_eq, hc]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [Nat.mul_comm d]
    exact Nat.add_le_add (Nat.le_add_right _ _)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  exact (hi.comp (id.pair (const []))).congr fun n => by simp [consIter_eq]

/-- Enumerate the coordinates of a vector from its unary dimension. -/
theorem pc_a24Indices : PolyComputable unaryCodec (Codec.list Codec.nat) List.range :=
  (list_range_length.comp (pc_a24Replicate Codec.bool false)).congr fun n => by simp

end PurePrivacy1694.KST81.A24
