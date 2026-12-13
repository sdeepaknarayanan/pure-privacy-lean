import Solutions.PolyNat

set_option autoImplicit false

/-! # Indexed operations on the polynomial-time list codec -/

namespace PurePrivacy1694
namespace PolyComputable

open Polynomial

variable {α : Type*} {c : Codec α}

/-- Prepend an element to a list. -/
theorem list_cons : PolyComputable (c.prod (Codec.list c)) (Codec.list c)
    (fun x : α × List α => x.1 :: x.2) :=
  ⟨fun w => true :: w, PolyBit.cons true, fun _ => rfl⟩

/-- Read the first element of an encoded list, using the supplied default. -/
theorem list_headDWith : PolyComputable ((Codec.list c).prod c) c
    (fun x : List α × α => x.1.headD x.2) :=
  ⟨bitBranch bitFst bitSnd bitSnd (fun w => bitFst (bitFst w).tail),
    PolyBit.bitBranch PolyBit.fst PolyBit.snd PolyBit.snd
      (PolyBit.comp PolyBit.fst (PolyBit.comp PolyBit.tail PolyBit.fst)),
    fun x => by
      rcases x with ⟨_ | ⟨a, l⟩, d⟩
      · rw [bitBranch_false (l := []) (by simp)]
        simp
      · rw [bitBranch_true (l := bitPair (c.encode a) ((Codec.list c).encode l)) (by simp)]
        simp⟩

/-- Read the first element of an encoded list, using a fixed default. -/
theorem list_headD (d : α) :
    PolyComputable (Codec.list c) c (fun l : List α => l.headD d) :=
  list_headDWith.comp (id.pair (const d))

private abbrev SplitState (α : Type*) := List α × ℕ × α × List α

private def splitCodec (c : Codec α) : Codec (SplitState α) :=
  (Codec.list c).prod (Codec.nat.prod (c.prod (Codec.list c)))

private def splitStep (s : SplitState α) : SplitState α :=
  match s with
  | (a :: l, i + 1, d, rev) => (l, i, d, a :: rev)
  | _ => s

private theorem splitStep_pc : PolyComputable (splitCodec c) (splitCodec c) splitStep := by
  have todo : PolyComputable (splitCodec c) (Codec.list c) (fun s => s.1) := fst
  have index : PolyComputable (splitCodec c) Codec.nat (fun s => s.2.1) := fst.comp snd
  have value : PolyComputable (splitCodec c) c (fun s => s.2.2.1) := fst.comp (snd.comp snd)
  have rev : PolyComputable (splitCodec c) (Codec.list c) (fun s => s.2.2.2) :=
    snd.comp (snd.comp snd)
  have advance : PolyComputable (splitCodec c) (splitCodec c)
      (fun s => (s.1.tail, s.2.1 - 1, s.2.2.1, s.1.headD s.2.2.1 :: s.2.2.2)) :=
    (list_tail.comp todo).pair ((nat_sub.comp (index.pair (const 1))).pair
      (value.pair (list_cons.comp ((list_headDWith.comp (todo.pair value)).pair rev))))
  exact (cond (nat_isZero.comp index) id (cond (list_isEmpty.comp todo) id advance)).congr
    (fun s => by rcases s with ⟨_ | ⟨a, l⟩, _ | n, d, rev⟩ <;> rfl)

private theorem splitStep_length (s : SplitState α) :
    ((splitCodec c).encode (splitStep s)).length ≤ ((splitCodec c).encode s).length := by
  rcases s with ⟨_ | ⟨a, l⟩, _ | n, d, rev⟩
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · have hn : n.size ≤ (n + 1).size := Nat.size_le_size (Nat.le_succ n)
    simp only [splitStep, splitCodec, Codec.prod_encode, Codec.list_encode_cons,
      Codec.nat_encode_length, bitPair_length, List.length_cons]
    omega

private def splitFinish (s : SplitState α) : SplitState α :=
  (s.1.drop s.2.1, s.2.1 - s.1.length, s.2.2.1, (s.1.take s.2.1).reverse ++ s.2.2.2)

private theorem splitStep_iterate (l : List α) (i : ℕ) (d : α) (rev : List α) :
    splitStep^[l.length] (l, i, d, rev) = splitFinish (l, i, d, rev) := by
  induction l generalizing i rev with
  | nil => simp [splitFinish]
  | cons a l ih =>
    cases i with
    | zero =>
      rw [Function.iterate_fixed (show splitStep (a :: l, 0, d, rev) =
        (a :: l, 0, d, rev) from rfl)]
      simp [splitFinish]
    | succ i =>
      rw [List.length_cons, Function.iterate_succ_apply]
      change splitStep^[l.length] (l, i, d, a :: rev) = splitFinish (a :: l, i + 1, d, rev)
      rw [ih]
      simp [splitFinish, Nat.succ_sub_succ_eq_sub]

private theorem splitFinish_fixed (s : SplitState α) : splitStep (splitFinish s) = splitFinish s := by
  rcases s with ⟨l, i, d, rev⟩
  by_cases h : l.length ≤ i
  · simp [splitFinish, List.drop_eq_nil_of_le h, splitStep]
  · simp [splitFinish, Nat.sub_eq_zero_of_le (by omega : i ≤ l.length), splitStep]

private theorem splitFinish_pc : PolyComputable (splitCodec c) (splitCodec c) splitFinish :=
  splitStep_pc.iterate_fixed_of_le X splitStep_length (fun s => by
    rcases s with ⟨l, i, d, rev⟩
    refine ⟨l.length, ?_, splitStep_iterate l i d rev, splitFinish_fixed _⟩
    have h := Codec.list_encode_length c l
    simp only [eval_X, splitCodec, Codec.prod_encode_length]
    omega)

/-- Indexed lookup in an encoded list, returning the default when out of range. -/
theorem list_getD (d : α) :
    PolyComputable ((Codec.list c).prod Codec.nat) c
      (fun x : List α × ℕ => x.1[x.2]?.getD d) := by
  have hInit : PolyComputable ((Codec.list c).prod Codec.nat) (splitCodec c)
      (fun x => (x.1, x.2, d, [])) :=
    fst.pair (snd.pair (const (d, [])))
  refine ((list_headD d).comp (fst.comp (splitFinish_pc.comp hInit))).congr ?_
  intro x
  change (x.1.drop x.2).headD d = x.1[x.2]?.getD d
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]

private def joinSet (s : SplitState α) : List α :=
  s.2.2.2.reverse ++ (bif s.1.isEmpty then [] else s.2.2.1 :: s.1.tail)

private theorem joinSet_pc : PolyComputable (splitCodec c) (Codec.list c) joinSet := by
  have todo : PolyComputable (splitCodec c) (Codec.list c) (fun s => s.1) := fst
  have value : PolyComputable (splitCodec c) c (fun s => s.2.2.1) := fst.comp (snd.comp snd)
  have rev : PolyComputable (splitCodec c) (Codec.list c) (fun s => s.2.2.2) :=
    snd.comp (snd.comp snd)
  exact list_append.comp (pair (list_reverse.comp rev)
    (cond (list_isEmpty.comp todo) (const []) (list_cons.comp (value.pair (list_tail.comp todo)))))

/-- Indexed replacement in an encoded list. Out-of-range indices leave the list unchanged. -/
theorem list_set : PolyComputable ((Codec.list c).prod (Codec.nat.prod c)) (Codec.list c)
    (fun x : List α × ℕ × α => x.1.set x.2.1 x.2.2) := by
  have hInit : PolyComputable ((Codec.list c).prod (Codec.nat.prod c)) (splitCodec c)
      (fun x => (x.1, x.2.1, x.2.2, [])) :=
    fst.pair ((fst.comp snd).pair ((snd.comp snd).pair (const [])))
  refine (joinSet_pc.comp (splitFinish_pc.comp hInit)).congr ?_
  rintro ⟨l, i, d⟩
  change joinSet (splitFinish (l, i, d, [])) = l.set i d
  rw [List.set_eq_take_append_cons_drop]
  by_cases h : i < l.length
  · have he : (l.drop i).isEmpty = false := by simpa [List.isEmpty_eq_false_iff, List.drop_eq_nil_iff]
        using (not_le.mpr h)
    simp [joinSet, splitFinish, h, he, List.tail_drop]
  · have hn := le_of_not_gt h
    simp [joinSet, splitFinish, List.drop_eq_nil_of_le hn, List.take_of_length_le hn, h]


/-- Bound a list encoding in terms of its length and a bound for each entry. -/
theorem list_codec_enc_upper (c : Codec α) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (c.encode a).length ≤ B) :
    ((Codec.list c).encode l).length ≤ 1 + l.length * (2 * B + 2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self)
    have hl := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [Codec.list_encode_cons, List.length_cons, bitPair_length]
    rw [Nat.succ_mul l.length (2 * B + 2)]
    omega

section Map

variable {β σ : Type*} {cb : Codec β} {cs : Codec σ}

/-- An indexed traversal retains a fixed context and builds the result in reverse. -/
private abbrev MapState (α β σ : Type*) := List α × ℕ × σ × List β

private def mapCodec (ca : Codec α) (cb : Codec β) (cs : Codec σ) :
    Codec (MapState α β σ) :=
  (Codec.list ca).prod (Codec.nat.prod (cs.prod (Codec.list cb)))

private def mapStep (f : σ × ℕ × α → β) (s : MapState α β σ) : MapState α β σ :=
  match s with
  | (a :: l, i, x, rev) => (l, i + 1, x, f (x, i, a) :: rev)
  | _ => s

private theorem mapStep_pc {f : σ × ℕ × α → β}
    (hf : PolyComputable (cs.prod (Codec.nat.prod c)) cb f) :
    PolyComputable (mapCodec c cb cs) (mapCodec c cb cs) (mapStep f) := by
  have todo : PolyComputable (mapCodec c cb cs) (Codec.list c) (fun s => s.1) := fst
  have index : PolyComputable (mapCodec c cb cs) Codec.nat (fun s => s.2.1) := fst.comp snd
  have context : PolyComputable (mapCodec c cb cs) cs (fun s => s.2.2.1) := fst.comp (snd.comp snd)
  have rev : PolyComputable (mapCodec c cb cs) (Codec.list cb) (fun s => s.2.2.2) :=
    snd.comp (snd.comp snd)
  have out := hf.comp (context.pair (index.pair ((list_headD (c.decode [])).comp todo)))
  exact (cond (list_isEmpty.comp todo) id
    ((list_tail.comp todo).pair ((nat_succ.comp index).pair
      (context.pair (list_cons.comp (out.pair rev)))))).congr
    (fun s => by rcases s with ⟨_ | ⟨a, l⟩, i, x, rev⟩ <;> rfl)

private def mapDone (f : σ × ℕ × α → β) (s : MapState α β σ) : MapState α β σ :=
  ([], s.2.1 + s.1.length, s.2.2.1,
    ((s.1.zipIdx s.2.1).map (fun p => f (s.2.2.1, p.2, p.1))).reverse ++ s.2.2.2)

private theorem mapStep_finish (f : σ × ℕ × α → β) (l : List α) (i : ℕ)
    (x : σ) (rev : List β) :
    (mapStep f)^[l.length] (l, i, x, rev) = mapDone f (l, i, x, rev) := by
  induction l generalizing i rev with
  | nil => simp [mapDone]
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (mapStep f)^[l.length] (l, i + 1, x, f (x, i, a) :: rev) = _
    rw [ih]
    simp [mapDone, Nat.add_assoc, Nat.add_comm 1]

private theorem size_succ_le (i : ℕ) : (i + 1).size ≤ i.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have hi := Nat.lt_size_self i
  omega

private theorem mapCodec_len (s : MapState α β σ) :
    ((mapCodec c cb cs).encode s).length =
      2 * ((Codec.list c).encode s.1).length + 2 * s.2.1.size +
      2 * (cs.encode s.2.2.1).length + ((Codec.list cb).encode s.2.2.2).length + 3 := by
  simp only [mapCodec, Codec.prod_encode_length, Codec.nat_encode_length]
  omega

private theorem mapTrail (f : σ × ℕ × α → β) (p : Polynomial ℕ)
    (hp : ∀ u, (cb.encode (f u)).length ≤ p.eval ((cs.prod (Codec.nat.prod c)).encode u).length)
    (s : MapState α β σ) (B : ℕ)
    (ht : ((Codec.list c).encode s.1).length ≤ B)
    (hi : s.2.1.size ≤ B) (hx : (cs.encode s.2.2.1).length ≤ B)
    (k : ℕ) (hk : k ≤ B) :
    let u := (mapStep f)^[k] s
    ((Codec.list c).encode u.1).length ≤ B ∧ u.2.1.size ≤ B + k ∧
      (cs.encode u.2.2.1).length ≤ B ∧
      ((Codec.list cb).encode u.2.2.2).length ≤
        ((Codec.list cb).encode s.2.2.2).length + k * (2 * p.eval (8 * B + 3) + 2) := by
  induction k with
  | zero => exact ⟨ht, by simpa using hi, hx, by simp⟩
  | succ k ih =>
    have ih' := ih (by omega : k ≤ B)
    dsimp only at ih' ⊢
    rw [Function.iterate_succ_apply']
    generalize (mapStep f)^[k] s = t at ih' ⊢
    rcases t with ⟨_ | ⟨a, l⟩, i, x, rev⟩
    · rcases ih' with ⟨ht', hi', hx', hr'⟩
      change i.size ≤ B + k at hi'
      change ((Codec.list cb).encode rev).length ≤ _ at hr'
      have hmul := Nat.mul_le_mul_right (2 * p.eval (8 * B + 3) + 2) (Nat.le_succ k)
      refine ⟨ht', ?_, hx', ?_⟩
      · change i.size ≤ B + (k + 1)
        omega
      · change ((Codec.list cb).encode rev).length ≤
          ((Codec.list cb).encode s.2.2.2).length + (k + 1) * (2 * p.eval (8 * B + 3) + 2)
        exact hr'.trans (Nat.add_le_add_left hmul _)
    · rcases ih' with ⟨ht', hi', hx', hr'⟩
      simp only [Codec.list_encode_cons, List.length_cons, bitPair_length] at ht'
      change i.size ≤ B + k at hi'
      change (cs.encode x).length ≤ B at hx'
      change ((Codec.list cb).encode rev).length ≤ _ at hr'
      have harg : ((cs.prod (Codec.nat.prod c)).encode (x, i, a)).length ≤ 8 * B + 3 := by
        simp only [Codec.prod_encode_length, Codec.nat_encode_length]
        omega
      have hout := (hp (x, i, a)).trans (polyEval_mono p harg)
      have hn := size_succ_le i
      have hacc :
          ((Codec.list cb).encode (f (x, i, a) :: rev)).length ≤
            ((Codec.list cb).encode s.2.2.2).length + (k + 1) * (2 * p.eval (8 * B + 3) + 2) := by
        simp only [Codec.list_encode_cons, List.length_cons, bitPair_length]
        rw [Nat.succ_mul k (2 * p.eval (8 * B + 3) + 2)]
        omega
      refine ⟨?_, ?_, hx', hacc⟩
      · change ((Codec.list c).encode l).length ≤ B
        omega
      · change (i + 1).size ≤ B + (k + 1)
        omega

private theorem mapDone_pc {f : σ × ℕ × α → β}
    (hf : PolyComputable (cs.prod (Codec.nat.prod c)) cb f) :
    PolyComputable (mapCodec c cb cs) (mapCodec c cb cs) (mapDone f) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨p, hp⟩ := hg.length_le
  have hp' (u : σ × ℕ × α) :
      (cb.encode (f u)).length ≤ p.eval ((cs.prod (Codec.nat.prod c)).encode u).length := by
    rw [← he]
    exact hp _
  refine (mapStep_pc ⟨g, hg, he⟩).iterate_fixed X
    (9 * X + 3 + X * (2 * p.comp (8 * X + 3) + 2)) (fun s => ?_)
  have hlen := mapCodec_len (c := c) (cb := cb) (cs := cs) s
  let B := ((mapCodec c cb cs).encode s).length
  have hcount := Codec.list_encode_length c s.1
  refine ⟨s.1.length, ?_, mapStep_finish f s.1 s.2.1 s.2.2.1 s.2.2.2, rfl, ?_⟩
  · simp only [eval_X]
    omega
  · intro k hk
    have hB : s.1.length ≤ B := by dsimp only [B]; omega
    have ht : ((Codec.list c).encode s.1).length ≤ B := by dsimp only [B]; omega
    have hi : s.2.1.size ≤ B := by dsimp only [B]; omega
    have hx : (cs.encode s.2.2.1).length ≤ B := by dsimp only [B]; omega
    have hr : ((Codec.list cb).encode s.2.2.2).length ≤ B := by dsimp only [B]; omega
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mapTrail f p hp' s B ht hi hx k (hk.trans hB)
    have hmul := Nat.mul_le_mul_right (2 * p.eval (8 * B + 3) + 2) (hk.trans hB)
    rw [mapCodec_len]
    simp only [eval_add, eval_mul, eval_X, eval_ofNat, eval_comp]
    change _ ≤ 9 * B + 3 + B * (2 * p.eval (8 * B + 3) + 2)
    omega

/-- Apply a polynomial-time function to each element and its index, with a fixed
context shared across the traversal. -/
theorem list_mapWithIndex {f : σ × ℕ × α → β}
    (hf : PolyComputable (cs.prod (Codec.nat.prod c)) cb f) :
    PolyComputable (cs.prod (Codec.list c)) (Codec.list cb)
      (fun s : σ × List α => s.2.mapIdx (fun i a => f (s.1, i, a))) := by
  have hInit : PolyComputable (cs.prod (Codec.list c)) (mapCodec c cb cs)
      (fun s => (s.2, 0, s.1, [])) :=
    snd.pair ((const 0).pair (fst.pair (const [])))
  refine (list_reverse.comp ((snd.comp (snd.comp snd)).comp
    ((mapDone_pc hf).comp hInit))).congr ?_
  intro s
  simp [mapDone, List.mapIdx_eq_zipIdx_map]

/-- Enumerate the indices of a list whose length is already represented in the input. -/
theorem list_range_length :
    PolyComputable (Codec.list c) (Codec.list Codec.nat) (fun l : List α => List.range l.length) := by
  have hf : PolyComputable (Codec.bool.prod (Codec.nat.prod c)) Codec.nat (fun s => s.2.1) :=
    fst.comp snd
  refine ((list_mapWithIndex hf).comp ((const false).pair id)).congr ?_
  intro l
  rw [List.mapIdx_eq_zipIdx_map]
  simp only [List.zipIdx_map_snd, List.range_eq_range']

end Map


private def chooseStep (l : List (Bool × α)) : List (Bool × α) :=
  match l with
  | (false, _) :: tail => tail
  | _ => l

private def chooseDone (l : List (Bool × α)) : List (Bool × α) :=
  l.dropWhile (fun b => !b.1)

private theorem chooseStep_pc (d : α) :
    PolyComputable (Codec.list (Codec.bool.prod c)) (Codec.list (Codec.bool.prod c)) chooseStep := by
  exact (cond (list_isEmpty) id
    (cond (fst.comp (list_headD (false, d))) id list_tail)).congr
    (fun l => by rcases l with _ | ⟨⟨_ | _, a⟩, l⟩ <;> rfl)

private theorem chooseStep_length (l : List (Bool × α)) :
    ((Codec.list (Codec.bool.prod c)).encode (chooseStep l)).length ≤
      ((Codec.list (Codec.bool.prod c)).encode l).length := by
  rcases l with _ | ⟨⟨_ | _, a⟩, l⟩
  · exact le_rfl
  · simp only [chooseStep, Codec.list_encode_cons, List.length_cons, bitPair_length]
    omega
  · exact le_rfl

private theorem chooseDone_fix (l : List (Bool × α)) : chooseStep (chooseDone l) = chooseDone l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨_ | _, a⟩
    · exact ih
    · rfl

private theorem chooseStep_iterate (l : List (Bool × α)) :
    chooseStep^[l.length] l = chooseDone l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨_ | _, a⟩
    · rw [List.length_cons, Function.iterate_succ_apply]
      exact ih
    · exact Function.iterate_fixed rfl _

/-- Return the first pair with a true tag, using the indicated default if
all tags are false. -/
theorem list_chooseTrue (d : α) :
    PolyComputable (Codec.list (Codec.bool.prod c)) (Codec.bool.prod c)
      (fun l : List (Bool × α) => (l.find? Prod.fst).getD (false, d)) := by
  have hd : PolyComputable (Codec.list (Codec.bool.prod c)) (Codec.list (Codec.bool.prod c))
      chooseDone :=
    (chooseStep_pc d).iterate_fixed_of_le X chooseStep_length (fun l => by
      have hn := Codec.list_encode_length (Codec.bool.prod c) l
      exact ⟨l.length, by simp only [eval_X]; omega, chooseStep_iterate l, chooseDone_fix l⟩)
  refine ((list_headD (false, d)).comp hd).congr ?_
  intro l
  simp only [chooseDone, List.find?_eq_head?_dropWhile_not, List.headD_eq_head?_getD]

end PolyComputable
end PurePrivacy1694
