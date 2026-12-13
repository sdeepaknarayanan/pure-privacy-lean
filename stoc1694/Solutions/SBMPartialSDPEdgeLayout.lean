import Solutions.KSA27VectorCost
import Solutions.PolyNatDivision

/-! An explicit, uniformly polynomial off-diagonal enumeration for A.18. -/

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81 KST81.A24 KST81.A27 PolyComputable Polynomial

abbrev pairCodec := Codec.nat.prod Codec.nat

private def splitPair (n k : ℕ) : ℕ × ℕ := (k / n, k % n)

private def upper (ij : ℕ × ℕ) : Bool := decide (ij.1 < ij.2)

/-- Enumerate the strict upper triangle in row-major order. -/
def edgePairs (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range (n * n)).map (splitPair n)).filter upper

private theorem splitPair_injective (n : ℕ) : Function.Injective (splitPair n) := by
  intro i j h
  have he := congrArg (fun ij : ℕ × ℕ => n * ij.1 + ij.2) h
  simpa only [splitPair, Nat.div_add_mod] using he

theorem edgePairs_nodup (n : ℕ) : (edgePairs n).Nodup :=
  (List.nodup_range.map (splitPair_injective n)).filter _

theorem mem_edgePairs_iff {n : ℕ} {ij : ℕ × ℕ} :
    ij ∈ edgePairs n ↔ ij.1 < ij.2 ∧ ij.2 < n := by
  constructor
  · intro h
    obtain ⟨hmem, hup⟩ := List.mem_filter.mp h
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hmem
    have hk' : k < n * n := List.mem_range.mp hk
    have hn : 0 < n := by
      by_contra! hz
      have he' : n = 0 := by omega
      simp [he'] at hk'
    rw [← he] at hup ⊢
    exact ⟨by simpa [upper] using hup, Nat.mod_lt _ hn⟩
  · rintro ⟨hij, hj⟩
    have hi : ij.1 < n := hij.trans hj
    have hn : 0 < n := Nat.zero_lt_of_lt hj
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ?_, by simpa [upper] using hij⟩
    refine ⟨n * ij.1 + ij.2, List.mem_range.mpr ?_, ?_⟩
    · calc
        _ < n * ij.1 + n := Nat.add_lt_add_left hj _
        _ = n * (ij.1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ n * n := Nat.mul_le_mul_left _ (by omega)
    · apply Prod.ext
      · simp [splitPair, Nat.mul_add_div hn, Nat.div_eq_of_lt hj]
      · simp [splitPair, Nat.mod_eq_of_lt hj]

private def toEdge (n : ℕ) (q : {ij // ij ∈ edgePairs n}) : Edge n :=
  let h := mem_edgePairs_iff.mp q.property
  ⟨(⟨q.val.1, h.1.trans h.2⟩, ⟨q.val.2, h.2⟩), h.1⟩

/-- The same enumeration with the finite bounds carried in the type. -/
def edgeList (n : ℕ) : List (Edge n) := (edgePairs n).attach.map (toEdge n)

def edgeVals {n : ℕ} (e : Edge n) : ℕ × ℕ := (e.val.1.val, e.val.2.val)

private theorem edgeVals_injective (n : ℕ) : Function.Injective (@edgeVals n) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst h)
  · exact Fin.ext (congrArg Prod.snd h)

theorem edgeList_values (n : ℕ) : (edgeList n).map edgeVals = edgePairs n := by
  unfold edgeList
  rw [List.map_map]
  change (edgePairs n).attach.map Subtype.val = _
  exact List.attach_map_subtype_val _

private theorem edgeList_nodup (n : ℕ) : (edgeList n).Nodup :=
  List.Nodup.of_map edgeVals (by rw [edgeList_values]; exact edgePairs_nodup n)

private theorem edgeList_mem {n : ℕ} (e : Edge n) : e ∈ edgeList n := by
  have hs : edgeVals e ∈ edgePairs n := mem_edgePairs_iff.mpr ⟨e.property, e.val.2.isLt⟩
  rw [← edgeList_values] at hs
  obtain ⟨e', he', he⟩ := List.mem_map.mp hs
  rwa [edgeVals_injective n he] at he'

/-- Number the off-diagonal coordinates by the actual row-major enumeration. -/
noncomputable def orderedEdgeIndex (n : ℕ) : Fin (edgeList n).length ≃ Edge n :=
  Equiv.ofBijective (edgeList n).get
    ⟨List.nodup_iff_injective_get.mp (edgeList_nodup n),
      fun e => List.mem_iff_get.mp (edgeList_mem e)⟩

theorem edgePairs_eq_ofFn (n : ℕ) :
    edgePairs n = List.ofFn (fun k => edgeVals (orderedEdgeIndex n k)) := by
  calc
    edgePairs n = (edgeList n).map edgeVals := (edgeList_values n).symm
    _ = (List.ofFn (edgeList n).get).map edgeVals := congrArg (List.map edgeVals) (List.ofFn_get _).symm
    _ = _ := by rw [List.map_ofFn]; rfl

private theorem encLen_sublist {β : Type*} (c : Codec β) {l m : List β}
    (h : List.Sublist l m) : ((Codec.list c).encode l).length ≤ ((Codec.list c).encode m).length := by
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih =>
    rw [Codec.list_encode_cons, List.length_cons, bitPair_length]
    omega
  | cons_cons x _ ih =>
    rw [Codec.list_encode_cons, Codec.list_encode_cons, List.length_cons, List.length_cons,
      bitPair_length, bitPair_length]
    omega

private def filterStep {β : Type*} (test : β → Bool) (l : List β) (x : β) : List β :=
  if test x then x :: l else l

private theorem filterStep_fold {β : Type*} (test : β → Bool) (l a : List β) :
    l.foldl (filterStep test) a = (l.filter test).reverse ++ a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    cases h : test x <;> simp [h, filterStep, ih, List.reverse_cons, List.append_assoc]

/-- Filter a list by a computable Boolean test in polynomial bit time. -/
theorem pc_filterList {β : Type*} {c : Codec β} {test : β → Bool}
    (h : PolyComputable c Codec.bool test) :
    PolyComputable (Codec.list c) (Codec.list c) (List.filter test) := by
  let st := (Codec.list c).prod c
  have hstep : PolyComputable st (Codec.list c) (fun x => filterStep test x.1 x.2) :=
    (cond (h.comp snd) (pc_listCons.comp (snd.pair fst)) fst).congr
      (fun _ => by simp only [filterStep, Bool.cond_eq_ite])
  have hstep' : PolyComputable (Codec.bool.prod st) (Codec.list c)
      (fun x => filterStep test x.2.1 x.2.2) := hstep.comp snd
  have hfold := pc_foldl (f := fun (_ : Bool) => filterStep test) hstep' (X + 3) (by
    intro e a l k hk
    rw [filterStep_fold]
    have hs := encLen_sublist c
      ((List.filter_sublist : List.Sublist ((l.take k).filter test) (l.take k)).trans (List.take_sublist k l))
    have ha := list_encode_append_length c ((l.take k).filter test).reverse a
    rw [list_encode_reverse_length] at ha
    simp only [eval_add, eval_X, eval_ofNat, Codec.prod_encode_length]
    omega)
  exact (list_reverse.comp (hfold.comp ((const false).pair ((const []).pair id)))).congr
    (fun l => by simp [filterStep_fold])

/-- One PolyBit program emits the ordered off-diagonal pairs from unary n. -/
theorem pc_edgePairs : PolyComputable unaryCodec (Codec.list pairCodec) edgePairs := by
  have hp : PolyComputable (unaryCodec.prod Codec.nat) pairCodec (fun x => splitPair x.1 x.2) :=
    (nat_divMod.comp (snd.pair (pc_unaryToNat.comp fst))).congr (fun _ => rfl)
  have hs := pc_map (g := splitPair) hp
  have hr : PolyComputable unaryCodec (Codec.list Codec.nat) (fun n => List.range (n * n)) :=
    pc_a24Indices.comp pc_natSquare
  exact ((pc_filterList pc_runNatLt).comp (hs.comp (id.pair hr))).congr (fun _ => rfl)

end PurePrivacy1694.SBMPartial.A18
