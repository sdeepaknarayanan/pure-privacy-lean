module

public import ListDecoding.Partition
public import MaxCut.TM.Prim
public import MaxCut.TM.ParamsCert
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
# Bit complexity of random-key partitioning

Key width, record count, dimension and block count can be supplied in unary. The key values
themselves are binary, so a key of width `k` has an encoding of length at most `k`.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

private theorem bitsFin_eq_bitsList {n : ℕ} (f : Fin n → Bool) :
    Nat.ofBits f = ofBits (List.ofFn f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.ofBits, Fin.foldr_succ, List.ofFn_succ, ofBits, List.foldr_cons]
    change 2 * Nat.ofBits (fun i : Fin n => f i.succ) + (f 0).toNat =
      Nat.bit (f 0) (ofBits (List.ofFn fun i => f i.succ))
    rw [ih]
    cases f 0 <;> rfl

private theorem partitionKey_asList (width : ℕ) (coins : List Bool) (index : ℕ) :
    partitionKey width coins index =
      ofBits ((List.range width).map fun j => coins.getD (index * width + j) false) := by
  rw [partitionKey, bitsFin_eq_bitsList]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp

/-- One width-bounded key is computable from the supplied tape in ordinary polynomial time. -/
theorem partitionKey_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (List Bool × ℕ) => partitionKey p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encUnary)) encNat := by
  simp only [partitionKey_asList]
  apply ComputableInPolyTime.bitsToNat.comp
  polytime

/-- The exact key-width expression used in the partition is polynomial even for binary `n`. -/
theorem partitionKeyWidth_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ => partitionKeyWidth p.1 p.2)
      (encPair encNat encRat) encUnary := by
  change ComputableInPolyTime (fun p : ℕ × ℚ => MaxCut.clogQ (8 * (p.1 : ℚ) ^ 2 / p.2)) _ _
  apply MaxCut.TM.clogQ_polyTime'
  polytime

abbrev encKeyOrderInput : (ℕ × (ℕ × List Bool)) ↪ List Bool :=
  encPair encUnary (encPair encUnary encBits)

private abbrev keyIndex : (ℕ × ℕ) ↪ List Bool := encPair encNat encUnary

private def keyBefore (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private instance (a b : ℕ × ℕ) : Decidable (keyBefore a b) :=
  inferInstanceAs (Decidable (_ < _ ∨ (_ = _ ∧ _ ≤ _)))

private theorem keyBefore_trans {a b c : ℕ × ℕ}
    (h₁ : keyBefore a b) (h₂ : keyBefore b c) : keyBefore a c := by
  unfold keyBefore at *
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · exact .inl (h₁.trans h₂)
  · exact .inl (h₂ ▸ h₁)
  · exact .inl (h₁ ▸ h₂)
  · exact .inr ⟨h₁.trans h₂, h₁'.trans h₂'⟩

private theorem keyBefore_total (a b : ℕ × ℕ) : keyBefore a b ∨ keyBefore b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact .inl (.inl h)
  · exact (le_total a.2 b.2).imp (fun h' => .inr ⟨h, h'⟩) (fun h' => .inr ⟨h.symm, h'⟩)
  · exact .inr (.inl h)

/-- Stable lexicographic ordering, with the same index tie-break as the executable partition. -/
theorem randomKeyOrder_polyTime :
    ComputableInPolyTime (fun p : ℕ × (ℕ × List Bool) => randomKeyOrder p.1 p.2.1 p.2.2)
      encKeyOrderInput (encList encUnary) := by
  have hindexed : ComputableInPolyTime
      (fun p : ℕ × (ℕ × List Bool) =>
        (List.range p.1).map fun i => (partitionKey p.2.1 p.2.2 i, i))
      encKeyOrderInput (encList keyIndex) := by
    apply ComputableInPolyTime.mapWithInput
    · fun_prop
    · apply ComputableInPolyTime.prod
      · refine partitionKey_polyTime.comp
          (g := fun (p : (ℕ × (ℕ × List Bool)) × ℕ) => (p.1.2.1, p.1.2.2, p.2)) ?_
        fun_prop
      · fun_prop
  have hbefore : ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (keyBefore p.1.2 p.2))
      (encCapturedComparison encKeyOrderInput keyIndex) encBool := by
    unfold keyBefore
    apply ComputableInPolyTime.decide_or
    · exact ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)
    · apply ComputableInPolyTime.decide_and
      · exact ComputableInPolyTime.decide_eq' (encB := encNat) (by fun_prop) (by fun_prop)
      · exact ComputableInPolyTime.unary_le' (by fun_prop) (by fun_prop)
  have hsort := ComputableInPolyTime.mergeSortWithInput (r := fun _ => keyBefore)
    hindexed hbefore (fun _ _ _ _ => keyBefore_trans) (fun _ => keyBefore_total)
  exact (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encUnary)).comp hsort

private theorem partitionSlices_asMap {A : Type} (blocks size : ℕ) (order : List A) :
    partitionSlices blocks size order =
      (List.range blocks).map fun b => (order.drop (b * size)).take size := by
  induction blocks generalizing order with
  | zero => rfl
  | succ n ih =>
    rw [partitionSlices, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.zero_mul, List.drop_zero, List.drop_drop, Function.comp_def, Nat.succ_mul,
      Nat.add_comm size]

/-- Slice a sorted ordering into equal-length blocks, preserving the handling of short orderings. -/
theorem partitionSlices_polyTime {A : Type} (enc : A ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × (ℕ × List A) => partitionSlices p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList enc))) (encList (encList enc)) := by
  simp only [partitionSlices_asMap]
  apply ComputableInPolyTime.mapWithInput
  · fun_prop
  · apply ComputableInPolyTime.listTakeWithInput
    · apply ComputableInPolyTime.listDropWithInput
      · fun_prop
      · polytime
    · fun_prop

/-- Padded public dimensions followed by rational records and the supplied partition tape. -/
abbrev encPartitionInput : (ℕ × (ℕ × (ℕ × (Output × List Bool)))) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encOutput encBits)))

/-- Construct the exact partition, with the public dimension used for the fallback record. -/
theorem partitionRecords_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ × (ℕ × (Output × List Bool))) =>
        partitionRecords p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encPartitionInput (encList encOutput) := by
  let data (p : ℕ × (ℕ × (ℕ × (Output × List Bool)))) := p.2.2.2.1
  let order (p : ℕ × (ℕ × (ℕ × (Output × List Bool)))) :=
    randomKeyOrder (data p).length p.2.2.1 p.2.2.2.2
  have horder : ComputableInPolyTime order encPartitionInput (encList encUnary) := by
    unfold order data
    refine randomKeyOrder_polyTime.comp
      (g := fun (p : ℕ × (ℕ × (ℕ × (Output × List Bool)))) =>
        (p.2.2.2.1.length, p.2.2.1, p.2.2.2.2)) ?_
    unfold encPartitionInput encKeyOrderInput encOutput
    polytime
  have hslices : ComputableInPolyTime
      (fun p : ℕ × (ℕ × (ℕ × (Output × List Bool))) =>
        partitionSlices p.2.1 ((data p).length / p.2.1) (order p))
      encPartitionInput (encList (encList encUnary)) := by
    refine (partitionSlices_polyTime encUnary).comp
      (g := fun (p : ℕ × (ℕ × (ℕ × (Output × List Bool)))) =>
        (p.2.1, (data p).length / p.2.1, order p)) ?_
    unfold data encPartitionInput encOutput at *
    polytime
  have hread : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × (ℕ × (Output × List Bool)))) × ℕ =>
        (data p.1).getD p.2 (List.replicate p.1.1 0))
      (encPair encPartitionInput encUnary) (encList encRat) := by
    have heq (p : (ℕ × (ℕ × (ℕ × (Output × List Bool)))) × ℕ) :
        (data p.1).getD p.2 (List.replicate p.1.1 0) =
          if p.2 < (data p.1).length then (data p.1).getD p.2 []
          else List.replicate p.1.1 0 := by
      rw [List.getD_eq_getElem?_getD]
      split
      · next h => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
      · next h => rw [List.getElem?_eq_none (by omega)]; rfl
    simp only [heq]
    unfold data encPartitionInput encOutput
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) [])
      (ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const 0))
  change ComputableInPolyTime
    (fun p => (partitionSlices p.2.1 ((data p).length / p.2.1) (order p)).map
      (List.map fun i => (data p).getD i (List.replicate p.1 0)))
    encPartitionInput (encList (encList (encList encRat)))
  apply ComputableInPolyTime.mapWithInput hslices
  apply ComputableInPolyTime.mapWithInput
  · exact ComputableInPolyTime.snd encPartitionInput (encList encUnary)
  · refine hread.comp
      (g := fun (p : ((ℕ × (ℕ × (ℕ × (Output × List Bool)))) × List ℕ) × ℕ) =>
        (p.1.1, p.2)) ?_
    fun_prop

end ListDecoding
