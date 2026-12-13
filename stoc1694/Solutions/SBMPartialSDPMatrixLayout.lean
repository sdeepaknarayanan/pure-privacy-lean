import Solutions.SBMPartialSDPEdgeLayout
import Solutions.SBMPartialSDPMatrixCost
import Solutions.PolyCertificateGridOps

/-! Uniform construction of the decoder's row-major layout. -/

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81 KST81.A24 KST81.A27 PolyComputable

private abbrev indexedCodec := pairCodec.prod (pairCodec.prod Codec.nat)
private abbrev slotWordCodec := Codec.bool.prod Codec.nat
private abbrev layoutWordCodec := Codec.list (Codec.list slotWordCodec)

private def matching (q : (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : Bool :=
  decide (q.1.1 = q.2.1.1 ∧ q.1.2 = q.2.1.2)

private theorem pc_matching : PolyComputable indexedCodec Codec.bool matching := by
  let c := indexedCodec
  have ha : PolyComputable c Codec.nat (fun x => x.1.1) := fst.comp fst
  have hb : PolyComputable c Codec.nat (fun x => x.1.2) := snd.comp fst
  have hd : PolyComputable c Codec.nat (fun x => x.2.1.1) := fst.comp (fst.comp snd)
  have he : PolyComputable c Codec.nat (fun x => x.2.1.2) := snd.comp (fst.comp snd)
  exact ((bool_fun₂ Bool.and).comp ((PolyCertificate.nat_eq_pc.comp (ha.pair hd)).pair
    (PolyCertificate.nat_eq_pc.comp (hb.pair he)))).congr (fun _ => by simp [matching])

private def edgeRank (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ :=
  let ts := E.mapIdx fun i a => (e,a,i)
  (((ts.filter matching)[0]?).getD ((0,0),(0,0),0)).2.2

private theorem pc_edgeRank :
    PolyComputable ((Codec.list pairCodec).prod pairCodec) Codec.nat (fun x => edgeRank x.1 x.2) := by
  have hp : PolyComputable (pairCodec.prod (Codec.nat.prod pairCodec)) indexedCodec
      (fun x => (x.1,x.2.2,x.2.1)) :=
    fst.pair ((snd.comp snd).pair (fst.comp snd))
  have hl := (list_mapWithIndex hp).comp (snd.pair fst)
  have hf := (pc_filterList pc_matching).comp hl
  have hh := (list_getD (c := indexedCodec) ((0,0),(0,0),0)).comp (hf.pair (const 0))
  exact ((snd.comp snd).comp hh).congr (fun _ => rfl)

private theorem edgeRank_eq (n : ℕ) (k : Fin (edgeList n).length) :
    edgeRank (edgePairs n) (edgeVals (orderedEdgeIndex n k)) = k.val := by
  let e := edgeVals (orderedEdgeIndex n k)
  let ts := (edgePairs n).mapIdx fun i a => (e,a,i)
  have hmem0 : (e,e,k.val) ∈ ts := by
    have hk : k.val < (edgePairs n).length := by simp [edgePairs_eq_ofFn]
    have he : (edgePairs n)[k.val] = e := by
      simp [edgePairs_eq_ofFn, e]
    apply List.mem_mapIdx.mpr
    exact ⟨k.val, hk, by rw [he]⟩
  have hmem : (e,e,k.val) ∈ ts.filter matching := by
    exact List.mem_filter.mpr ⟨hmem0, by simp [matching]⟩
  have hnon : ts.filter matching ≠ [] := fun h => by rw [h] at hmem; simp at hmem
  obtain ⟨a, as, hh⟩ := List.exists_cons_of_ne_nil hnon
  have ha : a ∈ ts.filter matching := by rw [hh]; exact List.mem_cons_self
  obtain ⟨hlist, heq⟩ := List.mem_filter.mp ha
  obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp hlist
  have hi' : i < (edgeList n).length := by
    rw [edgePairs_eq_ofFn, List.length_ofFn] at hi
    exact hi
  let j : Fin (edgeList n).length := ⟨i,hi'⟩
  have hav : (edgePairs n)[i] = edgeVals (orderedEdgeIndex n j) := by simp [edgePairs_eq_ofFn, j]
  have hs : edgeVals (orderedEdgeIndex n k) = edgeVals (orderedEdgeIndex n j) := by
    rw [← he, matching, decide_eq_true_eq] at heq
    exact Prod.ext heq.1 heq.2 |>.trans hav
  have hij := (orderedEdgeIndex n).injective
    (by
      apply Subtype.ext
      exact Prod.ext (Fin.ext (congrArg Prod.fst hs)) (Fin.ext (congrArg Prod.snd hs)))
  change (((ts.filter matching)[0]?).getD ((0,0),(0,0),0)).2.2 = _
  rw [hh, ← he]
  exact congrArg Fin.val hij.symm

private def rawSlot (E : List (ℕ × ℕ)) (i j : ℕ) : Bool × ℕ :=
  if i < j then (true, edgeRank E (i,j))
  else if j < i then (true, edgeRank E (j,i)) else (false,0)

private theorem pc_rawSlot :
    PolyComputable ((Codec.list pairCodec).prod pairCodec) slotWordCodec
      (fun x => rawSlot x.1 x.2.1 x.2.2) := by
  let c := (Codec.list pairCodec).prod pairCodec
  have hflip : PolyComputable c pairCodec (fun x => (x.2.2,x.2.1)) :=
    (snd.comp snd).pair (fst.comp snd)
  exact (cond (pc_runNatLt.comp snd) ((const true).pair pc_edgeRank)
    (cond (pc_runNatLt.comp hflip) ((const true).pair (pc_edgeRank.comp (fst.pair hflip)))
      (const (false,0)))).congr (fun _ => by simp [rawSlot, Bool.cond_eq_ite])

private def rawLayout (n : ℕ) : List (List (Bool × ℕ)) :=
  rectTabulate n n (rawSlot (edgePairs n))

private theorem pc_rawLayout : PolyComputable unaryCodec layoutWordCodec rawLayout :=
  ((pc_rectTabulate pc_rawSlot).comp (pc_edgePairs.pair (id.pair id))).congr (fun _ => rfl)

private theorem rawSlot_eq (n : ℕ) (i j : Fin n) :
    rawSlot (edgePairs n) i.val j.val =
      if h : i < j then (true, ((orderedEdgeIndex n).symm ⟨(i,j),h⟩).val)
      else if h : j < i then (true, ((orderedEdgeIndex n).symm ⟨(j,i),h⟩).val) else (false,0) := by
  unfold rawSlot
  by_cases hij : i < j
  · have h₁ : i.val < j.val := hij
    rw [if_pos h₁, dif_pos hij]
    have hk := edgeRank_eq n ((orderedEdgeIndex n).symm ⟨(i,j),hij⟩)
    rw [Equiv.apply_symm_apply] at hk
    rw [← hk]
    rfl
  · have h₁ : ¬ i.val < j.val := hij
    rw [if_neg h₁, dif_neg hij]
    by_cases hji : j < i
    · have h₂ : j.val < i.val := hji
      rw [if_pos h₂, dif_pos hji]
      have hk := edgeRank_eq n ((orderedEdgeIndex n).symm ⟨(j,i),hji⟩)
      rw [Equiv.apply_symm_apply] at hk
      rw [← hk]
      rfl
    · have h₂ : ¬ j.val < i.val := hji
      rw [if_neg h₂, dif_neg hji]

/-- Prepares the exact decoder matrix chart, using just the unary vertex count. -/
theorem poly_matrixInput :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {n : ℕ} (z : Fin ((edgeList n).length + 1) → ℚ),
        f ((unaryCodec.prod vec).encode (n,List.ofFn z)) = matrixInput (orderedEdgeIndex n) z := by
  obtain ⟨f,hf,he⟩ := (pc_runEncode (layoutWordCodec.prod vec)).comp ((pc_rawLayout.comp fst).pair snd)
  refine ⟨f,hf,fun {n} z => ?_⟩
  rw [he]
  change (layoutWordCodec.prod vec).encode (rawLayout n,List.ofFn z) = _
  unfold matrixInput
  rw [rawLayout, rectTabulate_ofFn]
  congr 2
  exact congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => rawSlot_eq n i j))

end PurePrivacy1694.SBMPartial.A18
