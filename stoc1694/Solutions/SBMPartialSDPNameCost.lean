import Solutions.SBMPartialSDPEdgeLayout
import Solutions.SBMPartialSDPCoefficientEntries
import Solutions.SBMPartialSDPGLS
import Solutions.PolyCertificateGridOps

/-! Uniform construction of the named rational A.18 GLS family from its raw parameters. -/

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81 KST81.A24 KST81.A27 PolyComputable
open scoped Matrix BigOperators

set_option maxHeartbeats 1500000

abbrev ratRowsCodec := Codec.list grid
abbrev nameInputCodec :=
  (unaryCodec.prod unaryCodec).prod (ratRowsCodec.prod (vec.prod (ratCodec.prod ratCodec)))

private abbrev pairNatCodec := Codec.nat.prod Codec.nat
private abbrev namePencilCodec := unaryCodec.prod (grid.prod (Codec.list grid))
private abbrev nameOutputCodec := ratCodec.prod (namePencilCodec.prod namePencilCodec)

private abbrev pc_eqNat := PolyCertificate.nat_eq_pc
private theorem pc_and : PolyComputable (Codec.bool.prod Codec.bool) Codec.bool
    (fun x => x.1 && x.2) := bool_fun₂ _
private theorem pc_or : PolyComputable (Codec.bool.prod Codec.bool) Codec.bool
    (fun x => x.1 || x.2) := bool_fun₂ _

private theorem pc_edgeEntry :
    PolyComputable (pairNatCodec.prod pairNatCodec) ratCodec
      (fun x => edgeEntry x.1 x.2.1 x.2.2) := by
  let c := pairNatCodec.prod pairNatCodec
  have a : PolyComputable c Codec.nat (fun x => x.1.1) := fst.comp fst
  have b : PolyComputable c Codec.nat (fun x => x.1.2) := snd.comp fst
  have i : PolyComputable c Codec.nat (fun x => x.2.1) := fst.comp snd
  have j : PolyComputable c Codec.nat (fun x => x.2.2) := snd.comp snd
  have h₁ := pc_and.comp ((pc_eqNat.comp (i.pair a)).pair (pc_eqNat.comp (j.pair b)))
  have h₂ := pc_and.comp ((pc_eqNat.comp (i.pair b)).pair (pc_eqNat.comp (j.pair a)))
  exact (cond (pc_or.comp (h₁.pair h₂)) (const 1) (const 0)).congr
    (fun _ => by simp [edgeEntry, Bool.cond_eq_ite])

private def rawRat (T : List (List (List ℚ))) (l i j : ℕ) : ℚ :=
  getGrid (T[l]?.getD []) i j

private theorem pc_rawRat : PolyComputable
    (ratRowsCodec.prod (Codec.nat.prod pairNatCodec)) ratCodec
    (fun x => rawRat x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  pc_getGrid.comp (((list_getD (c := grid) []).comp (fst.pair (fst.comp snd))).pair
    (snd.comp snd))

private theorem rawRat_ofFn {n p : ℕ} (T : Fin p → Fin n → Fin n → ℚ)
    (l : Fin p) (i j : Fin n) :
    rawRat (List.ofFn fun k => List.ofFn fun a => List.ofFn (T k a)) l.val i.val j.val = T l i j := by
  rw [rawRat, a24GetD_ofFn]
  exact getGrid_ofFn (T l) i j

private def diagResidual (n : ℕ) (T : List (List (List ℚ))) (w : List ℚ) (l : ℕ) : ℚ :=
  ((List.range n).map (fun i => rawRat T l i i)).sum - getRat w l

private abbrev baseCodec := unaryCodec.prod (ratRowsCodec.prod vec)

private theorem pc_diagResidual :
    PolyComputable (baseCodec.prod Codec.nat) ratCodec
      (fun x => diagResidual x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  let c := baseCodec.prod Codec.nat
  have hcell : PolyComputable ((ratRowsCodec.prod Codec.nat).prod Codec.nat) ratCodec
      (fun x => rawRat x.1.1 x.1.2 x.2 x.2) :=
    pc_rawRat.comp ((fst.comp fst).pair ((snd.comp fst).pair (snd.pair snd)))
  have hm := pc_map (g := fun (x : List (List (List ℚ)) × ℕ) i => rawRat x.1 x.2 i i) hcell
  have hT : PolyComputable c ratRowsCodec (fun x => x.1.2.1) := fst.comp (snd.comp fst)
  have hr : PolyComputable c (Codec.list Codec.nat) (fun x => List.range x.1.1) :=
    pc_a24Indices.comp (fst.comp fst)
  have hsum := pc_a24SumRat.comp (hm.comp ((hT.pair snd).pair hr))
  have hw : PolyComputable c ratCodec (fun x => getRat x.1.2.2 x.2) :=
    pc_getRat.comp ((snd.comp (snd.comp fst)).pair snd)
  exact (ratArithContract.sub.comp (hsum.pair hw)).congr (fun _ => rfl)

private def edgeResidual (T : List (List (List ℚ))) (e : ℕ × ℕ) (l : ℕ) : ℚ :=
  rawRat T l e.1 e.2 + rawRat T l e.2 e.1

private theorem pc_edgeResidual :
    PolyComputable ((ratRowsCodec.prod pairNatCodec).prod Codec.nat) ratCodec
      (fun x => edgeResidual x.1.1 x.1.2 x.2) := by
  let c := (ratRowsCodec.prod pairNatCodec).prod Codec.nat
  have hT : PolyComputable c ratRowsCodec (fun x => x.1.1) := fst.comp fst
  have hi : PolyComputable c Codec.nat (fun x => x.1.2.1) := fst.comp (snd.comp fst)
  have hj : PolyComputable c Codec.nat (fun x => x.1.2.2) := snd.comp (snd.comp fst)
  exact (ratArithContract.add.comp
    ((pc_rawRat.comp (hT.pair (snd.pair (hi.pair hj)))).pair
      (pc_rawRat.comp (hT.pair (snd.pair (hj.pair hi)))))).congr (fun _ => rfl)

private def rawSchur (p : ℕ) (t : ℚ) (v : List ℚ) : List (List ℚ) :=
  rectTabulate (1 + p) (1 + p) (schurEntry p t (getRat v))

private abbrev schurCodec := unaryCodec.prod (ratCodec.prod vec)

private theorem pc_rawSchur :
    PolyComputable schurCodec grid (fun x => rawSchur x.1 x.2.1 x.2.2) := by
  let c := schurCodec.prod pairNatCodec
  have hp : PolyComputable c ratCodec (fun x => (x.1.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp (fst.comp fst))
  have ht : PolyComputable c ratCodec (fun x => x.1.2.1) := fst.comp (snd.comp fst)
  have hv : PolyComputable c vec (fun x => x.1.2.2) := snd.comp (snd.comp fst)
  have hi : PolyComputable c Codec.nat (fun x => x.2.1) := fst.comp snd
  have hj : PolyComputable c Codec.nat (fun x => x.2.2) := snd.comp snd
  have hfind : PolyComputable (vec.prod Codec.nat) ratCodec
      (fun x => getRat x.1 (x.2 - 1)) := pc_getRat.comp (fst.pair (nat_sub.comp (snd.pair (const 1))))
  have he : PolyComputable c ratCodec (fun x => schurEntry x.1.1 x.1.2.1 (getRat x.1.2.2)
      x.2.1 x.2.2) := by
    refine (cond (nat_isZero.comp hi)
      (cond (nat_isZero.comp hj) (ratArithContract.mul.comp (hp.pair ht)) (hfind.comp (hv.pair hj)))
      (cond (nat_isZero.comp hj) (hfind.comp (hv.pair hi))
        (cond (pc_eqNat.comp (hi.pair hj)) ht (const 0)))).congr ?_
    intro x
    simp [schurEntry, Bool.cond_eq_ite]
  have hd : PolyComputable schurCodec unaryCodec (fun x => 1 + x.1) :=
    (pc_unarySucc.comp fst).congr (fun _ => Nat.add_comm _ _)
  exact ((pc_rectTabulate (f := fun x => schurEntry x.1 x.2.1 (getRat x.2.2)) he).comp
    (id.pair (hd.pair hd))).congr (fun _ => rfl)

private theorem rawSchur_eq {p : ℕ} (t : ℚ) (v : Fin p → ℚ) :
    rawSchur p t (List.ofFn v) = PolyMatrix.encodeRect (normalizedSchurFin t v) := by
  rw [rawSchur, rectTabulate_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact (normalizedSchurFin_entry t v (getRat (List.ofFn v)) (getRat_ofFn v) i j).symm

private def rawId (n : ℕ) : List (List ℚ) :=
  rectTabulate n n (fun i j => if i = j then 1 else 0)

private theorem pc_rawId : PolyComputable unaryCodec grid rawId := by
  have he : PolyComputable (Codec.bool.prod pairNatCodec) ratCodec
      (fun x => if x.2.1 = x.2.2 then 1 else 0) :=
    (cond (pc_eqNat.comp snd) (const 1) (const 0)).congr
      (fun _ => by simp [Bool.cond_eq_ite])
  exact ((pc_rectTabulate (f := fun (_ : Bool) i j => if i = j then 1 else 0) he).comp
    ((const false).pair (id.pair id))).congr (fun _ => rfl)

private def zeroGrid (n : ℕ) : List (List ℚ) := rectTabulate n n (fun _ _ => 0)

private theorem pc_zeroGrid : PolyComputable unaryCodec grid zeroGrid := by
  have he : PolyComputable (Codec.bool.prod pairNatCodec) ratCodec (fun _ => 0) := const 0
  exact ((pc_rectTabulate (f := fun (_ : Bool) _ _ => 0) he).comp
    ((const false).pair (id.pair id))).congr (fun _ => rfl)

private def rawCorrCoeff (n : ℕ) (e : ℕ × ℕ) : List (List ℚ) :=
  rectTabulate n n (edgeEntry e)

private theorem pc_rawCorrCoeff :
    PolyComputable (unaryCodec.prod pairNatCodec) grid (fun x => rawCorrCoeff x.1 x.2) :=
  ((pc_rectTabulate pc_edgeEntry).comp (snd.pair (fst.pair fst))).congr (fun _ => rfl)

private def rawConeConst (n p : ℕ) (T : List (List (List ℚ))) (w : List ℚ) (s : ℚ) :
    List (List ℚ) :=
  rawSchur p s ((List.range p).map (diagResidual n T w))

private theorem pc_rawConeConst :
    PolyComputable ((baseCodec.prod unaryCodec).prod ratCodec) grid
      (fun x => rawConeConst x.1.1.1 x.1.2 x.1.1.2.1 x.1.1.2.2 x.2) := by
  let c := (baseCodec.prod unaryCodec).prod ratCodec
  have hb : PolyComputable c baseCodec (fun x => x.1.1) := fst.comp fst
  have hp : PolyComputable c unaryCodec (fun x => x.1.2) := snd.comp fst
  have hr := pc_a24Indices.comp hp
  have hmap := pc_map (g := fun (x : ℕ × List (List (List ℚ)) × List ℚ) => diagResidual x.1 x.2.1 x.2.2) pc_diagResidual
  exact (pc_rawSchur.comp (hp.pair (snd.pair (hmap.comp (hb.pair hr))))).congr (fun _ => rfl)

private def rawConeCoeff (p : ℕ) (T : List (List (List ℚ))) (e : ℕ × ℕ) : List (List ℚ) :=
  rawSchur p 0 ((List.range p).map (edgeResidual T e))

private theorem pc_rawConeCoeff :
    PolyComputable ((unaryCodec.prod ratRowsCodec).prod pairNatCodec) grid
      (fun x => rawConeCoeff x.1.1 x.1.2 x.2) := by
  let c := (unaryCodec.prod ratRowsCodec).prod pairNatCodec
  have hp : PolyComputable c unaryCodec (fun x => x.1.1) := fst.comp fst
  have hT : PolyComputable c ratRowsCodec (fun x => x.1.2) := snd.comp fst
  have hr := pc_a24Indices.comp hp
  have hmap := pc_map (g := fun (x : List (List (List ℚ)) × (ℕ × ℕ)) => edgeResidual x.1 x.2) pc_edgeResidual
  exact (pc_rawSchur.comp (hp.pair ((const 0).pair (hmap.comp ((hT.pair snd).pair hr))))).congr
    (fun _ => rfl)

private def heightGrid (p : ℕ) : List (List ℚ) := rawSchur p 1 (List.replicate p 0)

private theorem pc_heightGrid : PolyComputable unaryCodec grid heightGrid :=
  (pc_rawSchur.comp (id.pair ((const 1).pair (pc_a24Replicate ratCodec 0)))).congr (fun _ => rfl)

private theorem pc_appendLast {β : Type} (c : Codec β) :
    PolyComputable ((Codec.list c).prod c) (Codec.list c) (fun x => x.1 ++ [x.2]) := by
  have h : PolyComputable ((Codec.list c).prod c) (Codec.list c) (fun x => x.2 :: x.1.reverse) :=
    pc_listCons.comp (snd.pair (list_reverse.comp fst))
  exact (list_reverse.comp h).congr (fun _ => by simp)

private def rawCorrPencil (n : ℕ) : ℕ × List (List ℚ) × List (List (List ℚ)) :=
  (n, rawId n, (edgePairs n).map (rawCorrCoeff n) ++ [zeroGrid n])

private theorem pc_rawCorrPencil : PolyComputable unaryCodec namePencilCodec rawCorrPencil := by
  have hCorr : PolyComputable unaryCodec (Codec.list grid)
      (fun n => (edgePairs n).map (rawCorrCoeff n)) :=
    (pc_map (g := rawCorrCoeff) pc_rawCorrCoeff).comp (id.pair pc_edgePairs)
  have hCorr' : PolyComputable unaryCodec (Codec.list grid)
      (fun n => (edgePairs n).map (rawCorrCoeff n) ++ [zeroGrid n]) :=
    (pc_appendLast grid).comp (hCorr.pair pc_zeroGrid)
  exact (id.pair (pc_rawId.pair hCorr')).congr (fun _ => rfl)

private abbrev ConeArgs := ((ℕ × List (List (List ℚ)) × List ℚ) × ℕ) × ℚ
private abbrev coneArgsCodec := (baseCodec.prod unaryCodec).prod ratCodec

private def rawConePencil (x : ConeArgs) : ℕ × List (List ℚ) × List (List (List ℚ)) :=
  (1 + x.1.2, rawConeConst x.1.1.1 x.1.2 x.1.1.2.1 x.1.1.2.2 x.2,
     (edgePairs x.1.1.1).map (rawConeCoeff x.1.2 x.1.1.2.1) ++ [heightGrid x.1.2])

section

-- Keep matrix-entry programs folded during unification of the codec composition.
attribute [local irreducible] rawConeConst rawConeCoeff heightGrid

set_option maxHeartbeats 350000 in
private theorem pc_rawConePencil : PolyComputable coneArgsCodec namePencilCodec rawConePencil := by
  let c := coneArgsCodec
  have hn : PolyComputable c unaryCodec (fun x => x.1.1.1) := fst.comp (fst.comp fst)
  have hp : PolyComputable c unaryCodec (fun x => x.1.2) := snd.comp fst
  have hT : PolyComputable c ratRowsCodec (fun x => x.1.1.2.1) := fst.comp (snd.comp (fst.comp fst))
  have he : PolyComputable c (Codec.list pairNatCodec) (fun x => edgePairs x.1.1.1) := pc_edgePairs.comp hn
  have hMap : PolyComputable ((unaryCodec.prod ratRowsCodec).prod (Codec.list pairNatCodec))
      (Codec.list grid) (fun x => x.2.map (rawConeCoeff x.1.1 x.1.2)) :=
    pc_map (g := fun (u : ℕ × List (List (List ℚ))) => rawConeCoeff u.1 u.2) pc_rawConeCoeff
  have hCone : PolyComputable c (Codec.list grid)
      (fun x => (edgePairs x.1.1.1).map (rawConeCoeff x.1.2 x.1.1.2.1)) :=
    hMap.comp ((hp.pair hT).pair he)
  have hCone' : PolyComputable c (Codec.list grid)
      (fun x => (edgePairs x.1.1.1).map (rawConeCoeff x.1.2 x.1.1.2.1) ++ [heightGrid x.1.2]) :=
    (pc_appendLast grid).comp (hCone.pair (pc_heightGrid.comp hp))
  have hd : PolyComputable c unaryCodec (fun x => 1 + x.1.2) :=
    (pc_unarySucc.comp hp).congr (fun _ => Nat.add_comm _ _)
  unfold rawConePencil
  exact hd.pair (pc_rawConeConst.pair hCone')

end

abbrev NameInput := (ℕ × ℕ) × List (List (List ℚ)) × List ℚ × ℚ × ℚ

def rawBodyName (x : NameInput) : List Bool :=
  nameOutputCodec.encode (x.2.2.2.2, rawCorrPencil x.1.1,
    rawConePencil (((x.1.1,x.2.1,x.2.2.1),x.1.2),x.2.2.2.1))

theorem pc_rawBodyName : PolyComputable nameInputCodec Codec.bits rawBodyName := by
  let c := nameInputCodec
  have hn : PolyComputable c unaryCodec (fun x => x.1.1) := fst.comp fst
  have hp : PolyComputable c unaryCodec (fun x => x.1.2) := snd.comp fst
  have hT : PolyComputable c ratRowsCodec (fun x => x.2.1) := fst.comp snd
  have hw : PolyComputable c vec (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hs : PolyComputable c ratCodec (fun x => x.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  have hH : PolyComputable c ratCodec (fun x => x.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  have hArgs : PolyComputable c coneArgsCodec (fun x =>
      (((x.1.1,x.2.1,x.2.2.1),x.1.2),x.2.2.2.1)) :=
    ((hn.pair (hT.pair hw)).pair hp).pair hs
  have hCorr : PolyComputable c namePencilCodec (fun x => rawCorrPencil x.1.1) :=
    pc_rawCorrPencil.comp hn
  have hCone : PolyComputable c namePencilCodec (fun x =>
      rawConePencil (((x.1.1,x.2.1,x.2.2.1),x.1.2),x.2.2.2.1)) :=
    pc_rawConePencil.comp hArgs
  exact ((pc_runEncode nameOutputCodec).comp (hH.pair (hCorr.pair hCone))).congr (fun _ => rfl)

private theorem rawId_eq (n : ℕ) : rawId n = PolyMatrix.encodeRect (1 : Matrix (Fin n) (Fin n) ℚ) := by
  rw [rawId, rectTabulate_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp [Matrix.one_apply, Fin.ext_iff]

private theorem rawCorrCoeff_eq {N n : ℕ} (index : Fin N ≃ Edge n) (k : Fin N) :
    rawCorrCoeff n (edgeVals (index k)) = PolyMatrix.encodeRect (corrCoefficients index k.castSucc) := by
  rw [rawCorrCoeff, rectTabulate_ofFn]
  exact congrArg List.ofFn (funext fun i => congrArg List.ofFn
    (funext fun j => (corrCoefficients_edge_entry index k i j).symm))

private theorem zeroGrid_eq (n : ℕ) :
    zeroGrid n = PolyMatrix.encodeRect (0 : Matrix (Fin n) (Fin n) ℚ) := by
  rw [zeroGrid, rectTabulate_ofFn]
  rfl

private theorem rawConeConst_eq {n p : ℕ} (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (s : ℚ) :
    rawConeConst n p (List.ofFn fun l => List.ofFn fun i => List.ofFn (T l i)) (List.ofFn w) s =
      PolyMatrix.encodeRect (coneConstant T w s) := by
  rw [rawConeConst, a24Range_ofFn p, List.map_ofFn, coneConstant_eq, ← rawSchur_eq]
  apply congrArg (rawSchur p s)
  apply congrArg List.ofFn
  funext l
  unfold Function.comp diagResidual
  rw [a24Range_ofFn n, List.map_ofFn, List.sum_ofFn, getRat_ofFn]
  exact congrArg (fun a => a - w l) (Finset.sum_congr rfl fun i _ => rawRat_ofFn T l i i)

private theorem rawConeCoeff_eq {N n p : ℕ} (index : Fin N ≃ Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (k : Fin N) :
    rawConeCoeff p (List.ofFn fun l => List.ofFn fun i => List.ofFn (T l i)) (edgeVals (index k)) =
      PolyMatrix.encodeRect (coneCoefficients index T k.castSucc) := by
  rw [rawConeCoeff, a24Range_ofFn p, List.map_ofFn, coneCoefficients_edge_eq, ← rawSchur_eq]
  apply congrArg (rawSchur p 0)
  apply congrArg List.ofFn
  funext l
  unfold Function.comp edgeResidual edgeVals
  rw [rawRat_ofFn, rawRat_ofFn]

private theorem heightGrid_eq {N n p : ℕ} (index : Fin N ≃ Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) :
    heightGrid p = PolyMatrix.encodeRect (coneCoefficients index T (Fin.last N)) := by
  rw [coneCoefficients_height_eq, ← rawSchur_eq, heightGrid]
  simp [Pi.zero_def, List.ofFn_const]

/-- The raw tableau of rational row coefficients is sufficient to produce the
exact GLS body name in polynomial bit time. -/
theorem rawBodyName_eq {n p : ℕ} (T : Fin p → Fin n → Fin n → ℚ)
    (w : Fin p → ℚ) (s H : ℚ) :
    rawBodyName ((n,p), List.ofFn (fun l => List.ofFn (fun i => List.ofFn (T l i))),
        List.ofFn w,s,H) = bodyName (orderedEdgeIndex n) T w s H := by
  unfold rawBodyName rawCorrPencil rawConePencil
  have hCorr : (edgePairs n).map (rawCorrCoeff n) ++ [zeroGrid n] =
      List.ofFn (fun k => PolyMatrix.encodeRect
        (corrCoefficients (R := ℚ) (orderedEdgeIndex n) k)) := by
    rw [List.ofFn_succ_last, edgePairs_eq_ofFn, List.map_ofFn, corrCoefficients_height_zero,
      zeroGrid_eq]
    exact congrArg (· ++ [_]) (congrArg List.ofFn (funext (rawCorrCoeff_eq (orderedEdgeIndex n))))
  have hCone : (edgePairs n).map
      (rawConeCoeff p (List.ofFn fun l => List.ofFn fun i => List.ofFn (T l i))) ++ [heightGrid p] =
      List.ofFn (fun k => PolyMatrix.encodeRect (coneCoefficients (orderedEdgeIndex n) T k)) := by
    rw [List.ofFn_succ_last, edgePairs_eq_ofFn, List.map_ofFn, heightGrid_eq (orderedEdgeIndex n) T]
    exact congrArg (· ++ [_]) (congrArg List.ofFn (funext (rawConeCoeff_eq (orderedEdgeIndex n) T)))
  dsimp only
  rw [rawId_eq, hCorr, rawConeConst_eq, hCone]
  rfl

end PurePrivacy1694.SBMPartial.A18
