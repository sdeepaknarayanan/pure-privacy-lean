import Solutions.SBMPartialSDPSeparationCost
import Solutions.SBMPartialSDPGeometry

/-! One GLS family for the rational A.18 score and decoder bodies. -/

namespace PurePrivacy1694.SBMPartial.A18

open KST81 KST81.A24 KST81.A27 PolyComputable

private abbrev Grid := List (List ℚ)
private abbrev PencilData := ℕ × Grid × List Grid
private abbrev pencilDataCodec := unaryCodec.prod (grid.prod (Codec.list grid))
private abbrev nameCodec := ratCodec.prod (pencilDataCodec.prod pencilDataCodec)

private def pencilData {D m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin D → Matrix (Fin m) (Fin m) ℚ) : PencilData :=
  (m, PolyMatrix.encodeRect B, List.ofFn (fun k => PolyMatrix.encodeRect (L k)))

/-- A GLS family name contains the rational coefficients of both PSD constraints
and the upper bound on height. -/
def bodyName {N n p : ℕ} (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H : ℚ) : List Bool :=
  nameCodec.encode (H,
    pencilData (1 : Matrix (Fin n) (Fin n) ℚ) (corrCoefficients index),
    pencilData (coneConstant T w shift) (coneCoefficients index T))

private def matrixFromGrid (m : ℕ) (g : Grid) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => getGrid g i.val j.val

private theorem matrixFromGrid_eq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ) :
    matrixFromGrid m (PolyMatrix.encodeRect B) = B := by
  ext i j
  exact getGrid_ofFn (fun i j => B i j) i j

private noncomputable def readPencil {D : ℕ} (data : PencilData) (x : Fin D → ℝ) :
    Matrix (Fin data.1) (Fin data.1) ℝ :=
  psdPencil ((matrixFromGrid data.1 data.2.1).map (Rat.castHom ℝ))
    (fun k => (matrixFromGrid data.1 (data.2.2[k.val]?.getD [])).map (Rat.castHom ℝ)) x

private theorem readPencil_eq {D m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin D → Matrix (Fin m) (Fin m) ℚ) (x : Fin D → ℝ) :
    readPencil (pencilData B L) x =
      psdPencil (B.map (Rat.castHom ℝ)) (fun k => (L k).map (Rat.castHom ℝ)) x := by
  change psdPencil ((matrixFromGrid m (PolyMatrix.encodeRect B)).map (Rat.castHom ℝ))
    (fun k => (matrixFromGrid m
      ((List.ofFn fun k => PolyMatrix.encodeRect (L k))[k.val]?.getD [])).map (Rat.castHom ℝ)) x = _
  rw [matrixFromGrid_eq]
  congr 1
  funext k
  rw [a24GetD_ofFn, matrixFromGrid_eq]

private def lastCoord {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  if h : 0 < D then x ⟨D - 1, by omega⟩ else 0

private theorem lastCoord_height {N : ℕ} (x : Fin (N + 1) → ℝ) :
    lastCoord x = height x := by
  unfold lastCoord
  rw [dif_pos (Nat.succ_pos _)]
  rfl

/-- The single body family interpreted by the cited GLS optimizer. -/
noncomputable def bodyFamily (D : ℕ) (_R : ℚ) (name : List Bool) : Set (Fin D → ℝ) :=
  let c := nameCodec.decode name
  {z | (readPencil c.2.1 z).PosSemidef ∧
    0 ≤ lastCoord z ∧ lastCoord z ≤ (c.1 : ℝ) ∧ (readPencil c.2.2 z).PosSemidef}

theorem bodyFamily_eq {N n p : ℕ} (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H R : ℚ) :
    bodyFamily (N + 1) R (bodyName index T w shift H) =
    body index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℝ) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]
  have hd : nameCodec.decode (bodyName index T w shift H) =
      (H, pencilData (1 : Matrix (Fin n) (Fin n) ℚ) (corrCoefficients index),
        pencilData (coneConstant T w shift) (coneCoefficients index T)) := by
    unfold bodyName
    exact Codec.decode_encode nameCodec _
  unfold bodyFamily
  rw [hd]
  ext z
  simp only [Set.mem_ofPred_eq, readPencil_eq, h1, corrCoefficients_ratCast, corrPencil_eq,
    lastCoord_height, coneConstant_ratCast, coneCoefficients_ratCast, conePencil_eq, body]
  rfl

private def packPencil (data : PencilData) (y : List ℚ) : List Bool :=
  (unaryCodec.prod (grid.prod ((Codec.list grid).prod vec))).encode (data.1, data.2.1, data.2.2, y)

private theorem pc_packPencil : PolyComputable (pencilDataCodec.prod vec) Codec.bits
    (fun x => packPencil x.1 x.2) := by
  have h : PolyComputable (pencilDataCodec.prod vec)
      (unaryCodec.prod (grid.prod ((Codec.list grid).prod vec)))
      (fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)) :=
    (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair ((snd.comp (snd.comp fst)).pair snd))
  exact ((pc_runEncode _).comp h).congr (fun _ => rfl)

private abbrev namedArgCodec := unaryCodec.prod (nameCodec.prod vec)
private abbrev rawSepCodec := unaryCodec.prod (ratCodec.prod (vec.prod (Codec.bits.prod Codec.bits)))

private def packSep (x : ℕ × (ℚ × PencilData × PencilData) × List ℚ) : List Bool :=
  rawSepCodec.encode (x.1 - 1, x.2.1.1, x.2.2,
    packPencil x.2.1.2.1 x.2.2, packPencil x.2.1.2.2 x.2.2)

private theorem pc_packSep : PolyComputable namedArgCodec Codec.bits packSep := by
  have hd : PolyComputable namedArgCodec unaryCodec (fun x => x.1 - 1) :=
    pc_unaryPred.comp fst
  have hH : PolyComputable namedArgCodec ratCodec (fun x => x.2.1.1) := fst.comp (fst.comp snd)
  have hy : PolyComputable namedArgCodec vec (fun x => x.2.2) := snd.comp snd
  have hA : PolyComputable namedArgCodec pencilDataCodec (fun x => x.2.1.2.1) :=
    fst.comp (snd.comp (fst.comp snd))
  have hB : PolyComputable namedArgCodec pencilDataCodec (fun x => x.2.1.2.2) :=
    snd.comp (snd.comp (fst.comp snd))
  have ha : PolyComputable namedArgCodec Codec.bits (fun x => packPencil x.2.1.2.1 x.2.2) :=
    (pc_packPencil.comp (hA.pair hy)).congr (fun _ => rfl)
  have hb : PolyComputable namedArgCodec Codec.bits (fun x => packPencil x.2.1.2.2 x.2.2) :=
    (pc_packPencil.comp (hB.pair hy)).congr (fun _ => rfl)
  exact ((pc_runEncode rawSepCodec).comp (hd.pair (hH.pair (hy.pair (ha.pair hb))))).congr (fun _ => rfl)

private def prepareSep (w : List Bool) : List Bool :=
  let bodyBits := bitFst w
  packSep ((bitFst bodyBits).length, nameCodec.decode (bitSnd (bitSnd bodyBits)),
    readCitedVec (bitFst (bitSnd w)))

private theorem pc_prepareSep : PolyComputable Codec.bits Codec.bits prepareSep := by
  have hd : PolyComputable Codec.bits unaryCodec (fun w => (bitFst (bitFst w)).length) :=
    pc_runBitsToUnary.comp ((pc_runBits PolyBit.fst).comp (pc_runBits PolyBit.fst))
  have hbase : PolyComputable Codec.bits Codec.bits (fun w => bitSnd (bitSnd (bitFst w))) :=
    pc_runBits (PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd PolyBit.fst))
  have hc : PolyComputable Codec.bits pencilDataCodec pencilDataCodec.decode :=
    pc_runDecodePair pc_runBitsToUnary (pc_runDecodePair pc_readGrid (pc_runListDecode grid pc_readGrid))
  have hn : PolyComputable Codec.bits nameCodec nameCodec.decode :=
    pc_runDecodePair pc_runRatDecode (pc_runDecodePair hc hc)
  have hy : PolyComputable Codec.bits vec (fun w => readCitedVec (bitFst (bitSnd w))) :=
    pc_readCitedVec.comp (pc_runBits (PolyBit.comp PolyBit.fst PolyBit.snd))
  exact (pc_packSep.comp (hd.pair ((hn.comp hbase).pair hy))).congr (fun _ => rfl)

private theorem prepareSep_eq {N n p : ℕ} (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H R : ℚ)
    (y : Fin (N + 1) → ℚ) (δ : ℚ) :
    prepareSep (Cited.pointQuery (N + 1) R (bodyName index T w shift H) y δ) =
      bodySepInput index T w shift H y := by
  simp only [prepareSep, Cited.pointQuery, Cited.instanceCode, bitFst_bitPair, bitSnd_bitPair,
    List.length_replicate, bodyName, Codec.decode_encode, readCitedVec_encVec]
  rfl

/-- One uniform cited GLS optimizer works on the encoded score and decoder
instances and supplies the exact weak-optimum hypothesis used by repair. -/
theorem liftedWeakOptimization_of_GLS (hGLS : Cited.GLSWeakOptimization) :
    ∃ opt : List Bool → List Bool, PolyBit opt ∧
      ∀ {N n p : ℕ} (_hn : 1 ≤ n) (_hp : 0 < p) (index : Fin N ≃ KSMain.Edge n)
        (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ)
        (shift : ℚ) (_hshift : 0 ≤ shift)
        (_hT : ∀ l i j, |(T l i j : ℝ)| ≤ 1) (_hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3)
        (a : Fin (N + 1) → ℚ) (δ : ℚ) (_hδ : 0 < δ),
        ∃ o : Option (Fin (N + 1) → ℚ),
          opt (Cited.optQuery (N + 1) (2 * heightCap n p) (bodyName index T w shift (heightCap n p)) a δ) =
            Cited.encOptVec o ∧
          Cited.WOPTValid
            (body index (realSketch T) (Cited.toReal w) (shift : ℝ) (heightCap n p : ℝ)) a δ o := by
  obtain ⟨pre, hp, ep⟩ := pc_prepareSep
  obtain ⟨sep, hs, es⟩ := poly_bodyWeakSep
  let sep' := fun w => sep (pre w)
  obtain ⟨opt, ho, eopt⟩ := hGLS bodyFamily sep' (hs.comp hp)
  refine ⟨opt, ho, ?_⟩
  intro N n p hn hp' index T w shift hshift hT hw a δ hδ
  let H := heightCap n p
  let R := 2 * H
  let name := bodyName index T w shift H
  have he := bodyFamily_eq index T w shift H R
  have hCirc : Cited.CircumscribedBody (bodyFamily (N + 1) R name) R := by
    rw [he]
    exact body_circumscribed hn hp' index _ _ (by exact_mod_cast hshift) hT hw
  have hK : (body index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ)).Nonempty := by
    rw [← he]
    exact hCirc.2.2.1.mono interior_subset
  have hsep : ∀ (y : Fin (N + 1) → ℚ) (η : ℚ), 0 < η →
      ∃ c, sep' (Cited.pointQuery (N + 1) R name y η) = Cited.encOptVec c ∧
        Cited.WSEPValid (bodyFamily (N + 1) R name) y η c := by
    intro y η hη
    refine ⟨bodyWeakSep index T w shift H y, ?_, ?_⟩
    · have e : pre (Cited.pointQuery (N + 1) R name y η) =
          bodySepInput index T w shift H y :=
        (ep (Cited.pointQuery (N + 1) R name y η)).trans (prepareSep_eq index T w shift H R y η)
      change sep (pre (Cited.pointQuery (N + 1) R name y η)) = _
      rw [e, es]
    · rw [he]
      exact bodyWeakSep_valid index T w shift H hK y η hη.le
  obtain ⟨o, eo, hv⟩ := eopt (N + 1) R name hCirc hsep a δ hδ
  rw [he] at hv
  exact ⟨o, eo, hv⟩

end PurePrivacy1694.SBMPartial.A18
