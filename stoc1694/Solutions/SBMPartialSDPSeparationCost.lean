import Solutions.SBMPartialSDPSeparation
import Solutions.SBMPartialPSDCutCost
import Solutions.KSA24SepCost

/-! Bit cost of the exact separation oracle on the encoded A.18 query operands. -/

namespace PurePrivacy1694.SBMPartial.A18

open KST81 KST81.A24 KST81.A27 PolyComputable

private abbrev SepArgs := ℕ × ℚ × List ℚ × List Bool × List Bool
private abbrev sepCodec :=
  unaryCodec.prod (ratCodec.prod (vec.prod (Codec.bits.prod Codec.bits)))
private abbrev taggedCodec := Codec.bool.prod vec

/-- Query operands for the two affine PSD constraints, together with the
rational height query and upper bound. -/
def bodySepInput {N n p : ℕ} (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H : ℚ)
    (y : Fin (N + 1) → ℚ) : List Bool :=
  sepCodec.encode (N, H, List.ofFn y,
    encodePencilQuery (1 : Matrix (Fin n) (Fin n) ℚ) (corrCoefficients index) y,
    encodePencilQuery (coneConstant T w shift) (coneCoefficients index T) y)

private def pencilDir (bits : List Bool) : Bool × List ℚ :=
  let c := pencilCutCodec.decode bits
  (c.1, normalizeCutVector c.2.1)

private theorem pc_pencilDir : PolyComputable Codec.bits taggedCodec pencilDir := by
  have hb : PolyComputable Codec.bits Codec.bool Codec.bool.decode := bits_headD false
  have hc : PolyComputable Codec.bits pencilCutCodec pencilCutCodec.decode :=
    pc_runDecodePair hb (pc_runDecodePair pc_runVecDecode pc_runRatDecode)
  exact ((fst.comp hc).pair
    (pc_normalizeCutVector.comp (fst.comp (snd.comp hc)))).congr (fun _ => rfl)

private theorem pencilDir_eq {N : ℕ} (cut : Option ((Fin N → ℚ) × ℚ)) :
    pencilDir (pencilCutCodec.encode (encodePencilCut cut)) =
      ((cut.map fun c => A24.normalizeQ (-c.1)).isSome,
        ((cut.map fun c => A24.normalizeQ (-c.1)).map List.ofFn).getD []) := by
  unfold pencilDir
  rw [Codec.decode_encode]
  cases cut with
  | none => rfl
  | some c =>
    exact congrArg (Prod.mk true) (normalizeCutVector_ofFn c.1)

private def heightDirection (n : ℕ) (s : ℚ) : List Bool :=
  encCitedOptVec (true, normalizeCutVector (List.replicate n 0 ++ [s]))

private theorem pc_heightDirection (s : ℚ) : PolyComputable unaryCodec Codec.bits
    (fun n => heightDirection n s) := by
  have hr : PolyComputable unaryCodec vec (fun n => List.replicate n 0) :=
    pc_a24Replicate ratCodec 0
  have hv : PolyComputable unaryCodec vec (fun n => List.replicate n 0 ++ [s]) := by
    have hc : PolyComputable unaryCodec vec (fun n => s :: List.replicate n 0) :=
      pc_listCons.comp ((const s).pair hr)
    exact (list_reverse.comp hc).congr (fun n => by simp)
  exact (pc_encCitedOptVec.comp ((const true).pair (pc_normalizeCutVector.comp hv))).congr
    (fun _ => rfl)

private def firstDirection (a b : Bool × List ℚ) : Bool × List ℚ :=
  if a.1 then a else b

private theorem pc_firstDirection :
    PolyComputable (taggedCodec.prod taggedCodec) taggedCodec (fun x => firstDirection x.1 x.2) :=
  (cond (fst.comp fst) fst snd).congr (fun _ => by simp [firstDirection, Bool.cond_eq_ite])

private def runBodySep (f : List Bool → List Bool) (x : SepArgs) : List Bool :=
  let q := getRat x.2.2.1 x.1
  if q < 0 then heightDirection x.1 1
  else if x.2.1 < q then heightDirection x.1 (-1)
  else encCitedOptVec
    (firstDirection (pencilDir (f x.2.2.2.1)) (pencilDir (f x.2.2.2.2)))

private theorem pc_runBodySep (f : List Bool → List Bool) (hf : PolyBit f) :
    PolyComputable sepCodec Codec.bits (runBodySep f) := by
  have hn : PolyComputable sepCodec unaryCodec Prod.fst := fst
  have hy : PolyComputable sepCodec vec (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hH : PolyComputable sepCodec ratCodec (fun x => x.2.1) := fst.comp snd
  have hquery : PolyComputable sepCodec ratCodec (fun x => getRat x.2.2.1 x.1) :=
    pc_getRat.comp (hy.pair (pc_unaryToNat.comp hn))
  have hlow : PolyComputable sepCodec Codec.bool (fun x => decide (getRat x.2.2.1 x.1 < 0)) :=
    pc_ratLt.comp (hquery.pair (const 0))
  have hhigh : PolyComputable sepCodec Codec.bool (fun x => decide (x.2.1 < getRat x.2.2.1 x.1)) :=
    pc_ratLt.comp (hH.pair hquery)
  have hc : PolyComputable sepCodec Codec.bits (fun x => x.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hs : PolyComputable sepCodec Codec.bits (fun x => x.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hd := pc_pencilDir.comp (pc_runBits hf)
  have hdirs : PolyComputable sepCodec taggedCodec
      (fun x => firstDirection (pencilDir (f x.2.2.2.1)) (pencilDir (f x.2.2.2.2))) :=
    (pc_firstDirection.comp ((hd.comp hc).pair (hd.comp hs))).congr (fun _ => rfl)
  exact (cond hlow ((pc_heightDirection 1).comp hn)
    (cond hhigh ((pc_heightDirection (-1)).comp hn) (pc_encCitedOptVec.comp hdirs))).congr
      (fun _ => by simp only [runBodySep, Bool.cond_eq_ite, decide_eq_true_eq])

private theorem unitList {N : ℕ} :
    List.ofFn (A24.unitQ (Fin.last N)) = List.replicate N 0 ++ [1] := by
  rw [List.ofFn_succ_last]
  simp [A24.unitQ, Fin.castSucc_ne_last, List.ofFn_const]

private theorem unitList_neg {N : ℕ} :
    List.ofFn (-A24.unitQ (Fin.last N)) = List.replicate N 0 ++ [-1] := by
  rw [List.ofFn_succ_last]
  simp [A24.unitQ, Fin.castSucc_ne_last, List.ofFn_const]

/-- Uniform PolyBit separator from the encoded rational pencils and query. -/
theorem poly_bodyWeakSep :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {N n p : ℕ} (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → ℚ)
        (w : Fin p → ℚ) (shift H : ℚ) (y : Fin (N + 1) → ℚ),
        f (bodySepInput index T w shift H y) = Cited.encOptVec (bodyWeakSep index T w shift H y) := by
  obtain ⟨f, hf, ef⟩ := poly_psdPencilSeparate
  obtain ⟨g, hg, eg⟩ := pc_runBodySep f hf
  refine ⟨g, hg, fun {N n p} index T w shift H y => ?_⟩
  let B : Matrix (Fin n) (Fin n) ℚ := 1
  let L : Fin (N + 1) → Matrix (Fin n) (Fin n) ℚ := corrCoefficients index
  let C := coneConstant T w shift
  let S := coneCoefficients index T
  have e := eg (N, H, List.ofFn y, encodePencilQuery B L y, encodePencilQuery C S y)
  change g (bodySepInput index T w shift H y) =
    runBodySep f (N, H, List.ofFn y, encodePencilQuery B L y, encodePencilQuery C S y) at e
  rw [e]
  have hq : getRat (List.ofFn y) N = height y := getRat_ofFn y (Fin.last N)
  unfold runBodySep bodyWeakSep bodyStrongSep
  change (if getRat (List.ofFn y) N < 0 then heightDirection N 1
    else if H < getRat (List.ofFn y) N then heightDirection N (-1)
    else encCitedOptVec (firstDirection (pencilDir (f (encodePencilQuery B L y)))
      (pencilDir (f (encodePencilQuery C S y))))) =
      Cited.encOptVec (((heightCut H y).orElse fun _ =>
        (psdPencilSeparate B L y).orElse fun _ => psdPencilSeparate C S y).map
          (fun c => A24.normalizeQ (-c.1)))
  rw [hq]
  by_cases hlo : height y < 0
  · simp only [hlo, if_pos, heightCut, Option.orElse, Option.map_some, heightDirection,
      ← unitList, normalizeCutVector_ofFn, encCitedOptVec_some]
  by_cases hhi : H < height y
  · simp only [hlo, hhi, if_pos, heightCut, Option.orElse,
      heightDirection, ← unitList_neg, normalizeCutVector_ofFn, encCitedOptVec_some]
    rfl
  simp only [hlo, hhi, heightCut, Option.orElse]
  rw [ef B L y, ef C S y, pencilDir_eq, pencilDir_eq]
  cases psdPencilSeparate B L y <;> cases psdPencilSeparate C S y <;> rfl

end PurePrivacy1694.SBMPartial.A18
