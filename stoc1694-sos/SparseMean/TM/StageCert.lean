import SparseMean.TM.StageNorm
import SparseMean.TM.StageSearch

/-!
# Polynomial-time certificates for the stage functions (`TM_PLAN.md`, §4, §5)

This file collects the certificates of the components of `alg` (`AlgPrivacy.lean`) below the
solver and the sampler. Normalization and the sketch are in `StageNorm.lean`, the searches and
`ivOf` in `StageSearch.lean`; this file adds the radius draw and the grids.

## The radius draw (`radiusDraw`)

The weights and the intervals are lists: `w = List.ofFn w`, `iv = List.ofFn iv`, the number of
levels `L` in unary. `massL`, `probL` are the lists of `levelMass` and `levelProb`
(`massL_eq`, `probL_eq`), `lvlIdx` is `levelOf ∘ optionIndex` (`levelOf_optionIndex`), and

  `radiusDrawL L wl ivl q b coins = indexDraw (ivl[lvlIdx L (pickIdx q (probL L wl ivl) coins|q)]) b
    (bitsVal b (coins.drop q))`

(MaxCut's `pickIdx` and `bitsVal`). `radiusDraw_eq`: `radiusDraw w iv q b coins =
radiusDrawL L (List.ofFn w) (List.ofFn iv) q b coins`. `radiusDrawL_polyTime`: `L, q, b` in
unary, weights in `encList encRat`, intervals in `encList (encPair encNat encNat)`.

**No cap is needed here.** The only powers are `2^q` (the ticket table of `pickIdx`) and `2^b`
(`indexDraw`), with `q, b` unary inputs, so their binary size is the unary size of the input. On
the algorithm's inputs `q = levelBitsQ …` and `b = indexBitsQ …` are computed in unary by
`levelBitsQ_polyTime`, `indexBitsQ_polyTime` (`WeightCert.lean`). The exponential in the level
weights is capped in `WeightCert.lean` (`levelWeightsC`, `levelWeightsC_eq` for
`levelK a L ≤ P`, and `P = L + 4` works for `a ≤ 8`).

## One radius stage

`drawStage L wl g thr J q b coins = radiusDrawL L wl (ivListN g thr J L) q b coins` is the stage
with the profile `g` (a certified function, `StageSearch.lean`); `radiusDraw_ivOf_eq`, and
`Parts.draw₁_eq`, `Parts.draw₂_eq` for the algorithm's two stages. `drawStage_polyTime`.

## The grids

`coarseGridL h J`, `fineGridL h δ Lc J` (the `J + 1` grid points, `J` in unary), with
`getD_coarseGridL`, `getD_fineGridL`. Since `J₁` may be exponential (`log J₁ ≲ n`), the algorithm
should use the pointwise forms: `coarseGridQ_polyTime`, `fineGridQ_polyTime` (`WeightCert.lean`,
index in binary) and the selected radius `lhatQ h δ j₁ j₂ = fineGridQ h δ (coarseGridQ h j₁) j₂`
(`lhatQ_polyTime`). The step `stepQ` is `stepQ_polyTime` (`WeightCert.lean`).

## Output sizes

Every certificate gives a polynomial bound on its output's encoded length
(`ComputableInPolyTime.polyBounded_length`): `radiusDrawL_size`, `drawStage_size`,
`coarseGridL_size`, `fineGridL_size`, `lhatQ_size`, `stepQ_size`; and `length_massL`,
`length_probL`, `length_coarseGridL`, `length_fineGridL`.
-/

open Turing.MultiTapeTM SparseMean.Bit SparseMean.Assembly

namespace SparseMean.TM

attribute [local fun_prop] MaxCut.TM.ratSum_polyTime'

/-! ### Lists of the level data -/

/-- The level masses `w_l M_l`, `l ≤ L`. -/
def massL (L : ℕ) (wl : List ℚ) (ivl : List (ℕ × ℕ)) : List ℚ :=
  (List.range (L + 1)).map fun l => wl.getD l 0 * ((ivl.getD l (0, 0)).2 : ℚ)

/-- The level probabilities. -/
def probL (L : ℕ) (wl : List ℚ) (ivl : List (ℕ × ℕ)) : List ℚ :=
  (massL L wl ivl).map fun x => x / (massL L wl ivl).sum

/-- The level of a ticket index: the remainder goes to the top level `L`. -/
def lvlIdx (L k : ℕ) : ℕ := if k < L + 1 then k else L

/-- **The radius draw, on lists.** -/
def radiusDrawL (L : ℕ) (wl : List ℚ) (ivl : List (ℕ × ℕ)) (q b : ℕ) (coins : List Bool) : ℕ :=
  indexDraw (ivl.getD (lvlIdx L (MaxCut.TM.pickIdx q (probL L wl ivl) (coins.take q))) (0, 0)) b
    (MaxCut.TM.bitsVal b (coins.drop q))

theorem length_massL (L : ℕ) (wl : List ℚ) (ivl : List (ℕ × ℕ)) : (massL L wl ivl).length = L + 1 := by
  simp [massL]

theorem length_probL (L : ℕ) (wl : List ℚ) (ivl : List (ℕ × ℕ)) : (probL L wl ivl).length = L + 1 := by
  simp [probL, length_massL]

theorem getD_ofFn' {β : Type} {L : ℕ} (f : Fin (L + 1) → β) (d : β) {l : ℕ} (hl : l < L + 1) :
    (List.ofFn f).getD l d = f ⟨l, hl⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_ofFn]

theorem massL_eq {L : ℕ} (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) :
    massL L (List.ofFn w) (List.ofFn iv) = List.ofFn (levelMass w iv) := by
  apply List.ext_getElem
  · simp [massL]
  · intro n h1 _
    have hn : n < L + 1 := by simpa [massL] using h1
    simp only [massL, List.getElem_map, List.getElem_range, List.getElem_ofFn, levelMass]
    rw [getD_ofFn' w 0 hn, getD_ofFn' iv (0, 0) hn]

theorem probL_eq {L : ℕ} (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) :
    probL L (List.ofFn w) (List.ofFn iv) = List.ofFn (levelProb w iv) := by
  rw [probL, massL_eq, List.map_ofFn, List.sum_ofFn]
  rfl

theorem levelOf_optionIndex (L k : ℕ) :
    ((levelOf (PurePrivacy1694.SBM.optionIndex (L + 1) k) : Fin (L + 1)) : ℕ) = lvlIdx L k := by
  unfold levelOf PurePrivacy1694.SBM.optionIndex lvlIdx
  split_ifs <;> simp

theorem lvlIdx_lt (L k : ℕ) : lvlIdx L k < L + 1 := by
  unfold lvlIdx
  split_ifs with h
  · exact h
  · omega

/-- **The radius draw on lists.** -/
theorem radiusDraw_eq {L : ℕ} (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) (q b : ℕ)
    (coins : List Bool) :
    radiusDraw w iv q b coins = radiusDrawL L (List.ofFn w) (List.ofFn iv) q b coins := by
  unfold radiusDraw radiusDrawL
  rw [MaxCut.TM.pick_eq, probL_eq]
  set k := MaxCut.TM.pickIdx q (List.ofFn (levelProb w iv)) (coins.take q)
  have e1 : iv (levelOf (PurePrivacy1694.SBM.optionIndex (L + 1) k)) =
      (List.ofFn iv).getD (lvlIdx L k) (0, 0) := by
    rw [getD_ofFn' iv _ (lvlIdx_lt L k)]
    congr 1
    exact Fin.ext (levelOf_optionIndex L k)
  rw [e1, SparseMean.Bit.bitsVal, ← MaxCut.TM.bitsVal_eq]

/-! ### Certificates of the draw -/

/-- The level data `(L, w, iv)`: `L` in unary. -/
abbrev encLvl : ℕ × List ℚ × List (ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair (encList encRat) (encList (encPair encNat encNat)))

theorem massL_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ × List (ℕ × ℕ) => massL p.1 p.2.1 p.2.2) encLvl
      (encList encRat) := by
  unfold massL
  have h1 : ComputableInPolyTime (fun q : (ℕ × List ℚ × List (ℕ × ℕ)) × ℕ => q.1.2.1.getD q.2 0)
      (encPair encLvl encUnary) encRat :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  have h2 : ComputableInPolyTime (fun q : (ℕ × List ℚ × List (ℕ × ℕ)) × ℕ =>
      q.1.2.2.getD q.2 (0, 0)) (encPair encLvl encUnary) (encPair encNat encNat) :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) (0, 0)
  have h3 : ComputableInPolyTime (fun q : (ℕ × List ℚ × List (ℕ × ℕ)) × ℕ =>
      (((q.1.2.2.getD q.2 (0, 0)).2 : ℕ) : ℚ)) (encPair encLvl encUnary) encRat :=
    ComputableInPolyTime.rat_natCast.comp ((ComputableInPolyTime.snd encNat encNat).comp h2)
  have hr : ComputableInPolyTime (fun p : ℕ × List ℚ × List (ℕ × ℕ) => List.range (p.1 + 1)) encLvl
      (encList encUnary) := by polytime
  exact ComputableInPolyTime.mapWith (ComputableInPolyTime.rat_mul' h1 h3) ComputableInPolyTime.id' hr

@[fun_prop]
theorem massL_polyTime' {α : Type} {input : α ↪ List Bool} {L : α → ℕ} {wl : α → List ℚ}
    {ivl : α → List (ℕ × ℕ)} (hL : ComputableInPolyTime L input encUnary)
    (hw : ComputableInPolyTime wl input (encList encRat))
    (hi : ComputableInPolyTime ivl input (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a => massL (L a) (wl a) (ivl a)) input (encList encRat) :=
  massL_polyTime.comp (hL.prod (hw.prod hi))

theorem probL_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ × List (ℕ × ℕ) => probL p.1 p.2.1 p.2.2) encLvl
      (encList encRat) := by
  unfold probL
  have hm : ComputableInPolyTime (fun p : ℕ × List ℚ × List (ℕ × ℕ) => massL p.1 p.2.1 p.2.2)
      encLvl (encList encRat) := massL_polyTime
  have hs : ComputableInPolyTime (fun p : ℕ × List ℚ × List (ℕ × ℕ) => (massL p.1 p.2.1 p.2.2).sum)
      encLvl encRat := by polytime
  have hd : ComputableInPolyTime (fun q : ℚ × ℚ => q.2 / q.1) (encPair encRat encRat) encRat := by
    polytime
  exact ComputableInPolyTime.mapWith hd hs hm

@[fun_prop]
theorem probL_polyTime' {α : Type} {input : α ↪ List Bool} {L : α → ℕ} {wl : α → List ℚ}
    {ivl : α → List (ℕ × ℕ)} (hL : ComputableInPolyTime L input encUnary)
    (hw : ComputableInPolyTime wl input (encList encRat))
    (hi : ComputableInPolyTime ivl input (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a => probL (L a) (wl a) (ivl a)) input (encList encRat) :=
  probL_polyTime.comp (hL.prod (hw.prod hi))

theorem lvlIdx_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => lvlIdx p.1 p.2) (encPair encUnary encUnary) encUnary := by
  unfold lvlIdx
  polytime

@[fun_prop]
theorem lvlIdx_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => lvlIdx (f a) (g a)) input encUnary :=
  lvlIdx_polyTime.comp (hf.prod hg)

/-- The index draw `s + ⌊M J / 2^b⌋`, `b` in unary. -/
theorem indexDraw_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ × ℕ => indexDraw p.1 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encUnary encNat)) encNat := by
  unfold indexDraw
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ × ℕ => p.1.2 * p.2.2)
      (encPair (encPair encNat encNat) (encPair encUnary encNat)) encNat := by polytime
  have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ × ℕ => 2 ^ p.2.1)
      (encPair (encPair encNat encNat) (encPair encUnary encNat)) encNat := by polytime
  exact ComputableInPolyTime.binary_add' (by polytime) (ComputableInPolyTime.binary_div' hm hp)

@[fun_prop]
theorem indexDraw_polyTime' {α : Type} {input : α ↪ List Bool} {iv : α → ℕ × ℕ} {b J : α → ℕ}
    (hiv : ComputableInPolyTime iv input (encPair encNat encNat))
    (hb : ComputableInPolyTime b input encUnary) (hJ : ComputableInPolyTime J input encNat) :
    ComputableInPolyTime (fun a => indexDraw (iv a) (b a) (J a)) input encNat :=
  indexDraw_polyTime.comp (hiv.prod (hb.prod hJ))

/-- The arguments `((L, w, iv), q, b, coins)`: `L, q, b` in unary. -/
abbrev encDrawArgs : (ℕ × List ℚ × List (ℕ × ℕ)) × ℕ × ℕ × List Bool ↪ List Bool :=
  encPair encLvl (encPair encUnary (encPair encUnary encBits))

/-- **The radius draw on lists.** -/
theorem radiusDrawL_polyTime :
    ComputableInPolyTime (fun x : (ℕ × List ℚ × List (ℕ × ℕ)) × ℕ × ℕ × List Bool =>
      radiusDrawL x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2) encDrawArgs encNat := by
  unfold radiusDrawL
  have hk : ComputableInPolyTime (fun x : (ℕ × List ℚ × List (ℕ × ℕ)) × ℕ × ℕ × List Bool =>
      lvlIdx x.1.1 (MaxCut.TM.pickIdx x.2.1 (probL x.1.1 x.1.2.1 x.1.2.2) (x.2.2.2.take x.2.1)))
      encDrawArgs encUnary := by polytime
  have hiv : ComputableInPolyTime (fun x : (ℕ × List ℚ × List (ℕ × ℕ)) × ℕ × ℕ × List Bool =>
      x.1.2.2.getD (lvlIdx x.1.1 (MaxCut.TM.pickIdx x.2.1 (probL x.1.1 x.1.2.1 x.1.2.2)
        (x.2.2.2.take x.2.1))) (0, 0)) encDrawArgs (encPair encNat encNat) :=
    ComputableInPolyTime.listGetDWithInput (by polytime) hk (0, 0)
  exact indexDraw_polyTime' hiv (by polytime) (by polytime)

@[fun_prop]
theorem radiusDrawL_polyTime' {α : Type} {input : α ↪ List Bool} {L q b : α → ℕ}
    {wl : α → List ℚ} {ivl : α → List (ℕ × ℕ)} {coins : α → List Bool}
    (hL : ComputableInPolyTime L input encUnary) (hw : ComputableInPolyTime wl input (encList encRat))
    (hi : ComputableInPolyTime ivl input (encList (encPair encNat encNat)))
    (hq : ComputableInPolyTime q input encUnary) (hb : ComputableInPolyTime b input encUnary)
    (hc : ComputableInPolyTime coins input encBits) :
    ComputableInPolyTime (fun a => radiusDrawL (L a) (wl a) (ivl a) (q a) (b a) (coins a)) input
      encNat :=
  radiusDrawL_polyTime.comp ((hL.prod (hw.prod hi)).prod (hq.prod (hb.prod hc)))

theorem radiusDrawL_size :
    PolyBounded (fun x => (encDrawArgs x).length)
      (fun x : (ℕ × List ℚ × List (ℕ × ℕ)) × ℕ × ℕ × List Bool =>
        (encNat (radiusDrawL x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2)).length) :=
  radiusDrawL_polyTime.polyBounded_length

/-! ### One radius stage -/

/-- One radius stage: the intervals of the profile `g`, then the draw. -/
def drawStage (L : ℕ) (wl : List ℚ) (g : ℕ → ℚ) (thr : ℚ) (J q b : ℕ) (coins : List Bool) : ℕ :=
  radiusDrawL L wl (ivListN g thr J L) q b coins

/-- **One radius stage on lists.** -/
theorem radiusDraw_ivOf_eq {L : ℕ} (w : Fin (L + 1) → ℚ) (g : ℕ → ℚ) (thr : ℚ) (J q b : ℕ)
    (coins : List Bool) :
    radiusDraw w (ivOf g thr J L) q b coins = drawStage L (List.ofFn w) g thr J q b coins := by
  rw [radiusDraw_eq, ofFn_ivOf]
  rfl

/-- The coarse draw of `alg`. -/
theorem Parts.draw₁_eq {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (c : Cst) (sk : Sk)
    (Y : List Rec) (r : List Bool) :
    C.draw₁ c sk Y r = drawStage (C.L₁ c) (List.ofFn (C.w₁ c)) (C.prof₁ c sk Y) (C.thr₁ c)
      (C.J₁ c) (C.q₁ c) (C.b₁ c) r :=
  radiusDraw_ivOf_eq _ _ _ _ _ _ _

/-- The fine draw of `alg`. -/
theorem Parts.draw₂_eq {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (c : Cst) (sk : Sk) (j₁ : ℕ)
    (Y : List Rec) (r : List Bool) :
    C.draw₂ c sk j₁ Y r = drawStage (C.L₂ c) (List.ofFn (C.w₂ c)) (C.prof₂ c sk j₁ Y) (C.thr₂ c)
      (C.J₂ c) (C.q₂ c) (C.b₂ c) r :=
  radiusDraw_ivOf_eq _ _ _ _ _ _ _

section Stage

variable {π : Type} {encP : π ↪ List Bool} {gF : π → ℕ → ℚ}
  (hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat)
include hg

/-- The arguments `(((p, thr), J, L), w, q, b, coins)`: `J` in binary, `L, q, b` in unary. -/
abbrev encStageArgs (encP : π ↪ List Bool) :
    ((π × ℚ) × ℕ × ℕ) × List ℚ × ℕ × ℕ × List Bool ↪ List Bool :=
  encPair (encIvsArgs encP) (encPair (encList encRat) (encPair encUnary (encPair encUnary encBits)))

/-- **One radius stage**, for a certified profile family. -/
theorem drawStage_polyTime :
    ComputableInPolyTime (fun x : ((π × ℚ) × ℕ × ℕ) × List ℚ × ℕ × ℕ × List Bool =>
      drawStage x.1.2.2 x.2.1 (gF x.1.1.1) x.1.1.2 x.1.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encStageArgs encP) encNat := by
  unfold drawStage
  have hiv : ComputableInPolyTime (fun x : ((π × ℚ) × ℕ × ℕ) × List ℚ × ℕ × ℕ × List Bool =>
      ivListN (gF x.1.1.1) x.1.1.2 x.1.2.1 x.1.2.2) (encStageArgs encP)
      (encList (encPair encNat encNat)) :=
    ivListN_polyTime' hg (by polytime) (by polytime) (by polytime) (by polytime)
  exact radiusDrawL_polyTime' (by polytime) (by polytime) hiv (by polytime) (by polytime)
    (by polytime)

theorem drawStage_size :
    PolyBounded (fun x => (encStageArgs encP x).length)
      (fun x : ((π × ℚ) × ℕ × ℕ) × List ℚ × ℕ × ℕ × List Bool =>
        (encNat (drawStage x.1.2.2 x.2.1 (gF x.1.1.1) x.1.1.2 x.1.2.1 x.2.2.1 x.2.2.2.1
          x.2.2.2.2)).length) :=
  (drawStage_polyTime hg).polyBounded_length

end Stage

/-! ### The grids -/

/-- The `J + 1` coarse grid points. -/
def coarseGridL (h : ℚ) (J : ℕ) : List ℚ := (List.range (J + 1)).map (SparseMean.coarseGridQ h)

/-- The `J + 1` fine grid points around `Lc`. -/
def fineGridL (h δ Lc : ℚ) (J : ℕ) : List ℚ :=
  (List.range (J + 1)).map (SparseMean.fineGridQ h δ Lc)

/-- The selected radius from the coarse and fine indices. -/
def lhatQ (h δ : ℚ) (j₁ j₂ : ℕ) : ℚ := SparseMean.fineGridQ h δ (SparseMean.coarseGridQ h j₁) j₂

theorem length_coarseGridL (h : ℚ) (J : ℕ) : (coarseGridL h J).length = J + 1 := by
  simp [coarseGridL]

theorem length_fineGridL (h δ Lc : ℚ) (J : ℕ) : (fineGridL h δ Lc J).length = J + 1 := by
  simp [fineGridL]

theorem getD_coarseGridL (h : ℚ) {J j : ℕ} (hj : j ≤ J) :
    (coarseGridL h J).getD j 0 = SparseMean.coarseGridQ h j := by
  rw [List.getD_eq_getElem _ _ (by simp [coarseGridL]; omega)]
  simp [coarseGridL]

theorem getD_fineGridL (h δ Lc : ℚ) {J j : ℕ} (hj : j ≤ J) :
    (fineGridL h δ Lc J).getD j 0 = SparseMean.fineGridQ h δ Lc j := by
  rw [List.getD_eq_getElem _ _ (by simp [fineGridL]; omega)]
  simp [fineGridL]

@[fun_prop]
theorem coarseGridQ_polyTime' {α : Type} {input : α ↪ List Bool} {h : α → ℚ} {j : α → ℕ}
    (hh : ComputableInPolyTime h input encRat) (hj : ComputableInPolyTime j input encNat) :
    ComputableInPolyTime (fun a => SparseMean.coarseGridQ (h a) (j a)) input encRat :=
  coarseGridQ_polyTime.comp (hh.prod hj)

@[fun_prop]
theorem fineGridQ_polyTime' {α : Type} {input : α ↪ List Bool} {h δ Lc : α → ℚ} {j : α → ℕ}
    (hh : ComputableInPolyTime h input encRat) (hδ : ComputableInPolyTime δ input encRat)
    (hL : ComputableInPolyTime Lc input encRat) (hj : ComputableInPolyTime j input encNat) :
    ComputableInPolyTime (fun a => SparseMean.fineGridQ (h a) (δ a) (Lc a) (j a)) input encRat :=
  fineGridQ_polyTime.comp ((hh.prod (hδ.prod hL)).prod hj)

/-- **The coarse grid points**, `J` in unary. -/
theorem coarseGridL_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ => coarseGridL p.1 p.2) (encPair encRat encUnary)
      (encList encRat) := by
  unfold coarseGridL
  have hf : ComputableInPolyTime (fun q : (ℚ × ℕ) × ℕ => SparseMean.coarseGridQ q.1.1 q.2)
      (encPair (encPair encRat encUnary) encUnary) encRat :=
    coarseGridQ_polyTime' (by polytime) (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' (by polytime)

/-- **The fine grid points**, `J` in unary. -/
theorem fineGridL_polyTime :
    ComputableInPolyTime (fun p : (ℚ × ℚ × ℚ) × ℕ => fineGridL p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encRat (encPair encRat encRat)) encUnary) (encList encRat) := by
  unfold fineGridL
  have hf : ComputableInPolyTime (fun q : ((ℚ × ℚ × ℚ) × ℕ) × ℕ =>
      SparseMean.fineGridQ q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2)
      (encPair (encPair (encPair encRat (encPair encRat encRat)) encUnary) encUnary) encRat :=
    fineGridQ_polyTime' (by polytime) (by polytime) (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' (by polytime)

/-- **The selected radius**, the indices in binary. -/
theorem lhatQ_polyTime :
    ComputableInPolyTime (fun p : (ℚ × ℚ) × ℕ × ℕ => lhatQ p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encRat encRat) (encPair encNat encNat)) encRat := by
  unfold lhatQ
  exact fineGridQ_polyTime' (by polytime) (by polytime)
    (coarseGridQ_polyTime' (by polytime) (by polytime)) (by polytime)

theorem coarseGridL_size :
    PolyBounded (fun p => (encPair encRat encUnary p).length)
      (fun p : ℚ × ℕ => (encList encRat (coarseGridL p.1 p.2)).length) :=
  coarseGridL_polyTime.polyBounded_length

theorem fineGridL_size :
    PolyBounded (fun p => (encPair (encPair encRat (encPair encRat encRat)) encUnary p).length)
      (fun p : (ℚ × ℚ × ℚ) × ℕ => (encList encRat (fineGridL p.1.1 p.1.2.1 p.1.2.2 p.2)).length) :=
  fineGridL_polyTime.polyBounded_length

theorem lhatQ_size :
    PolyBounded (fun p => (encPair (encPair encRat encRat) (encPair encNat encNat) p).length)
      (fun p : (ℚ × ℚ) × ℕ × ℕ => (encRat (lhatQ p.1.1 p.1.2 p.2.1 p.2.2)).length) :=
  lhatQ_polyTime.polyBounded_length

theorem stepQ_size :
    PolyBounded (fun k => (encNat k).length) (fun k : ℕ => (encRat (SparseMean.stepQ k)).length) :=
  stepQ_polyTime.polyBounded_length

end SparseMean.TM
