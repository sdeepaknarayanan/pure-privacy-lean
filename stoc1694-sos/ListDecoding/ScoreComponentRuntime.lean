module

public import ListDecoding.ScorePublicRuntime

/-! Bit-machine implementation of the actual scheduled coefficient and membership handlers. -/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 1000000

namespace ListDecoding

section Row

variable {A : Type} {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters}
variable {s : (a : A) → ScoreDensitySchedule (p a)}

abbrev encRow (encA : A ↪ List Bool) := encPair encA encScoreKey

theorem scoreRowThreshold_polyTime
    (hWidth : ComputableInPolyTime (fun a => (s a).width) encA encUnary)
    (hOffset : ComputableInPolyTime (fun a => (s a).offset) encA encBits)
    (hLow : ComputableInPolyTime (fun a : A × ℕ => ((s a.1).lowBall a.2).1)
      (encPair encA encUnary) encRat) :
    ComputableInPolyTime (fun a : A × (ℕ × ℕ) => (s a.1).threshold a.2.1 a.2.2)
      (encRow encA) encRat := by
  let left := ComputableInPolyTime.fst encA encScoreKey
  let hkey := ComputableInPolyTime.snd encA encScoreKey
  have hi := hkey.fst'
  have hk := ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
  have hM := hLow.comp (left.prod hk)
  have hw := hWidth.comp left
  have hO := scoreOffset_polyTime hw (scoreOffsetTape_polyTime hw hi (hOffset.comp left))
  exact levelThreshold_polyTime hM hO hkey.snd'

theorem scoreRowCenter_polyTime
    (hMesh : ComputableInPolyTime (fun a => (p a).grid.mesh) encA encRat)
    (hLow : ComputableInPolyTime (fun a : A × ℕ => List.ofFn ((s a.1).lowBall a.2).2)
      (encPair encA encUnary) (encList encRat)) :
    ComputableInPolyTime (fun a : A × (ℕ × ℕ) => List.ofFn ((s a.1).componentAt a.2).center)
      (encRow encA) (encList encRat) := by
  let left := ComputableInPolyTime.fst encA encScoreKey
  let hkey := ComputableInPolyTime.snd encA encScoreKey
  have hk := ComputableInPolyTime.unary_add' hkey.fst' (ComputableInPolyTime.const 1)
  refine (nearestMeshList_polyTime (hMesh.comp left) (hLow.comp (left.prod hk))).of_enc_eq
    fun a => congrArg (encList encRat) ?_
  dsimp only [Function.comp_def]
  rw [List.map_ofFn]
  rfl

private theorem scoreRowScale_bound {p : ScoreSamplerParameters} (s : ScoreDensitySchedule p)
    (i j : ℕ) (hlam : 0 < p.lambda) (hlam₁ : p.lambda ≤ 1)
    (hLow : 0 ≤ (s.lowBall (i + 1)).1) (hHigh : (s.lowBall (i + 1)).1 ≤ p.cap (i + 1)) :
    ⌈|p.lambda * (((i + 1 : ℕ) : ℚ) - s.threshold i j)|⌉₊ + 1 ≤ (i + 1) + j + 3 := by
  have hO := scoreOffset_bounds s.width (scoreOffsetTape s.width s.offset i)
  have ho₀ : 0 ≤ scoreOffset s.width (scoreOffsetTape s.width s.offset i) :=
    (offsetMesh_pos s.width).le.trans hO.1
  have hj₀ : (0 : ℚ) ≤ j := Nat.cast_nonneg _
  have hT₀ : 0 ≤ s.threshold i j := by unfold ScoreDensitySchedule.threshold levelThreshold; positivity
  have hT₁ : s.threshold i j ≤ (i + 1 : ℕ) + 1 / p.lambda + 1 + (j : ℚ) := by
    unfold ScoreDensitySchedule.threshold levelThreshold
    unfold ScoreSamplerParameters.cap at hHigh
    linarith only [hHigh, hO.2, hj₀]
  have hneg : -(2 + (j : ℚ)) ≤ p.lambda * (((i + 1 : ℕ) : ℚ) - s.threshold i j) := by
    have h := mul_le_mul_of_nonneg_left hT₁ hlam.le
    have hv : p.lambda * (1 / p.lambda) = 1 := by field_simp
    have hj := mul_le_mul_of_nonneg_right hlam₁ hj₀
    nlinarith only [h, hv, hj, hlam₁]
  have hup : p.lambda * (((i + 1 : ℕ) : ℚ) - s.threshold i j) ≤ (i + 1 : ℕ) :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ hT₀) hlam.le).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hlam₁)
  have hScale : ⌈|p.lambda * (((i + 1 : ℕ) : ℚ) - s.threshold i j)|⌉₊ ≤ (i + 1) + j + 2 := by
    apply Nat.ceil_le.2
    push_cast at hneg hup
    push_cast
    exact abs_le.mpr ⟨by linarith only [hneg, Nat.cast_nonneg (α := ℚ) i], by linarith only [hup, hj₀]⟩
  omega

theorem scoreRowCoefficient_polyTime
    (hε : ComputableInPolyTime (fun a => (p a).epsilon) encA encRat)
    (hεV : ∀ a, 0 < (p a).epsilon ∧ (p a).epsilon ≤ 1)
    (hLow : ComputableInPolyTime (fun a : A × ℕ => ((s a.1).lowBall a.2).1)
      (encPair encA encUnary) encRat)
    (hLowRange : ∀ a k, 0 ≤ ((s a).lowBall k).1 ∧ ((s a).lowBall k).1 ≤ (p a).cap k)
    (hThreshold : ComputableInPolyTime (fun a : A × (ℕ × ℕ) => (s a.1).threshold a.2.1 a.2.2)
      (encRow encA) encRat) :
    ComputableInPolyTime (fun a : A × (ℕ × ℕ) => ((s a.1).componentAt a.2).coefficient)
      (encRow encA) encRat := by
  let left := ComputableInPolyTime.fst encA encScoreKey
  let hkey := ComputableInPolyTime.snd encA encScoreKey
  let e := encRow encA
  have hi := hkey.fst'
  have hj := hkey.snd'
  have hk := ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
  have hcap := scoreCap_polyTime (p := fun a : A × (ℕ × ℕ) => p a.1) (hε.comp left) hk
  have hJ := levelLastIndex_binary_polyTime (hLow.comp (left.prod hk)) hcap
  have hIsLast : ComputableInPolyTime
      (fun a : A × (ℕ × ℕ) => a.2.2 == (s a.1).last a.2.1) e encBool := by
    refine ((ComputableInPolyTime.unary_to_binary.comp hj).decide_eq' hJ).of_enc_eq fun a => ?_
    change encBool (a.2.2 == (s a.1).last a.2.1) = encBool (decide (a.2.2 = (s a.1).last a.2.1))
    congr 1
  have hp := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hk hj) (ComputableInPolyTime.const 3)
  have hlam := ComputableInPolyTime.rat_div' (hε.comp left) (ComputableInPolyTime.const 4)
  have hζ := ComputableInPolyTime.rat_div' (hε.comp left) (ComputableInPolyTime.const 32)
  have hδ := ComputableInPolyTime.rat_div' hζ (ComputableInPolyTime.const 8)
  apply ScoreMixture.thresholdWeight_polyTime hδ hlam hζ hThreshold hk hIsLast hp
  intro a
  have hl : 0 < (p a.1).lambda := div_pos (hεV a.1).1 (by norm_num)
  have hl₁ : (p a.1).lambda ≤ 1 := by unfold ScoreSamplerParameters.lambda; linarith [(hεV a.1).2]
  exact scoreRowScale_bound (s a.1) a.2.1 a.2.2 hl hl₁
    (hLowRange a.1 (a.2.1 + 1)).1 (hLowRange a.1 (a.2.1 + 1)).2

theorem scoreRowReply_polyTime
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hρ : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hMesh : ComputableInPolyTime (fun a => (p a).queryMesh (s a).width) encA encRat)
    (hCenter : ComputableInPolyTime (fun a : A × (ℕ × ℕ) => List.ofFn ((s a.1).componentAt a.2).center)
      (encRow encA) (encList encRat))
    (hThreshold : ComputableInPolyTime (fun a : A × (ℕ × ℕ) => (s a.1).threshold a.2.1 a.2.2)
      (encRow encA) encRat)
    (hEst : ComputableInPolyTime (fun a : A × (ℕ × List ℚ) =>
      (s a.1).estimate a.2.1 (listPoint (p a.1).dimension a.2.2))
      (encPair encA (encPair encUnary (encList encRat))) encRat) :
    ComputableInPolyTime (fun a : (A × (ℕ × ℕ)) × List Bool => ((s a.1.1).componentAt a.1.2).reply a.2)
      (encPair (encRow encA) encBits) encBool := by
  let B := (A × (ℕ × ℕ)) × List Bool
  let encB := encPair (encRow encA) encBits
  let arg := ComputableInPolyTime.fst (encRow encA) encBits
  let left := (ComputableInPolyTime.fst encA encScoreKey).comp arg
  let key := (ComputableInPolyTime.snd encA encScoreKey).comp arg
  let estimate (a : B) (x : List ℚ) := (s a.1.1).estimate (a.1.2.1 + 1)
    (listPoint (p a.1.1).dimension (x.map (nearestMesh ((p a.1.1).queryMesh (s a.1.1).width))))
  have hE : ComputableInPolyTime (fun a : B × List ℚ => estimate a.1 a.2)
      (encPair encB (encList encRat)) encRat := by
    let par := ComputableInPolyTime.fst encB (encList encRat)
    have hk := (ComputableInPolyTime.unary_add' key.fst' (ComputableInPolyTime.const 1)).comp par
    have hx := nearestMeshList_polyTime (hMesh.comp (left.comp par))
      (ComputableInPolyTime.snd encB (encList encRat))
    exact hEst.comp ((left.comp par).prod (hk.prod hx))
  have h := levelOracleList_polyTime (estimate := estimate)
    (ComputableInPolyTime.unary_to_binary.comp (hd.comp left)) (hρ.comp left)
    (hThreshold.comp arg) (hCenter.comp arg) hE (ComputableInPolyTime.snd (encRow encA) encBits)
  refine h.of_enc_eq fun a => congrArg encBool ?_
  have he (x : QPoint (p a.1.1).dimension) : estimate a (List.ofFn x) = (s a.1.1).roundedEstimate a.1.2.1 x := by
    unfold estimate ScoreDensitySchedule.roundedEstimate
    rw [List.map_ofFn]
    congr 1
    funext i
    unfold listPoint
    exact MaxCut.TM.getD_ofFn_val _ _ _
  exact (levelOracleList_eq _ _ _ _ _ he a.2).symm

end Row

private theorem scoreBaseReply_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters}
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hr : ComputableInPolyTime (fun a => (p a).radius) encA encRat) :
    ComputableInPolyTime (fun a : A × List Bool => (scoreBaseComponent (p a.1)).reply a.2)
      (encPair encA encBits) encBool := by
  let arg := ComputableInPolyTime.fst encA encBits
  have hc := ComputableInPolyTime.replicate (hd.comp arg) (ComputableInPolyTime.const (encOut := encRat) 0)
  have h := levelOracleList_polyTime (estimate := fun _ _ => 0)
    (ComputableInPolyTime.unary_to_binary.comp (hd.comp arg)) (hr.comp arg)
    (ComputableInPolyTime.const 0) hc (ComputableInPolyTime.const 0) (ComputableInPolyTime.snd encA encBits)
  refine h.of_enc_eq fun a => congrArg encBool ?_
  have hz : List.replicate (p a.1).dimension (0 : ℚ) = List.ofFn (0 : QPoint (p a.1).dimension) := by
    exact (List.ofFn_const _ _).symm
  change (scoreBaseComponent (p a.1)).reply a.2 = levelOracleList (p a.1).dimension
    (p a.1).radius 0 (List.replicate (p a.1).dimension 0) (fun _ => 0) a.2
  rw [hz]
  exact (levelOracleList_eq (p a.1).radius 0 (0 : QPoint (p a.1).dimension)
    (fun _ => 0) (fun _ => 0) (fun _ => rfl) a.2).symm

/-- An inverse-temperature magnitude bound makes every row length polynomial, including
calls made by the bit-machine adapter at arbitrary unary indices. -/
theorem scoreRowLast_le {p : ScoreSamplerParameters} (s : ScoreDensitySchedule p) (i B : ℕ)
    (hInverse : 1 / p.lambda ≤ (B : ℚ)) (hLow : 0 ≤ (s.lowBall (i + 1)).1) :
    s.last i ≤ 8 * ((i + 1) + B) := by
  unfold ScoreDensitySchedule.last levelLastIndex
  apply Nat.ceil_le.2
  unfold ScoreSamplerParameters.cap
  push_cast
  linarith

/-- The executable score sampler compiles from the low-ball and deficit search certificates,
with all other operations performed by the proved exact rational readers. -/
theorem runScoreSampler_polyTime_of_oracleSearch {ks kc : ℕ} {S C A : Type} [Finite S] [Finite C]
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters}
    {s : (a : A) → ScoreDensitySchedule (p a)} {q clock : A → ℕ} {counts tape : A → List Bool}
    {rowBound : A × ℕ → ℕ}
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hk : ComputableInPolyTime (fun a => (p a).levels) encA encUnary)
    (he : ComputableInPolyTime (fun a => (p a).epsilon) encA encRat)
    (heV : ∀ a, 0 < (p a).epsilon ∧ (p a).epsilon ≤ 1)
    (hr : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hη : ComputableInPolyTime (fun a => (p a).tolerance) encA encRat)
    (hν : ComputableInPolyTime (fun a => (p a).slack) encA encRat)
    (hWidth : ComputableInPolyTime (fun a => (s a).width) encA encUnary)
    (hOffset : ComputableInPolyTime (fun a => (s a).offset) encA encBits)
    (hRow : ComputableInPolyTime rowBound (encPair encA encUnary) encUnary)
    (hRowLe : ∀ a i, (s a).last i ≤ rowBound (a, i))
    (hq : ComputableInPolyTime q encA encUnary) (hc : ComputableInPolyTime clock encA encUnary)
    (hn : ComputableInPolyTime counts encA encBits) (ht : ComputableInPolyTime tape encA encBits)
    (hLow : ComputableInPolyTime (fun a : A × ℕ =>
      (((s a.1).lowBall a.2).1, List.ofFn ((s a.1).lowBall a.2).2))
      (encPair encA encUnary) (encPair encRat (encList encRat)))
    (hLowRange : ∀ a k, 0 ≤ ((s a).lowBall k).1 ∧ ((s a).lowBall k).1 ≤ (p a).cap k)
    (hEst : ComputableInPolyTime (fun a : A × (ℕ × List ℚ) =>
      (s a.1).estimate a.2.1 (listPoint (p a.1).dimension a.2.2))
      (encPair encA (encPair encUnary (encList encRat))) encRat) :
    ComputableInPolyTime (fun a => List.ofFn (runScoreSampler sample count (p a) (s a).width (q a)
      (s a).lowBall (s a).estimate (scoreOffsetTape (s a).width (s a).offset)
      (scoreOffsetTape (clock a) (counts a)) (tape a))) encA (encList encRat) := by
  let B := A × ℕ
  let encB := encPair encA encUnary
  let left := ComputableInPolyTime.fst encA encUnary
  let index := ComputableInPolyTime.snd encA encUnary
  have hg := scoreGridParams_polyTime hd he hr hη
  have hM := scoreGridMesh_polyTime.comp hg
  have hβ := ComputableInPolyTime.rat_div' (scoreFailureBudget_polyTime hg he (fun a => (heV a).2) hr hd hk)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) (scoreMaxCalls_polyTime (p := p) he hk))
  have hζ := ComputableInPolyTime.rat_div' he (ComputableInPolyTime.const 32)
  have hQc := scoreQueryMesh_polyTime hd hν hWidth
  have hThreshold := scoreRowThreshold_polyTime (s := s) hWidth hOffset hLow.fst'
  have hCenter := scoreRowCenter_polyTime (s := s) hM hLow.snd'
  have hCoef := scoreRowCoefficient_polyTime (s := s) he heV hLow.fst' hLowRange hThreshold
  have hReply := scoreRowReply_polyTime (s := s) hd hr hQc hCenter hThreshold hEst
  have hkNext := ComputableInPolyTime.unary_add' index (ComputableInPolyTime.const 1)
  have hcap := scoreCap_polyTime (p := fun a : B => p a.1) (he.comp left) hkNext
  have hLast : ComputableInPolyTime (fun a : B => (s a.1).last a.2) encB encUnary :=
    levelLastIndex_polyTime (hLow.fst'.comp (left.prod hkNext)) hcap hRow (fun a => hRowLe a.1 a.2)
  have hKeys := scoreScheduleKeys_polyTime (s := s) hk hLast
  let sB (a : B) := s a.1
  let unpack (a : B × (ℕ × ℕ)) : A × (ℕ × ℕ) := (a.1.1, a.2)
  have hUnpack : ComputableInPolyTime unpack (encPair encB encScoreKey) (encRow encA) :=
    (left.comp (ComputableInPolyTime.fst encB encScoreKey)).prod
      (ComputableInPolyTime.snd encB encScoreKey)
  have hBaseCenter : ComputableInPolyTime (fun a : B => List.ofFn (scoreBaseComponent (p a.1)).center)
      encB (encList encRat) :=
    (ComputableInPolyTime.replicate (hd.comp left) (ComputableInPolyTime.const (encOut := encRat) 0)).of_enc_eq
      fun a => congrArg (encList encRat) (List.ofFn_const (p a.1).dimension (0 : ℚ))
  have hSelectedCenter := scoreScheduleComponentRead_polyTime (p := fun a : B => p a.1) (s := sB)
    (fun _ v => List.ofFn v.center) (hKeys.comp left) index
    hBaseCenter (hCenter.comp hUnpack)
  have hBaseCoef : ComputableInPolyTime (fun a => (scoreBaseComponent (p a)).coefficient) encA encRat :=
    ScoreMixture.baselineWeight_polyTime
      (ComputableInPolyTime.rat_div' hζ (ComputableInPolyTime.const 8))
      (ComputableInPolyTime.rat_div' he (ComputableInPolyTime.const 4))
  have hBaseCoef' : ComputableInPolyTime (fun a : B => (scoreBaseComponent (p a.1)).coefficient)
      encB encRat := hBaseCoef.comp left
  have hPackedCoef := hCoef.comp hUnpack
  have hCoef' : ComputableInPolyTime (fun a : B × (ℕ × ℕ) => ((sB a.1).componentAt a.2).coefficient)
      (encPair encB encScoreKey) encRat := hPackedCoef.of_enc_eq fun _ => rfl
  have hSelectedCoef := scoreScheduleComponentRead_polyTime (p := fun a : B => p a.1) (s := sB)
    (encY := encRat) (fun _ v => v.coefficient) (hKeys.comp left) index
    hBaseCoef' hCoef'
  let J := B × List Bool
  let encJ := encPair encB encBits
  let first := ComputableInPolyTime.fst encB encBits
  let word := ComputableInPolyTime.snd encB encBits
  let sJ (a : J) := s a.1.1
  have hSelectedReply := scoreScheduleComponentRead_polyTime (p := fun a : J => p a.1.1) (s := sJ)
    (encY := encBool)
    (fun a v => v.reply a.2) (hKeys.comp (left.comp first)) (index.comp first)
    ((scoreBaseReply_polyTime hd hr).comp ((left.comp first).prod word))
    (hReply.comp (((left.comp (first.comp (ComputableInPolyTime.fst encJ encScoreKey))).prod
      (ComputableInPolyTime.snd encJ encScoreKey)).prod (word.comp (ComputableInPolyTime.fst encJ encScoreKey))))
  exact runScoreSampler_polyTime sample count (s := s) hg hd hr
    (ComputableInPolyTime.rat_div' hζ (ComputableInPolyTime.const 2)) hβ hKeys hq hc hn ht
    hSelectedReply hSelectedCenter hSelectedCoef

end ListDecoding
