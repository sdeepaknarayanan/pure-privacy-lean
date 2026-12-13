module

public import ListDecoding.ScoreDensity
public import ListDecoding.LevelMixtureRuntime
public import ListDecoding.ScoreWeightRuntime
public import ListDecoding.OracleClockRuntime

/-! Bit-machine readers for the actual A.69 level schedule and its rounded queries. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem scoreOffsetTape_polyTime {A : Type} {encA : A ↪ List Bool}
    {width index : A → ℕ} {bits : A → List Bool}
    (hw : ComputableInPolyTime width encA encUnary) (hi : ComputableInPolyTime index encA encUnary)
    (hb : ComputableInPolyTime bits encA encBits) :
    ComputableInPolyTime (fun a => scoreOffsetTape (width a) (bits a) (index a)) encA encBits :=
  ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hb (ComputableInPolyTime.unary_mul' hi hw)) hw

theorem offsetMesh_polyTime {A : Type} {encA : A ↪ List Bool} {width : A → ℕ}
    (hw : ComputableInPolyTime width encA encUnary) :
    ComputableInPolyTime (fun a => offsetMesh (width a)) encA encRat := by
  unfold offsetMesh
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 / 8))
    (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hw)

theorem scoreOffset_polyTime {A : Type} {encA : A ↪ List Bool} {width : A → ℕ} {bits : A → List Bool}
    (hw : ComputableInPolyTime width encA encUnary) (hb : ComputableInPolyTime bits encA encBits) :
    ComputableInPolyTime (fun a => scoreOffset (width a) (bits a)) encA encRat := by
  have hi := ComputableInPolyTime.rat_natCast.comp
    (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsTakeWithInput hb hw))
  exact ComputableInPolyTime.rat_mul' (offsetMesh_polyTime hw)
    (ComputableInPolyTime.rat_add' hi (ComputableInPolyTime.const 1))

theorem levelThreshold_polyTime {A : Type} {encA : A ↪ List Bool}
    {low offset : A → ℚ} {j : A → ℕ}
    (hl : ComputableInPolyTime low encA encRat) (ho : ComputableInPolyTime offset encA encRat)
    (hj : ComputableInPolyTime j encA encUnary) :
    ComputableInPolyTime (fun a => levelThreshold (low a) (offset a) (j a)) encA encRat := by
  have hJ := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hj)
  unfold levelThreshold
  polytime

theorem levelLastIndex_binary_polyTime {A : Type} {encA : A ↪ List Bool} {low cap : A → ℚ}
    (hl : ComputableInPolyTime low encA encRat) (hc : ComputableInPolyTime cap encA encRat) :
    ComputableInPolyTime (fun a => levelLastIndex (low a) (cap a)) encA encNat := by
  exact MaxCut.TM.natCeil_polyTime' (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 8)
    (ComputableInPolyTime.rat_sub' hc hl))

theorem levelLastIndex_polyTime {A : Type} {encA : A ↪ List Bool} {low cap : A → ℚ} {bound : A → ℕ}
    (hl : ComputableInPolyTime low encA encRat) (hc : ComputableInPolyTime cap encA encRat)
    (hb : ComputableInPolyTime bound encA encUnary) (hle : ∀ a, levelLastIndex (low a) (cap a) ≤ bound a) :
    ComputableInPolyTime (fun a => levelLastIndex (low a) (cap a)) encA encUnary :=
  (ComputableInPolyTime.binary_min_unary' hb (levelLastIndex_binary_polyTime hl hc)).of_enc_eq
    fun a => congrArg encUnary (Nat.min_eq_right (hle a)).symm

theorem nearestMesh_polyTime {A : Type} {encA : A ↪ List Bool} {mesh x : A → ℚ}
    (hm : ComputableInPolyTime mesh encA encRat) (hx : ComputableInPolyTime x encA encRat) :
    ComputableInPolyTime (fun a => nearestMesh (mesh a) (x a)) encA encRat := by
  unfold nearestMesh
  have hv := ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_div' hx hm)
    (ComputableInPolyTime.const (1 / 2))
  have hh := ComputableInPolyTime.intBin_neg.comp (ComputableInPolyTime.rat_floor.comp
    (ComputableInPolyTime.rat_neg.comp hv))
  exact ComputableInPolyTime.rat_mul' hm (ComputableInPolyTime.rat_intCast.comp hh)

theorem nearestMeshList_polyTime {A : Type} {encA : A ↪ List Bool} {mesh : A → ℚ} {x : A → List ℚ}
    (hm : ComputableInPolyTime mesh encA encRat) (hx : ComputableInPolyTime x encA (encList encRat)) :
    ComputableInPolyTime (fun a => (x a).map (nearestMesh (mesh a))) encA (encList encRat) :=
  ComputableInPolyTime.mapWith (nearestMesh_polyTime
    (ComputableInPolyTime.fst encRat encRat) (ComputableInPolyTime.snd encRat encRat)) hm hx

/-- Both public dimensions of the level enumeration use unary machine bounds. -/
abbrev encScoreKey : (ℕ × ℕ) ↪ List Bool := encPair encUnary encUnary

theorem scoreScheduleKeys_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → ScoreSamplerParameters} {s : (a : A) → ScoreDensitySchedule (p a)}
    (hlevels : ComputableInPolyTime (fun a => (p a).levels) encA encUnary)
    (hlast : ComputableInPolyTime (fun a : A × ℕ => (s a.1).last a.2) (encPair encA encUnary) encUnary) :
    ComputableInPolyTime (fun a => (s a).keys) encA (encList encScoreKey) := by
  have hlevelsList : ComputableInPolyTime (fun a => List.range ((p a).levels)) encA
      (encList encUnary) := by polytime
  let encB := encPair encA encUnary
  have hrow : ComputableInPolyTime (fun a : A × ℕ => List.range ((s a.1).last a.2 + 1))
      encB (encList encUnary) := by dsimp [encB]; polytime
  have hpair : ComputableInPolyTime (fun v : (A × ℕ) × ℕ => (v.1.2, v.2))
      (encPair encB encUnary) encScoreKey := by dsimp [encB, encScoreKey]; fun_prop
  have hrows := ComputableInPolyTime.mapWithInput (f := fun a j => (a.2, j)) hrow hpair
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun a i => (List.range ((s a).last i + 1)).map fun j => (i, j)) hlevelsList hrows

/-- An exact packed key for a nonbaseline component, with no key for the residual component. -/
def scoreScheduleKeyAt {p : ScoreSamplerParameters} (s : ScoreDensitySchedule p) (i : ℕ) : Option (ℕ × ℕ) :=
  (s.keys.map some).getD i none

theorem scoreScheduleKeyAt_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → ScoreSamplerParameters} {s : (a : A) → ScoreDensitySchedule (p a)} {i : A → ℕ}
    (hkeys : ComputableInPolyTime (fun a => (s a).keys) encA (encList encScoreKey))
    (hi : ComputableInPolyTime i encA encUnary) :
    ComputableInPolyTime (fun a => scoreScheduleKeyAt (s a) (i a)) encA (encOption encScoreKey) :=
  ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.map (ComputableInPolyTime.optionSome encScoreKey)).comp hkeys) hi none

theorem scoreScheduleKeyAt_component_eq {p : ScoreSamplerParameters} (s : ScoreDensitySchedule p) (i : ℕ) :
    levelComponentAt s.component i =
      (scoreScheduleKeyAt s i).elim (scoreBaseComponent p) s.componentAt := by
  have hlen : s.components.length = s.keys.length := by rw [s.components_eq_map, List.length_map]
  unfold levelComponentAt PurePrivacy1694.SBM.optionIndex scoreScheduleKeyAt
  by_cases hi : i < s.components.length
  · have hk : i < s.keys.length := hlen ▸ hi
    have hm : i < (s.keys.map some).length := by simpa only [List.length_map] using hk
    rw [dite_eq_left hi, List.getD_eq_getElem _ _ hm, List.getElem_map, Option.elim_some]
    exact s.component_some ⟨i, hi⟩
  · rw [dite_eq_right hi]
    have hge : (s.keys.map some).length ≤ i := by
      simpa only [List.length_map, ← hlen] using Nat.le_of_not_gt hi
    rw [List.getD_eq_default _ _ hge]
    rfl

/-- Compile an operation that either reads the baseline or reads an indexed component. -/
theorem scoreScheduleComponentRead_polyTime {A Y : Type} {encA : A ↪ List Bool} {encY : Y ↪ List Bool}
    {p : A → ScoreSamplerParameters} {s : (a : A) → ScoreDensitySchedule (p a)} {i : A → ℕ}
    (read : (a : A) → LevelMixtureComponent (p a).dimension → Y)
    (hkeys : ComputableInPolyTime (fun a => (s a).keys) encA (encList encScoreKey))
    (hi : ComputableInPolyTime i encA encUnary)
    (hbase : ComputableInPolyTime (fun a => read a (scoreBaseComponent (p a))) encA encY)
    (hrow : ComputableInPolyTime (fun v : A × (ℕ × ℕ) => read v.1 ((s v.1).componentAt v.2))
      (encPair encA encScoreKey) encY) :
    ComputableInPolyTime (fun a => read a (levelComponentAt (s a).component (i a))) encA encY := by
  refine ((scoreScheduleKeyAt_polyTime hkeys hi).optionElimWithInput
    (body := fun a j => read a ((s a).componentAt j)) hbase hrow).of_enc_eq fun a => ?_
  rw [scoreScheduleKeyAt_component_eq]
  cases scoreScheduleKeyAt (s a) (i a) <;> rfl

/-- The exact score-stage mixture is polynomial once the branch-specific reader
certificates and its public parameters are available. -/
theorem runScoreSampler_polyTime {ks kc : ℕ} {S C A : Type} [Finite S] [Finite C]
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters} 
    {s : (a : A) → ScoreDensitySchedule (p a)} {q clock : A → ℕ} {counts tape : A → List Bool}
    (hg : ComputableInPolyTime (fun a => (p a).grid) encA encHKMNGridParams)
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hr : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hζ : ComputableInPolyTime (fun a => (p a).zeta / 2) encA encRat)
    (hβ : ComputableInPolyTime (fun a => (p a).failureBudget / (2 * (p a).maxCalls)) encA encRat)
    (hkeys : ComputableInPolyTime (fun a => (s a).keys) encA (encList encScoreKey))
    (hq : ComputableInPolyTime q encA encUnary) (hc : ComputableInPolyTime clock encA encUnary)
    (hn : ComputableInPolyTime counts encA encBits) (ht : ComputableInPolyTime tape encA encBits)
    (hreply : ComputableInPolyTime (fun v : (A × ℕ) × List Bool =>
      (levelComponentAt (s v.1.1).component v.1.2).reply v.2)
      (encPair (encPair encA encUnary) encBits) encBool)
    (hcenter : ComputableInPolyTime (fun v : A × ℕ =>
      List.ofFn (levelComponentAt (s v.1).component v.2).center)
      (encPair encA encUnary) (encList encRat))
    (hcoef : ComputableInPolyTime (fun v : A × ℕ =>
      (levelComponentAt (s v.1).component v.2).coefficient)
      (encPair encA encUnary) encRat) :
    ComputableInPolyTime (fun a => List.ofFn (runScoreSampler sample count (p a) (s a).width (q a)
      (s a).lowBall (s a).estimate (scoreOffsetTape (s a).width (s a).offset)
      (scoreOffsetTape (clock a) (counts a)) (tape a))) encA (encList encRat) := by
  let m (a : A) := (s a).components.length
  have hm : ComputableInPolyTime m encA encUnary := by
    refine ((ComputableInPolyTime.length_list encScoreKey).comp hkeys).of_enc_eq fun a => ?_
    change encUnary (s a).components.length = encUnary (s a).keys.length
    rw [(s a).components_eq_map, List.length_map]
  let encB := encPair encA encUnary
  have hfst : ComputableInPolyTime (fun v : A × ℕ => v.1) encB encA := ComputableInPolyTime.fst _ _
  have hsnd : ComputableInPolyTime (fun v : A × ℕ => v.2) encB encUnary := ComputableInPolyTime.snd _ _
  have hslot : ComputableInPolyTime
      (fun v : A × ℕ => scoreCountSlot (PurePrivacy1694.SBM.optionIndex (m v.1) v.2)) encB encUnary := by
    have htest := ComputableInPolyTime.unary_lt' hsnd (hm.comp hfst)
    have hsucc := ComputableInPolyTime.unary_add' hsnd (ComputableInPolyTime.const 1)
    refine (ComputableInPolyTime.ite htest hsucc (ComputableInPolyTime.const 0)).of_enc_eq fun v => ?_
    unfold scoreCountSlot PurePrivacy1694.SBM.optionIndex
    by_cases h : v.2 < m v.1 <;> simp [h]
  have hcountTape := scoreOffsetTape_polyTime (hc.comp hfst) hslot (hn.comp hfst)
  exact runLevelMixture_polyTime sample count (p := fun a => (p a).grid)
    (component := fun a => (s a).component)
    (counts := fun a idx => scoreOffsetTape (clock a) (counts a) (scoreCountSlot idx))
    hg hd hr hζ hβ hm hq hreply hcenter hcoef hcountTape ht

end ListDecoding
