module

public import ListDecoding.LevelMixture
public import ListDecoding.OracleRequestsRuntime
public import MaxCut.TM.Prim

/-! Exact polynomial-time composition of the count, choose, sample, and grid check. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem checkedCountHKMN_polyTime {k : ℕ} {State A : Type} [Finite State]
    (M : Turing.MultiTapePTM k Bool State Unit)
    {encA : A ↪ List Bool} {p : A → Cited.HKMNGridParams}
    {reply : A → List Bool → Bool} {accuracy failure : A → ℚ} {coins : A → List Bool}
    (hp : ComputableInPolyTime p encA encHKMNGridParams)
    (hreply : ComputableInPolyTime (fun a : A × List Bool => reply a.1 a.2)
      (encPair encA encBits) encBool)
    (haccuracy : ComputableInPolyTime accuracy encA encRat)
    (hfailure : ComputableInPolyTime failure encA encRat)
    (hcoins : ComputableInPolyTime coins encA encBits) :
    ComputableInPolyTime
      (fun a => checkedCountHKMN M (p a) (reply a) (accuracy a) (failure a) (coins a))
      encA (encOption encRat) := by
  have hinput := hkmnCountBits_polyTime.comp (g := fun a => (p a, accuracy a, failure a))
    (hp.prod (haccuracy.prod hfailure))
  exact decodeHKMNRat_polyTime.comp (runHKMN_polyTime M hreply hinput hcoins
    (ComputableInPolyTime.const (encOut := encBits) []))

/-- The weight routine preserves the checked count's timeout and negative-count branches. -/
theorem levelMixtureWeight_polyTime {k : ℕ} {State A : Type} [Finite State]
    (M : Turing.MultiTapePTM k Bool State Unit)
    {encA : A ↪ List Bool} {p : A → Cited.HKMNGridParams}
    {component : (a : A) → LevelMixtureComponent (p a).dimension}
    {accuracy failure : A → ℚ} {coins : A → List Bool}
    (hp : ComputableInPolyTime p encA encHKMNGridParams)
    (hreply : ComputableInPolyTime (fun a : A × List Bool => (component a.1).reply a.2)
      (encPair encA encBits) encBool)
    (hcoef : ComputableInPolyTime (fun a => (component a).coefficient) encA encRat)
    (haccuracy : ComputableInPolyTime accuracy encA encRat)
    (hfailure : ComputableInPolyTime failure encA encRat)
    (hcoins : ComputableInPolyTime coins encA encBits) :
    ComputableInPolyTime
      (fun a => levelMixtureWeight M (p a) (accuracy a) (failure a) (component a) (coins a))
      encA (encOption encRat) := by
  have hcall := checkedCountHKMN_polyTime M (reply := fun a => (component a).reply)
    hp hreply haccuracy hfailure hcoins
  have hbody : ComputableInPolyTime
      (fun v : A × ℚ => if v.2 < 0 then none else some ((component v.1).coefficient * v.2))
      (encPair encA encRat) (encOption encRat) := by
    have hc := hcoef.comp (ComputableInPolyTime.fst encA encRat)
    polytime
  refine (hcall.optionElimWithInput
    (body := fun a n => if n < 0 then none else some ((component a).coefficient * n))
    (ComputableInPolyTime.const none) hbody).of_enc_eq fun a => ?_
  unfold levelMixtureWeight
  cases checkedCountHKMN M (p a) (component a).reply (accuracy a) (failure a) (coins a) <;> rfl

/-- The executable predicates applied to the rational sample after translation. -/
def inLevelMixtureGridList (mesh radius : ℚ) (x : List ℚ) : Bool :=
  decide ((x.map fun a => a ^ 2).sum ≤ radius ^ 2) &&
    x.all (fun a => decide ((a / mesh).den = 1))

theorem inLevelMixtureGridList_eq (p : Cited.HKMNGridParams) (radius : ℚ) (x : QPoint p.dimension) :
    inLevelMixtureGridList p.mesh radius (List.ofFn x) = inLevelMixtureGrid p radius x := by
  unfold inLevelMixtureGridList inLevelMixtureGrid
  rw [List.map_ofFn, List.sum_ofFn]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_ofFn]
  constructor
  · rintro ⟨hball, hlattice⟩
    exact ⟨hball, fun i => hlattice (x i) ⟨i, rfl⟩⟩
  · rintro ⟨hball, hlattice⟩
    exact ⟨hball, fun _ ⟨i, hi⟩ => hi ▸ hlattice i⟩

theorem inLevelMixtureGridList_polyTime {A : Type} {encA : A ↪ List Bool}
    {mesh radius : A → ℚ} {x : A → List ℚ}
    (hm : ComputableInPolyTime mesh encA encRat) (hr : ComputableInPolyTime radius encA encRat)
    (hx : ComputableInPolyTime x encA (encList encRat)) :
    ComputableInPolyTime (fun a => inLevelMixtureGridList (mesh a) (radius a) (x a)) encA encBool := by
  have hSq : ComputableInPolyTime (fun q : ℚ => q ^ 2) encRat encRat := by polytime
  have hnorm := MaxCut.TM.ratSum_polyTime.comp ((ComputableInPolyTime.map hSq).comp hx)
  have hball := ComputableInPolyTime.rat_le' hnorm (hSq.comp hr)
  have htest : ComputableInPolyTime
      (fun v : ℚ × ℚ => decide ((v.2 / v.1).den = 1)) (encPair encRat encRat) encBool := by
    have hdiv := ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.snd encRat encRat) (ComputableInPolyTime.fst encRat encRat)
    exact (ComputableInPolyTime.rat_den.comp hdiv).decide_eq' (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.bool_and' hball (ComputableInPolyTime.allWith htest hm hx)

/-- The selected list index is below the list length for nonbaseline components, and is
otherwise interpreted by the sampler callback as the baseline. -/
def levelMixturePick (q : ℕ) (baseline : ℚ) (weights : List ℚ) (coins : List Bool) : ℕ :=
  MaxCut.TM.pickIdx q (weights.map fun w => w / (baseline + weights.sum)) coins

theorem levelMixturePick_eq {m : ℕ} (q : ℕ) (baseline : ℚ)
    (weights : Fin m → ℚ) (coins : List Bool) :
    finiteCategorical q baseline weights coins =
      PurePrivacy1694.SBM.optionIndex m (levelMixturePick q baseline (List.ofFn weights) coins) := by
  unfold finiteCategorical levelMixturePick
  rw [MaxCut.TM.pick_eq]
  rw [List.map_ofFn]
  rfl

theorem levelMixturePick_polyTime {A : Type} {encA : A ↪ List Bool}
    {q : A → ℕ} {baseline : A → ℚ} {weights : A → List ℚ} {coins : A → List Bool}
    (hq : ComputableInPolyTime q encA encUnary)
    (hb : ComputableInPolyTime baseline encA encRat)
    (hw : ComputableInPolyTime weights encA (encList encRat))
    (ht : ComputableInPolyTime coins encA encBits) :
    ComputableInPolyTime (fun a => levelMixturePick (q a) (baseline a) (weights a) (coins a))
      encA encUnary := by
  have hsum := hb.rat_add' (MaxCut.TM.ratSum_polyTime.comp hw)
  have hlower := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.snd encRat encRat)
      (ComputableInPolyTime.fst encRat encRat)) hsum hw
  exact MaxCut.TM.pickIdx_polyTime' hq hlower ht

/-- The complete mixture on packed data. The sampler callback decodes an ordinary list
index or the distinguished residual index to the appropriate component. -/
def runLevelMixtureList (d q : ℕ) (baseline : Option ℚ) (weights : List (Option ℚ))
    (sample : ℕ → List Bool → Option (List ℚ)) (gate : List ℚ → Bool) (tape : List Bool) : List ℚ :=
  let fallback := List.replicate d 0
  baseline.elim fallback fun b =>
    if b ≤ 0 ∨ weights.any Option.isNone then fallback
    else
      let i := levelMixturePick q b (weights.map (·.getD 0)) (tape.take q)
      ((sample i (tape.drop q)).filter gate).getD fallback

theorem runLevelMixture_eq_list {ks kc m : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : Cited.HKMNGridParams) (radius ζ β₀ : ℚ) (q : ℕ)
    (component : Option (Fin m) → LevelMixtureComponent p.dimension)
    (counts : Option (Fin m) → List Bool) (tape : List Bool) :
    let w := fun i => levelMixtureWeight count p ζ β₀ (component i) (counts i)
    let draw := fun i fresh =>
      let D := component (PurePrivacy1694.SBM.optionIndex m i)
      (sampleHKMNTranslated sample p D.reply D.center fresh).map List.ofFn
    List.ofFn (runLevelMixture sample count p radius ζ β₀ component counts q tape) =
      runLevelMixtureList p.dimension q (w none) (List.ofFn fun i => w (some i))
        draw (inLevelMixtureGridList p.mesh radius) tape := by
  intro w draw
  have hzero : List.ofFn (0 : QPoint p.dimension) = List.replicate p.dimension 0 := by
    change List.ofFn (fun _ : Fin p.dimension => (0 : ℚ)) = _
    exact List.ofFn_const _ _
  unfold runLevelMixture runLevelMixtureList
  change List.ofFn (match w none with | none => 0 | some b => _) = _
  cases h : w none with
  | none => exact hzero
  | some b =>
    have hAny : (List.finRange m).any (fun i => (w (some i)).isNone) =
        (List.ofFn fun i => w (some i)).any Option.isNone := by
      rw [List.ofFn_eq_map, List.any_map]
      rfl
    dsimp only [Option.elim_some]
    rw [hAny]
    by_cases hBad : b ≤ 0 ∨ (List.ofFn fun i => w (some i)).any Option.isNone
    · rw [ite_eq_left hBad, ite_eq_left hBad]
      exact hzero
    simp only [ite_eq_right hBad, List.map_ofFn]
    unfold chooseLevelMixture
    rw [levelMixturePick_eq]
    let idx := levelMixturePick q b (List.ofFn fun i => (w (some i)).getD 0) (tape.take q)
    let D := component (PurePrivacy1694.SBM.optionIndex m idx)
    let v := sampleHKMNTranslated sample p D.reply D.center (tape.drop q)
    change List.ofFn ((v.filter (inLevelMixtureGrid p radius)).getD 0) =
      (((v.map List.ofFn).filter (inLevelMixtureGridList p.mesh radius))).getD (List.replicate p.dimension 0)
    cases v with
    | none => exact hzero
    | some x =>
      simp only [Option.map_some, Option.filter, inLevelMixtureGridList_eq]
      cases inLevelMixtureGrid p radius x <;> simp [hzero]

/-- Polynomial time for all control logic of the executable mixture, including its exact
fallback and the two independent tape slices. -/
theorem runLevelMixtureList_polyTime {A : Type} {encA : A ↪ List Bool}
    {d q : A → ℕ} {baseline : A → Option ℚ} {weights : A → List (Option ℚ)}
    {sample : A → ℕ → List Bool → Option (List ℚ)} {gate : A → List ℚ → Bool}
    {tape : A → List Bool}
    (hd : ComputableInPolyTime d encA encUnary) (hq : ComputableInPolyTime q encA encUnary)
    (hb : ComputableInPolyTime baseline encA (encOption encRat))
    (hw : ComputableInPolyTime weights encA (encList (encOption encRat)))
    (hs : ComputableInPolyTime (fun v : A × (ℕ × List Bool) => sample v.1 v.2.1 v.2.2)
      (encPair encA (encPair encUnary encBits)) (encOption (encList encRat)))
    (hg : ComputableInPolyTime (fun v : A × List ℚ => gate v.1 v.2)
      (encPair encA (encList encRat)) encBool)
    (ht : ComputableInPolyTime tape encA encBits) :
    ComputableInPolyTime (fun a => runLevelMixtureList (d a) (q a) (baseline a) (weights a)
      (sample a) (gate a) (tape a)) encA (encList encRat) := by
  let B := A × ℚ
  let encB := encPair encA encRat
  let first : B → A := Prod.fst
  have hfirst : ComputableInPolyTime first encB encA := ComputableInPolyTime.fst _ _
  have hsecond : ComputableInPolyTime Prod.snd encB encRat := ComputableInPolyTime.snd _ _
  have hzero := ComputableInPolyTime.replicate hd (ComputableInPolyTime.const (encOut := encRat) 0)
  have hbase := hzero.comp hfirst
  have hW := hw.comp hfirst
  have hnz : ComputableInPolyTime (fun z : Option ℚ => z.isNone) (encOption encRat) encBool := by
    refine (ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.id' (encIn := encOption encRat)).optionIsSome)).of_enc_eq fun z => ?_
    cases z <;> rfl
  have hbad := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.rat_le' hsecond (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.anyWithInput (test := fun _ v => v.isNone) hW
      (hnz.comp (ComputableInPolyTime.snd encB (encOption encRat))))
  have hdefault : ComputableInPolyTime (fun z : Option ℚ => z.getD 0) (encOption encRat) encRat := by
    refine ((ComputableInPolyTime.id' (encIn := encOption encRat)).optionElimWithInput
      (body := fun _ n => n)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.snd (encOption encRat) encRat)).of_enc_eq
      fun z => ?_
    cases z <;> rfl
  have hWeights := (ComputableInPolyTime.map hdefault).comp hW
  have hq' := hq.comp hfirst
  have ht' := ht.comp hfirst
  have hprefix := ComputableInPolyTime.bitsTakeWithInput ht' hq'
  have hsuffix := ComputableInPolyTime.bitsDropWithInput ht' hq'
  have hIndex := levelMixturePick_polyTime hq' hsecond hWeights hprefix
  have hSample := hs.comp (hfirst.prod (hIndex.prod hsuffix))
  have hKeep : ComputableInPolyTime
      (fun v : B × List ℚ => if gate v.1.1 v.2 then v.2 else List.replicate (d v.1.1) 0)
      (encPair encB (encList encRat)) (encList encRat) := by
    have hl := ComputableInPolyTime.fst encB (encList encRat)
    have hr := ComputableInPolyTime.snd encB (encList encRat)
    exact ComputableInPolyTime.ite (hg.comp ((hfirst.comp hl).prod hr)) hr (hbase.comp hl)
  have hGood := hSample.optionElimWithInput
    (body := fun v x => if gate v.1 x then x else List.replicate (d v.1) 0) hbase hKeep
  let outBody (v : B) : List ℚ :=
    if decide (v.2 ≤ 0) || (weights v.1).any Option.isNone then List.replicate (d v.1) 0
    else (sample v.1 (levelMixturePick (q v.1) v.2 ((weights v.1).map (·.getD 0))
      ((tape v.1).take (q v.1))) ((tape v.1).drop (q v.1))).elim
        (List.replicate (d v.1) 0) (fun x => if gate v.1 x then x else List.replicate (d v.1) 0)
  have hbody : ComputableInPolyTime outBody encB (encList encRat) :=
    ComputableInPolyTime.ite hbad hbase hGood
  refine (hb.optionElimWithInput (body := fun a b => outBody (a, b)) hzero hbody).of_enc_eq fun a => ?_
  unfold runLevelMixtureList outBody
  cases h : baseline a with
  | none => rfl
  | some b =>
    dsimp only [Option.elim_some, first] at *
    have hPred : (decide (b ≤ 0) || (weights a).any Option.isNone) = true ↔
        (b ≤ 0 ∨ (weights a).any Option.isNone) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hGuard : b ≤ 0 ∨ (weights a).any Option.isNone
    · rw [ite_eq_left hGuard, ite_eq_left (hPred.mpr hGuard)]
    · rw [ite_eq_right hGuard, ite_eq_right (mt hPred.mp hGuard)]
      generalize sample a (levelMixturePick (q a) b ((weights a).map (·.getD 0))
        ((tape a).take (q a))) ((tape a).drop (q a)) = val
      cases val with
      | none => rfl
      | some l => cases hgate : gate a l <;> simp [Option.filter, hgate]

/-- A numerical ordinal addresses one packed component, with the final residual choice
represented by the distinguished baseline. -/
def levelComponentAt {d m : ℕ} (component : Option (Fin m) → LevelMixtureComponent d)
    (index : ℕ) : LevelMixtureComponent d :=
  component (PurePrivacy1694.SBM.optionIndex m index)

theorem scoreGridMesh_polyTime :
    ComputableInPolyTime Cited.HKMNGridParams.mesh encHKMNGridParams encRat := by
  have hfields : ComputableInPolyTime hkmnGridFields encHKMNGridParams
      (encPair encUnary (encPair encRat (encPair encRat encRat))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hd := ComputableInPolyTime.rat_natCast.comp
    (ComputableInPolyTime.unary_to_binary.comp hfields.fst')
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' hfields.snd'.fst' hfields.snd'.snd'.snd')
    (ComputableInPolyTime.rat_pow' hd (ComputableInPolyTime.const 3))

/-- Compose the full exact level mixture from polynomial-time component readers and
the exact scheduled count and sample tapes. -/
theorem runLevelMixture_polyTime {ks kc : ℕ} {S C A : Type} [Finite S] [Finite C]
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    {encA : A ↪ List Bool} {p : A → Cited.HKMNGridParams}
    {radius accuracy failure : A → ℚ} {m q : A → ℕ}
    {component : (a : A) → Option (Fin (m a)) → LevelMixtureComponent (p a).dimension}
    {counts : (a : A) → Option (Fin (m a)) → List Bool} {tape : A → List Bool}
    (hp : ComputableInPolyTime p encA encHKMNGridParams)
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hr : ComputableInPolyTime radius encA encRat)
    (haccuracy : ComputableInPolyTime accuracy encA encRat)
    (hfailure : ComputableInPolyTime failure encA encRat)
    (hm : ComputableInPolyTime m encA encUnary) (hq : ComputableInPolyTime q encA encUnary)
    (hreply : ComputableInPolyTime (fun v : (A × ℕ) × List Bool =>
      (levelComponentAt (component v.1.1) v.1.2).reply v.2)
      (encPair (encPair encA encUnary) encBits) encBool)
    (hcenter : ComputableInPolyTime (fun v : A × ℕ => List.ofFn (levelComponentAt (component v.1) v.2).center)
      (encPair encA encUnary) (encList encRat))
    (hcoef : ComputableInPolyTime (fun v : A × ℕ => (levelComponentAt (component v.1) v.2).coefficient)
      (encPair encA encUnary) encRat)
    (hcoins : ComputableInPolyTime (fun v : A × ℕ => counts v.1 (PurePrivacy1694.SBM.optionIndex (m v.1) v.2))
      (encPair encA encUnary) encBits)
    (htape : ComputableInPolyTime tape encA encBits) :
    ComputableInPolyTime (fun a => List.ofFn (runLevelMixture sample count (p a) (radius a)
      (accuracy a) (failure a) (component a) (counts a) (q a) (tape a))) encA (encList encRat) := by
  let B := A × ℕ
  let encB := encPair encA encUnary
  let w (a : A) (i : Option (Fin (m a))) :=
    levelMixtureWeight count (p a) (accuracy a) (failure a) (component a i) (counts a i)
  have hfst : ComputableInPolyTime Prod.fst encB encA := ComputableInPolyTime.fst _ _
  have hW : ComputableInPolyTime (fun v : B => w v.1 (PurePrivacy1694.SBM.optionIndex (m v.1) v.2))
      encB (encOption encRat) :=
    levelMixtureWeight_polyTime count (component := fun v : B => levelComponentAt (component v.1) v.2)
      (hp.comp hfst) hreply hcoef (haccuracy.comp hfst) (hfailure.comp hfst) hcoins
  have hBaseline : ComputableInPolyTime (fun a => w a none) encA (encOption encRat) := by
    refine (hW.comp (ComputableInPolyTime.id'.prod hm)).of_enc_eq fun a => ?_
    simp only [Function.comp_def, PurePrivacy1694.SBM.optionIndex, lt_irrefl, dite_false]
  have hRange : ComputableInPolyTime (fun a => List.range (m a)) encA (encList encUnary) := by
    polytime
  have hWeights : ComputableInPolyTime (fun a => List.ofFn fun i => w a (some i)) encA
      (encList (encOption encRat)) := by
    refine (ComputableInPolyTime.mapWithInput
      (f := fun a i => w a (PurePrivacy1694.SBM.optionIndex (m a) i)) hRange hW).of_enc_eq
      fun a => congrArg _ ?_
    rw [← MaxCut.TM.ofFn_val]
    congr 1
    funext i
    simp only [PurePrivacy1694.SBM.optionIndex, i.isLt, dite_true]
  let U := A × (ℕ × List Bool)
  let encU := encPair encA (encPair encUnary encBits)
  let first (v : U) : B := (v.1, v.2.1)
  have hfirst : ComputableInPolyTime first encU encB := by dsimp [first, encU, encB]; fun_prop
  have hcoin : ComputableInPolyTime (fun v : U => v.2.2) encU encBits := by dsimp [encU]; fun_prop
  have hReply' : ComputableInPolyTime (fun v : U × List Bool =>
      (levelComponentAt (component v.1.1) v.1.2.1).reply v.2)
      (encPair encU encBits) encBool :=
    hreply.comp ((hfirst.comp (ComputableInPolyTime.fst encU encBits)).prod
      (ComputableInPolyTime.snd encU encBits))
  let draw (a : A) (i : ℕ) (fresh : List Bool) :=
    let D := levelComponentAt (component a) i
    (sampleHKMNTranslated sample (p a) D.reply D.center fresh).map List.ofFn
  have hDraw : ComputableInPolyTime (fun v : U => draw v.1 v.2.1 v.2.2) encU
      (encOption (encList encRat)) :=
    sampleHKMNTranslated_polyTime sample (reply := fun v : U => (levelComponentAt (component v.1) v.2.1).reply)
      (center := fun v : U => (levelComponentAt (component v.1) v.2.1).center)
      ((hp.comp hfst).comp hfirst) hReply' (hcenter.comp hfirst) hcoin
  have hGate : ComputableInPolyTime (fun v : A × List ℚ => inLevelMixtureGridList
      (p v.1).mesh (radius v.1) v.2) (encPair encA (encList encRat)) encBool :=
    inLevelMixtureGridList_polyTime
      ((scoreGridMesh_polyTime.comp hp).comp (ComputableInPolyTime.fst encA (encList encRat)))
      (hr.comp (ComputableInPolyTime.fst encA (encList encRat)))
      (ComputableInPolyTime.snd encA (encList encRat))
  exact (runLevelMixtureList_polyTime (gate := fun a x => inLevelMixtureGridList (p a).mesh (radius a) x)
    hd hq hBaseline hWeights hDraw hGate htape).of_enc_eq
    fun a => congrArg (encList encRat)
      (runLevelMixture_eq_list sample count (p a) (radius a) (accuracy a) (failure a)
        (q a) (component a) (counts a) (tape a))

end ListDecoding
