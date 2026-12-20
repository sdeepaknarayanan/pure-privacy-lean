module

public import ListDecoding.Aggregation
public import MaxCut.TM.Prim
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! Exact bit complexity of the DensestBall-and-prune recurrence, under a
certificate for each bounded DensestBall call. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem rationalSqDistance_polyTime :
    ComputableInPolyTime (fun xy : List ℚ × List ℚ => rationalSqDistance xy.1 xy.2)
      (encPair (encList encRat) (encList encRat)) encRat := by
  have hstep : ComputableInPolyTime (fun q : ℚ × ℚ => (q.1 - q.2) ^ 2)
      (encPair encRat encRat) encRat := by polytime
  have h := MaxCut.TM.ratSum_polyTime' ((ComputableInPolyTime.map hstep).comp
    (ComputableInPolyTime.zip encRat encRat))
  refine h.of_enc_eq (fun p => ?_)
  obtain ⟨x, y⟩ := p
  apply congrArg encRat
  unfold rationalSqDistance
  dsimp only [Function.comp_apply]
  congr 1
  induction x generalizing y with
  | nil => rfl
  | cons a x ih => cases y with
    | nil => rfl
    | cons b y => simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, ih]

theorem pruneCandidates_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → AggregationParameters} {center : A → List ℚ} {Y : A → Output}
    (hr : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hc : ComputableInPolyTime center encA (encList encRat))
    (hy : ComputableInPolyTime Y encA encOutput) :
    ComputableInPolyTime (fun a => (p a).prune (center a) (Y a)) encA encOutput := by
  let e := encList encRat
  let par := ComputableInPolyTime.fst encA e
  let point := ComputableInPolyTime.snd encA e
  have hConstant := ComputableInPolyTime.const (encIn := encA) (encOut := encRat) (1 + 1 / 2000 : ℚ)
  have hR := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.rat_mul' hConstant hr)
    (ComputableInPolyTime.const 2)
  have hDist := rationalSqDistance_polyTime.comp (point.prod (hc.comp par))
  exact ComputableInPolyTime.filterWithInput hy (ComputableInPolyTime.rat_lt' (hR.comp par) hDist)

private theorem encOutput_length_le_of_sublist {x y : Output} (h : x.Sublist y) :
    (encOutput x).length ≤ (encOutput y).length := by
  change (encList (encList encRat) x).length ≤ (encList (encList encRat) y).length
  rw [length_encList, length_encList]
  exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- The current candidate sublist and the centers accumulated in reverse order. -/
def aggregationFoldStep (p : AggregationParameters)
    (call : Output → List Bool → List ℚ) (state : Output × Output) (bits : List Bool) :
    Output × Output :=
  let c := call state.1 bits
  (p.prune c state.1, c :: state.2)

/-- The recurrence with a separately compiled single-call operation. -/
def pruneAndRepeatWith (p : AggregationParameters)
    (call : Output → List Bool → List ℚ) : Output → List (List Bool) → Output
  | _, [] => []
  | candidates, tape :: rest =>
    let center := call candidates tape
    center :: pruneAndRepeatWith p call (p.prune center candidates) rest

theorem aggregationFoldStep_eq (p : AggregationParameters)
    (call : Output → List Bool → List ℚ) (Y out : Output) (tapes : List (List Bool)) :
    ((tapes.foldl (aggregationFoldStep p call) (Y, out)).2).reverse =
      out.reverse ++ pruneAndRepeatWith p call Y tapes := by
  induction tapes generalizing Y out with
  | nil => simp [pruneAndRepeatWith]
  | cons tape rest ih =>
    simp only [List.foldl_cons, aggregationFoldStep, pruneAndRepeatWith]
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem aggregationFoldStep_length_bound {p : AggregationParameters}
    {call : Output → List Bool → List ℚ}
    {Y current out : Output} {tapes : List (List Bool)} {B : ℕ}
    (hCurrent : current.Sublist Y)
    (hCall : ∀ Z, Z.Sublist Y → ∀ tape ∈ tapes,
      (encList encRat (call Z tape)).length ≤ B) :
    let z := tapes.foldl (aggregationFoldStep p call) (current, out)
    z.1.Sublist Y ∧ (encOutput z.2).length ≤ (encOutput out).length + tapes.length * (2 * B + 1) := by
  induction tapes generalizing current out with
  | nil => exact ⟨hCurrent, by simp⟩
  | cons tape rest ih =>
    let c := call current tape
    have hC : (encList encRat c).length ≤ B := hCall current hCurrent tape (List.mem_cons_self)
    have hSub : (p.prune c current).Sublist Y := List.filter_sublist.trans hCurrent
    have h := ih (current := p.prune c current) (out := c :: out) hSub
      (fun Z hZ t ht => hCall Z hZ t (List.mem_cons_of_mem _ ht))
    dsimp only [List.foldl_cons, aggregationFoldStep]
    refine ⟨h.1, h.2.trans ?_⟩
    have hEnc : (encOutput (c :: out)).length = 2 * (encList encRat c).length + 1 + (encOutput out).length := by
      change (encList (encList encRat) (c :: out)).length = _ + (encList (encList encRat) out).length
      simp only [encList_cons, List.length_append, length_frame]
    rw [hEnc, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- The loop charges an oracle call only on a sublist of the original candidates.
The tape list includes every round used by the exact recurrence. -/
theorem pruneAndRepeatWith_polyTime {A : Type} {encA : A ↪ List Bool}
    {call : (A × Output) × List Bool → List ℚ}
    {p : A → AggregationParameters} {Y : A → Output} {tapes : A → List (List Bool)}
    (hY : ComputableInPolyTime Y encA encOutput)
    (hTapes : ComputableInPolyTime tapes encA (encList encBits))
    (hRadius : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hCall : ComputableInPolyTime call
      (encPair (encPair encA encOutput) encBits) (encList encRat)) :
    ComputableInPolyTime (fun a => pruneAndRepeatWith (p a) (fun Z t => call ((a, Z), t)) (Y a) (tapes a)) encA encOutput := by
  let state := encPair encOutput encOutput
  let loopParams := encPair (encPair encA state) encBits
  have hA := (ComputableInPolyTime.fst encA state).comp (ComputableInPolyTime.fst (encPair encA state) encBits)
  have hState := (ComputableInPolyTime.snd encA state).comp (ComputableInPolyTime.fst (encPair encA state) encBits)
  have hCurrent := (ComputableInPolyTime.fst encOutput encOutput).comp hState
  have hOut := (ComputableInPolyTime.snd encOutput encOutput).comp hState
  have hTape := ComputableInPolyTime.snd (encPair encA state) encBits
  have hCenter := hCall.comp ((hA.prod hCurrent).prod hTape)
  have hStep : ComputableInPolyTime
      (fun s : (A × (Output × Output)) × List Bool => aggregationFoldStep (p s.1.1)
        (fun Z t => call ((s.1.1, Z), t)) s.1.2 s.2)
      loopParams state := (pruneCandidates_polyTime (hRadius.comp hA) hCenter hCurrent).prod
        (ComputableInPolyTime.cons' hCenter hOut)
  obtain ⟨K, D, hB⟩ := hCall.polyBounded_length.exists_le
  let B (a : A) := K * (2 * (2 * (encA a).length + 1 + (encOutput (Y a)).length) + 1 +
    (encList encBits (tapes a)).length + 1) ^ D
  have hBPoly : PolyBounded (fun a => (encA a).length) B := by
    have hId := PolyBounded.self (size := fun a => (encA a).length)
    exact (PolyBounded.const K).mul (((((((PolyBounded.const 2).mul hId).add (PolyBounded.const 1)).add
      hY.polyBounded_length |> (PolyBounded.const 2).mul).add (PolyBounded.const 1)).add
      hTapes.polyBounded_length).add (PolyBounded.const 1) |>.pow D)
  have hCallBound (a : A) (Z : Output) (hZ : Z.Sublist (Y a)) (tape : List Bool) (ht : tape ∈ tapes a) :
      (encList encRat (call ((a, Z), tape))).length ≤ B a := by
    refine (hB ((a, Z), tape)).trans ?_
    dsimp only [B]
    simp only [length_encPair]
    gcongr
    exact encOutput_length_le_of_sublist hZ
    exact length_le_encList_of_mem encBits ht
  let M (a : A) := 2 * (encOutput (Y a)).length + 1 +
    (encList encBits (tapes a)).length * (2 * B a + 1)
  have hM : PolyBounded (fun a => (encA a).length) M :=
    (((PolyBounded.const 2).mul hY.polyBounded_length).add (PolyBounded.const 1)).add
      (hTapes.polyBounded_length.mul (((PolyBounded.const 2).mul hBPoly).add (PolyBounded.const 1)))
  have hLoop := ComputableInPolyTime.foldlWith (encA := encBits) (encL := encList encBits) (encB := state)
    (step := fun a s bits => aggregationFoldStep (p a) (fun Z t => call ((a, Z), t)) s bits)
    ComputableInPolyTime.id' hTapes (hY.prod (ComputableInPolyTime.const [])) hStep (B := M) hM
    (fun a i _ => by
      have h := aggregationFoldStep_length_bound (p := p a) (call := fun Z t => call ((a, Z), t))
        (out := []) (tapes := (tapes a).take i) (B := B a) (List.Sublist.refl (Y a))
        (fun Z hZ tape ht => hCallBound a Z hZ tape (List.mem_of_mem_take ht))
      have hLength' : ((tapes a).take i).length ≤ (encList encBits (tapes a)).length :=
        (List.Sublist.length_le (List.take_sublist _ _)).trans (length_le_length_encList encBits (tapes a))
      have hZ := encOutput_length_le_of_sublist h.1
      have hOut := h.2
      change (encPair encOutput encOutput _).length ≤ _
      rw [length_encPair]
      let z := ((tapes a).take i).foldl (aggregationFoldStep (p a) (fun Z t => call ((a, Z), t))) (Y a, [])
      change 2 * (encOutput z.1).length + 1 + (encOutput z.2).length ≤
        2 * (encOutput (Y a)).length + 1 + _
      change (encOutput z.1).length ≤ _ at hZ
      change (encOutput z.2).length ≤ _ at hOut
      have hMul := Nat.mul_le_mul_right (2 * B a + 1) hLength'
      have hEmpty : (encOutput ([] : Output)).length = 0 := rfl
      omega)
  have h := (ComputableInPolyTime.listReverse (encList encRat)).comp hLoop.snd'
  exact h.of_enc_eq fun a => congrArg encOutput (by simpa using
    (aggregationFoldStep_eq (p a) (fun Z t => call ((a, Z), t)) (Y a) [] (tapes a)).symm)

/-- Replacing the oracle on all reached sublists and tape blocks preserves the recurrence. -/
theorem pruneAndRepeatWith_eq_of_promise (p : AggregationParameters)
    (call : Output → List Bool → List ℚ)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ) {Y current : Output} {tapes : List (List Bool)}
    (hCurrent : current.Sublist Y)
    (hCall : ∀ Z, Z.Sublist Y → ∀ tape ∈ tapes, call Z tape = p.call choose coins Z tape) :
    pruneAndRepeatWith p call current tapes = p.pruneAndRepeat choose coins current tapes := by
  induction tapes generalizing current with
  | nil => rfl
  | cons tape rest ih =>
    simp only [pruneAndRepeatWith, AggregationParameters.pruneAndRepeat]
    rw [hCall current hCurrent tape List.mem_cons_self]
    rw [ih (current := p.prune (p.call choose coins current tape) current)
      (List.filter_sublist.trans hCurrent) fun Z hZ t ht => hCall Z hZ t (List.mem_cons_of_mem _ ht)]

theorem aggregate_polyTime_of_call {A : Type} {encA : A ↪ List Bool}
    {choose : Cited.DensestBallInput × List Bool → List ℚ} {coins : Cited.DensestBallInput → ℕ}
    {call : (A × Output) × List Bool → List ℚ}
    {p : A → AggregationParameters} {Y : A → Output} {tapes : A → List (List Bool)}
    (hY : ComputableInPolyTime Y encA encOutput)
    (hTapes : ComputableInPolyTime tapes encA (encList encBits))
    (hRadius : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hBound : ComputableInPolyTime (fun a => (p a).bound) encA encRat)
    (hDimension : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hRounds : ComputableInPolyTime (fun a => (p a).rounds) encA encUnary)
    (hCall : ComputableInPolyTime call (encPair (encPair encA encOutput) encBits) (encList encRat))
    (hPromise : ∀ a, ¬ (p a).bound ≤ (p a).radius → ∀ Z, Z.Sublist (Y a) →
      ∀ tape ∈ (tapes a).take (p a).rounds, call ((a, Z), tape) = (p a).call choose coins Z tape) :
    ComputableInPolyTime (fun a => (p a).aggregate choose coins (Y a) (tapes a)) encA encOutput := by
  have hRun := pruneAndRepeatWith_polyTime (p := p) hY (ComputableInPolyTime.listTakeWithInput hTapes hRounds) hRadius hCall
  have hZero : ComputableInPolyTime (fun a => [zeroPoint (p a).dimension]) encA encOutput := by
    exact ComputableInPolyTime.cons' (ComputableInPolyTime.replicate hDimension
      (ComputableInPolyTime.const (encOut := encRat) 0)) (ComputableInPolyTime.const [])
  refine (ComputableInPolyTime.ite (ComputableInPolyTime.rat_le' hBound hRadius) hZero hRun).of_enc_eq fun a => ?_
  simp only [AggregationParameters.aggregate, decide_eq_true_eq]
  by_cases h : (p a).bound ≤ (p a).radius
  · simp [h]
  · simp only [h, ite_false]
    exact congrArg encOutput (pruneAndRepeatWith_eq_of_promise (p a) _ choose coins
      (List.Sublist.refl _) (hPromise a h)).symm

theorem aggregate_polyTime {A : Type} {encA : A ↪ List Bool}
    {choose : Cited.DensestBallInput × List Bool → List ℚ} {coins : Cited.DensestBallInput → ℕ}
    {p : A → AggregationParameters} {Y : A → Output} {tapes : A → List (List Bool)}
    (hY : ComputableInPolyTime Y encA encOutput)
    (hTapes : ComputableInPolyTime tapes encA (encList encBits))
    (hRadius : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hBound : ComputableInPolyTime (fun a => (p a).bound) encA encRat)
    (hDimension : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hRounds : ComputableInPolyTime (fun a => (p a).rounds) encA encUnary)
    (hCall : ComputableInPolyTime (fun s : (A × Output) × List Bool =>
      (p s.1.1).call choose coins s.1.2 s.2)
      (encPair (encPair encA encOutput) encBits) (encList encRat)) :
    ComputableInPolyTime (fun a => (p a).aggregate choose coins (Y a) (tapes a)) encA encOutput := by
  exact aggregate_polyTime_of_call hY hTapes hRadius hBound hDimension hRounds hCall
    (fun _ _ _ _ _ _ => rfl)

end ListDecoding
