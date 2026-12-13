import Solutions.PolyEliminationBackLoop

set_option autoImplicit false

/-!
# Uniform bit-cost bound for symmetric rational elimination

Each stage builds a PolyBit map from the actual bit encoding of its input.
The maps are composed and proved to return the canonical result.
-/

namespace PurePrivacy1694.PolyElimination

open Polynomial PolyComputable

private abbrev forwardCodec := gridCodec.prod phaseCodec

private def forwardStart (m : Grid) : Grid × RuntimePhase :=
  (m, false, false, (m, m.mapIdx (fun _ _ => true), []), [])

private theorem poly_forwardStart : PolyComputable gridCodec forwardCodec forwardStart := by
  have flags : PolyComputable gridCodec (Codec.list Codec.bool)
      (fun m : Grid => m.mapIdx (fun _ _ => true)) :=
    (list_mapWithIndex (const true : PolyComputable
      (gridCodec.prod (Codec.nat.prod vecCodec)) Codec.bool (fun _ => true))).comp
      (id.pair id)
  exact id.pair ((const false).pair ((const false).pair
    ((id.pair (flags.pair (const []))).pair (const []))))

private theorem forwardStart_encode {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    forwardStart (encodeMatrix M) = (encodeMatrix M, encodePhase (.running (Elim.init M))) := by
  have flags : (encodeMatrix M).mapIdx (fun _ _ => true) =
      List.ofFn (fun i : Fin n => decide (i ∈ (Finset.univ : Finset (Fin n)))) := by
    apply List.ext_getElem (by simp [encodeMatrix])
    intro i hi hj
    simp
  simp [forwardStart, encodePhase, encodeState, Elim.init, flags]

private def forwardStep (s : Grid × RuntimePhase) : Grid × RuntimePhase :=
  (s.1, runtimeStep s.2)

private theorem poly_forwardStep : PolyComputable forwardCodec forwardCodec forwardStep :=
  fst.pair (poly_runtimeStep.comp snd)

private theorem forwardStep_iterate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    forwardStep^[k] (forwardStart (encodeMatrix M)) =
      (encodeMatrix M, encodePhase (Elim.runPhases M k)) := by
  induction k with
  | zero => exact forwardStart_encode M
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [forwardStep, runtimeStep_encode, Elim.runPhases, Function.iterate_succ_apply']

/-- A single PolyBit map computes the encoded canonical forward phase at the
canonical cutoff for matrices of every size. -/
theorem forwardCost :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ),
        f (gridCodec.encode (encodeMatrix M)) =
          phaseCodec.encode (encodePhase (Elim.runPhases M (n + 1))) := by
  obtain ⟨prep, hprep, eprep⟩ := poly_forwardStart
  obtain ⟨loop, hloop, eloop⟩ :=
    compileBounded poly_forwardStep X (forwardBudget (X : Polynomial ℕ))
  refine ⟨fun w => bitSnd (loop (prep w)), PolyBit.comp PolyBit.snd (hloop.comp hprep), ?_⟩
  intro n M
  let input := forwardStart (encodeMatrix M)
  let L := (forwardCodec.encode input).length
  let b := (gridCodec.encode (encodeMatrix M)).length
  have hb : b ≤ L := by
    change (gridCodec.encode (encodeMatrix M)).length ≤
      (forwardCodec.encode (forwardStart (encodeMatrix M))).length
    simp only [forwardCodec, Codec.prod_encode_length, forwardStart]
    omega
  have hn : n + 1 ≤ L := by
    have hn0 := inputRows_le M
    change 2 * n + 1 ≤ b at hn0
    omega
  have hlen (k : ℕ) (_ : k ≤ (X : Polynomial ℕ).eval (forwardCodec.encode input).length) :
      (forwardCodec.encode (forwardStep^[k] input)).length ≤
        (forwardBudget (X : Polynomial ℕ)).eval (forwardCodec.encode input).length := by
    change (forwardCodec.encode (forwardStep^[k] (forwardStart (encodeMatrix M)))).length ≤ _
    rw [forwardStep_iterate, eval_forwardBudget]
    have hphase := phaseLength_le M (inputEntrySize_le M) (show n ≤ L by omega) hb k
    change (forwardCodec.encode (encodeMatrix M, encodePhase (Elim.runPhases M k))).length ≤
      forwardBudget L
    simp only [forwardCodec, Codec.prod_encode_length, forwardBudget]
    change 2 * b + 1 + _ ≤ _
    omega
  change bitSnd (loop (prep (gridCodec.encode (encodeMatrix M)))) = _
  rw [eprep, eloop input hlen, eval_X, forwardStep_iterate]
  have heq : Elim.runPhases M L = Elim.runPhases M (n + 1) :=
    iterate_eq_of_fixed hn rfl (Elim.runPhases_final_fixed M)
  rw [heq]
  exact bitSnd_bitPair _ _

/-- Codec for the two result tags and a witness vector when present. -/
abbrev resultCodec := Codec.bool.prod (Codec.bool.prod vecCodec)

/-- Represent the three constructors of the canonical result. -/
def encodeResult {n : ℕ} : Elim.Result n → Bool × Bool × List ℚ
  | .unfinished => (false, false, [])
  | .psd => (true, false, [])
  | .witness y => (true, true, encodeVec y)

private theorem poly_prepareBack :
    PolyComputable (gridCodec.prod phaseCodec) backPassCodec
      (fun v : Grid × RuntimePhase => (v.1, v.2.2.2.1.2.2, v.2.2.2.2)) := by
  have phase : PolyComputable (gridCodec.prod phaseCodec) (stateCodec.prod vecCodec)
      (fun s : Grid × RuntimePhase => s.2.2.2) :=
    snd.comp (snd.comp snd)
  have records : PolyComputable stateCodec (Codec.list pivotCodec)
      (fun s : RuntimeState => s.2.2) := snd.comp snd
  exact fst.pair ((records.comp (fst.comp phase)).pair (snd.comp phase))

private theorem poly_firstTag :
    PolyComputable (gridCodec.prod phaseCodec) Codec.bool
      (fun v : Grid × RuntimePhase => v.2.1) := fst.comp snd

private theorem poly_secondTag :
    PolyComputable (gridCodec.prod phaseCodec) Codec.bool
      (fun v : Grid × RuntimePhase => v.2.2.1) := fst.comp (snd.comp snd)

private theorem poly_noWitness :
    PolyComputable (gridCodec.prod phaseCodec) resultCodec
      (fun v : Grid × RuntimePhase => (v.2.1, false, [])) :=
  poly_firstTag.pair (const (false, []))

/-- Uniform PolyBit computation of the exact rational symmetric elimination
result. The input consists of the canonical matrix entries in row-major list
order. The claim applies to every encoded matrix dimension with one bit map. -/
theorem poly_eliminate :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ),
        f (gridCodec.encode (encodeMatrix M)) =
          resultCodec.encode (encodeResult (Elim.eliminate M)) := by
  obtain ⟨forward, hf, ef⟩ := forwardCost
  obtain ⟨back, hb, eb⟩ := backCost
  obtain ⟨prep, hp, ep⟩ := poly_prepareBack
  obtain ⟨tag, ht, et⟩ := poly_secondTag
  obtain ⟨noWitness, hn, en⟩ := poly_noWitness
  let yesWitness := fun w =>
    bitPair [true] (bitPair [true] (back (prep w)))
  have hy : PolyBit yesWitness :=
    PolyBit.pair (PolyBit.const [true])
      (PolyBit.pair (PolyBit.const [true]) (hb.comp hp))
  let classify := bitBranch tag noWitness noWitness yesWitness
  have hc : PolyBit classify := PolyBit.bitBranch ht hn hn hy
  refine ⟨fun w => classify (bitPair w (forward w)),
    hc.comp (PolyBit.pair PolyBit.id hf), ?_⟩
  intro n M
  change classify (bitPair (gridCodec.encode (encodeMatrix M))
    (forward (gridCodec.encode (encodeMatrix M)))) = _
  rw [ef]
  change classify ((gridCodec.prod phaseCodec).encode
    (encodeMatrix M, encodePhase (Elim.runPhases M (n + 1)))) = _
  unfold classify Elim.eliminate
  cases h : Elim.runPhases M (n + 1) with
  | running s =>
    rw [bitBranch_false (l := []) (et _), en]
    rfl
  | psd s =>
    rw [bitBranch_false (l := []) (et _), en]
    rfl
  | stopped s y =>
    rw [bitBranch_true (l := []) (et _)]
    unfold yesWitness
    rw [ep]
    change bitPair [true] (bitPair [true]
      (back (backPassCodec.encode (encodeMatrix M, s.pivots.map encodePivot, encodeVec y)))) = _
    rw [eb M s y h]
    rfl

end PurePrivacy1694.PolyElimination
