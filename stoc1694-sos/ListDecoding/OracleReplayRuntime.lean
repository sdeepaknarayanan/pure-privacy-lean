module

public import ListDecoding.OracleReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Bit complexity of captured one-bit oracle replay

The deterministic simulation reads the supplied coins and closes the oracle with a
polynomial-time handler that may capture the full caller input. The simulation retains the
halt state, so its behavior includes the prescribed fallback on timeout.
-/

@[expose] public section

open Cslib Turing Turing.MultiTapeMachine Turing.MultiTapeTM

namespace ListDecoding

variable {k : ℕ} {State : Type}

private abbrev membershipSpec : OracleSpec (Unit × List Bool) := fun _ => List Bool

private def atCoin (M : MultiTapePTM k Bool State Unit) (coin : Bool) :
    MultiTapePTM k Bool State Unit :=
  { M with tr := fun s i w a _ => M.tr s i w a coin }

private def replayStep (M : MultiTapePTM k Bool State Unit) (reply : List Bool → Bool)
    (cfg : FiniteConfig k Bool State Unit) (coin : Bool) : FiniteConfig k Bool State Unit :=
  (atCoin M coin).answerStep (fun q => [reply q.2]) cfg

private theorem replay_observes (M : MultiTapePTM k Bool State Unit) (reply : List Bool → Bool)
    (coins : List Bool) {finite : FiniteConfig k Bool State Unit}
    {native : Config k Bool State Unit finite.tapes.input}
    (h : finite.Represents native) :
    let f := coins.foldl (replayStep M reply) finite
    let c := OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [reply q.2])
      (M.runConfigFromCoins (spec := membershipSpec) (fun op word => OracleComp.query (op, word))
        coins native)
    f.tapes.state = c.tapes.state ∧ f.tapes.output = c.tapes.output := by
  induction coins generalizing finite with
  | nil => exact ⟨h.tapes.state, h.tapes.output⟩
  | cons bit coins ih =>
    dsimp only
    rw [List.foldl_cons, MultiTapePTM.runConfigFromCoins_cons, OracleComp.interpret_bind]
    unfold replayStep
    simp only [MultiTapePTM.answerStep, atCoin, MultiTapePTM.runConfigFrom,
      MultiTapeMachine.runConfigFrom, h.tapes.state, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
      h.answerSymbols]
    cases hs : native.tapes.state with
    | none =>
      simp only [OracleComp.interpret_pure, pure_bind]
      exact ih h
    | some s =>
      simp only [map_pure, pure_bind]
      cases ht : M.tr s native.tapes.inputSymbol native.tapes.workTapeSymbols
          native.answerSymbols bit with
      | step action symbol move =>
        simp only [OracleComp.interpret_pure, pure_bind]
        exact ih (h.step action symbol move)
      | query op next =>
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.interpret_pure, h.queries]
        exact ih (h.receive op next [reply ((native.channels op).queryBuffer)])

private theorem replay_spaceBound (M : MultiTapePTM k Bool State Unit)
    (reply : List Bool → Bool) (word coins : List Bool) :
    FiniteConfig.SpaceBound word.length coins.length 1
      (coins.foldl (replayStep M reply) (FiniteConfig.init M.initial word)) := by
  induction coins using List.reverseRecOn with
  | nil => exact FiniteConfig.spaceBound_init _ _ _
  | append_singleton coins bit ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    exact (atCoin M bit).spaceBound_answerStep reply ih

private theorem replayStep_polyTime (M : MultiTapePTM k Bool State Unit) [Finite State]
    {A : Type} {encA : A ↪ List Bool} {reply : A → List Bool → Bool}
    (hreply : ComputableInPolyTime (fun p : A × List Bool => reply p.1 p.2)
      (encPair encA encBits) encBool) :
    ComputableInPolyTime
      (fun p : (A × FiniteConfig k Bool State Unit) × Bool => replayStep M (reply p.1.1) p.1.2 p.2)
      (encPair (encPair encA encFiniteConfig) encBool) encFiniteConfig := by
  let enc := encPair (encPair encA (encFiniteConfig (k := k) (State := State) (Oracle := Unit))) encBool
  have harg : ComputableInPolyTime (fun p : (A × FiniteConfig k Bool State Unit) × Bool => p.1.1)
      enc encA := by dsimp [enc]; fun_prop
  have hcfg : ComputableInPolyTime (fun p : (A × FiniteConfig k Bool State Unit) × Bool => p.1.2)
      enc encFiniteConfig := by dsimp [enc]; fun_prop
  have hfixed (bit : Bool) : ComputableInPolyTime
      (fun p : (A × FiniteConfig k Bool State Unit) × Bool => replayStep M (reply p.1.1) p.1.2 bit)
      enc encFiniteConfig := by
    let N := atCoin M bit
    have htest := (ComputableInPolyTime.of_finite
      (encIn := encFinite (Option (Unit × State))) (encOut := encBool) Option.isSome).comp
      (N.pendingQuery_pt.comp hcfg)
    have hreq := hreply.comp (harg.prod (N.pendingRequest_pt.comp hcfg))
    have hyes := N.receiveBit_pt.comp (hcfg.prod hreq)
    have hno := N.localStep_pt.comp hcfg
    refine (ComputableInPolyTime.ite htest hyes hno).of_enc_eq fun p => ?_
    exact congrArg encFiniteConfig (N.answerStep_bit (reply p.1.1) p.1.2)
  have hcoin := ComputableInPolyTime.snd
    (encPair encA (encFiniteConfig (k := k) (State := State) (Oracle := Unit))) encBool
  refine (ComputableInPolyTime.ite hcoin (hfixed true) (hfixed false)).of_enc_eq fun p => ?_
  cases p.2 <;> rfl

/-- Exact replay against a runtime-supplied polynomial-time membership handler is plain
polynomial time. Its result includes the original timeout convention. -/
theorem runHKMN_polyTime (M : MultiTapePTM k Bool State Unit) [Finite State]
    {A : Type} {encA : A ↪ List Bool} {reply : A → List Bool → Bool}
    (hreply : ComputableInPolyTime (fun p : A × List Bool => reply p.1 p.2)
      (encPair encA encBits) encBool)
    {input coins fallback : A → List Bool}
    (hinput : ComputableInPolyTime input encA encBits)
    (hcoins : ComputableInPolyTime coins encA encBits)
    (hfallback : ComputableInPolyTime fallback encA encBits) :
    ComputableInPolyTime
      (fun a => runHKMN M (reply a) (input a) (coins a) (fallback a)) encA encBits := by
  obtain ⟨c, hc⟩ := length_encFiniteConfig_le (k := k) (State := State) (Oracle := Unit)
  let cfg (a : A) := (coins a).foldl (replayStep M (reply a)) (FiniteConfig.init M.initial (input a))
  have hcfg : ComputableInPolyTime cfg encA encFiniteConfig := by
    exact ComputableInPolyTime.foldlWith
      (encA := encBool) (encL := encList encBool) (encB := encFiniteConfig)
      (step := fun a => replayStep M (reply a))
      ComputableInPolyTime.id' ((bits_encList_polyTime encBool).1.comp hcoins)
      (ComputableInPolyTime.finiteConfig_init hinput M.initial) (replayStep_polyTime M hreply)
      (B := fun a => c * ((input a).length + (coins a).length + 1 + 1))
      ((PolyBounded.const c).mul
        (((hinput.polyBounded_length.add hcoins.polyBounded_length).add (.const 1)).add (.const 1)))
      (fun a i hi => (hc _ _ _ _ (replay_spaceBound M (reply a) (input a) ((coins a).take i))).trans
        (Nat.mul_le_mul_left c (by rw [List.length_take]; omega)))
  have hstate : ComputableInPolyTime (fun a => (cfg a).tapes.state.isNone) encA encBool :=
    (ComputableInPolyTime.of_finite
      (encIn := encFinite (Option State)) (encOut := encBool) Option.isNone).comp
      (ComputableInPolyTime.finiteCfg_state.comp (ComputableInPolyTime.finiteConfig_tapes.comp hcfg))
  have houtput : ComputableInPolyTime (fun a => (cfg a).tapes.output) encA encBits :=
    ComputableInPolyTime.finiteCfg_output.comp (ComputableInPolyTime.finiteConfig_tapes.comp hcfg)
  refine (ComputableInPolyTime.ite hstate houtput hfallback).of_enc_eq fun a => ?_
  have h := replay_observes M (reply a) (coins a)
    (FiniteConfig.represents_init M.initial (input a))
  change (cfg a).tapes.state = _ ∧ (cfg a).tapes.output = _ at h
  unfold runHKMN Cited.hkmnReplay
  rw [h.1, h.2]
  rfl

end ListDecoding
