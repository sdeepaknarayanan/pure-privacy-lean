module

public import ListDecoding.ProgramBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TrackedRun

/-!
# Clocked extension of a compiled partial-domain program

A polynomial-time machine on promised input words extends to all words, using a
polynomial clock. If the output encoding has a polynomial-time decoder, a default
value suffices for invalid output words.
-/

@[expose] public section

open Turing.MultiTapeTM Cslib

namespace ListDecoding

theorem exists_polyTime_word_extension {A B : Type} {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {f : A → B} {decode : List Bool → Option B} (fallback : B)
    (hf : ComputableInPolyTime f encA encB)
    (hd : ComputableInPolyTime decode encBits (encOption encB))
    (hdecode : ∀ b, decode (encB b) = some b) :
    ∃ g : List Bool → B, ComputableInPolyTime g encBits encB ∧ ∀ a, g (encA a) = f a := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := hf
  obtain ⟨c, d, ht⟩ := polynomiallyBounded_iff_le.mp ht
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hp (w : List Bool) : t w.length ≤ p.eval w.length := by simpa [p] using ht w.length
  let out (w : List Bool) := (trackedRun tm (w, p.eval w.length)).1.output
  have hSteps : ComputableInPolyTime (fun w : List Bool => p.eval w.length) encBits encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encBits)
  have hRun := (computableInPolyTime_trackedRun tm).comp (ComputableInPolyTime.id'.prod hSteps)
  have hOut : ComputableInPolyTime out encBits encBits :=
    ComputableInPolyTime.finiteCfg_output.comp hRun.fst'
  refine ⟨fun w => (decode (out w)).elim fallback (fun x => x), ?_, fun a => ?_⟩
  · exact (hd.comp hOut).optionElimWithInput (ComputableInPolyTime.const fallback)
      (ComputableInPolyTime.snd encBits encB)
  · dsimp only [out]
    rw [(trackedAgrees_trackedRun tm (encA a) (p.eval (encA a).length)).output,
      ((htm a).runFrom_of_le (hp (encA a))).2, hdecode, Option.elim_some]

/-- The compiler runs on the promised padded domain. The clocked evaluation
preserves its answer there and permits ordinary total polynomial composition. -/
theorem exists_padded_program {A : Program} {valid : Input → Prop} (K a b : ℕ)
    (h : ComputableInPolyTime
      (fun p : {v : ℕ × (Input × List Bool) //
          valid v.2.1 ∧ v.2.2.length = A.coinCount v.2.1 ∧ inputBitBudget K a b v.2.1 ≤ v.1} =>
        A.run (encInput p.val.2.1) p.val.2.2)
      ((Function.Embedding.subtype _).trans (encPair encUnary (encPair encInput encBits))) encOutput) :
    ∃ A_pad : ℕ → Program,
      (∀ x, valid x → ∀ tape : List Bool, tape.length = A.coinCount x →
        ∀ pad, inputBitBudget K a b x ≤ pad →
          (A_pad pad).run (encInput x) tape = A.run (encInput x) tape) ∧
      ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) =>
        (A_pad p.1).run p.2.1 p.2.2) encPaddedMainRun encOutput := by
  obtain ⟨g, hg, hEq⟩ := exists_polyTime_word_extension [] h decodeOutput_polyTime decodeOutput_encOutput
  refine ⟨fun pad => ⟨fun word tape => g (encPaddedMainRun (pad,word,tape)), A.coinCount⟩,
    ?_, hg.comp (ComputableInPolyTime.of_eq fun _ => rfl)⟩
  intro x hx tape ht pad hp
  exact hEq ⟨(pad, x, tape), hx, ht, hp⟩

end ListDecoding
