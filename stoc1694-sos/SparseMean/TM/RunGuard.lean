import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.TrackedRun

/-! Compile a parameter gate with a branch certified only on admitted inputs. -/

open Turing.MultiTapeTM

namespace SparseMean.TM

/-- On every codeword, a polynomial clock suffices to recover the compiled output.
On other words the value of the clocked evaluator is unrestricted. -/
private theorem exists_wordEvaluator {A B : Type} {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {f : A → B} (h : ComputableInPolyTime f encA encB) :
    ∃ g : List Bool → List Bool, ComputableInPolyTime g encBits encBits ∧
      ∀ a, g (encA a) = encB (f a) := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, hTM⟩ := h
  obtain ⟨c, d, hbound⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hp (w : List Bool) : t w.length ≤ p.eval w.length := by simpa [p] using hbound w.length
  have hSteps : ComputableInPolyTime (fun w : List Bool => p.eval w.length) encBits encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encBits)
  have hRun := (computableInPolyTime_trackedRun tm).comp (ComputableInPolyTime.id'.prod hSteps)
  refine ⟨fun w => (trackedRun tm (w, p.eval w.length)).1.output,
    ComputableInPolyTime.finiteCfg_output.comp hRun.fst', fun a => ?_⟩
  dsimp only
  rw [(trackedAgrees_trackedRun tm (encA a) (p.eval (encA a).length)).output,
    ((hTM a).runFrom_of_le (hp (encA a))).2]

/-- The accepted branch needs a native certificate only where it is invoked. The
machine can use the branch's framed output directly, so no decoder is required. -/
theorem guarded_polyTime {A B : Type} {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {f : A → B} {guard : A → Bool} (fallback : B)
    (hguard : ComputableInPolyTime guard encA encBool)
    (hGood : ComputableInPolyTime (fun a : {a // guard a = true} => f a.val)
      ((Function.Embedding.subtype _).trans encA) encB) :
    ComputableInPolyTime (fun a => if guard a then f a else fallback) encA encB := by
  obtain ⟨g, hg, heq⟩ := exists_wordEvaluator hGood
  have hEncode : ComputableInPolyTime encA encA encBits := ComputableInPolyTime.of_eq fun _ => rfl
  refine (ComputableInPolyTime.ite hguard (hg.comp hEncode)
    (ComputableInPolyTime.const (encB fallback))).of_enc_eq fun a => ?_
  by_cases ha : guard a = true
  · simp only [ha, ite_true, Function.comp_apply, encBits_apply]
    exact (heq ⟨a, ha⟩).symm
  · have hf : guard a = false := Bool.eq_false_of_not_eq_true ha
    simp [hf, encBits_apply]

end SparseMean.TM
