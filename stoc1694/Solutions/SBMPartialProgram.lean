import Solutions.KSRunTape
import Solutions.SBMGatedComposition
import Solutions.SBMFiniteWalk

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open KSA37 SBM1694FiniteWalk

/-- Equivalent sequential tape program for the already verified finite walk. -/
def walkProgram {S : Type} {q : ℕ} (step : S → BitBlock q → S) : ℕ → S → BitProg S
  | 0, x => .ret x
  | T + 1, x => .read q fun b => walkProgram step T (step x b)

private theorem walkProgram_law_eq {S : Type} {q : ℕ} (step : S → BitBlock q → S)
    (T : ℕ) (x : S) : (walkProgram step T x).law = walkLaw (kernel step) T x := by
  induction T generalizing x with
  | zero => rfl
  | succ T ih =>
    simp only [walkProgram, BitProg.law, walkLaw, kernel, PMF.bind_map, Function.comp_def, ih]
    rfl

theorem walkProgram_law {S : Type} {q : ℕ} (step : S → BitBlock q → S)
    (T : ℕ) (x : S) : (walkProgram step T x).law = (tapeLaw q T).map (run step x) := by
  rw [walkProgram_law_eq, run_law]

theorem walkProgram_fits {S : Type} {q : ℕ} (step : S → BitBlock q → S)
    (T : ℕ) (x : S) : (walkProgram step T x).Fits (q * T) := by
  induction T generalizing x with
  | zero => trivial
  | succ T ih =>
    change (BitProg.read q (fun b => walkProgram step T (step x b))).Fits (q * (T + 1))
    rw [Nat.mul_succ, Nat.add_comm (q * T) q]
    exact BitProg.fits_read fun b => ih (step x b)

theorem walkProgram_run {S : Type} {q : ℕ} (step : S → BitBlock q → S)
    (T : ℕ) (x : S) (l : List Bool) :
    (walkProgram step T x).run l = run step x ((KST81.chunks q T l).map (takeBlock q)) := by
  induction T generalizing x l with
  | zero => rfl
  | succ T ih =>
    simp only [walkProgram, KST81.bitProg_run_read, KST81.chunks, List.map_cons,
      KST81.takeBlock_takeList_self, run, ih]

/-- Read the independent scalar releases, then conditionally read the sign map
and a finite grid walk. This is the single tape control flow used by A.21. -/
def partialProgram {R₁ R₂ A Y Ω : Type} {q₁ q₂ : ℕ}
    (scalar₁ : BitBlock q₁ → R₁) (scalar₂ : BitBlock q₂ → R₂)
    (accept : R₁ × R₂ → Bool) (fallback : Ω) (signCodec : BitCodec A)
    (grid : R₁ × R₂ → A → BitProg Y) (decode : R₁ × R₂ → A → Y → Ω) : BitProg Ω :=
  .read q₁ fun b₁ => .read q₂ fun b₂ =>
    let released := (scalar₁ b₁, scalar₂ b₂)
    if accept released then
      BitProg.readU signCodec fun a => (grid released a).map (decode released a)
    else .ret fallback

theorem partialProgram_fits {R₁ R₂ A Y Ω : Type} {q₁ q₂ : ℕ}
    (scalar₁ : BitBlock q₁ → R₁) (scalar₂ : BitBlock q₂ → R₂)
    (accept : R₁ × R₂ → Bool) (fallback : Ω) (signCodec : BitCodec A)
    (grid : R₁ × R₂ → A → BitProg Y) (decode : R₁ × R₂ → A → Y → Ω)
    (t : ℕ) (h : ∀ r a, (grid r a).Fits t) :
    (partialProgram scalar₁ scalar₂ accept fallback signCodec grid decode).Fits
      (q₁ + (q₂ + (signCodec.bits + t))) := by
  apply BitProg.fits_read
  intro b₁
  apply BitProg.fits_read
  intro b₂
  by_cases he : accept (scalar₁ b₁, scalar₂ b₂)
  · simp only [he, if_true]
    exact BitProg.fits_readU signCodec fun a => (h _ a).map _
  · simp only [he, if_false]
    trivial

/-- The two scalar blocks are independent, and sign and walk bits are fresh
conditional on their released values and the branch. -/
theorem partialProgram_law {D R₁ R₂ A Y Ω : Type} [Fintype A] [Nonempty A]
    {q₁ q₂ : ℕ} (scalar₁ : D → BitBlock q₁ → R₁) (scalar₂ : D → BitBlock q₂ → R₂)
    (accept : R₁ × R₂ → Bool) (fallback : Ω) (signCodec : BitCodec A)
    (grid : D → R₁ × R₂ → A → BitProg Y) (decode : R₁ × R₂ → A → Y → Ω) (d : D) :
    (partialProgram (scalar₁ d) (scalar₂ d) accept fallback signCodec (grid d) decode).law =
      SBM.Gated.algorithmLaw
        (fun d => ((blockLaw q₁).map (scalar₁ d)).bind fun x =>
          ((blockLaw q₂).map (scalar₂ d)).map (Prod.mk x))
        accept fallback (PMF.uniformOfFintype A) (fun d r a => (grid d r a).law) decode d := by
  unfold partialProgram SBM.Gated.algorithmLaw
  simp only [BitProg.law, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  change (bitsLaw q₁).bind (fun b₁ => (bitsLaw q₂).bind fun b₂ => _) = _
  congr 1
  funext b₁
  congr 1
  funext b₂
  unfold SBM.Gated.branchLaw SBM.Gated.acceptedLaw
  by_cases h : accept (scalar₁ d b₁, scalar₂ d b₂)
  · simp only [h, if_true, BitProg.law_readU, BitProg.law_map]
  · simp only [h, Bool.false_eq_true, if_false, BitProg.law]

end PurePrivacy1694.SBMPartial
