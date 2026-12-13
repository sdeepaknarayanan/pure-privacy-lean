import MaxCut.Compose
import CslibFrontier.Privacy.DifferentialPrivacy.Basic

/-!
# Privacy of the algorithm's pipeline (`ASSEMBLY_PLAN.md`, item A4)

The algorithm has four stages:
* a data-free stage (the sketch), with law `P₀`;
* three data-dependent stages (coarse radius, fine radius, sampler), each with pointwise likelihood
  ratios bounded by `e^{εᵢ}` on adjacent data sets for every value of the earlier stages;
* a data-free post-processing (decoding).

The composed law is pure `(ε₁ + ε₂ + ε₃)`-differentially private (`pipeline_dp`), shown pointwise
with MaxCut's `bind_apply_le`.
-/

open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

variable {D α β γ δ ω : Type*}

/-- The composed law of the pipeline. -/
def pipeline (P₀ : PMF α) (P₁ : D → α → PMF β) (P₂ : D → α → β → PMF γ)
    (P₃ : D → α → β → γ → PMF δ) (f : α → δ → ω) (X : D) : PMF ω :=
  P₀.bind fun s => (P₁ X s).bind fun a => (P₂ X s a).bind fun b => (P₃ X s a b).map (f s)

/-- **Pointwise ratio of the pipeline.** -/
theorem pipeline_apply_le {Adj : D → D → Prop} {P₀ : PMF α} {P₁ : D → α → PMF β}
    {P₂ : D → α → β → PMF γ} {P₃ : D → α → β → γ → PMF δ} {f : α → δ → ω}
    {ε₁ ε₂ ε₃ : ℝ}
    (h₁ : ∀ ⦃X X'⦄, Adj X X' → ∀ s a, P₁ X s a ≤ ENNReal.ofReal (Real.exp ε₁) * P₁ X' s a)
    (h₂ : ∀ ⦃X X'⦄, Adj X X' → ∀ s a b,
      P₂ X s a b ≤ ENNReal.ofReal (Real.exp ε₂) * P₂ X' s a b)
    (h₃ : ∀ ⦃X X'⦄, Adj X X' → ∀ s a b c,
      P₃ X s a b c ≤ ENNReal.ofReal (Real.exp ε₃) * P₃ X' s a b c)
    {X X' : D} (hX : Adj X X') (o : ω) :
    pipeline P₀ P₁ P₂ P₃ f X o ≤
      ENNReal.ofReal (Real.exp (ε₁ + ε₂ + ε₃)) * pipeline P₀ P₁ P₂ P₃ f X' o := by
  unfold pipeline
  have e3 : ∀ s a b y, ((P₃ X s a b).map (f s)) y ≤
      ENNReal.ofReal (Real.exp ε₃) * ((P₃ X' s a b).map (f s)) y :=
    fun s a b y => MaxCut.map_apply_le (h₃ hX s a b) (f s) y
  have e2 : ∀ s a y, ((P₂ X s a).bind fun b => (P₃ X s a b).map (f s)) y ≤
      ENNReal.ofReal (Real.exp ε₂) * ENNReal.ofReal (Real.exp ε₃) *
        ((P₂ X' s a).bind fun b => (P₃ X' s a b).map (f s)) y :=
    fun s a y => MaxCut.bind_apply_le (h₂ hX s a) (fun b y => e3 s a b y) y
  have e1 : ∀ s y, ((P₁ X s).bind fun a => (P₂ X s a).bind fun b => (P₃ X s a b).map (f s)) y ≤
      ENNReal.ofReal (Real.exp ε₁) * (ENNReal.ofReal (Real.exp ε₂) *
        ENNReal.ofReal (Real.exp ε₃)) *
        ((P₁ X' s).bind fun a => (P₂ X' s a).bind fun b => (P₃ X' s a b).map (f s)) y :=
    fun s y => MaxCut.bind_apply_le (h₁ hX s) (fun a y => e2 s a y) y
  have e0 := MaxCut.bind_apply_le (p := P₀) (p' := P₀) (c := 1)
    (fun s => by rw [one_mul]) (fun s y => e1 s y) o
  rw [one_mul] at e0
  refine e0.trans (le_of_eq ?_)
  rw [MaxCut.ofReal_exp_add, MaxCut.ofReal_exp_add]
  ring

/-- **The pipeline is pure `(ε₁ + ε₂ + ε₃)`-differentially private.** -/
theorem pipeline_dp {Adj : D → D → Prop} {P₀ : PMF α} {P₁ : D → α → PMF β}
    {P₂ : D → α → β → PMF γ} {P₃ : D → α → β → γ → PMF δ} {f : α → δ → ω}
    {ε₁ ε₂ ε₃ : ℝ}
    (h₁ : ∀ ⦃X X'⦄, Adj X X' → ∀ s a, P₁ X s a ≤ ENNReal.ofReal (Real.exp ε₁) * P₁ X' s a)
    (h₂ : ∀ ⦃X X'⦄, Adj X X' → ∀ s a b,
      P₂ X s a b ≤ ENNReal.ofReal (Real.exp ε₂) * P₂ X' s a b)
    (h₃ : ∀ ⦃X X'⦄, Adj X X' → ∀ s a b c,
      P₃ X s a b c ≤ ENNReal.ofReal (Real.exp ε₃) * P₃ X' s a b c) :
    Cslib.Privacy.DifferentiallyPrivate Adj (pipeline P₀ P₁ P₂ P₃ f) (ε₁ + ε₂ + ε₃) 0 :=
  (Cslib.Privacy.DifferentiallyPrivate.iff_apply_le).2 fun _ _ hX o =>
    pipeline_apply_le h₁ h₂ h₃ hX o

/-- A data set mapped through a map that sends adjacent sets to adjacent or equal ones keeps
privacy (the per-record normalization: `ℓ∞` zeroing, padding/truncation). -/
theorem dp_comp_of_adj {D' : Type*} {Adj : D → D → Prop} {Adj' : D' → D' → Prop}
    {M : D' → PMF ω} {ε : ℝ} (hε : 0 ≤ ε) (hM : Cslib.Privacy.DifferentiallyPrivate Adj' M ε 0)
    (g : D → D') (hg : ∀ ⦃X X'⦄, Adj X X' → Adj' (g X) (g X') ∨ g X = g X') :
    Cslib.Privacy.DifferentiallyPrivate Adj (M ∘ g) ε 0 := by
  intro X X' hX S
  rcases hg hX with h | h
  · exact hM h S
  · simp only [Function.comp_apply, h, add_zero]
    calc (M (g X')).toOuterMeasure S = 1 * (M (g X')).toOuterMeasure S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * (M (g X')).toOuterMeasure S := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)

end SparseMean.Assembly
