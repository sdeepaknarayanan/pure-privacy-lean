import Solutions.KSCachedWalk
import Solutions.KSFiniteSources
import Solutions.KSRoundingProbability
import Solutions.KSBoundaryVolume

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

/-!
# Finite simulation of the cached walk (Lemma A.33)

Submitted paper #1694, "Pure privacy for structured problems in polynomial time", Appendix A,
Lemma A.33 (Finite simulation of the cached walk), printed p.244 (proof pp.244–245), with the
rounding probabilities (A.46) and the bound (A.47); the boundary set-up is that of Lemma A.32 and
(A.45), printed p.243.

## Notation

* `R` is the support radius, `ℓ` the proposal radius, `h` the mesh of the cache key
  `κ(y) = (round (yᵢ/h))ᵢ` (`cacheKey`), `N` the number of lazy steps and `ϑ` the per-call
  tolerance; `E = (N+1)ϑ`. The rounding scale `M` of (A.46) is called `Mr`, to keep it apart from
  the support radius `R`: `pᵢ(y) = (1 + clip(√n yᵢ / Mr))/2` (`roundProb`).
* The cached field is an ARBITRARY function `a : (Fin n → ℤ) → ℝ`. The walk weight is
  `fieldWeight a h R = 1_{B(0,R)} · exp(a ∘ κ)`. No boundedness, accuracy, log-concavity or RIP
  assumption on the field is used anywhere (the case of a failed sketch is included).
* Ideal law: `(stepLaw P (ballLaw R) N).bind (roundKernel Mr)` for any kernel `P` with
  `P x = stepMeasure (fieldWeight a h R) R ℓ x`; `roundKernel Mr y` is the paper's rounding kernel
  `KS1694Rounding.sourceLaw (1/(2Mr)) y` (`roundKernel_eq_sourceLaw`).
* Finite law: `(iterLaw Q (μ₀.map Û₀) N).bind ρ` where `Q y` is the law of `finiteStep` (exact
  support test, acceptance coin `v ≤ coinProb (κ y) (κ ŷ')`) and `ρ y = coinLaw (rProb y)`
  (independent rounding coins). Both walks use the same randomness `(b, ω, v)`: lazy bit, source
  draw, coin uniform (`stepSrc`).

## Hypotheses of the core theorem

They are exactly the conclusions of Lemmas A.30–A.32 (`lemmaA33` discharges A.31 and A.32):
* A.31: `μ₀.map U₀ = ballUniform n R`, `μ₀ {ϑ < ‖Û₀ − U₀‖} ≤ ϑ`; `μ.map U = ballUniform n ℓ`,
  `μ {ϑ < ‖Û − U‖} ≤ ϑ`;
* A.30: `|min{1, exp(a g' − a g)} − coinProb g g'| ≤ 2ϑ`, `|pᵢ(y) − rProb y i| ≤ ϑ`;
* A.32 at radius `E`: off `Bd`, points within `E` have the same key and support decision; the
  start and every proposal from a point of `B(0,R)` hit `Bd` with probability `≤ E𝓑`.
Besides these, only measurability of the source maps and of `Bd` is assumed.

## Main results

* `stepMeasure_eq_map`: random-mapping representation of the lazy Metropolis step.
* Generic coupling: `iterLaw_map_fst`, `iterLaw_map_snd`, `iterLaw_compl_le` (adaptive bad-event
  bound), `bind_fst_le`, `bind_snd_le`.
* Rounding coupling: `coinLaw_le`, `sum_roundProb_sub_le`, `coinLaw_round_le`
  (`n E/(2Mr) + nϑ`).
* `lemmaA33_core`: the bound (A.47), `ϑ((N+1)²𝓑 + 3N + 1 + n + n(N+1)/(2Mr))`, on every label set.
* `lemmaA33_average`: the same bound after averaging over any law of fields.
* Finite bits: `finiteStep_map_eq_tape`, `finiteBallStep_tape` (the finite step is a function of a
  fair bit, the A.31 tape and a uniform `8c`-bit integer) and `coinLaw_dyadic`.
* `lemmaA33`: the instantiation with the sources of Lemma A.31 and the bound of Lemma A.32.

## Not covered

Bit-operation and fair-bit counts, the rational interval evaluations behind the coin evaluators,
the equivalence of lazy and preassigned cache tapes, and the choice of `k`.
-/

namespace PurePrivacy1694.KSWalkSim

open PurePrivacy1694.Cited PurePrivacy1694.BallWalk

noncomputable section

/-! ## Generic kernels, iterates and couplings -/

section Generic

variable {X Y Z S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace S]

/-- The law after `m` steps of a kernel `K` started from `μ` (`stepLaw` on a general space). -/
def iterLaw (K : Kernel Z Z) (μ : Measure Z) (m : ℕ) : Measure Z :=
  (fun ν : Measure Z => ν.bind K)^[m] μ

/-- The iterate after `m + 1` steps is one more step after `m` steps. -/
theorem iterLaw_succ (K : Kernel Z Z) (μ : Measure Z) (m : ℕ) :
    iterLaw K μ (m + 1) = (iterLaw K μ m).bind K := by
  simp only [iterLaw]
  rw [Function.iterate_succ_apply']

/-- `stepLaw` is `iterLaw` on `ℝⁿ`. -/
theorem stepLaw_eq_iterLaw {d : ℕ} (P : Kernel (E d) (E d)) (σ : Measure (E d)) (m : ℕ) :
    stepLaw P σ m = iterLaw P σ m := rfl

private lemma bind_isProbability (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X Y)
    [IsMarkovKernel K] : IsProbabilityMeasure (μ.bind K) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]
  simp [measure_univ]

/-- Iterates of a Markov kernel from a probability law are probability laws. -/
instance iterLaw_isProbability (K : Kernel Z Z) [IsMarkovKernel K] (μ : Measure Z)
    [IsProbabilityMeasure μ] (m : ℕ) : IsProbabilityMeasure (iterLaw K μ m) := by
  induction m with
  | zero => simpa [iterLaw] using ‹IsProbabilityMeasure μ›
  | succ m ih =>
    rw [iterLaw_succ]
    exact bind_isProbability _ _

private lemma bind_map_fst (ρ : Measure (X × Y)) (K : Kernel (X × Y) (X × Y)) (P : Kernel X X)
    (hK : ∀ z, (K z).map Prod.fst = P z.1) :
    (ρ.bind K).map Prod.fst = (ρ.map Prod.fst).bind P := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    Measure.bind_apply (measurable_fst hs) K.measurable.aemeasurable,
    Measure.bind_apply hs P.measurable.aemeasurable,
    lintegral_map (Kernel.measurable_coe P hs) measurable_fst]
  refine lintegral_congr fun z => ?_
  rw [← Measure.map_apply measurable_fst hs, hK z]

private lemma bind_map_snd (ρ : Measure (X × Y)) (K : Kernel (X × Y) (X × Y)) (Q : Kernel Y Y)
    (hK : ∀ z, (K z).map Prod.snd = Q z.2) :
    (ρ.bind K).map Prod.snd = (ρ.map Prod.snd).bind Q := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs,
    Measure.bind_apply (measurable_snd hs) K.measurable.aemeasurable,
    Measure.bind_apply hs Q.measurable.aemeasurable,
    lintegral_map (Kernel.measurable_coe Q hs) measurable_snd]
  refine lintegral_congr fun z => ?_
  rw [← Measure.map_apply measurable_snd hs, hK z]

/-- Coupling of iterates: if the kernel `K` on pairs has marginals `P x` and `Q y` at `(x, y)`,
the first marginal of its iterates from `π` is the iterate of `P` from the first marginal of `π`. -/
theorem iterLaw_map_fst (K : Kernel (X × Y) (X × Y)) (P : Kernel X X)
    (hK : ∀ z, (K z).map Prod.fst = P z.1) (π : Measure (X × Y)) (m : ℕ) :
    (iterLaw K π m).map Prod.fst = iterLaw P (π.map Prod.fst) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterLaw_succ, iterLaw_succ, bind_map_fst _ K P hK, ih]

/-- Coupling of iterates, second marginal. -/
theorem iterLaw_map_snd (K : Kernel (X × Y) (X × Y)) (Q : Kernel Y Y)
    (hK : ∀ z, (K z).map Prod.snd = Q z.2) (π : Measure (X × Y)) (m : ℕ) :
    (iterLaw K π m).map Prod.snd = iterLaw Q (π.map Prod.snd) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterLaw_succ, iterLaw_succ, bind_map_snd _ K Q hK, ih]

/-- Adaptive bad-event bound: if from every state of `G j` one step leaves `G (j+1)` with
probability at most `δ j`, then after `m` steps the mass outside `G m` is at most
`π (G 0)ᶜ + ∑_{j<m} δ j`. -/
theorem iterLaw_compl_le (K : Kernel Z Z) [IsMarkovKernel K] (π : Measure Z)
    [IsProbabilityMeasure π] (G : ℕ → Set Z) (hG : ∀ j, MeasurableSet (G j)) (δ : ℕ → ℝ≥0∞)
    (m : ℕ) (hstep : ∀ j < m, ∀ z ∈ G j, K z (G (j + 1))ᶜ ≤ δ j) :
    iterLaw K π m (G m)ᶜ ≤ π (G 0)ᶜ + ∑ j ∈ Finset.range m, δ j := by
  induction m with
  | zero => simp [iterLaw]
  | succ m ih =>
    have ih' := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    rw [iterLaw_succ, Measure.bind_apply (hG (m + 1)).compl K.measurable.aemeasurable,
      Finset.sum_range_succ]
    calc ∫⁻ z, K z (G (m + 1))ᶜ ∂iterLaw K π m
        ≤ ∫⁻ z, (δ m + (G m)ᶜ.indicator 1 z) ∂iterLaw K π m := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ G m
          · exact (hstep m (Nat.lt_succ_self m) z hz).trans le_self_add
          · rw [Set.indicator_of_mem (Set.mem_compl hz), Pi.one_apply]
            exact prob_le_one.trans le_add_self
      _ = δ m + iterLaw K π m (G m)ᶜ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one (hG m).compl]
      _ ≤ π (G 0)ᶜ + (∑ j ∈ Finset.range m, δ j + δ m) := by
          rw [add_comm (δ m), ← add_assoc]
          gcongr

/-- Final comparison through a coupling: if the post-processing kernels differ by at most `ε`
on the good set `G`, the two post-processed marginals differ by at most `ε + π Gᶜ`. -/
theorem bind_fst_le (π : Measure (X × Y)) [IsProbabilityMeasure π] (ρ : Kernel X Z)
    (ρ' : Kernel Y Z) [IsMarkovKernel ρ] (G : Set (X × Y)) (hG : MeasurableSet G) {s : Set Z}
    (hs : MeasurableSet s) (ε : ℝ≥0∞) (h : ∀ z ∈ G, ρ z.1 s ≤ ρ' z.2 s + ε) :
    (π.map Prod.fst).bind ρ s ≤ (π.map Prod.snd).bind ρ' s + (ε + π Gᶜ) := by
  rw [Measure.bind_apply hs ρ.measurable.aemeasurable,
    Measure.bind_apply hs ρ'.measurable.aemeasurable,
    lintegral_map (ρ.measurable_coe hs) measurable_fst,
    lintegral_map (ρ'.measurable_coe hs) measurable_snd]
  calc ∫⁻ z, ρ z.1 s ∂π ≤ ∫⁻ z, (ρ' z.2 s + (ε + Gᶜ.indicator 1 z)) ∂π := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ G
        · exact (h z hz).trans (add_le_add le_rfl le_self_add)
        · rw [Set.indicator_of_mem (Set.mem_compl hz), Pi.one_apply]
          exact prob_le_one.trans (le_add_left le_add_self)
    _ = ∫⁻ z, ρ' z.2 s ∂π + (ε + π Gᶜ) := by
        rw [lintegral_add_left (f := fun z : X × Y => ρ' z.2 s)
          ((ρ'.measurable_coe hs).comp measurable_snd),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hG.compl]

/-- Final comparison through a coupling, with the roles of the two marginals exchanged. -/
theorem bind_snd_le (π : Measure (X × Y)) [IsProbabilityMeasure π] (ρ : Kernel X Z)
    (ρ' : Kernel Y Z) [IsMarkovKernel ρ'] (G : Set (X × Y)) (hG : MeasurableSet G) {s : Set Z}
    (hs : MeasurableSet s) (ε : ℝ≥0∞) (h : ∀ z ∈ G, ρ' z.2 s ≤ ρ z.1 s + ε) :
    (π.map Prod.snd).bind ρ' s ≤ (π.map Prod.fst).bind ρ s + (ε + π Gᶜ) := by
  rw [Measure.bind_apply hs ρ.measurable.aemeasurable,
    Measure.bind_apply hs ρ'.measurable.aemeasurable,
    lintegral_map (ρ.measurable_coe hs) measurable_fst,
    lintegral_map (ρ'.measurable_coe hs) measurable_snd]
  calc ∫⁻ z, ρ' z.2 s ∂π ≤ ∫⁻ z, (ρ z.1 s + (ε + Gᶜ.indicator 1 z)) ∂π := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ G
        · exact (h z hz).trans (add_le_add le_rfl le_self_add)
        · rw [Set.indicator_of_mem (Set.mem_compl hz), Pi.one_apply]
          exact prob_le_one.trans (le_add_left le_add_self)
    _ = ∫⁻ z, ρ z.1 s ∂π + (ε + π Gᶜ) := by
        rw [lintegral_add_left (f := fun z : X × Y => ρ z.1 s)
            ((ρ.measurable_coe hs).comp measurable_fst),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hG.compl]

private lemma abs_toReal_sub_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    (h1 : a ≤ b + ENNReal.ofReal t) (h2 : b ≤ a + ENNReal.ofReal t) :
    |a.toReal - b.toReal| ≤ t := by
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h1
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e2
  rw [abs_le]
  constructor <;> linarith

/-- The kernel `x ↦ law of F x s` for `s ∼ σ` (random-mapping representation). -/
def mapKernel (σ : Measure S) [SFinite σ] (F : X → S → Y)
    (hF : Measurable (Function.uncurry F)) : Kernel X Y where
  toFun x := σ.map (F x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hx : ∀ x, Measurable (F x) := fun x => hF.comp measurable_prodMk_left
    simp_rw [Measure.map_apply (hx _) hB]
    exact measurable_measure_prodMk_left (hF hB)

/-- The value of `mapKernel` at `x` is the law of `F x`. -/
theorem mapKernel_apply (σ : Measure S) [SFinite σ] (F : X → S → Y)
    (hF : Measurable (Function.uncurry F)) (x : X) : mapKernel σ F hF x = σ.map (F x) := rfl

/-- `mapKernel` of a probability law is a Markov kernel. -/
instance mapKernel_isMarkov (σ : Measure S) [IsProbabilityMeasure σ] (F : X → S → Y)
    (hF : Measurable (Function.uncurry F)) : IsMarkovKernel (mapKernel σ F hF) :=
  ⟨fun _ => Measure.isProbabilityMeasure_map (hF.comp measurable_prodMk_left).aemeasurable⟩

end Generic

/-! ## Coins driven by a uniform variable on `(0,1]` -/

section Coins

open PurePrivacy1694.KSFinite

/-- The set of `v` on which the coins `v ≤ p` and `v ≤ q` disagree lies in `(min p q, max p q]`. -/
private lemma mismatch_subset (p q : ℝ) :
    {v : ℝ | ¬((v ≤ p) ↔ (v ≤ q))} ⊆ Set.Ioc (min p q) (max p q) := by
  intro v hv
  have hv' : ¬((v ≤ p) ↔ (v ≤ q)) := hv
  rw [Set.mem_Ioc, min_lt_iff, le_max_iff]
  by_cases h1 : v ≤ p <;> by_cases h2 : v ≤ q
  · exact absurd ⟨fun _ => h2, fun _ => h1⟩ hv'
  · exact ⟨Or.inr (lt_of_not_ge h2), Or.inl h1⟩
  · exact ⟨Or.inl (lt_of_not_ge h1), Or.inr h2⟩
  · exact absurd ⟨fun h => absurd h h1, fun h => absurd h h2⟩ hv'

/-- The coins `v ≤ p` and `v ≤ q` for `v ∼ Unif(0,1]` disagree with probability at most
`|p - q|`. -/
theorem unitUniform_mismatch_le (p q : ℝ) :
    unitUniform {v : ℝ | ¬((v ≤ p) ↔ (v ≤ q))} ≤ ENNReal.ofReal |p - q| := by
  calc unitUniform {v : ℝ | ¬((v ≤ p) ↔ (v ≤ q))}
      ≤ volume {v : ℝ | ¬((v ≤ p) ↔ (v ≤ q))} := Measure.restrict_le_self _
    _ ≤ volume (Set.Ioc (min p q) (max p q)) := measure_mono (mismatch_subset p q)
    _ = ENNReal.ofReal |p - q| := by
        rw [Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm]

end Coins

/-! ## Independent label coins and the rounding kernel (A.46) -/

section Rounding

open PurePrivacy1694.KSFinite

variable {n : ℕ}

/-- The law of `n` independent uniform variables on `(0,1]`, the sources of the label coins. -/
def coinSrc (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => unitUniform

/-- The coin sources form a probability law. -/
instance coinSrc_isProbability : IsProbabilityMeasure (coinSrc n) := by
  unfold coinSrc; infer_instance

/-- The labels `ωᵢ = 1[vᵢ ≤ pᵢ]` read off the coin sources `v`. -/
def coinLabels (p v : Fin n → ℝ) : Fin n → Bool := fun i => decide (v i ≤ p i)

private lemma measurable_coinLabels {α : Type*} [MeasurableSpace α] {f g : α → Fin n → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => coinLabels (f a) (g a) := by
  refine measurable_pi_lambda _ fun i => measurable_to_bool ?_
  have : (fun a => coinLabels (f a) (g a) i) ⁻¹' {true} = {a | g a i ≤ f a i} := by
    ext a; simp [coinLabels]
  rw [this]
  exact measurableSet_le ((measurable_pi_apply i).comp hg) ((measurable_pi_apply i).comp hf)

/-- Independent coins, coordinate `i` showing `true` with probability `pᵢ` (clipped to `[0,1]`). -/
def coinLaw (p : Fin n → ℝ) : Measure (Fin n → Bool) := (coinSrc n).map (coinLabels p)

/-- Independent coins form a probability law. -/
instance coinLaw_isProbability (p : Fin n → ℝ) : IsProbabilityMeasure (coinLaw p) :=
  Measure.isProbabilityMeasure_map
    (measurable_coinLabels (f := fun _ : Fin n → ℝ => p) measurable_const measurable_id).aemeasurable

/-- Coupling of independent coins: changing the probabilities from `p` to `q` changes the
probability of every label set by at most `∑ᵢ |pᵢ - qᵢ|`. -/
theorem coinLaw_le (p q : Fin n → ℝ) (A : Set (Fin n → Bool)) :
    coinLaw p A ≤ coinLaw q A + ENNReal.ofReal (∑ i, |p i - q i|) := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hp : Measurable (coinLabels p) :=
    measurable_coinLabels (f := fun _ : Fin n → ℝ => p) measurable_const measurable_id
  have hq : Measurable (coinLabels q) :=
    measurable_coinLabels (f := fun _ : Fin n → ℝ => q) measurable_const measurable_id
  rw [coinLaw, coinLaw, Measure.map_apply hp hA, Measure.map_apply hq hA]
  set D : Fin n → Set (Fin n → ℝ) := fun i => {v | ¬((v i ≤ p i) ↔ (v i ≤ q i))}
  have hsub : coinLabels p ⁻¹' A ⊆ coinLabels q ⁻¹' A ∪ ⋃ i, D i := by
    intro v hv
    by_cases heq : coinLabels p v = coinLabels q v
    · left
      show coinLabels q v ∈ A
      rw [← heq]
      exact hv
    · right
      obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      show ¬((v i ≤ p i) ↔ (v i ≤ q i))
      intro hiff
      apply hi
      show decide (v i ≤ p i) = decide (v i ≤ q i)
      exact decide_eq_decide.mpr hiff
  have hD : ∀ i, coinSrc n (D i) ≤ ENNReal.ofReal |p i - q i| := by
    intro i
    have hmap : (coinSrc n).map (fun v => v i) = unitUniform :=
      (measurePreserving_eval (fun _ : Fin n => unitUniform) i).map_eq
    calc coinSrc n (D i) = coinSrc n ((fun v : Fin n → ℝ => v i) ⁻¹'
          {t : ℝ | ¬((t ≤ p i) ↔ (t ≤ q i))}) := rfl
      _ ≤ (coinSrc n).map (fun v => v i) {t : ℝ | ¬((t ≤ p i) ↔ (t ≤ q i))} :=
          Measure.le_map_apply (measurable_pi_apply i).aemeasurable _
      _ = unitUniform {t : ℝ | ¬((t ≤ p i) ↔ (t ≤ q i))} := by rw [hmap]
      _ ≤ _ := unitUniform_mismatch_le (p i) (q i)
  calc coinSrc n (coinLabels p ⁻¹' A)
      ≤ coinSrc n (coinLabels q ⁻¹' A ∪ ⋃ i, D i) := measure_mono hsub
    _ ≤ coinSrc n (coinLabels q ⁻¹' A) + coinSrc n (⋃ i, D i) := measure_union_le _ _
    _ ≤ coinSrc n (coinLabels q ⁻¹' A) + ∑ i, ENNReal.ofReal |p i - q i| := by
        gcongr
        exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hD i)
    _ = _ := by rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]

/-- The rounding probabilities (A.46), `pᵢ(y) = (1 + clip(√n yᵢ / Mr))/2`; here `Mr` is the
rounding scale `M` of the paper (not the support radius `R`). -/
def roundProb (Mr : ℝ) (y : E n) (i : Fin n) : ℝ :=
  (1 + KS1694Rounding.clip (Real.sqrt n * y i / Mr)) / 2

private lemma measurable_coord (i : Fin n) : Measurable (fun x : E n => x i) :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)

private lemma measurable_clip : Measurable KS1694Rounding.clip := by
  unfold KS1694Rounding.clip
  exact measurable_const.max (measurable_const.min measurable_id)

private lemma measurable_roundProb (Mr : ℝ) : Measurable (roundProb (n := n) Mr) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold roundProb
  exact ((measurable_const.add (measurable_clip.comp
    ((measurable_const.mul (measurable_coord i)).div_const _))).div_const _)

/-- `clip` is `1`-Lipschitz. -/
theorem clip_sub_le (u v : ℝ) :
    |KS1694Rounding.clip u - KS1694Rounding.clip v| ≤ |u - v| := by
  unfold KS1694Rounding.clip
  have h1 : |min 1 u - min 1 v| ≤ |u - v| := by
    have := abs_min_sub_min_le_max (1 : ℝ) u 1 v
    rw [sub_self, abs_zero] at this
    exact this.trans (max_le (abs_nonneg _) le_rfl)
  have h2 : |max (-1) (min 1 u) - max (-1) (min 1 v)| ≤ |min 1 u - min 1 v| := by
    have := abs_max_sub_max_le_max (-1 : ℝ) (min 1 u) (-1) (min 1 v)
    rw [sub_self, abs_zero] at this
    exact this.trans (max_le (abs_nonneg _) le_rfl)
  exact h2.trans h1

/-- `‖x‖₁ ≤ √n ‖x‖₂` on `ℝⁿ`. -/
theorem sum_abs_le_sqrt_mul_norm (x : E n) : ∑ i, |x i| ≤ Real.sqrt n * ‖x‖ := by
  have hsq : (∑ i, |x i|) ^ 2 ≤ n * ‖x‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => |x i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
    rw [EuclideanSpace.real_norm_sq_eq]
    exact h
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  calc ∑ i, |x i| = Real.sqrt ((∑ i, |x i|) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (n * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt n * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg x)]

/-- Lipschitz bound for the rounding probabilities:
`∑ᵢ |pᵢ(y) - pᵢ(y')| ≤ (√n/(2Mr)) ‖y - y'‖₁ ≤ (n/(2Mr)) ‖y - y'‖₂`. -/
theorem sum_roundProb_sub_le {Mr : ℝ} (hMr : 0 < Mr) (y y' : E n) :
    ∑ i, |roundProb Mr y i - roundProb Mr y' i| ≤ n / (2 * Mr) * ‖y - y'‖ := by
  have hterm : ∀ i, |roundProb Mr y i - roundProb Mr y' i| ≤
      Real.sqrt n / (2 * Mr) * |(y - y') i| := by
    intro i
    unfold roundProb
    have hc := clip_sub_le (Real.sqrt n * y i / Mr) (Real.sqrt n * y' i / Mr)
    have he : Real.sqrt n * y i / Mr - Real.sqrt n * y' i / Mr =
        Real.sqrt n / Mr * (y - y') i := by
      rw [PiLp.sub_apply]; field_simp
    rw [he, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hMr.le)] at hc
    rw [show (1 + KS1694Rounding.clip (Real.sqrt n * y i / Mr)) / 2 -
        (1 + KS1694Rounding.clip (Real.sqrt n * y' i / Mr)) / 2 =
        (KS1694Rounding.clip (Real.sqrt n * y i / Mr) -
          KS1694Rounding.clip (Real.sqrt n * y' i / Mr)) / 2 by ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc _ ≤ Real.sqrt n / Mr * |(y - y') i| / 2 := by gcongr
      _ = _ := by field_simp
  calc ∑ i, |roundProb Mr y i - roundProb Mr y' i|
      ≤ ∑ i, Real.sqrt n / (2 * Mr) * |(y - y') i| := Finset.sum_le_sum fun i _ => hterm i
    _ = Real.sqrt n / (2 * Mr) * ∑ i, |(y - y') i| := by rw [Finset.mul_sum]
    _ ≤ Real.sqrt n / (2 * Mr) * (Real.sqrt n * ‖y - y'‖) := by
        gcongr
        exact sum_abs_le_sqrt_mul_norm _
    _ = n / (2 * Mr) * ‖y - y'‖ := by
        rw [← mul_assoc, div_mul_eq_mul_div, mul_comm (Real.sqrt n) (Real.sqrt n),
          Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Rounding coupling: for `‖y - ŷ‖ ≤ Erad`, the ideal rounding law at `y` and independent
coins at `ŷ` whose probabilities are within `ϑ` of `pᵢ(ŷ)` differ by at most
`n Erad/(2Mr) + n ϑ` on every label set. -/
theorem coinLaw_round_le {Mr ϑ Erad : ℝ} (hMr : 0 < Mr) (pr : Fin n → ℝ) {y yh : E n}
    (hpr : ∀ i, |roundProb Mr yh i - pr i| ≤ ϑ) (hyy : ‖y - yh‖ ≤ Erad)
    (A : Set (Fin n → Bool)) :
    coinLaw (roundProb Mr y) A ≤
        coinLaw pr A + ENNReal.ofReal (n * Erad / (2 * Mr) + n * ϑ) ∧
      coinLaw pr A ≤
        coinLaw (roundProb Mr y) A + ENNReal.ofReal (n * Erad / (2 * Mr) + n * ϑ) := by
  have hsum : ∑ i, |roundProb Mr y i - pr i| ≤ n * Erad / (2 * Mr) + n * ϑ := by
    calc ∑ i, |roundProb Mr y i - pr i|
        ≤ ∑ i, (|roundProb Mr y i - roundProb Mr yh i| + |roundProb Mr yh i - pr i|) :=
          Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
      _ = ∑ i, |roundProb Mr y i - roundProb Mr yh i| + ∑ i, |roundProb Mr yh i - pr i| :=
          Finset.sum_add_distrib
      _ ≤ n / (2 * Mr) * ‖y - yh‖ + ∑ _i : Fin n, ϑ := by
          gcongr with i
          · exact sum_roundProb_sub_le hMr y yh
          · exact hpr i
      _ ≤ n / (2 * Mr) * Erad + n * ϑ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
      _ = n * Erad / (2 * Mr) + n * ϑ := by ring
  constructor
  · exact (coinLaw_le _ _ A).trans (by gcongr)
  · refine (coinLaw_le pr (roundProb Mr y) A).trans ?_
    gcongr
    calc ∑ i, |pr i - roundProb Mr y i| = ∑ i, |roundProb Mr y i - pr i| := by
          simp_rw [abs_sub_comm]
      _ ≤ _ := hsum

/-- The paper's rounding kernel (8.34) with the probabilities (A.46) is
`KS1694Rounding.sourceLaw (1/(2Mr))`; `true` is the label `+1`. -/
theorem coinLaw_roundProb_eq_sourceLaw {Mr : ℝ} (hMr : 0 < Mr) (y : E n) :
    coinLaw (roundProb Mr y) = KS1694Rounding.sourceLaw (1 / (2 * Mr)) y := by
  have hmeas : ∀ i, Measurable (fun t : ℝ => decide (t ≤ roundProb Mr y i)) := fun i =>
    measurable_to_bool (by
      have : (fun t : ℝ => decide (t ≤ roundProb Mr y i)) ⁻¹' {true} = Set.Iic (roundProb Mr y i) := by
        ext t; simp
      rw [this]; exact measurableSet_Iic)
  rw [coinLaw, coinSrc]
  show (Measure.pi fun _ : Fin n => unitUniform).map
    (fun v i => decide (v i ≤ roundProb Mr y i)) = _
  rw [Measure.pi_map_pi (fun i => (hmeas i).aemeasurable)]
  unfold KS1694Rounding.sourceLaw KS1694Rounding.clippedLaw KS1694Rounding.roundingLaw
  congr 1
  funext i
  unfold KS1694Rounding.coordinateLaw
  have hb : KS1694Rounding.biases (1 / (2 * Mr)) (fun i => Real.sqrt n * y i) i =
      KS1694Rounding.clip (Real.sqrt n * y i / Mr) := by
    unfold KS1694Rounding.biases
    congr 1
    field_simp
  have hp : roundProb Mr y i ∈ Set.Icc (0 : ℝ) 1 := by
    have := KS1694Rounding.clip_mem_Icc (Real.sqrt n * y i / Mr)
    unfold roundProb
    constructor <;> linarith [this.1, this.2]
  apply Measure.ext_iff_singleton.mpr
  intro b
  rw [Measure.map_apply (hmeas i) (measurableSet_singleton b),
    bernoulliMeasure_apply _ (measurableSet_singleton b)]
  simp only [KS1694Rounding.biasProbability, hb]
  have hIoc : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → unitUniform (Set.Iic c) = ENNReal.ofReal c := by
    intro c hc0 hc1
    rw [unitUniform, Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioc_of_le hc1,
      Real.volume_Ioc, sub_zero]
  cases b
  · have hpre : (fun t : ℝ => decide (t ≤ roundProb Mr y i)) ⁻¹' {false} =
        (Set.Iic (roundProb Mr y i))ᶜ := by
      ext t; simp
    rw [hpre, prob_compl_eq_one_sub measurableSet_Iic, hIoc _ hp.1 hp.2]
    simp only [Set.mem_singleton_iff, Bool.true_eq_false, if_false, if_true]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp.1]
    simp [unitInterval.symm, roundProb, ENNReal.ofReal]
    apply NNReal.eq
    rw [unitInterval.coe_toNNReal, Real.coe_toNNReal _ (by unfold roundProb at hp; linarith [hp.2])]
    try rfl
  · have hpre : (fun t : ℝ => decide (t ≤ roundProb Mr y i)) ⁻¹' {true} =
        Set.Iic (roundProb Mr y i) := by
      ext t; simp
    rw [hpre, hIoc _ hp.1 hp.2]
    simp only [Set.mem_singleton_iff, Bool.false_eq_true, if_false, if_true]
    simp [roundProb, ENNReal.ofReal]
    apply NNReal.eq
    rw [unitInterval.coe_toNNReal, Real.coe_toNNReal _ (by unfold roundProb at hp; linarith [hp.1])]
    try rfl

/-- The ideal rounding kernel `y ↦ ⊗ᵢ Bernoulli(pᵢ(y))` of (A.46). -/
def roundKernel (Mr : ℝ) : Kernel (E n) (Fin n → Bool) :=
  mapKernel (coinSrc n) (fun y v => coinLabels (roundProb Mr y) v)
    (measurable_coinLabels (f := fun p : E n × (Fin n → ℝ) => roundProb Mr p.1)
      (g := fun p => p.2) ((measurable_roundProb Mr).comp measurable_fst) measurable_snd)

/-- The value of the ideal rounding kernel at `y`. -/
theorem roundKernel_apply (Mr : ℝ) (y : E n) : roundKernel Mr y = coinLaw (roundProb Mr y) := rfl

/-- The ideal rounding kernel is a Markov kernel. -/
instance roundKernel_isMarkov (Mr : ℝ) : IsMarkovKernel (roundKernel (n := n) Mr) :=
  mapKernel_isMarkov _ _ _

/-- The ideal rounding kernel is the paper's kernel (8.34), `KS1694Rounding.sourceLaw (1/(2Mr))`. -/
theorem roundKernel_eq_sourceLaw {Mr : ℝ} (hMr : 0 < Mr) (y : E n) :
    roundKernel Mr y = KS1694Rounding.sourceLaw (1 / (2 * Mr)) y :=
  coinLaw_roundProb_eq_sourceLaw hMr y

/-- A kernel `y ↦ coinLaw (rProb y)` exists whenever the evaluated rounding probabilities are
measurable. -/
theorem exists_coinKernel {rProb : E n → Fin n → ℝ} (hr : Measurable rProb) :
    ∃ ρ : Kernel (E n) (Fin n → Bool), IsMarkovKernel ρ ∧ ∀ y, ρ y = coinLaw (rProb y) :=
  ⟨mapKernel (coinSrc n) (fun y v => coinLabels (rProb y) v)
    (measurable_coinLabels (f := fun p : E n × (Fin n → ℝ) => rProb p.1)
      (g := fun p => p.2) (hr.comp measurable_fst) measurable_snd), mapKernel_isMarkov _ _ _,
    fun _ => rfl⟩

end Rounding

/-! ## The ideal and the finite step -/

section Walk

open PurePrivacy1694.KSFinite

variable {n : ℕ}

/-- The cache key `κ(y)`: in each coordinate, the index `round (yᵢ / h)` of the nearest multiple
of the mesh `h` (Mathlib's `round`, ties rounded up). -/
def cacheKey (h : ℝ) (y : E n) : Fin n → ℤ := fun i => round (y i / h)

/-- The cache key is measurable. -/
theorem measurable_cacheKey (h : ℝ) : Measurable (cacheKey (n := n) h) := by
  refine measurable_pi_lambda _ fun i => ?_
  have : (fun y : E n => cacheKey h y i) = fun y => ⌊y i / h + 1 / 2⌋ := by
    funext y; exact round_eq _
  rw [this]
  exact Int.measurable_floor.comp (((measurable_coord i).div_const h).add_const _)

/-- The walk weight of a cached field `a`: `w(y) = exp(a(κ y))` on `B(0,R)` and `0` outside. -/
def fieldWeight (a : (Fin n → ℤ) → ℝ) (h R : ℝ) : E n → ℝ :=
  (closedBall (0 : E n) R).indicator fun y => Real.exp (a (cacheKey h y))

/-- The weight of every field is measurable. -/
theorem measurable_fieldWeight (a : (Fin n → ℤ) → ℝ) (h R : ℝ) :
    Measurable (fieldWeight a h R) :=
  (Real.measurable_exp.comp ((measurable_of_countable a).comp (measurable_cacheKey h))).indicator
    measurableSet_closedBall

/-- The weight of every field is nonnegative. -/
theorem fieldWeight_nonneg (a : (Fin n → ℤ) → ℝ) (h R : ℝ) (y : E n) :
    0 ≤ fieldWeight a h R y :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y

/-- Between two points of `B(0,R)` the Metropolis acceptance probability of the cached field is
`min {1, exp(a(κ y) - a(κ x))}`. -/
theorem accept_fieldWeight (a : (Fin n → ℤ) → ℝ) (h R : ℝ) {x y : E n}
    (hx : x ∈ closedBall (0 : E n) R) (hy : y ∈ closedBall (0 : E n) R) :
    accept (fieldWeight a h R) R x y = min 1 (Real.exp (a (cacheKey h y) - a (cacheKey h x))) := by
  unfold accept fieldWeight
  rw [if_pos hy, Set.indicator_of_mem hy, Set.indicator_of_mem hx, Real.exp_sub]

private lemma accept_eq_indicator (w : E n → ℝ) (R : ℝ) (x y : E n) :
    accept w R x y = (closedBall (0 : E n) R).indicator (fun y => min 1 (w y / w x)) y := by
  unfold accept
  by_cases hy : y ∈ closedBall (0 : E n) R
  · rw [if_pos hy, Set.indicator_of_mem hy]
  · rw [if_neg hy, Set.indicator_of_notMem hy]

private lemma measurable_accept_comp {α : Type*} [MeasurableSpace α] {w : E n → ℝ} {R : ℝ}
    (hw : Measurable w) {f g : α → E n} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => accept w R (f a) (g a)) := by
  have : (fun a => accept w R (f a) (g a)) =
      (g ⁻¹' closedBall (0 : E n) R).indicator (fun a => min 1 (w (g a) / w (f a))) := by
    funext a
    rw [accept_eq_indicator]
    by_cases ha : g a ∈ closedBall (0 : E n) R
    · rw [Set.indicator_of_mem ha,
        Set.indicator_of_mem (show a ∈ g ⁻¹' closedBall (0 : E n) R from ha)]
    · rw [Set.indicator_of_notMem ha,
        Set.indicator_of_notMem (show a ∉ g ⁻¹' closedBall (0 : E n) R from ha)]
  rw [this]
  exact (measurable_const.min ((hw.comp hg).div (hw.comp hf))).indicator
    (hg measurableSet_closedBall)

private lemma accept_nonneg {w : E n → ℝ} {R : ℝ} (hw : ∀ y, 0 ≤ w y) (x y : E n) :
    0 ≤ accept w R x y := by
  unfold accept
  split_ifs
  · exact le_min zero_le_one (div_nonneg (hw y) (hw x))
  · exact le_rfl

private lemma accept_le_one {w : E n → ℝ} {R : ℝ} (x y : E n) : accept w R x y ≤ 1 := by
  unfold accept
  split_ifs
  · exact min_le_left _ _
  · exact zero_le_one

private lemma accept_of_not_mem {w : E n → ℝ} {R : ℝ} (x : E n) {y : E n}
    (hy : y ∉ closedBall (0 : E n) R) : accept w R x y = 0 := by
  unfold accept
  rw [if_neg hy]

/-- The fair lazy bit. -/
def fairBit : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- The fair bit is a probability law. -/
instance fairBit_isProbability : IsProbabilityMeasure fairBit := by
  constructor
  rw [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma lintegral_fairBit (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂fairBit = 2⁻¹ * g true + 2⁻¹ * g false := by
  rw [fairBit, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    smul_eq_mul, mul_add]

/-- The randomness of one step: the lazy bit, a draw of the proposal source, and an acceptance
coin `v ∼ Unif(0,1]`. -/
def stepSrc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Measure (Bool × Ω × ℝ) :=
  fairBit.prod (μ.prod unitUniform)

/-- The step randomness is a probability law. -/
instance stepSrc_isProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (stepSrc μ) := by
  unfold stepSrc; infer_instance

private lemma stepSrc_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Set (Ω × ℝ)) :
    stepSrc μ (Set.univ ×ˢ C) = (μ.prod unitUniform) C := by
  rw [stepSrc, Measure.prod_prod, measure_univ, one_mul]

private lemma stepSrc_fst {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Set Ω) :
    stepSrc μ {s | s.2.1 ∈ B} = μ B := by
  have : {s : Bool × Ω × ℝ | s.2.1 ∈ B} = Set.univ ×ˢ (B ×ˢ Set.univ) := by
    ext s; simp
  rw [this, stepSrc_prod, Measure.prod_prod, measure_univ, mul_one]

open Classical in
/-- One step of the ideal walk from `x` with randomness `(b, ω, v)`: stay if `b`; otherwise
propose `y' = x + U ω`, reject if `y' ∉ B(0,R)`, and accept if `v ≤ accept w R x y'`. -/
def idealStep (w : E n → ℝ) (R : ℝ) {Ω : Type*} (U : Ω → E n) (x : E n)
    (s : Bool × Ω × ℝ) : E n :=
  if s.1 = true then x
  else if x + U s.2.1 ∈ closedBall (0 : E n) R ∧ s.2.2 ≤ accept w R x (x + U s.2.1)
    then x + U s.2.1 else x

open Classical in
/-- One step of the finite walk from `y` with the same randomness `(b, ω, v)`: stay if `b`;
otherwise propose `ŷ' = y + Û ω`, decide `ŷ' ∈ B(0,R)` exactly, and accept if
`v ≤ coinProb (κ y) (κ ŷ')`, the evaluated acceptance probability of the cache keys. -/
def finiteStep (h R : ℝ) {Ω : Type*} (Uh : Ω → E n)
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (y : E n) (s : Bool × Ω × ℝ) : E n :=
  if s.1 = true then y
  else if y + Uh s.2.1 ∈ closedBall (0 : E n) R ∧
      s.2.2 ≤ coinProb (cacheKey h y) (cacheKey h (y + Uh s.2.1))
    then y + Uh s.2.1 else y

open Classical in
private lemma measurable_idealStep {Ω : Type*} [MeasurableSpace Ω] {w : E n → ℝ}
    (hw : Measurable w) (R : ℝ) {U : Ω → E n} (hU : Measurable U) :
    Measurable (Function.uncurry (idealStep w R U)) := by
  have hy : Measurable fun z : E n × (Bool × Ω × ℝ) => z.1 + U z.2.2.1 := by fun_prop
  have hacc : Measurable fun z : E n × (Bool × Ω × ℝ) => accept w R z.1 (z.1 + U z.2.2.1) :=
    measurable_accept_comp hw measurable_fst hy
  have hv : Measurable fun z : E n × (Bool × Ω × ℝ) => z.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hb : MeasurableSet {z : E n × (Bool × Ω × ℝ) | z.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  have hc : MeasurableSet {z : E n × (Bool × Ω × ℝ) | z.1 + U z.2.2.1 ∈ closedBall (0 : E n) R ∧
      z.2.2.2 ≤ accept w R z.1 (z.1 + U z.2.2.1)} :=
    (hy measurableSet_closedBall).inter (measurableSet_le hv hacc)
  have heq : Function.uncurry (idealStep w R U) = fun z : E n × (Bool × Ω × ℝ) =>
      if z.2.1 = true then z.1 else
        if z.1 + U z.2.2.1 ∈ closedBall (0 : E n) R ∧
          z.2.2.2 ≤ accept w R z.1 (z.1 + U z.2.2.1) then z.1 + U z.2.2.1 else z.1 := rfl
  rw [heq]
  exact Measurable.ite hb measurable_fst (Measurable.ite hc hy measurable_fst)

open Classical in
private lemma measurable_finiteStep {Ω : Type*} [MeasurableSpace Ω] (h R : ℝ) {Uh : Ω → E n}
    (hUh : Measurable Uh) (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) :
    Measurable (Function.uncurry (finiteStep h R Uh coinProb)) := by
  have hy : Measurable fun z : E n × (Bool × Ω × ℝ) => z.1 + Uh z.2.2.1 := by fun_prop
  have hcp : Measurable fun z : E n × (Bool × Ω × ℝ) =>
      coinProb (cacheKey h z.1) (cacheKey h (z.1 + Uh z.2.2.1)) :=
    (measurable_of_countable (Function.uncurry coinProb)).comp
      (((measurable_cacheKey h).comp measurable_fst).prodMk ((measurable_cacheKey h).comp hy))
  have hv : Measurable fun z : E n × (Bool × Ω × ℝ) => z.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hb : MeasurableSet {z : E n × (Bool × Ω × ℝ) | z.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  have hc : MeasurableSet {z : E n × (Bool × Ω × ℝ) | z.1 + Uh z.2.2.1 ∈ closedBall (0 : E n) R ∧
      z.2.2.2 ≤ coinProb (cacheKey h z.1) (cacheKey h (z.1 + Uh z.2.2.1))} :=
    (hy measurableSet_closedBall).inter (measurableSet_le hv hcp)
  have heq : Function.uncurry (finiteStep h R Uh coinProb) = fun z : E n × (Bool × Ω × ℝ) =>
      if z.2.1 = true then z.1 else
        if z.1 + Uh z.2.2.1 ∈ closedBall (0 : E n) R ∧
          z.2.2.2 ≤ coinProb (cacheKey h z.1) (cacheKey h (z.1 + Uh z.2.2.1))
        then z.1 + Uh z.2.2.1 else z.1 := rfl
  rw [heq]
  exact Measurable.ite hb measurable_fst (Measurable.ite hc hy measurable_fst)

/-! ### Random-mapping representation of the ball-walk step -/

/-- The proposal `Unif(B(x,ℓ))` is the translate by `x` of `Unif(B(0,ℓ))`. -/
theorem ballUniform_map_add (ℓ : ℝ) (x : E n) :
    (ballUniform n ℓ).map (fun u => x + u) = proposal ℓ x := by
  have hmp : MeasurePreserving (fun u : E n => x + u) volume volume :=
    measurePreserving_add_left volume x
  have hpre : (fun u : E n => x + u) ⁻¹' closedBall x ℓ = closedBall 0 ℓ := by
    ext u; simp [Metric.mem_closedBall, dist_eq_norm]
  have hres : (volume.restrict (closedBall (0 : E n) ℓ)).map (fun u => x + u) =
      volume.restrict (closedBall x ℓ) := by
    rw [← hpre]; exact (hmp.restrict_preimage measurableSet_closedBall).map_eq
  rw [ballUniform, Measure.map_smul, hres, proposal, ballWalk_volume_closedBall_center ℓ x]

private lemma unitUniform_Iic {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    unitUniform (Set.Iic c) = ENNReal.ofReal c := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioc_of_le hc1,
    Real.volume_Ioc, sub_zero]

open Classical in
/-- The coin integral of one non-lazy step with a fixed proposal `y'`. -/
private lemma lintegral_coin {w : E n → ℝ} {R : ℝ} (hw : ∀ y, 0 ≤ w y) (x y' : E n)
    {B : Set (E n)} :
    ∫⁻ v, B.indicator 1 (if y' ∈ closedBall (0 : E n) R ∧ v ≤ accept w R x y' then y' else x)
        ∂unitUniform =
      ENNReal.ofReal (accept w R x y') * B.indicator 1 y' +
        ENNReal.ofReal (1 - accept w R x y') * B.indicator 1 x := by
  have h0 := accept_nonneg (R := R) hw x y'
  have h1 := accept_le_one (w := w) (R := R) x y'
  by_cases hy : y' ∈ closedBall (0 : E n) R
  · have : (fun v : ℝ => B.indicator (1 : E n → ℝ≥0∞)
        (if y' ∈ closedBall (0 : E n) R ∧ v ≤ accept w R x y' then y' else x)) =
        fun v => (Set.Iic (accept w R x y')).indicator (fun _ => B.indicator 1 y') v +
          (Set.Iic (accept w R x y'))ᶜ.indicator (fun _ => B.indicator 1 x) v := by
      funext v
      by_cases hv : v ≤ accept w R x y'
      · rw [if_pos ⟨hy, hv⟩, Set.indicator_of_mem (show v ∈ Set.Iic _ from hv),
          Set.indicator_of_notMem (show v ∉ (Set.Iic (accept w R x y'))ᶜ from fun h => h hv),
          add_zero]
      · rw [if_neg (fun h => hv h.2), Set.indicator_of_notMem (show v ∉ Set.Iic _ from hv),
          Set.indicator_of_mem (show v ∈ (Set.Iic (accept w R x y'))ᶜ from hv), zero_add]
    rw [this, lintegral_add_left (measurable_const.indicator measurableSet_Iic),
      lintegral_indicator_const measurableSet_Iic, lintegral_indicator_const measurableSet_Iic.compl,
      prob_compl_eq_one_sub measurableSet_Iic, unitUniform_Iic h0 h1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ h0, mul_comm, mul_comm (B.indicator 1 x)]
  · have hacc : accept w R x y' = 0 := accept_of_not_mem x hy
    have : (fun v : ℝ => B.indicator (1 : E n → ℝ≥0∞)
        (if y' ∈ closedBall (0 : E n) R ∧ v ≤ accept w R x y' then y' else x)) =
        fun _ => B.indicator 1 x := by
      funext v
      rw [if_neg (fun h => hy h.1)]
    rw [this, lintegral_const, measure_univ, mul_one, hacc, ENNReal.ofReal_zero, zero_mul,
      sub_zero, ENNReal.ofReal_one, one_mul, zero_add]

private lemma lintegral_stepSrc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Bool × Ω × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s ∂stepSrc μ = 2⁻¹ * ∫⁻ t, f (true, t) ∂(μ.prod unitUniform) +
      2⁻¹ * ∫⁻ t, f (false, t) ∂(μ.prod unitUniform) := by
  rw [stepSrc, lintegral_prod _ hf.aemeasurable, lintegral_fairBit]

open Classical in
/-- Random-mapping representation: the lazy Metropolis step `stepMeasure w R ℓ x` is the law of
`idealStep w R U x (b, ω, v)` for a fair bit `b`, a source `ω` with `U ω ∼ Unif(B(0,ℓ))`, and
`v ∼ Unif(0,1]`, all independent. -/
theorem stepMeasure_eq_map {Ω : Type*} [MeasurableSpace Ω] {w : E n → ℝ} (hw : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) {R ℓ : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → E n}
    (hU : Measurable U) (hUlaw : μ.map U = ballUniform n ℓ) (x : E n) :
    stepMeasure w R ℓ x = (stepSrc μ).map (idealStep w R U x) := by
  have hstep : Measurable (idealStep w R U x) :=
    (measurable_idealStep hw R hU).comp measurable_prodMk_left
  have hxU : Measurable fun ω => x + U ω := hU.const_add x
  have hprop : (μ.map fun ω => x + U ω) = proposal ℓ x := by
    rw [← ballUniform_map_add, ← hUlaw, Measure.map_map (measurable_const_add x) hU]
    rfl
  have hPprob : IsProbabilityMeasure (proposal ℓ x) := by
    rw [← hprop]; exact Measure.isProbabilityMeasure_map hxU.aemeasurable
  have hacc_meas : Measurable (accept w R x) :=
    measurable_accept_comp (f := fun _ => x) (g := fun y => y) hw measurable_const measurable_id'
  have hint : Integrable (accept w R x) (proposal ℓ x) := by
    refine (integrable_const (1 : ℝ)).mono' hacc_meas.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (accept_nonneg hw0 x y)]
    exact accept_le_one x y
  have hmove : ∫⁻ y, ENNReal.ofReal (1 - accept w R x y) ∂proposal ℓ x =
      ENNReal.ofReal (1 - moveMass w R ℓ x) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal ((integrable_const (1 : ℝ)).sub hint)
      (ae_of_all _ fun y => sub_nonneg.mpr (accept_le_one x y))
    simp only [Pi.sub_apply] at h1
    rw [← h1, integral_sub (integrable_const 1) hint, integral_const]
    simp [moveMass]
  ext B hB
  have hf : Measurable fun s : Bool × Ω × ℝ => B.indicator (1 : E n → ℝ≥0∞) (idealStep w R U x s) :=
    (measurable_const.indicator hB).comp hstep
  have hlhs : (stepSrc μ).map (idealStep w R U x) B =
      ∫⁻ s, B.indicator (1 : E n → ℝ≥0∞) (idealStep w R U x s) ∂stepSrc μ := by
    rw [Measure.map_apply hstep hB, ← lintegral_indicator_one (hstep hB)]
    rfl
  have htrue : ∫⁻ t, B.indicator (1 : E n → ℝ≥0∞) (idealStep w R U x (true, t))
      ∂μ.prod unitUniform = B.indicator 1 x := by
    have : ∀ t : Ω × ℝ, idealStep w R U x (true, t) = x := fun t => by
      unfold idealStep; rw [if_pos rfl]
    simp_rw [this]
    rw [lintegral_const, measure_univ, mul_one]
  have e1 : ∀ t : Ω × ℝ, idealStep w R U x (false, t) =
      if x + U t.1 ∈ closedBall (0 : E n) R ∧ t.2 ≤ accept w R x (x + U t.1)
        then x + U t.1 else x := fun t => by
    unfold idealStep; rw [if_neg Bool.false_ne_true]
  have hg : Measurable fun y : E n => ENNReal.ofReal (accept w R x y) * B.indicator 1 y +
      ENNReal.ofReal (1 - accept w R x y) * B.indicator 1 x :=
    (hacc_meas.ennreal_ofReal.mul (measurable_const.indicator hB)).add
      ((measurable_const.sub hacc_meas).ennreal_ofReal.mul measurable_const)
  have hfalse : ∫⁻ t, B.indicator (1 : E n → ℝ≥0∞) (idealStep w R U x (false, t))
      ∂μ.prod unitUniform =
      ∫⁻ y in B, ENNReal.ofReal (accept w R x y) ∂proposal ℓ x +
        ENNReal.ofReal (1 - moveMass w R ℓ x) * B.indicator 1 x := by
    calc ∫⁻ t, B.indicator (1 : E n → ℝ≥0∞) (idealStep w R U x (false, t)) ∂μ.prod unitUniform
        = ∫⁻ ω, ∫⁻ v, B.indicator (1 : E n → ℝ≥0∞) (idealStep w R U x (false, (ω, v)))
            ∂unitUniform ∂μ :=
          lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable
      _ = ∫⁻ ω, (ENNReal.ofReal (accept w R x (x + U ω)) * B.indicator 1 (x + U ω) +
            ENNReal.ofReal (1 - accept w R x (x + U ω)) * B.indicator 1 x) ∂μ := by
          refine lintegral_congr fun ω => ?_
          simp_rw [e1]
          exact lintegral_coin hw0 x (x + U ω)
      _ = ∫⁻ y, (ENNReal.ofReal (accept w R x y) * B.indicator 1 y +
            ENNReal.ofReal (1 - accept w R x y) * B.indicator 1 x) ∂proposal ℓ x := by
          rw [← hprop, lintegral_map hg hxU]
      _ = ∫⁻ y, ENNReal.ofReal (accept w R x y) * B.indicator 1 y ∂proposal ℓ x +
            (∫⁻ y, ENNReal.ofReal (1 - accept w R x y) ∂proposal ℓ x) * B.indicator 1 x := by
          rw [lintegral_add_left (f := fun y => ENNReal.ofReal (accept w R x y) * B.indicator 1 y)
              (hacc_meas.ennreal_ofReal.mul (measurable_const.indicator hB)),
            lintegral_mul_const (f := fun y => ENNReal.ofReal (1 - accept w R x y)) _
              (measurable_const.sub hacc_meas).ennreal_ofReal]
      _ = _ := by
          rw [hmove, ← lintegral_indicator hB]
          congr 2
          funext y
          by_cases hy : y ∈ B
          · simp [hy]
          · simp [hy]
  rw [hlhs, lintegral_stepSrc μ _ hf, htrue, hfalse]
  simp only [stepMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hB, Measure.dirac_apply' _ hB]

end Walk

/-! ## The coupling of the ideal and the finite walk -/

section PathCoupling

open PurePrivacy1694.KSFinite

variable {n : ℕ}

open Classical in
private lemma idealStep_false (w : E n → ℝ) (R : ℝ) {Ω : Type*} (U : Ω → E n) (x : E n)
    (ω : Ω) (v : ℝ) : idealStep w R U x (false, ω, v) =
      if x + U ω ∈ closedBall (0 : E n) R ∧ v ≤ accept w R x (x + U ω) then x + U ω else x := by
  unfold idealStep; rw [if_neg Bool.false_ne_true]

open Classical in
private lemma finiteStep_false (h R : ℝ) {Ω : Type*} (Uh : Ω → E n)
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (y : E n) (ω : Ω) (v : ℝ) :
    finiteStep h R Uh coinProb y (false, ω, v) =
      if y + Uh ω ∈ closedBall (0 : E n) R ∧
        v ≤ coinProb (cacheKey h y) (cacheKey h (y + Uh ω)) then y + Uh ω else y := by
  unfold finiteStep; rw [if_neg Bool.false_ne_true]

private lemma idealStep_true (w : E n → ℝ) (R : ℝ) {Ω : Type*} (U : Ω → E n) (x : E n)
    (t : Ω × ℝ) : idealStep w R U x (true, t) = x := by
  unfold idealStep; rw [if_pos rfl]

private lemma finiteStep_true (h R : ℝ) {Ω : Type*} (Uh : Ω → E n)
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (y : E n) (t : Ω × ℝ) :
    finiteStep h R Uh coinProb y (true, t) = y := by
  unfold finiteStep; rw [if_pos rfl]

/-- A kernel with the values `y ↦ law of finiteStep y` exists whenever the finite source is
measurable. -/
theorem exists_finiteKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h R : ℝ) {Uh : Ω → E n} (hUh : Measurable Uh)
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) :
    ∃ Q : Kernel (E n) (E n), IsMarkovKernel Q ∧
      ∀ y, Q y = (stepSrc μ).map (finiteStep h R Uh coinProb y) :=
  ⟨mapKernel (stepSrc μ) _ (measurable_finiteStep h R hUh coinProb), inferInstance, fun _ => rfl⟩

/-- For every field `a` (no boundedness, accuracy or log-concavity is needed), the lazy
Metropolis walk with weight `exp(a(κ y))` on `B(0,R)` is a Markov kernel. -/
theorem exists_fieldKernel {ℓ : ℝ} (hℓ : 0 < ℓ) (a : (Fin n → ℤ) → ℝ) (h R : ℝ) :
    ∃ P : Kernel (E n) (E n), IsMarkovKernel P ∧
      ∀ x, P x = stepMeasure (fieldWeight a h R) R ℓ x := by
  have : IsProbabilityMeasure (ballUniform n ℓ) :=
    PurePrivacy1694.KSCached.ballLaw_isProbability hℓ
  refine ⟨mapKernel (stepSrc (ballUniform n ℓ)) _
    (measurable_idealStep (measurable_fieldWeight a h R) R measurable_id), inferInstance,
    fun x => ?_⟩
  rw [stepMeasure_eq_map (measurable_fieldWeight a h R) (fieldWeight_nonneg a h R)
    (ballUniform n ℓ) measurable_id (Measure.map_id) x]
  rfl

/-- The good set after `j` coupled steps: the ideal state lies in `B(0,R)` and off the boundary
set `Bd`, and the two states are within `(j+1) ϑ`. -/
def goodSet (R : ℝ) (Bd : Set (E n)) (ϑ : ℝ) (j : ℕ) : Set (E n × E n) :=
  {z | z.1 ∈ closedBall (0 : E n) R ∧ z.1 ∉ Bd ∧ ‖z.1 - z.2‖ ≤ ((j : ℝ) + 1) * ϑ}

private lemma measurableSet_goodSet (R : ℝ) {Bd : Set (E n)} (hBd : MeasurableSet Bd) (ϑ : ℝ)
    (j : ℕ) : MeasurableSet (goodSet R Bd ϑ j) :=
  (measurableSet_closedBall.preimage measurable_fst).inter ((hBd.compl.preimage measurable_fst).inter
    (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const))

/-- The coupled step on pairs (ideal state, finite state), with shared randomness. -/
def pairStep (w : E n → ℝ) (h R : ℝ) {Ω : Type*} (U Uh : Ω → E n)
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (z : E n × E n) (s : Bool × Ω × ℝ) :
    E n × E n :=
  (idealStep w R U z.1 s, finiteStep h R Uh coinProb z.2 s)

private lemma measurable_pairStep {Ω : Type*} [MeasurableSpace Ω] {w : E n → ℝ}
    (hw : Measurable w) (h R : ℝ) {U Uh : Ω → E n} (hU : Measurable U) (hUh : Measurable Uh)
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) :
    Measurable (Function.uncurry (pairStep w h R U Uh coinProb)) := by
  have h1 : Measurable fun p : (E n × E n) × (Bool × Ω × ℝ) => idealStep w R U p.1.1 p.2 :=
    (measurable_idealStep hw R hU).comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable fun p : (E n × E n) × (Bool × Ω × ℝ) =>
      finiteStep h R Uh coinProb p.1.2 p.2 :=
    (measurable_finiteStep h R hUh coinProb).comp (measurable_fst.snd.prodMk measurable_snd)
  exact h1.prodMk h2

/-- The two acceptance probabilities agree up to `2ϑ` when the proposals are matched off the
boundary set. -/
private lemma coin_close {a : (Fin n → ℤ) → ℝ} {h R ϑ Erad : ℝ}
    {coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
    (hcoin : ∀ g g', |min 1 (Real.exp (a g' - a g)) - coinProb g g'| ≤ 2 * ϑ)
    {Bd : Set (E n)}
    (hst : ∀ y, y ∉ Bd → ∀ y', ‖y' - y‖ ≤ Erad →
      cacheKey h y' = cacheKey h y ∧ (y' ∈ closedBall (0 : E n) R ↔ y ∈ closedBall 0 R))
    {x y y' yh' : E n} (hx : x ∈ closedBall (0 : E n) R) (hxBd : x ∉ Bd)
    (hxy : ‖y - x‖ ≤ Erad) (hy' : y' ∈ closedBall (0 : E n) R) (hy'Bd : y' ∉ Bd)
    (hyy' : ‖yh' - y'‖ ≤ Erad) :
    |accept (fieldWeight a h R) R x y' - coinProb (cacheKey h y) (cacheKey h yh')| ≤ 2 * ϑ := by
  rw [accept_fieldWeight a h R hx hy', (hst x hxBd y hxy).1, (hst y' hy'Bd yh' hyy').1]
  exact hcoin _ _

/-- One coupled step leaves the good set with probability at most `ϑ + E𝓑 + 2ϑ`. -/
private lemma pairStep_bad_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a : (Fin n → ℤ) → ℝ} {h R ℓ ϑ 𝓑 : ℝ} {N : ℕ} (hϑ : 0 ≤ ϑ)
    (h𝓑 : 0 ≤ 𝓑) {U Uh : Ω → E n} (hU : Measurable U) (hUh : Measurable Uh)
    (hUlaw : μ.map U = ballUniform n ℓ)
    (hUerr : μ {ω | ϑ < ‖Uh ω - U ω‖} ≤ ENNReal.ofReal ϑ)
    {coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
    (hcoin : ∀ g g', |min 1 (Real.exp (a g' - a g)) - coinProb g g'| ≤ 2 * ϑ)
    {Bd : Set (E n)} (hBd : MeasurableSet Bd)
    (hst : ∀ y, y ∉ Bd → ∀ y', ‖y' - y‖ ≤ (N + 1) * ϑ →
      cacheKey h y' = cacheKey h y ∧ (y' ∈ closedBall (0 : E n) R ↔ y ∈ closedBall 0 R))
    (hprop : ∀ x ∈ closedBall (0 : E n) R, proposal ℓ x Bd ≤ ENNReal.ofReal ((N + 1) * ϑ * 𝓑))
    {j : ℕ} (hj : j < N) {z : E n × E n} (hz : z ∈ goodSet R Bd ϑ j) :
    stepSrc μ {s | pairStep (fieldWeight a h R) h R U Uh coinProb z s ∉ goodSet R Bd ϑ (j + 1)} ≤
      ENNReal.ofReal (ϑ + (N + 1) * ϑ * 𝓑 + 2 * ϑ) := by
  classical
  obtain ⟨x, y⟩ := z
  obtain ⟨hx, hxBd, hxy⟩ := hz
  simp only at hx hxBd hxy
  set w := fieldWeight a h R with hw_def
  have hw : Measurable w := measurable_fieldWeight a h R
  have hjN : ((j : ℝ) + 1 + 1) ≤ (N : ℝ) + 1 := by
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    linarith
  have hE1 : ((j : ℝ) + 1) * ϑ ≤ (N + 1) * ϑ := by
    apply mul_le_mul_of_nonneg_right _ hϑ; linarith
  have hE2 : ((j : ℝ) + 1 + 1) * ϑ ≤ (N + 1) * ϑ := mul_le_mul_of_nonneg_right hjN hϑ
  have hyx : ‖y - x‖ ≤ (N + 1) * ϑ := by rw [norm_sub_rev]; exact hxy.trans hE1
  -- the three bad events
  set Cond : Set Ω := {ω | x + U ω ∈ closedBall (0 : E n) R ∧ x + U ω ∉ Bd ∧
    ‖Uh ω - U ω‖ ≤ ϑ} with hCond_def
  set p : Ω → ℝ := fun ω => accept w R x (x + U ω) with hp_def
  set q : Ω → ℝ := fun ω => coinProb (cacheKey h y) (cacheKey h (y + Uh ω)) with hq_def
  set C : Set (Ω × ℝ) := {t | t.1 ∈ Cond ∧ ¬((t.2 ≤ p t.1) ↔ (t.2 ≤ q t.1))} with hC_def
  have hdist : ∀ ω, ‖Uh ω - U ω‖ ≤ ϑ →
      ‖(y + Uh ω) - (x + U ω)‖ ≤ ((j : ℝ) + 1 + 1) * ϑ := by
    intro ω hω
    calc ‖(y + Uh ω) - (x + U ω)‖ = ‖(y - x) + (Uh ω - U ω)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖Uh ω - U ω‖ := norm_add_le _ _
      _ ≤ ((j : ℝ) + 1) * ϑ + ϑ := by rw [norm_sub_rev]; exact add_le_add hxy hω
      _ = ((j : ℝ) + 1 + 1) * ϑ := by ring
  have hsub : {s : Bool × Ω × ℝ | pairStep w h R U Uh coinProb (x, y) s ∉ goodSet R Bd ϑ (j + 1)} ⊆
      ({s | s.2.1 ∈ {ω | ϑ < ‖Uh ω - U ω‖}} ∪ {s | s.2.1 ∈ {ω | x + U ω ∈ Bd}}) ∪
        Set.univ ×ˢ C := by
    intro s hs
    by_contra hns
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
      not_or, not_lt] at hns
    obtain ⟨⟨h1, h2⟩, h3⟩ := hns
    apply hs
    obtain ⟨b, ω, v⟩ := s
    simp only at h1 h2 h3
    have hgood_stay : (x, y) ∈ goodSet R Bd ϑ (j + 1) := by
      refine ⟨hx, hxBd, hxy.trans ?_⟩
      push_cast
      apply mul_le_mul_of_nonneg_right _ hϑ; linarith
    cases b
    · have hd := hdist ω h1
      have hd' : ‖(y + Uh ω) - (x + U ω)‖ ≤ (N + 1) * ϑ := hd.trans hE2
      obtain ⟨_, hball⟩ := hst (x + U ω) h2 (y + Uh ω) hd'
      show (idealStep w R U x (false, ω, v), finiteStep h R Uh coinProb y (false, ω, v)) ∈ _
      rw [idealStep_false, finiteStep_false]
      by_cases hy' : x + U ω ∈ closedBall (0 : E n) R
      · have hyh' : y + Uh ω ∈ closedBall (0 : E n) R := hball.mpr hy'
        have hiff : (v ≤ p ω ↔ v ≤ q ω) := by
          by_contra hne
          exact h3 ⟨by rw [hCond_def]; exact ⟨hy', h2, h1⟩, hne⟩
        by_cases hv : v ≤ p ω
        · have hvq : v ≤ q ω := hiff.mp hv
          rw [if_pos ⟨hy', hv⟩, if_pos ⟨hyh', hvq⟩]
          refine ⟨hy', h2, ?_⟩
          rw [norm_sub_rev]
          push_cast
          exact hd
        · have hvq : ¬ v ≤ q ω := fun hq => hv (hiff.mpr hq)
          rw [if_neg (fun hc => hv hc.2), if_neg (fun hc => hvq hc.2)]
          exact hgood_stay
      · have hyh' : y + Uh ω ∉ closedBall (0 : E n) R := fun hc => hy' (hball.mp hc)
        rw [if_neg (fun hc => hy' hc.1), if_neg (fun hc => hyh' hc.1)]
        exact hgood_stay
    · show (idealStep w R U x (true, ω, v), finiteStep h R Uh coinProb y (true, ω, v)) ∈ _
      rw [idealStep_true, finiteStep_true]
      exact hgood_stay
  -- the measures of the three events
  have hA1 : stepSrc μ {s : Bool × Ω × ℝ | s.2.1 ∈ {ω | ϑ < ‖Uh ω - U ω‖}} ≤
      ENNReal.ofReal ϑ := by
    rw [stepSrc_fst]; exact hUerr
  have hA2 : stepSrc μ {s : Bool × Ω × ℝ | s.2.1 ∈ {ω | x + U ω ∈ Bd}} ≤
      ENNReal.ofReal ((N + 1) * ϑ * 𝓑) := by
    rw [stepSrc_fst]
    calc μ {ω | x + U ω ∈ Bd} = μ (U ⁻¹' ((fun u => x + u) ⁻¹' Bd)) := rfl
      _ ≤ μ.map U ((fun u => x + u) ⁻¹' Bd) := Measure.le_map_apply hU.aemeasurable _
      _ = ballUniform n ℓ ((fun u => x + u) ⁻¹' Bd) := by rw [hUlaw]
      _ ≤ (ballUniform n ℓ).map (fun u => x + u) Bd :=
          Measure.le_map_apply (measurable_const_add x).aemeasurable _
      _ = proposal ℓ x Bd := by rw [ballUniform_map_add]
      _ ≤ _ := hprop x hx
  have hpm : Measurable p := measurable_accept_comp hw measurable_const (hU.const_add x)
  have hqm : Measurable q :=
    (measurable_of_countable (coinProb (cacheKey h y))).comp
      ((measurable_cacheKey h).comp (hUh.const_add y))
  have hCondm : MeasurableSet Cond :=
    ((hU.const_add x) measurableSet_closedBall).inter
      (((hU.const_add x) hBd).compl.inter (measurableSet_le (hUh.sub hU).norm measurable_const))
  have hCm : MeasurableSet C := by
    have hL1 : MeasurableSet {t : Ω × ℝ | t.2 ≤ p t.1} :=
      measurableSet_le measurable_snd (hpm.comp measurable_fst)
    have hL2 : MeasurableSet {t : Ω × ℝ | t.2 ≤ q t.1} :=
      measurableSet_le measurable_snd (hqm.comp measurable_fst)
    have : C = Prod.fst ⁻¹' Cond ∩ (({t : Ω × ℝ | t.2 ≤ p t.1} \ {t | t.2 ≤ q t.1}) ∪
        ({t | t.2 ≤ q t.1} \ {t | t.2 ≤ p t.1})) := by
      ext t
      simp only [hC_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union,
        Set.mem_sdiff]
      tauto
    rw [this]
    exact (hCondm.preimage measurable_fst).inter ((hL1.diff hL2).union (hL2.diff hL1))
  have hA3 : stepSrc μ (Set.univ ×ˢ C) ≤ ENNReal.ofReal (2 * ϑ) := by
    rw [stepSrc_prod, Measure.prod_apply hCm]
    calc ∫⁻ ω, unitUniform (Prod.mk ω ⁻¹' C) ∂μ ≤ ∫⁻ _ω, ENNReal.ofReal (2 * ϑ) ∂μ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ Cond
          · have hsec : Prod.mk ω ⁻¹' C = {v : ℝ | ¬((v ≤ p ω) ↔ (v ≤ q ω))} := by
              ext v; simp [hC_def, hω]
            rw [hsec]
            refine (unitUniform_mismatch_le _ _).trans (ENNReal.ofReal_le_ofReal ?_)
            obtain ⟨hy', hy'Bd, hω'⟩ := hω
            exact coin_close hcoin hst hx hxBd hyx hy' hy'Bd ((hdist ω hω').trans hE2)
          · have hsec : Prod.mk ω ⁻¹' C = ∅ := by
              ext v; simp [hC_def, hω]
            rw [hsec, measure_empty]
            exact zero_le
      _ = ENNReal.ofReal (2 * ϑ) := by rw [lintegral_const, measure_univ, mul_one]
  calc stepSrc μ {s | pairStep w h R U Uh coinProb (x, y) s ∉ goodSet R Bd ϑ (j + 1)}
      ≤ stepSrc μ (({s | s.2.1 ∈ {ω | ϑ < ‖Uh ω - U ω‖}} ∪ {s | s.2.1 ∈ {ω | x + U ω ∈ Bd}}) ∪
        Set.univ ×ˢ C) := measure_mono hsub
    _ ≤ stepSrc μ {s : Bool × Ω × ℝ | s.2.1 ∈ {ω | ϑ < ‖Uh ω - U ω‖}} +
        stepSrc μ {s : Bool × Ω × ℝ | s.2.1 ∈ {ω | x + U ω ∈ Bd}} +
        stepSrc μ (Set.univ ×ˢ C) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal ϑ + ENNReal.ofReal ((N + 1) * ϑ * 𝓑) + ENNReal.ofReal (2 * ϑ) := by
        gcongr
    _ = ENNReal.ofReal (ϑ + (N + 1) * ϑ * 𝓑 + 2 * ϑ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hϑ (by positivity)]

end PathCoupling

/-! ## Lemma A.33 -/

section Main

open PurePrivacy1694.KSFinite

variable {n : ℕ}

/-- The initial coupling leaves the good set with probability at most `ϑ + E𝓑`. -/
private lemma init_bad_le {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    [IsProbabilityMeasure μ₀] {R ϑ Erad 𝓑 : ℝ} (hϑ : 0 ≤ ϑ) (hEB : 0 ≤ Erad * 𝓑)
    {U₀ Uh₀ : Ω₀ → E n} (hU₀ : Measurable U₀) (hUh₀ : Measurable Uh₀)
    (hU₀law : μ₀.map U₀ = ballUniform n R)
    (hU₀err : μ₀ {ω | ϑ < ‖Uh₀ ω - U₀ ω‖} ≤ ENNReal.ofReal ϑ)
    {Bd : Set (E n)} (hBd : MeasurableSet Bd)
    (hinit : PurePrivacy1694.KSCached.ballLaw R Bd ≤ ENNReal.ofReal (Erad * 𝓑)) :
    μ₀.map (fun ω => (U₀ ω, Uh₀ ω)) (goodSet R Bd ϑ 0)ᶜ ≤ ENNReal.ofReal (ϑ + Erad * 𝓑) := by
  rw [Measure.map_apply (hU₀.prodMk hUh₀) (measurableSet_goodSet R hBd ϑ 0).compl]
  have hsub : (fun ω => (U₀ ω, Uh₀ ω)) ⁻¹' (goodSet R Bd ϑ 0)ᶜ ⊆
      (U₀ ⁻¹' (closedBall (0 : E n) R)ᶜ ∪ U₀ ⁻¹' Bd) ∪ {ω | ϑ < ‖Uh₀ ω - U₀ ω‖} := by
    intro ω hω
    by_contra hns
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or,
      not_not, not_lt] at hns
    obtain ⟨⟨h1, h2⟩, h3⟩ := hns
    apply hω
    refine ⟨h1, h2, ?_⟩
    simp only [Nat.cast_zero, zero_add, one_mul]
    rw [norm_sub_rev]
    exact h3
  have hball : μ₀ (U₀ ⁻¹' (closedBall (0 : E n) R)ᶜ) = 0 := by
    rw [← Measure.map_apply hU₀ measurableSet_closedBall.compl, hU₀law, ballUniform,
      Measure.smul_apply, Measure.restrict_apply measurableSet_closedBall.compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  have hBdm : μ₀ (U₀ ⁻¹' Bd) ≤ ENNReal.ofReal (Erad * 𝓑) := by
    rw [← Measure.map_apply hU₀ hBd, hU₀law]
    exact hinit
  calc μ₀ ((fun ω => (U₀ ω, Uh₀ ω)) ⁻¹' (goodSet R Bd ϑ 0)ᶜ)
      ≤ μ₀ ((U₀ ⁻¹' (closedBall (0 : E n) R)ᶜ ∪ U₀ ⁻¹' Bd) ∪ {ω | ϑ < ‖Uh₀ ω - U₀ ω‖}) :=
        measure_mono hsub
    _ ≤ μ₀ (U₀ ⁻¹' (closedBall (0 : E n) R)ᶜ) + μ₀ (U₀ ⁻¹' Bd) +
        μ₀ {ω | ϑ < ‖Uh₀ ω - U₀ ω‖} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 0 + ENNReal.ofReal (Erad * 𝓑) + ENNReal.ofReal ϑ := by
        rw [hball]; gcongr
    _ = ENNReal.ofReal (ϑ + Erad * 𝓑) := by
        rw [zero_add, add_comm, ENNReal.ofReal_add hϑ hEB]

private lemma total_eq {N : ℕ} {ϑ 𝓑 Mr : ℝ} (n : ℕ) (hϑ : 0 ≤ ϑ) (h𝓑 : 0 ≤ 𝓑) (hMr : 0 < Mr) :
    ENNReal.ofReal (n * ((N + 1) * ϑ) / (2 * Mr) + n * ϑ) +
        (ENNReal.ofReal (ϑ + (N + 1) * ϑ * 𝓑) +
          ∑ _j ∈ Finset.range N, ENNReal.ofReal (ϑ + (N + 1) * ϑ * 𝓑 + 2 * ϑ)) =
      ENNReal.ofReal (ϑ * ((N + 1) ^ 2 * 𝓑 + 3 * N + 1 + n + n * (N + 1) / (2 * Mr))) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- **Lemma A.33 (finite simulation of the cached walk), core coupling bound.**
For every cached field `a` (arbitrary; no accuracy, boundedness, log-concavity or RIP
assumption), let the ideal walk start from `Unif(B(0,R))`, take `N` lazy Metropolis steps
`stepMeasure (fieldWeight a h R) R ℓ` and round with (A.46) at rounding scale `Mr` (the paper's
`M`; `R` is the support radius). Let the finite walk start from `Û₀`, propose `y + Û`, decide
support exactly, accept with probability `coinProb (κ y) (κ ŷ')`, and round with coins
`rProb ŷ`. Assume the conclusions of Lemma A.31 for both sources (`U₀ ∼ Unif(B(0,R))`,
`U ∼ Unif(B(0,ℓ))`, displacement `> ϑ` with probability `≤ ϑ`), of Lemma A.30 for the coins
(errors `2ϑ` and `ϑ`), and of Lemma A.32 for a boundary set `Bd` at radius `E = (N+1)ϑ` with
constant `𝓑`. Then the two label laws differ on every label set by at most (A.47),
`ϑ((N+1)²𝓑 + 3N + 1 + n + n(N+1)/(2Mr))`. -/
theorem lemmaA33_core {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {R ℓ h Mr ϑ 𝓑 : ℝ} {N : ℕ} (hMr : 0 < Mr) (hϑ : 0 ≤ ϑ) (h𝓑 : 0 ≤ 𝓑)
    (a : (Fin n → ℤ) → ℝ)
    -- Lemma A.31 for the initial point
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] {U₀ Uh₀ : Ω₀ → E n}
    (hU₀ : Measurable U₀) (hUh₀ : Measurable Uh₀) (hU₀law : μ₀.map U₀ = ballUniform n R)
    (hU₀err : μ₀ {ω | ϑ < ‖Uh₀ ω - U₀ ω‖} ≤ ENNReal.ofReal ϑ)
    -- Lemma A.31 for the proposals
    (μ : Measure Ω) [IsProbabilityMeasure μ] {U Uh : Ω → E n}
    (hU : Measurable U) (hUh : Measurable Uh) (hUlaw : μ.map U = ballUniform n ℓ)
    (hUerr : μ {ω | ϑ < ‖Uh ω - U ω‖} ≤ ENNReal.ofReal ϑ)
    -- Lemma A.30 for the acceptance and rounding coins
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ)
    (hcoin : ∀ g g', |min 1 (Real.exp (a g' - a g)) - coinProb g g'| ≤ 2 * ϑ)
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ ϑ)
    -- Lemma A.32 for the boundary set at radius `E = (N+1)ϑ`
    (Bd : Set (E n)) (hBd : MeasurableSet Bd)
    (hBd_stable : ∀ y, y ∉ Bd → ∀ y', ‖y' - y‖ ≤ (N + 1) * ϑ →
      cacheKey h y' = cacheKey h y ∧ (y' ∈ closedBall (0 : E n) R ↔ y ∈ closedBall 0 R))
    (hBd_init : PurePrivacy1694.KSCached.ballLaw R Bd ≤ ENNReal.ofReal ((N + 1) * ϑ * 𝓑))
    (hBd_prop : ∀ x ∈ closedBall (0 : E n) R,
      proposal ℓ x Bd ≤ ENNReal.ofReal ((N + 1) * ϑ * 𝓑))
    -- the ideal walk, the finite walk and the finite rounding as kernels
    (P : Kernel (E n) (E n)) (hP : ∀ x, P x = stepMeasure (fieldWeight a h R) R ℓ x)
    (Q : Kernel (E n) (E n)) (hQ : ∀ y, Q y = (stepSrc μ).map (finiteStep h R Uh coinProb y))
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(((stepLaw P (PurePrivacy1694.KSCached.ballLaw R) N).bind (roundKernel Mr)) S).toReal -
        (((iterLaw Q (μ₀.map Uh₀) N).bind ρ) S).toReal| ≤
      ϑ * ((N + 1) ^ 2 * 𝓑 + 3 * N + 1 + n + n * (N + 1) / (2 * Mr)) := by
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  set w := fieldWeight a h R with hw_def
  have hw : Measurable w := measurable_fieldWeight a h R
  have hw0 : ∀ y, 0 ≤ w y := fieldWeight_nonneg a h R
  have hPmap : ∀ x, P x = (stepSrc μ).map (idealStep w R U x) := fun x =>
    (hP x).trans (stepMeasure_eq_map hw hw0 μ hU hUlaw x)
  have : IsMarkovKernel P := ⟨fun x => by
    rw [hPmap x]
    exact Measure.isProbabilityMeasure_map
      ((measurable_idealStep hw R hU).comp measurable_prodMk_left).aemeasurable⟩
  have : IsMarkovKernel Q := ⟨fun y => by
    rw [hQ y]
    exact Measure.isProbabilityMeasure_map
      ((measurable_finiteStep h R hUh coinProb).comp measurable_prodMk_left).aemeasurable⟩
  have : IsMarkovKernel ρ := ⟨fun y => by rw [hρ y]; infer_instance⟩
  -- the coupling kernel
  have hpm := measurable_pairStep hw h R hU hUh coinProb
  have hpz : ∀ z, Measurable (pairStep w h R U Uh coinProb z) := fun z =>
    hpm.comp measurable_prodMk_left
  set K := mapKernel (stepSrc μ) (pairStep w h R U Uh coinProb) hpm with hK_def
  have hK1 : ∀ z, (K z).map Prod.fst = P z.1 := by
    intro z
    rw [hPmap, hK_def, mapKernel_apply, Measure.map_map measurable_fst (hpz z)]
    rfl
  have hK2 : ∀ z, (K z).map Prod.snd = Q z.2 := by
    intro z
    rw [hQ, hK_def, mapKernel_apply, Measure.map_map measurable_snd (hpz z)]
    rfl
  -- the initial coupling
  set π₀ := μ₀.map (fun ω => (U₀ ω, Uh₀ ω)) with hπ₀_def
  have : IsProbabilityMeasure π₀ :=
    Measure.isProbabilityMeasure_map (hU₀.prodMk hUh₀).aemeasurable
  have hπ₀1 : π₀.map Prod.fst = PurePrivacy1694.KSCached.ballLaw R := by
    rw [hπ₀_def, Measure.map_map measurable_fst (hU₀.prodMk hUh₀)]
    exact hU₀law
  have hπ₀2 : π₀.map Prod.snd = μ₀.map Uh₀ := by
    rw [hπ₀_def, Measure.map_map measurable_snd (hU₀.prodMk hUh₀)]
    rfl
  -- the bad event after `N` steps
  have hstep : ∀ j < N, ∀ z ∈ goodSet R Bd ϑ j,
      K z (goodSet R Bd ϑ (j + 1))ᶜ ≤ ENNReal.ofReal (ϑ + (N + 1) * ϑ * 𝓑 + 2 * ϑ) := by
    intro j hj z hz
    rw [hK_def, mapKernel_apply,
      Measure.map_apply (hpz z) (measurableSet_goodSet R hBd ϑ (j + 1)).compl]
    exact pairStep_bad_le μ hϑ h𝓑 hU hUh hUlaw hUerr hcoin hBd hBd_stable hBd_prop hj hz
  have hbad := iterLaw_compl_le K π₀ (goodSet R Bd ϑ) (measurableSet_goodSet R hBd ϑ)
    (fun _ => ENNReal.ofReal (ϑ + (N + 1) * ϑ * 𝓑 + 2 * ϑ)) N hstep
  have hinit := init_bad_le μ₀ hϑ (by positivity) hU₀ hUh₀ hU₀law hU₀err hBd hBd_init
  -- the final comparison
  set π := iterLaw K π₀ N with hπ_def
  have hfst : π.map Prod.fst = stepLaw P (PurePrivacy1694.KSCached.ballLaw R) N := by
    rw [hπ_def, iterLaw_map_fst K P hK1, hπ₀1]
    rfl
  have hsnd : π.map Prod.snd = iterLaw Q (μ₀.map Uh₀) N := by
    rw [hπ_def, iterLaw_map_snd K Q hK2, hπ₀2]
  have hround : ∀ z ∈ goodSet R Bd ϑ N,
      roundKernel Mr z.1 S ≤ ρ z.2 S +
          ENNReal.ofReal (n * ((N + 1) * ϑ) / (2 * Mr) + n * ϑ) ∧
        ρ z.2 S ≤ roundKernel Mr z.1 S +
          ENNReal.ofReal (n * ((N + 1) * ϑ) / (2 * Mr) + n * ϑ) := by
    intro z hz
    rw [roundKernel_apply, hρ]
    exact coinLaw_round_le hMr (rProb z.2) (hrProb z.2) hz.2.2 S
  have h1 := bind_fst_le π (roundKernel Mr) ρ _ (measurableSet_goodSet R hBd ϑ N) hS _
    (fun z hz => (hround z hz).1)
  have h2 := bind_snd_le π (roundKernel Mr) ρ _ (measurableSet_goodSet R hBd ϑ N) hS _
    (fun z hz => (hround z hz).2)
  rw [hfst, hsnd] at h1 h2
  have hgood : π (goodSet R Bd ϑ N)ᶜ ≤ ENNReal.ofReal (ϑ + (N + 1) * ϑ * 𝓑) +
      ∑ _j ∈ Finset.range N, ENNReal.ofReal (ϑ + (N + 1) * ϑ * 𝓑 + 2 * ϑ) :=
    hbad.trans (add_le_add hinit le_rfl)
  have htot : ENNReal.ofReal (n * ((N + 1) * ϑ) / (2 * Mr) + n * ϑ) +
      π (goodSet R Bd ϑ N)ᶜ ≤
      ENNReal.ofReal (ϑ * ((N + 1) ^ 2 * 𝓑 + 3 * N + 1 + n + n * (N + 1) / (2 * Mr))) := by
    rw [← total_eq n hϑ h𝓑 hMr]
    gcongr
  have : IsProbabilityMeasure (stepLaw P (PurePrivacy1694.KSCached.ballLaw R) N) := by
    rw [stepLaw_eq_iterLaw]
    have : IsProbabilityMeasure (PurePrivacy1694.KSCached.ballLaw (d := n) R) := by
      rw [← hπ₀1]; exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    infer_instance
  have : IsProbabilityMeasure (μ₀.map Uh₀) := Measure.isProbabilityMeasure_map hUh₀.aemeasurable
  exact abs_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _) (by positivity)
    (h1.trans (add_le_add le_rfl htot)) (h2.trans (add_le_add le_rfl htot))

end Main

/-! ## Averaging over the field -/

section Average

open PurePrivacy1694.KSFinite

variable {n : ℕ}

private lemma isMarkov_of_eq_map {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] (P : Kernel X Y) (σ : Measure S) [IsProbabilityMeasure σ]
    (F : X → S → Y) (hF : Measurable (Function.uncurry F)) (hP : ∀ x, P x = σ.map (F x)) :
    IsMarkovKernel P :=
  ⟨fun x => by
    rw [hP x]; exact Measure.isProbabilityMeasure_map (hF.comp measurable_prodMk_left).aemeasurable⟩

private lemma le_add_of_abs_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ}
    (h : |a.toReal - b.toReal| ≤ t) : a ≤ b + ENNReal.ofReal t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans h
  have h1 : a.toReal ≤ b.toReal + t := by linarith [(abs_le.1 h).2]
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    _ ≤ ENNReal.ofReal (b.toReal + t) := ENNReal.ofReal_le_ofReal h1
    _ = b + ENNReal.ofReal t := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ht, ENNReal.ofReal_toReal hb]

/-- **Lemma A.33, averaged over the field.** The bound (A.47) also holds after averaging both
label probabilities over any probability law `ν` of fields `a φ` (with field-dependent coin
evaluators), drawn independently of the sources of the walk. No measurability in `φ` is assumed:
the averages are lower Lebesgue integrals, which are the probabilities of `S` under the
`ν`-mixtures whenever `φ ↦` the label laws is measurable (e.g. for a countable field space). -/
theorem lemmaA33_average {Φ Ω₀ Ω : Type*} [MeasurableSpace Φ] [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] {R ℓ h Mr ϑ 𝓑 : ℝ} {N : ℕ} (hMr : 0 < Mr) (hϑ : 0 ≤ ϑ) (h𝓑 : 0 ≤ 𝓑)
    (ν : Measure Φ) [IsProbabilityMeasure ν] (a : Φ → (Fin n → ℤ) → ℝ)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] {U₀ Uh₀ : Ω₀ → E n}
    (hU₀ : Measurable U₀) (hUh₀ : Measurable Uh₀) (hU₀law : μ₀.map U₀ = ballUniform n R)
    (hU₀err : μ₀ {ω | ϑ < ‖Uh₀ ω - U₀ ω‖} ≤ ENNReal.ofReal ϑ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {U Uh : Ω → E n}
    (hU : Measurable U) (hUh : Measurable Uh) (hUlaw : μ.map U = ballUniform n ℓ)
    (hUerr : μ {ω | ϑ < ‖Uh ω - U ω‖} ≤ ENNReal.ofReal ϑ)
    (coinProb : Φ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ)
    (hcoin : ∀ φ g g', |min 1 (Real.exp (a φ g' - a φ g)) - coinProb φ g g'| ≤ 2 * ϑ)
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ ϑ)
    (Bd : Set (E n)) (hBd : MeasurableSet Bd)
    (hBd_stable : ∀ y, y ∉ Bd → ∀ y', ‖y' - y‖ ≤ (N + 1) * ϑ →
      cacheKey h y' = cacheKey h y ∧ (y' ∈ closedBall (0 : E n) R ↔ y ∈ closedBall 0 R))
    (hBd_init : PurePrivacy1694.KSCached.ballLaw R Bd ≤ ENNReal.ofReal ((N + 1) * ϑ * 𝓑))
    (hBd_prop : ∀ x ∈ closedBall (0 : E n) R,
      proposal ℓ x Bd ≤ ENNReal.ofReal ((N + 1) * ϑ * 𝓑))
    (P : Φ → Kernel (E n) (E n)) (hP : ∀ φ x, P φ x = stepMeasure (fieldWeight (a φ) h R) R ℓ x)
    (Q : Φ → Kernel (E n) (E n))
    (hQ : ∀ φ y, Q φ y = (stepSrc μ).map (finiteStep h R Uh (coinProb φ) y))
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(∫⁻ φ, ((stepLaw (P φ) (PurePrivacy1694.KSCached.ballLaw R) N).bind (roundKernel Mr)) S
        ∂ν).toReal -
      (∫⁻ φ, ((iterLaw (Q φ) (μ₀.map Uh₀) N).bind ρ) S ∂ν).toReal| ≤
      ϑ * ((N + 1) ^ 2 * 𝓑 + 3 * N + 1 + n + n * (N + 1) / (2 * Mr)) := by
  set T : ℝ := ϑ * ((N + 1) ^ 2 * 𝓑 + 3 * N + 1 + n + n * (N + 1) / (2 * Mr)) with hT
  have hT0 : 0 ≤ T := by positivity
  set f : Φ → ℝ≥0∞ := fun φ =>
    ((stepLaw (P φ) (PurePrivacy1694.KSCached.ballLaw R) N).bind (roundKernel Mr)) S with hf
  set g : Φ → ℝ≥0∞ := fun φ => ((iterLaw (Q φ) (μ₀.map Uh₀) N).bind ρ) S with hg
  have : IsProbabilityMeasure (PurePrivacy1694.KSCached.ballLaw (d := n) R) := by
    have : PurePrivacy1694.KSCached.ballLaw (d := n) R = μ₀.map U₀ := hU₀law.symm
    rw [this]; exact Measure.isProbabilityMeasure_map hU₀.aemeasurable
  have : IsProbabilityMeasure (μ₀.map Uh₀) := Measure.isProbabilityMeasure_map hUh₀.aemeasurable
  have : IsMarkovKernel ρ := ⟨fun y => by rw [hρ y]; infer_instance⟩
  have hf1 : ∀ φ, f φ ≤ 1 := by
    intro φ
    have : IsMarkovKernel (P φ) := isMarkov_of_eq_map (P φ) (stepSrc μ) _
      (measurable_idealStep (measurable_fieldWeight (a φ) h R) R hU) fun x =>
        (hP φ x).trans (stepMeasure_eq_map (measurable_fieldWeight (a φ) h R)
          (fieldWeight_nonneg (a φ) h R) μ hU hUlaw x)
    have : IsProbabilityMeasure (stepLaw (P φ) (PurePrivacy1694.KSCached.ballLaw R) N) := by
      rw [stepLaw_eq_iterLaw]; infer_instance
    exact prob_le_one
  have hg1 : ∀ φ, g φ ≤ 1 := by
    intro φ
    have : IsMarkovKernel (Q φ) := isMarkov_of_eq_map (Q φ) (stepSrc μ) _
      (measurable_finiteStep h R hUh (coinProb φ)) (hQ φ)
    exact prob_le_one
  have hkey : ∀ φ, |(f φ).toReal - (g φ).toReal| ≤ T := fun φ =>
    lemmaA33_core hMr hϑ h𝓑 (a φ) μ₀ hU₀ hUh₀ hU₀law hU₀err μ hU hUh hUlaw hUerr (coinProb φ)
      (hcoin φ) rProb hrProb Bd hBd hBd_stable hBd_init hBd_prop (P φ) (hP φ) (Q φ) (hQ φ) ρ hρ S
  have hfne : ∀ φ, f φ ≠ ⊤ := fun φ => ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 φ)
  have hgne : ∀ φ, g φ ≠ ⊤ := fun φ => ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 φ)
  have hint_le : ∀ u : Φ → ℝ≥0∞, (∀ φ, u φ ≤ 1) → ∫⁻ φ, u φ ∂ν ≤ 1 := fun u hu =>
    (lintegral_mono hu).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hmix : ∀ u v : Φ → ℝ≥0∞, (∀ φ, u φ ≤ v φ + ENNReal.ofReal T) →
      ∫⁻ φ, u φ ∂ν ≤ ∫⁻ φ, v φ ∂ν + ENNReal.ofReal T := by
    intro u v huv
    calc ∫⁻ φ, u φ ∂ν ≤ ∫⁻ φ, (v φ + ENNReal.ofReal T) ∂ν := lintegral_mono huv
      _ = ∫⁻ φ, v φ ∂ν + ENNReal.ofReal T := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact abs_toReal_sub_le (ne_top_of_le_ne_top ENNReal.one_ne_top (hint_le f hf1))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hint_le g hg1)) hT0
    (hmix f g fun φ => le_add_of_abs_le (hfne φ) (hgne φ) (hkey φ))
    (hmix g f fun φ => le_add_of_abs_le (hgne φ) (hfne φ) (by rw [abs_sub_comm]; exact hkey φ))

end Average

/-! ## The finite walk reads a finite uniform tape -/

section Tape

open PurePrivacy1694.KSFinite

variable {n : ℕ}

private lemma measurable_roundU' (q : ℕ) : Measurable (roundU q) := by
  have : roundU q = (fun m : ℕ => (⟨min (m - 1) (gridSize q - 1),
      by have : 0 < gridSize q := by positivity
         omega⟩ : Fin (gridSize q))) ∘
      (fun u : ℝ => ⌈(gridSize q : ℝ) * u⌉₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_ceil (measurable_const_mul _))

/-- The upward-rounded `8c`-bit integer `roundU c v` of `v ∈ (0,1]` decides the dyadic coin
exactly: `roundU c v < m ↔ v ≤ m / 2^{8c}`. -/
theorem roundU_lt_iff (c : ℕ) {v : ℝ} (hv : v ∈ Set.Ioc (0 : ℝ) 1) (m : ℕ) :
    ((roundU c v : ℕ) < m) ↔ v ≤ (m : ℝ) / gridSize c := by
  have hN : (0 : ℝ) < gridSize c := by positivity
  have h1 : 1 ≤ ⌈(gridSize c : ℝ) * v⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (mul_pos hN hv.1)))
  have h2 : ⌈(gridSize c : ℝ) * v⌉₊ ≤ gridSize c := Nat.ceil_le.mpr (by
    calc (gridSize c : ℝ) * v ≤ gridSize c * 1 := by gcongr; exact hv.2
      _ = _ := mul_one _)
  show min (⌈(gridSize c : ℝ) * v⌉₊ - 1) (gridSize c - 1) < m ↔ _
  rw [min_eq_left (by omega), le_div_iff₀ hN, mul_comm v]
  constructor
  · intro h
    exact Nat.ceil_le.mp (by omega)
  · intro h
    have := Nat.ceil_le.mpr h
    omega

/-- The rounded coin integer `roundU c v` of `v ∼ Unif(0,1]` is uniform on `Fin 2^{8c}`. -/
theorem unitUniform_map_roundU (c : ℕ) : unitUniform.map (roundU c) = unifFin (gridSize c) := by
  have hN : (0 : ℝ) < gridSize c := by positivity
  apply Measure.ext_iff_singleton.mpr
  intro k
  rw [Measure.map_apply (measurable_roundU' c) (measurableSet_singleton k), unifFin,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), PMF.uniformOfFintype_apply,
    Fintype.card_fin, unitUniform, Measure.restrict_apply (measurable_roundU' c (measurableSet_singleton k))]
  have hk : (k : ℕ) < gridSize c := k.2
  have hset : roundU c ⁻¹' {k} ∩ Set.Ioc 0 1 =
      Set.Ioc ((k : ℕ) / (gridSize c : ℝ)) (((k : ℕ) + 1 : ℕ) / (gridSize c : ℝ)) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨hvk, hv⟩
      have hlt := (roundU_lt_iff c hv ((k : ℕ) + 1)).mp (by rw [hvk]; omega)
      have hge : ¬ (roundU c v : ℕ) < k := by rw [hvk]; omega
      rw [roundU_lt_iff c hv] at hge
      exact ⟨lt_of_not_ge hge, hlt⟩
    · rintro ⟨h1, h2⟩
      have hk0 : (0 : ℝ) ≤ (k : ℕ) / (gridSize c : ℝ) := by positivity
      have hk1 : (((k : ℕ) + 1 : ℕ) : ℝ) / (gridSize c : ℝ) ≤ 1 := by
        rw [div_le_one hN]; exact_mod_cast hk
      have hv : v ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt hk0 h1, h2.trans hk1⟩
      refine ⟨?_, hv⟩
      have hlt := (roundU_lt_iff c hv ((k : ℕ) + 1)).mpr h2
      have hge : ¬ (roundU c v : ℕ) < k := by
        rw [roundU_lt_iff c hv]; exact not_le.mpr h1
      apply Fin.ext
      omega
  rw [hset, Real.volume_Ioc]
  rw [show (((k : ℕ) + 1 : ℕ) : ℝ) / (gridSize c : ℝ) - (k : ℕ) / (gridSize c : ℝ) =
      (gridSize c : ℝ)⁻¹ by push_cast; field_simp; ring]
  rw [ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]

open Classical in
/-- The finite step as a function of a finite tape `(b, t, k)`: lazy bit `b`, source tape `t`,
and an `8c`-bit coin integer `k`; the coin accepts iff `k < num (κ y) (κ ŷ')`. -/
def finiteStepTape (h R : ℝ) {T : Type*} (src : T → E n) (c : ℕ)
    (num : (Fin n → ℤ) → (Fin n → ℤ) → ℕ) (y : E n) (t : Bool × T × Fin (gridSize c)) : E n :=
  if t.1 = true then y
  else if y + src t.2.1 ∈ closedBall (0 : E n) R ∧
      (t.2.2 : ℕ) < num (cacheKey h y) (cacheKey h (y + src t.2.1))
    then y + src t.2.1 else y

/-- **The finite walk is a finite-bit algorithm.** If the finite source is `Û = src ∘ tape` for a
countable tape type and the acceptance probabilities are dyadic, `num/2^{8c}`, then the finite
step from `y` is a deterministic function of an independent fair bit, the tape (with its law),
and a uniform `8c`-bit integer. -/
theorem finiteStep_map_eq_tape {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {tape : Ω → T} (htape : Measurable tape) (src : T → E n) (c : ℕ)
    (num : (Fin n → ℤ) → (Fin n → ℤ) → ℕ) (h R : ℝ) (y : E n) :
    (stepSrc μ).map (finiteStep h R (src ∘ tape)
        (fun g g' => (num g g' : ℝ) / gridSize c) y) =
      (fairBit.prod ((μ.map tape).prod (unifFin (gridSize c)))).map
        (finiteStepTape h R src c num y) := by
  have htmm : Measurable (Prod.map id (Prod.map tape (roundU c)) :
      Bool × Ω × ℝ → Bool × T × Fin (gridSize c)) :=
    measurable_id.prodMap (htape.prodMap (measurable_roundU' c))
  have hG : Measurable (finiteStepTape h R src c num y) := measurable_of_countable _
  have hae : finiteStep h R (src ∘ tape) (fun g g' => (num g g' : ℝ) / gridSize c) y =ᵐ[stepSrc μ]
      (finiteStepTape h R src c num y) ∘ (Prod.map id (Prod.map tape (roundU c))) := by
    have hnull : stepSrc μ {s : Bool × Ω × ℝ | s.2.2 ∉ Set.Ioc (0 : ℝ) 1} = 0 := by
      have : {s : Bool × Ω × ℝ | s.2.2 ∉ Set.Ioc (0 : ℝ) 1} =
          Set.univ ×ˢ (Set.univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ) := by
        ext s; simp
      rw [this, stepSrc_prod, Measure.prod_prod, unitUniform,
        Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty,
        mul_zero]
    refine measure_mono_null (fun s hs => ?_) hnull
    intro hv
    apply hs
    obtain ⟨b, ω, v⟩ := s
    have hv' : v ∈ Set.Ioc (0 : ℝ) 1 := hv
    show finiteStep h R (src ∘ tape) (fun g g' => (num g g' : ℝ) / gridSize c) y (b, ω, v) =
      finiteStepTape h R src c num y (b, tape ω, roundU c v)
    unfold finiteStep finiteStepTape
    congr 2
    exact propext (and_congr Iff.rfl (roundU_lt_iff c hv' _).symm)
  rw [Measure.map_congr hae, ← Measure.map_map hG htmm]
  congr 1
  rw [stepSrc, ← Measure.map_prod_map _ _ measurable_id (htape.prodMap (measurable_roundU' c)),
    ← Measure.map_prod_map _ _ htape (measurable_roundU' c), Measure.map_id,
    unitUniform_map_roundU]

/-- Independent dyadic label coins are a function of a uniform tape of `8c`-bit integers:
`coinLaw (m/2^{8c})` is the law of `i ↦ 1[kᵢ < mᵢ]` for independent uniform `kᵢ`. -/
theorem coinLaw_dyadic (c : ℕ) (m : Fin n → ℕ) :
    coinLaw (fun i => (m i : ℝ) / gridSize c) =
      (Measure.pi fun _ : Fin n => unifFin (gridSize c)).map
        (fun k i => decide ((k i : ℕ) < m i)) := by
  have hk : Measurable (fun (k : Fin n → Fin (gridSize c)) i => decide ((k i : ℕ) < m i)) :=
    measurable_of_countable _
  have hR : Measurable (fun (v : Fin n → ℝ) i => roundU c (v i)) :=
    measurable_pi_lambda _ fun i => (measurable_roundU' c).comp (measurable_pi_apply i)
  have hae : coinLabels (fun i => (m i : ℝ) / gridSize c) =ᵐ[coinSrc n]
      (fun k i => decide ((k i : ℕ) < m i)) ∘ (fun v i => roundU c (v i)) := by
    have hnull : ∀ i : Fin n, coinSrc n {v | v i ∉ Set.Ioc (0 : ℝ) 1} = 0 := by
      intro i
      have hmap : (coinSrc n).map (fun v => v i) = unitUniform :=
        (measurePreserving_eval (fun _ : Fin n => unitUniform) i).map_eq
      calc coinSrc n {v | v i ∉ Set.Ioc (0 : ℝ) 1}
          = coinSrc n ((fun v : Fin n → ℝ => v i) ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ) := rfl
        _ = unitUniform (Set.Ioc (0 : ℝ) 1)ᶜ := by
            rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioc.compl, hmap]
        _ = 0 := by
            rw [unitUniform, Measure.restrict_apply measurableSet_Ioc.compl,
              Set.compl_inter_self, measure_empty]
    have hall : coinSrc n (⋃ i, {v : Fin n → ℝ | v i ∉ Set.Ioc (0 : ℝ) 1}) = 0 :=
      measure_iUnion_null hnull
    refine measure_mono_null (fun v hv => ?_) hall
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hcon0
    have hcon : ∀ i, v i ∈ Set.Ioc (0 : ℝ) 1 := fun i => by
      by_contra hi
      exact hcon0 ⟨i, hi⟩
    apply hv
    funext i
    simp only [coinLabels, Function.comp_apply]
    exact decide_eq_decide.mpr (roundU_lt_iff c (hcon i) (m i)).symm
  rw [coinLaw, Measure.map_congr hae, ← Measure.map_map hk hR, coinSrc,
    Measure.pi_map_pi (fun _ => (measurable_roundU' c).aemeasurable)]
  simp only [unitUniform_map_roundU]

end Tape

/-! ## Instantiation with Lemmas A.31 and A.32 -/

section Instance

open PurePrivacy1694.KSFinite

variable {n : ℕ}

private lemma measurable_bmRadius' : Measurable bmRadius := by
  unfold bmRadius; fun_prop

private lemma measurable_boxMuller' : Measurable boxMuller := by
  unfold boxMuller
  have := measurable_bmRadius'
  fun_prop

private lemma measurable_pairsToVec' (d : ℕ) : Measurable (pairsToVec d) := by
  apply measurable_pi_lambda
  intro i
  unfold pairsToVec
  split_ifs
  · exact measurable_fst.comp (measurable_pi_apply _)
  · exact measurable_snd.comp (measurable_pi_apply _)

private lemma measurable_boxMullerVec' (d : ℕ) : Measurable (boxMullerVec d) :=
  (WithLp.measurable_toLp 2 _).comp ((measurable_pairsToVec' d).comp
    (measurable_pi_lambda _ (fun j => measurable_boxMuller'.comp (measurable_pi_apply j))))

private lemma measurable_ballPoint' (d : ℕ) (r : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ => ballPoint d r z.1 z.2) := by
  have hrp : Measurable (fun w : ℝ => w ^ (1 / (d : ℝ))) := measurable_id.pow_const _
  unfold ballPoint; fun_prop

private lemma measurable_roundV' (q : ℕ) : Measurable (roundV q) := by
  have : roundV q = (fun m : ℕ => (⟨min m (gridSize q - 1),
      by have : 0 < gridSize q := by positivity
         omega⟩ : Fin (gridSize q))) ∘
      (fun v : ℝ => ⌊(gridSize q : ℝ) * v⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_floor (measurable_const_mul _))

private lemma measurable_ballTapeOf' (q d : ℕ) : Measurable (ballTapeOf q d) := by
  have ht : Measurable (tapeOf q d) :=
    measurable_pi_lambda _ (fun j =>
      ((measurable_roundU' q).comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
        ((measurable_roundV' q).comp (measurable_snd.comp (measurable_pi_apply j))))
  exact ht.prodMap (measurable_roundU' q)

/-- The ideal uniform-ball source of Lemma A.31: `U = r W^{1/n} G/‖G‖₂` from the continuous
inputs. -/
def idealBallSource (r : ℝ) (p : (Fin (numPairs n) → ℝ × ℝ) × ℝ) : E n :=
  ballPoint n r (boxMullerVec n p.1) p.2

/-- The finite uniform-ball source of Lemma A.31 at precision `q`: `Û = r â Ĝ/D`, read from the
finite tape `ballTapeOf q n p`. -/
def finiteBallSource (r : ℝ) (q : ℕ)
    (approx : (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) → E n)
    (ahat : Fin (gridSize q) → ℝ) (Dn : E n → ℝ) (p : (Fin (numPairs n) → ℝ × ℝ) × ℝ) : E n :=
  finiteBall n r (approx (tapeOf q n p.1)) (ahat (roundU q p.2)) (Dn (approx (tapeOf q n p.1)))

private lemma measurable_idealBallSource (r : ℝ) : Measurable (idealBallSource (n := n) r) :=
  (measurable_ballPoint' n r).comp (((measurable_boxMullerVec' n).comp measurable_fst).prodMk
    measurable_snd)

private lemma finiteBallSource_eq (r : ℝ) (q : ℕ)
    (approx : (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) → E n)
    (ahat : Fin (gridSize q) → ℝ) (Dn : E n → ℝ) :
    finiteBallSource r q approx ahat Dn =
      (fun t => finiteBall n r (approx t.1) (ahat t.2) (Dn (approx t.1))) ∘ ballTapeOf q n := rfl

private lemma measurable_finiteBallSource (r : ℝ) (q : ℕ)
    (approx : (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) → E n)
    (ahat : Fin (gridSize q) → ℝ) (Dn : E n → ℝ) :
    Measurable (finiteBallSource r q approx ahat Dn) := by
  rw [finiteBallSource_eq]
  exact (measurable_of_countable _).comp (measurable_ballTapeOf' q n)

/-- With the A.31 ball source, the finite walk step reads a fair bit, the A.31 tape
(`ballTapeLaw`, independent uniform `8q`-bit integers) and a uniform `8c`-bit coin integer. -/
theorem finiteBallStep_tape (r : ℝ) (q : ℕ)
    (approx : (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) → E n)
    (ahat : Fin (gridSize q) → ℝ) (Dn : E n → ℝ) (c : ℕ)
    (num : (Fin n → ℤ) → (Fin n → ℤ) → ℕ) (h R : ℝ) (y : E n) :
    (stepSrc (ballInputLaw n)).map (finiteStep h R (finiteBallSource r q approx ahat Dn)
        (fun g g' => (num g g' : ℝ) / gridSize c) y) =
      (fairBit.prod ((ballTapeLaw q n).prod (unifFin (gridSize c)))).map
        (finiteStepTape h R (fun t => finiteBall n r (approx t.1) (ahat t.2) (Dn (approx t.1)))
          c num y) := by
  rw [finiteBallSource_eq, finiteStep_map_eq_tape (ballInputLaw n) (measurable_ballTapeOf' q n),
    ballTapeOf_law]

/-- Mathlib's `round (t/h)` is a nearest-multiple rounding rule in the sense of Lemma A.32. -/
theorem isNearestRounding_round {h : ℝ} (hh : 0 < h) :
    IsNearestRounding h (fun t => round (t / h)) := by
  intro t
  have h1 := abs_sub_round (t / h)
  have : t - (round (t / h) : ℝ) * h = (t / h - round (t / h)) * h := by
    field_simp
  rw [this, abs_mul, abs_of_pos hh]
  calc |t / h - round (t / h)| * h ≤ 1 / 2 * h := by gcongr
    _ = h / 2 := by ring

/-- **Lemma A.33 (finite simulation of the cached walk), with the sources of Lemma A.31 and the
boundary bound of Lemma A.32.** Let `ϑ = 2^{-k}` with `(N+1)ϑ ≤ min{1, R/2}`. For every cached
field `a`, start and propose with the A.31 uniform-ball sources (precisions
`ballPrecision n k R` and `ballPrecision n k ℓ`, any evaluators within the A.31 tolerances),
accept with any coin probabilities within `2ϑ` of `min{1, exp(a(κ y') − a(κ y))}` and round with
any probabilities within `ϑ` of (A.46). Then on every label set the finite and the ideal
rounded-label laws differ by at most (A.47) with `𝓑_n = boundaryFactor n R ℓ h` of (A.45). -/
theorem lemmaA33 (hn : 1 ≤ n) {R ℓ h Mr : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ) (hh : 0 < h)
    (hMr : 0 < Mr) (k N : ℕ) (hrad : (N + 1) * (1 / (2 : ℝ) ^ k) ≤ min 1 (R / 2))
    (a : (Fin n → ℤ) → ℝ)
    -- Lemma A.31 evaluators of the initial point (radius `R`)
    (approx₀ : (Fin (numPairs n) → Fin (gridSize (ballPrecision n k R)) ×
      Fin (gridSize (ballPrecision n k R))) → E n)
    (happrox₀ : ∀ t i, |approx₀ t i - finiteBoxMuller (ballPrecision n k R) n t i| ≤
      1 / (2 : ℝ) ^ (3 * ballPrecision n k R))
    (ahat₀ : Fin (gridSize (ballPrecision n k R)) → ℝ)
    (hahat₀ : ∀ c, 0 ≤ ahat₀ c ∧ ahat₀ c ≤ dyadicU (ballPrecision n k R) c ^ (1 / (n : ℝ)) ∧
      dyadicU (ballPrecision n k R) c ^ (1 / (n : ℝ)) - ahat₀ c ≤
        1 / (2 : ℝ) ^ (3 * ballPrecision n k R))
    (Dn₀ : E n → ℝ)
    (hDn₀ : ∀ x, ‖x‖ ≤ Dn₀ x ∧ Dn₀ x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * ballPrecision n k R))
    -- Lemma A.31 evaluators of the proposals (radius `ℓ`)
    (approx : (Fin (numPairs n) → Fin (gridSize (ballPrecision n k ℓ)) ×
      Fin (gridSize (ballPrecision n k ℓ))) → E n)
    (happrox : ∀ t i, |approx t i - finiteBoxMuller (ballPrecision n k ℓ) n t i| ≤
      1 / (2 : ℝ) ^ (3 * ballPrecision n k ℓ))
    (ahat : Fin (gridSize (ballPrecision n k ℓ)) → ℝ)
    (hahat : ∀ c, 0 ≤ ahat c ∧ ahat c ≤ dyadicU (ballPrecision n k ℓ) c ^ (1 / (n : ℝ)) ∧
      dyadicU (ballPrecision n k ℓ) c ^ (1 / (n : ℝ)) - ahat c ≤
        1 / (2 : ℝ) ^ (3 * ballPrecision n k ℓ))
    (Dn : E n → ℝ)
    (hDn : ∀ x, ‖x‖ ≤ Dn x ∧ Dn x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * ballPrecision n k ℓ))
    -- Lemma A.30 coin evaluators
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ)
    (hcoin : ∀ g g', |min 1 (Real.exp (a g' - a g)) - coinProb g g'| ≤ 2 * (1 / (2 : ℝ) ^ k))
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ 1 / (2 : ℝ) ^ k)
    -- the walks and the finite rounding as kernels
    (P : Kernel (E n) (E n)) (hP : ∀ x, P x = stepMeasure (fieldWeight a h R) R ℓ x)
    (Q : Kernel (E n) (E n))
    (hQ : ∀ y, Q y = (stepSrc (ballInputLaw n)).map
      (finiteStep h R (finiteBallSource ℓ (ballPrecision n k ℓ) approx ahat Dn) coinProb y))
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(((stepLaw P (PurePrivacy1694.KSCached.ballLaw R) N).bind (roundKernel Mr)) S).toReal -
        (((iterLaw Q ((ballInputLaw n).map
          (finiteBallSource R (ballPrecision n k R) approx₀ ahat₀ Dn₀)) N).bind ρ) S).toReal| ≤
      1 / (2 : ℝ) ^ k * ((N + 1) ^ 2 * boundaryFactor n R ℓ h + 3 * N + 1 + n +
        n * (N + 1) / (2 * Mr)) := by
  set ϑ : ℝ := 1 / (2 : ℝ) ^ k with hϑ_def
  have hϑ : 0 ≤ ϑ := by positivity
  set Erad : ℝ := (N + 1) * ϑ with hErad
  have hE : 0 < Erad := by positivity
  have h𝓑 : 0 ≤ boundaryFactor n R ℓ h := by
    unfold boundaryFactor boundarySlabFactor
    have : 0 < min R ℓ := lt_min hR hℓ
    positivity
  obtain ⟨hU₀law, -, -, hU₀err⟩ :=
    lemmaA31_ball n k hn hR approx₀ happrox₀ ahat₀ hahat₀ Dn₀ hDn₀
  obtain ⟨hUlaw, -, -, hUerr⟩ :=
    lemmaA31_ball n k hn hℓ approx happrox ahat hahat Dn hDn
  have hstable : ∀ y, y ∉ boundaryEvent n R h Erad → ∀ y', ‖y' - y‖ ≤ (N + 1) * ϑ →
      cacheKey h y' = cacheKey h y ∧
        (y' ∈ closedBall (0 : E n) R ↔ y ∈ closedBall 0 R) := by
    intro y hy y' hyy'
    have hd : dist y y' ≤ Erad := by rw [dist_eq_norm, norm_sub_rev]; exact hyy'
    refine ⟨?_, (mem_closedBall_iff_of_not_mem_boundaryEvent n hn hR.le hy hd).symm⟩
    funext i
    exact (round_eq_of_not_mem_boundaryEvent n hn hR.le hh (isNearestRounding_round hh) hy
      hd i).symm
  have hprop : ∀ x ∈ closedBall (0 : E n) R,
      proposal ℓ x (boundaryEvent n R h Erad) ≤
        ENNReal.ofReal ((N + 1) * ϑ * boundaryFactor n R ℓ h) := by
    intro x hx
    rw [← ballUniform_map_add, Measure.map_apply (measurable_const_add x)
      (measurableSet_boundaryEvent n R h Erad)]
    exact boundaryVolume_proposal n hn hR hℓ hh hE hrad hx
  exact lemmaA33_core hMr hϑ h𝓑 a (ballInputLaw n) (measurable_idealBallSource R)
    (measurable_finiteBallSource R _ approx₀ ahat₀ Dn₀) hU₀law hU₀err (ballInputLaw n)
    (measurable_idealBallSource ℓ) (measurable_finiteBallSource ℓ _ approx ahat Dn) hUlaw hUerr
    coinProb hcoin rProb hrProb (boundaryEvent n R h Erad)
    (measurableSet_boundaryEvent n R h Erad) hstable
    (boundaryVolume_uniform n hn hR hℓ hh hE hrad) hprop P hP Q hQ ρ hρ S

end Instance

end

end PurePrivacy1694.KSWalkSim
