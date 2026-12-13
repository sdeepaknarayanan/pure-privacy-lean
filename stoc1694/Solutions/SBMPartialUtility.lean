import Solutions.SBMPartialBranch
import Solutions.SBMPartialDecodeTransfer
import Solutions.KSA37Utility

set_option autoImplicit false

/-!
# Utility of the exact gated law of the finite SBM algorithm

The five failure events in Proposition A.22 are the SBM noise event, two
scalar errors, rank-four RIP failure, and the conditional sketch error.
This module composes the actual `SBM.Gated.algorithmLaw` and proves the
total failure bound with the same rational test and rational spectral
rounding on both branches. Its premises are the probability and decoder
guarantees of the subroutines, before any bit-time accounting.
-/

open MeasureTheory
open scoped ENNReal Matrix
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.SBMPartial

variable {n : ℕ}

private theorem eventProb_compl {Ω : Type*} (p : PMF Ω) (E : Set Ω) :
    KSMain.eventProb p Eᶜ = 1 - KSMain.eventProb p E := by
  let _ : MeasurableSpace Ω := ⊤
  have hE : MeasurableSet E := MeasurableSpace.measurableSet_top
  unfold KSMain.eventProb
  rw [← p.toMeasure_apply_eq_toOuterMeasure_apply hE.compl,
    ← p.toMeasure_apply_eq_toOuterMeasure_apply hE, ← measureReal_def, ← measureReal_def,
    probReal_compl_eq_one_sub hE]

private theorem outer_ne_top {Ω : Type*} (p : PMF Ω) (E : Set Ω) :
    p.toOuterMeasure E ≠ ⊤ := by
  have h : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    ((MeasureTheory.measure_mono (Set.subset_univ E)).trans h.le)

private theorem eventProb_mono {Ω : Type*} (p : PMF Ω) {E F : Set Ω}
    (h : E ⊆ F) : KSMain.eventProb p E ≤ KSMain.eventProb p F :=
  ENNReal.toReal_mono (outer_ne_top p F) (MeasureTheory.measure_mono h)

private theorem eventProb_union_le {Ω : Type*} (p : PMF Ω) (E F : Set Ω) :
    KSMain.eventProb p (E ∪ F) ≤ KSMain.eventProb p E + KSMain.eventProb p F := by
  unfold KSMain.eventProb
  have hE := outer_ne_top p E
  have hF := outer_ne_top p F
  rw [← ENNReal.toReal_add hE hF]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hE, hF⟩) (measure_union_le E F)

/-- A near-optimal feasible witness with the residual slack needed to use the
public decoder's additional tolerance of (1/8). The paper's penalized score
gives residual at most (1/2+24/128=11/16), so (3/4) suffices here. -/
def sketchWitness {m : ℕ} (G : Graph n) (ξ : Fin m → Fin n → Fin n → Bool)
    (point : Fin m → ℝ) (u : ℝ) : Prop :=
  ∃ X ∈ elliptope n, empiricalOpt G - u ≤ empiricalScore G X ∧
    PurePrivacy1694.Cited.eNorm (fun k => KSMain.signSketch ξ X k - point k) ≤ 3 / 4

/-- Proposition A.22's (1-7e^{-n}) utility bound for the exact finite gated law.
The map law is the independent uniform sign law. The two scalar tails are
conditional on the graph, and the sketch tail is conditional on the graph,
accepted scalar output, and public map. -/
theorem a22_utility (hGroth : Cited.RealGrothendieck)
    (hn : 2 ≤ n) (C₀ : ℕ) {α d γ : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    {α₀ ε₀ : ℚ} (hα₀ : 0 < α₀) (hα₀small : (α₀ : ℝ) ≤ α / 2) (hε₀ : 0 < ε₀)
    (hd : 0 < d) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hsize : d * (1 + γ) ≤ n)
    (hstat : max ((2 : ℝ) ^ 30) (2 ^ 14 * ((C₀ : ℝ) + 1)) / (α₀ : ℝ) ^ 4 ≤ γ ^ 2 * d)
    (hpriv : max ((2 : ℝ) ^ 30) (2 ^ 14 * ((C₀ : ℝ) + 1)) / (α₀ : ℝ) ^ 2 ≤
      (ε₀ : ℝ) * γ * d)
    {R W : Type*} (scalars : Graph n → PMF R) (released : R → ℚ × ℚ)
    (sketch : Graph n → R → (Fin (C₀ * n) → Fin n → Fin n → Bool) → PMF W)
    (point : W → Fin (C₀ * n) → ℝ)
    (decode : R → (Fin (C₀ * n) → Fin n → Fin n → Bool) → W → Matrix (Fin n) (Fin n) ℚ)
    (u : ℝ) (hu : u ≤ 24 * ((C₀ : ℝ) + 1) * n / (ε₀ : ℝ))
    (hscalarEdges : ∀ G,
      eventProb (scalars G) {r | 4 * n / (ε₀ : ℝ) < |((released r).1 : ℝ) - edgeCount G|} ≤
        2 * Real.exp (-(n : ℝ)))
    (hscalarScore : ∀ G,
      eventProb (scalars G) {r | 8 * n / (ε₀ : ℝ) < |((released r).2 : ℝ) - empiricalOpt G|} ≤
        2 * Real.exp (-(n : ℝ)))
    (hRIP : 1 - Real.exp (-(n : ℝ)) ≤
      eventProb (PMF.uniformOfFintype (Fin (C₀ * n) → Fin n → Fin n → Bool))
        {ξ | Cited.RankRIP 4 (1 / 10) ξ})
    (hSketch : ∀ G r ξ,
      SBM.Gated.a21Accept n C₀ α₀ ε₀ (released r) = true → Cited.RankRIP 4 (1 / 10) ξ →
      eventProb (sketch G r ξ) {w | ¬ sketchWitness G ξ (point w) u} ≤ Real.exp (-(n : ℝ)))
    (hDecode : ∀ r ξ w,
      (spectralRealMatrix (decode r ξ w)) ∈ elliptope n ∧
      ∀ X ∈ elliptope n,
        PurePrivacy1694.Cited.eNorm (fun k =>
            KSMain.signSketch ξ (spectralRealMatrix (decode r ξ w)) k - point w k) ≤
          PurePrivacy1694.Cited.eNorm (fun k => KSMain.signSketch ξ X k - point w k) + 1 / 8) :
    ∀ x : Label n, 1 - 7 * Real.exp (-(n : ℝ)) ≤
      eventProb ((sbmLaw d γ x).bind
        (SBM.Gated.algorithmLaw scalars (fun r => SBM.Gated.a21Accept n C₀ α₀ ε₀ (released r))
          (fun _ => true) (PMF.uniformOfFintype (Fin (C₀ * n) → Fin n → Fin n → Bool))
          sketch (fun r ξ w => spectralRound (decode r ξ w) α₀)))
        {z | error z x ≤ α} := by
  classical
  let M := Fin (C₀ * n) → Fin n → Fin n → Bool
  let mapLaw : PMF M := PMF.uniformOfFintype M
  let gate (r : R) := SBM.Gated.a21Accept n C₀ α₀ ε₀ (released r)
  let round (r : R) (ξ : M) (w : W) := spectralRound (decode r ξ w) α₀
  let A := SBM.Gated.algorithmLaw scalars gate (fun _ => true) mapLaw sketch round
  let q := Real.exp (-(n : ℝ))
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hn₀ : 0 < n := by omega
  have hαR : (0 : ℝ) < α₀ := by exact_mod_cast hα₀
  have hαhalf' : α₀ < 1 / 2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    linarith
  have hαquarter : α₀ < 1 / 4 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    linarith
  have hεR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  have hC₀ : (0 : ℚ) ≤ C₀ := by positivity
  have hγ' : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1.le, hγ.2⟩
  have hαrange : (α₀ : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hαR, by linarith⟩
  obtain ⟨hdlarge, hepslarge, hnlarge, hsizeα, hsignalD, hsignalE⟩ :=
    gateSignalConsequences hd hγ hαrange hεR hsize hstat hpriv
  let scalarGood (G : Graph n) : Set R :=
    {r | |((released r).1 : ℝ) - edgeCount G| ≤ 4 * n / (ε₀ : ℝ) ∧
      |((released r).2 : ℝ) - empiricalOpt G| ≤ 8 * n / (ε₀ : ℝ)}
  let mapGood : Set M := {ξ | Cited.RankRIP 4 (1 / 10) ξ}
  have hbadMap : eventProb mapLaw mapGoodᶜ ≤ q := by
    rw [eventProb_compl]
    linarith only [hRIP]
  have hbadScalar (G : Graph n) : eventProb (scalars G) (scalarGood G)ᶜ ≤ 4 * q := by
    let E : Set R := {r | 4 * n / (ε₀ : ℝ) < |((released r).1 : ℝ) - edgeCount G|}
    let F : Set R := {r | 8 * n / (ε₀ : ℝ) < |((released r).2 : ℝ) - empiricalOpt G|}
    have heq : (scalarGood G)ᶜ = E ∪ F := by
      apply Set.ext
      intro r
      change (¬ (|((released r).1 : ℝ) - edgeCount G| ≤ 4 * n / (ε₀ : ℝ) ∧
        |((released r).2 : ℝ) - empiricalOpt G| ≤ 8 * n / (ε₀ : ℝ))) ↔
        (4 * n / (ε₀ : ℝ) < |((released r).1 : ℝ) - edgeCount G| ∨
          8 * n / (ε₀ : ℝ) < |((released r).2 : ℝ) - empiricalOpt G|)
      simp only [not_and_or, not_le]
    rw [heq]
    exact (eventProb_union_le (scalars G) E F).trans
      (by linarith only [hscalarEdges G, hscalarScore G])
  intro x
  let noiseGood : Set (Graph n) := {G | noiseSup d γ x G ≤ 9 * n * Real.sqrt d}
  let good : Set (Label n) := {z | error z x ≤ α}
  let bad := goodᶜ
  have hd₁ : 1 ≤ d := by linarith
  have hbadNoise : eventProb (sbmLaw d γ x) noiseGoodᶜ ≤ q := by
    have h := uniformNoise_simple hGroth hn hd₁ hγ' x hsize
    rw [eventProb_compl]
    linarith only [h]
  have hbadBranch (G : Graph n) (hnoise : G ∈ noiseGood) (r : R) (hsc : r ∈ scalarGood G) :
      eventProb (SBM.Gated.branchLaw gate (fun _ => true) mapLaw sketch round G r) bad ≤ 2 * q := by
    obtain ⟨-, -, hdegreeLo, hdegreeHi⟩ :=
      degreeScaleBounds hnlarge hdlarge hγ' x hsize G hε₀ hepslarge (released r).1 hnoise hsc.1
    obtain ⟨herror, hbudget⟩ := gateScale_errors hnlarge hd hγ' x hsize G hC₀ hε₀ (released r)
      hnoise hdegreeLo hsc.2 (by simpa using hu)
    cases hgate : gate r with
    | false =>
      have hfallback : error (fun _ => true) x ≤ α := (rejecting_error hnlarge hd hγ x hsize
        hC₀ hα₀ hαhalf' hε₀ (released r) hgate hdegreeHi herror hsignalD
        (by simpa using hsignalE)).trans (by linarith)
      have hnot : (fun _ => true) ∉ bad := fun h => h hfallback
      rw [SBM.Gated.branchLaw, hgate]
      change eventProb (PMF.pure (fun _ => true)) bad ≤ _
      unfold KSMain.eventProb
      rw [PMF.toOuterMeasure_pure_apply, if_neg hnot, ENNReal.toReal_zero]
      positivity
    | true =>
      simp only [SBM.Gated.branchLaw, hgate, ↓reduceIte, SBM.Gated.acceptedLaw]
      have hgoodMap (ξ : M) (hξ : ξ ∈ mapGood) :
          eventProb ((sketch G r ξ).map (round r ξ)) bad ≤ q := by
        rw [KSGlue.eventProb_map]
        have hsub : (round r ξ) ⁻¹' bad ⊆ {w | ¬ sketchWitness G ξ (point w) u} := by
          intro w hw hwit
          obtain ⟨X, hX, hscore, hxres⟩ := hwit
          obtain ⟨hY, hYbound⟩ := hDecode r ξ w
          have hyres := hYbound X hX
          have htransfer := decode_planted_deficit_of_residuals hn₀ ξ hξ x hX hY (point w)
            (by linarith only [hxres]) (by linarith only [hxres, hyres])
          have hdeficit := accepting_quadraticDeficit hnlarge hd hγ' x hsize G hC₀ hα₀
            hαhalf' hε₀ (released r) hgate herror hbudget hsizeα hX hscore htransfer
          have hout := accepted_rounding_error hn hα₀ hαquarter x (decode r ξ w) hY hdeficit
          exact hw (hout.trans (by linarith))
        exact (eventProb_mono (sketch G r ξ) hsub).trans (hSketch G r ξ hgate hξ)
      exact (KSA37.eventProb_bind_le_of_good mapLaw
        (fun ξ => (sketch G r ξ).map (round r ξ)) mapGood bad hq hgoodMap).trans
        (by linarith only [hbadMap])
  have hbadGraph (G : Graph n) (hG : G ∈ noiseGood) : eventProb (A G) bad ≤ 6 * q := by
    unfold A SBM.Gated.algorithmLaw
    exact (KSA37.eventProb_bind_le_of_good (scalars G)
      (SBM.Gated.branchLaw gate (fun _ => true) mapLaw sketch round G) (scalarGood G)
      bad (by positivity) (hbadBranch G hG)).trans (by linarith only [hbadScalar G])
  have htotal : eventProb ((sbmLaw d γ x).bind A) bad ≤ 7 * q :=
    (KSA37.eventProb_bind_le_of_good (sbmLaw d γ x) A noiseGood bad (by positivity) hbadGraph).trans
      (by linarith only [hbadNoise])
  change eventProb ((sbmLaw d γ x).bind A) goodᶜ ≤ 7 * q at htotal
  rw [eventProb_compl] at htotal
  change 1 - 7 * q ≤ eventProb ((sbmLaw d γ x).bind A) good
  linarith only [htotal]

end PurePrivacy1694.SBMPartial
