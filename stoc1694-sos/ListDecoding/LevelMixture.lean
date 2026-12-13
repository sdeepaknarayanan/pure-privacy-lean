module

public import ListDecoding.Categorical
public import ListDecoding.OracleReplay
public import ListDecoding.ScoreMixture
public import CslibFrontier.Probability.PMF.ToReal
public import CslibFrontier.Probability.PMF.EventBind
public import CslibFrontier.Probability.PMF.TotalProbability

/-!
# Finite execution of the A.69 mixture

The baseline and the level sets use the same public lattice mesh. Each level can
translate its local membership oracle and output through its own lattice center.
The caller supplies separate fair tapes for counting, choosing the component, and
sampling. This file handles the mixture after the threshold oracles are formed.
-/

@[expose] public section

namespace ListDecoding

/-- One membership oracle in the mixture and its local center in global coordinates. -/
structure LevelMixtureComponent (d : ℕ) where
  center : QPoint d
  reply : List Bool → Bool
  coefficient : ℚ

/-- Count one component and multiply its decoded count by the rational coefficient. -/
def levelMixtureWeight {k : ℕ} {State : Type} (count : Turing.MultiTapePTM k Bool State Unit)
    (p : Cited.HKMNGridParams) (ζ β₀ : ℚ) (component : LevelMixtureComponent p.dimension)
    (tape : List Bool) : Option ℚ := do
  let n ← checkedCountHKMN count p component.reply ζ β₀ tape
  if n < 0 then none else some (component.coefficient * n)

/-- Choose one weighted component and translate the returned bounded sample. The baseline
occupies the residual interval. -/
def chooseLevelMixture {k : ℕ} {State : Type} {m : ℕ}
    (sample : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams)
    (component : Option (Fin m) → LevelMixtureComponent p.dimension) (q : ℕ)
    (baseline : ℚ) (weights : Fin m → ℚ) (coins : List Bool) : Option (QPoint p.dimension) :=
  let i := finiteCategorical q baseline weights (coins.take q)
  let C := component i
  sampleHKMNTranslated sample p C.reply C.center (coins.drop q)

/-- Test membership in the public rational lattice intersected with the sampling ball. -/
def inLevelMixtureGrid (p : Cited.HKMNGridParams) (radius : ℚ) (x : QPoint p.dimension) : Bool :=
  decide ((∑ i, (x i) ^ 2) ≤ radius ^ 2 ∧ ∀ i, (x i / p.mesh).den = 1)

/-- Count every component on its own tape and sample from the resulting mixture.
Invalid counts or malformed samples have the fixed global fallback. -/
def runLevelMixture {ks kc : ℕ} {SampleState CountState : Type} {m : ℕ}
    (sample : Turing.MultiTapePTM ks Bool SampleState Unit)
    (count : Turing.MultiTapePTM kc Bool CountState Unit)
    (p : Cited.HKMNGridParams) (radius ζ β₀ : ℚ)
    (component : Option (Fin m) → LevelMixtureComponent p.dimension)
    (countTape : Option (Fin m) → List Bool) (q : ℕ) (sampleTape : List Bool) : QPoint p.dimension :=
  let w := fun i => levelMixtureWeight count p ζ β₀ (component i) (countTape i)
  match w none with
  | none => 0
  | some baseline =>
    if baseline ≤ 0 ∨ (List.finRange m).any (fun i => (w (some i)).isNone) then 0
    else
      let result := chooseLevelMixture sample p component q baseline
        (fun i => (w (some i)).getD 0) sampleTape
      (result.filter (inLevelMixtureGrid p radius)).getD 0

/-- Splitting the public tape into disjoint blocks gives independent causal draws. -/
private theorem splitCoins_law {A B : Type} (q clock : ℕ) (choose : List Bool → A)
    (reply : A → List Bool → B) :
    (MaxCut.coins (q + clock)).map (fun bits => reply (choose (bits.take q)) (bits.drop q)) =
      ((MaxCut.coins q).map choose).bind (fun a => (MaxCut.coins clock).map (reply a)) := by
  rw [MaxCut.coins_add, PMF.map_bind, PMF.bind_map]
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro r
  by_cases hr : r ∈ (MaxCut.coins q).support
  · have hlen := MaxCut.mem_support_coins.mp hr
    rw [PMF.map_comp]
    have hh : ((fun bits => reply (choose (bits.take q)) (bits.drop q)) ∘ (r ++ ·)) =
        reply (choose r) := by
      funext rr
      simp [← hlen]
    rw [hh]
    rfl
  · have hz := ((MaxCut.coins q).apply_eq_zero_iff r).mpr hr
    simp [hz]

/-- The tape-level executable mixture realizes the factorization used in A.69 conditional
on the already computed offsets and counts. -/
theorem chooseLevelMixture_law {k : ℕ} {State : Type} {m : ℕ}
    (sample : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams)
    (component : Option (Fin m) → LevelMixtureComponent p.dimension)
    (q clock : ℕ) (baseline : ℚ) (weights : Fin m → ℚ) :
    (MaxCut.coins (q + clock)).map (chooseLevelMixture sample p component q baseline weights) =
      ((MaxCut.coins q).map (finiteCategorical q baseline weights)).bind (fun i =>
        (Cited.hkmnLaw sample (Cited.hkmnGridBits p)
          {w | (component i).reply w = true} clock (hkmnLatticeWord (d := p.dimension) 0)).map
          (translateHKMNWord p.mesh (component i).center)) := by
  change (MaxCut.coins (q + clock)).map (fun coins =>
    sampleHKMNTranslated sample p ((component (finiteCategorical q baseline weights
      (coins.take q))).reply) ((component (finiteCategorical q baseline weights
      (coins.take q))).center) (coins.drop q)) = _
  rw [splitCoins_law q clock (finiteCategorical q baseline weights)
    (fun i => sampleHKMNTranslated sample p (component i).reply (component i).center)]
  simp_rw [sampleHKMNTranslated_law]


/-- Conditional on the assembled weights and oracle calls, the executable mixture preserves
the pointwise exponential comparison of A.69. -/
theorem chooseLevelMixture_bounds {k : ℕ} {State : Type} {m : ℕ}
    (sample : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams)
    (component : Option (Fin m) → LevelMixtureComponent p.dimension)
    (q clock : ℕ) (baseline : ℚ) (weights : Fin m → ℚ)
    (out : Option (QPoint p.dimension))
    (ζ γ₆ : ℝ) (hγ : γ₆ ≤ ζ / 4)
    (weight localMass : Option (Fin m) → ℝ) (ideal : ℝ) (hi : 0 ≤ ideal)
    (hw : ∀ i, 0 ≤ weight i) (htotal : 0 < ∑ i, weight i) (hl : ∀ i, 0 ≤ localMass i)
    (hround : ScoreMixture.ExpBounds (3 * ζ) (3 * ζ)
      ((∑ i, weight i * localMass i) / ∑ i, weight i) ideal)
    (happrox : ∀ i, ScoreMixture.ExpBounds (ζ + ζ / 8) (ζ + ζ / 8)
      (i.elim (baseline : ℝ) (fun i => (weights i : ℝ))) (weight i))
    (hcat : ∀ i, ScoreMixture.ExpBounds (ζ / 4) (ζ / 4)
      (((MaxCut.coins q).map (finiteCategorical q baseline weights)) i).toReal
      ((i.elim (baseline : ℝ) (fun i => (weights i : ℝ))) /
        ∑ j : Option (Fin m), j.elim (baseline : ℝ) (fun j => (weights j : ℝ))))
    (hsample : ∀ i, ScoreMixture.ExpBounds (2 * γ₆) (2 * γ₆)
      ((((Cited.hkmnLaw sample (Cited.hkmnGridBits p)
        {w | (component i).reply w = true} clock (hkmnLatticeWord (d := p.dimension) 0)).map
          (translateHKMNWord p.mesh (component i).center)) out).toReal) (localMass i)) :
    ScoreMixture.ExpBounds (6 * ζ) (6 * ζ)
      (((MaxCut.coins (q + clock)).map
        (chooseLevelMixture sample p component q baseline weights)) out).toReal ideal := by
  rw [chooseLevelMixture_law, Cslib.Probability.PMF.bind_apply_toReal]
  apply ScoreMixture.conditional_bounds hγ _ hround hi
  exact ScoreMixture.weighted_mixture_bounds
    (fun i _ => happrox i) (fun i _ => hw i) htotal (fun i _ => hcat i)
    (fun i _ => hsample i) (fun i _ => hl i)


/-- Absorb the total probability of a bad shell or inaccurate count in the pointwise law.
The choices used for the final draw are still fresh after conditioning on the first stage. -/
theorem levelMixture_absorb_bad_event {A B : Type} (firstStage : PMF A)
    (lastStage : A → PMF B) (good : Set A) (out : B) {ζ β ideal : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hi : 0 ≤ ideal) (hi₁ : ideal ≤ 1)
    (hβ : β ≤ ζ * ideal / 2) (hbad : (firstStage.toOuterMeasure goodᶜ).toReal ≤ β)
    (hcond : ∀ a ∈ firstStage.support, a ∈ good →
      ScoreMixture.ExpBounds (6 * ζ) (6 * ζ) (lastStage a out).toReal ideal) :
    ScoreMixture.ExpBounds (7 * ζ) (7 * ζ) (firstStage.bind lastStage out).toReal ideal := by
  open Cslib.Probability.PMF in
  have hgood : 1 - β ≤ (firstStage.toOuterMeasure good).toReal := by
    linarith [toOuterMeasure_toReal_add_compl firstStage good]
  have hlo : 0 ≤ Real.exp (-(6 * ζ)) * ideal := mul_nonneg (Real.exp_nonneg _) hi
  have hhi : 0 ≤ Real.exp (6 * ζ) * ideal := mul_nonneg (Real.exp_nonneg _) hi
  apply ScoreMixture.absorb_failure hζ hζ₁ hi hi₁ hβ
  · rw [mul_assoc]
    simpa only [PMF.toOuterMeasure_apply_singleton] using
      (Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul firstStage lastStage good {out}
        hlo hgood (fun a ha hg => by simpa only [PMF.toOuterMeasure_apply_singleton] using (hcond a ha hg).1))
  · have huv := Cslib.Probability.PMF.toOuterMeasure_bind_toReal_le_mul_add_mul firstStage
      lastStage good {out} hhi (by norm_num : 0 ≤ (1 : ℝ))
      (fun a ha hg => by simpa only [PMF.toOuterMeasure_apply_singleton] using (hcond a ha hg).2)
      (fun a _ _ => Cslib.Probability.PMF.toOuterMeasure_toReal_le_one (lastStage a) {out})
    have hgp := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one firstStage good
    rw [PMF.toOuterMeasure_apply_singleton, mul_one] at huv
    calc
      _ ≤ _ := huv
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hgp hhi
        linarith


/-- When all counts decode and the baseline is positive, the only remaining check is
membership in the public output grid. -/
theorem runLevelMixture_of_weights {ks kc : ℕ} {S C : Type} {m : ℕ}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : Cited.HKMNGridParams) (radius ζ β₀ : ℚ)
    (component : Option (Fin m) → LevelMixtureComponent p.dimension)
    (countTape : Option (Fin m) → List Bool) (q : ℕ) (coins : List Bool)
    {baseline : ℚ} (hb : 0 < baseline) (weights : Fin m → ℚ)
    (hbaseline : levelMixtureWeight count p ζ β₀ (component none) (countTape none) = some baseline)
    (hweights : ∀ i, levelMixtureWeight count p ζ β₀ (component (some i))
      (countTape (some i)) = some (weights i)) :
    runLevelMixture sample count p radius ζ β₀ component countTape q coins =
      ((chooseLevelMixture sample p component q baseline weights coins).filter
        (inLevelMixtureGrid p radius)).getD 0 := by
  unfold runLevelMixture
  simp [hbaseline, hweights, hb.not_ge]

end ListDecoding
