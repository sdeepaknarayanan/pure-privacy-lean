module

public import ListDecoding.LevelMixture
public import ListDecoding.LatticeVolume

/-!
# The bounded oracle law in global lattice coordinates
-/

@[expose] public section

namespace ListDecoding

theorem hkmnMesh_pos (p : Cited.HKMNGridParams) (hp : p.Valid) : 0 < p.mesh := by
  obtain ⟨hd, hr, _, _, hγ, _⟩ := hp
  unfold Cited.HKMNGridParams.mesh
  exact div_pos (mul_pos hr hγ) (pow_pos (by exact_mod_cast hd) 3)

theorem hkmnAcceptedGrid_finite (p : Cited.HKMNGridParams) (hp : p.Valid)
    (K₁ K₂ : Set (Vec p.dimension)) (O : Set (List Bool))
    (hOuter : K₂ ⊆ Metric.closedBall 0 (p.outerRadius : ℝ)) (hO : Cited.HKMNMembershipOracle K₁ K₂ O) :
    (Cited.hkmnAcceptedGrid p O).Finite := by
  have hf := ballLattice_finite (show 0 < (p.mesh : ℝ) by exact_mod_cast hkmnMesh_pos p hp)
    (0 : Vec p.dimension) p.outerRadius
  apply hf.subset
  intro z hz
  have ht := hOuter ((hO (fun i => p.mesh * (z i : ℚ))).2 hz)
  simpa [ballLattice, latticePoint, ofRat] using ht

theorem translatedLattice_injective {d : ℕ} {mesh : ℚ} (hm : mesh ≠ 0) (c : QPoint d) :
    Function.Injective (fun z : Fin d → ℤ => fun i => c i + mesh * (z i : ℚ)) := by
  intro x y h
  funext i
  have hi : mesh * (x i : ℚ) = mesh * (y i : ℚ) := add_left_cancel (congrFun h i)
  exact_mod_cast (mul_left_cancel₀ hm hi)

private theorem exponential_le_one_sub {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) :
    Real.exp (-(2 * γ)) ≤ 1 - γ := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * γ))
    (by linarith : 0 ≤ 1 - γ)
  have hp : 0 ≤ γ * (1 - 2 * γ) := mul_nonneg hγ (by linarith)
  have h1 : 1 ≤ (1 - γ) * Real.exp (2 * γ) := by nlinarith only [h, hp]
  rw [Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h1

open Classical in
/-- The translated bounded sampling law is pointwise exponentially close to the
uniform law of the translated accepted set, including every timeout. -/
theorem translatedSampler_exp_bounds {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams) (hp : p.Valid)
    (reply : List Bool → Bool) (center : QPoint p.dimension) (clock : ℕ)
    (haccuracy : (p.meshAccuracy : ℝ) ≤ 1 / 2) :
    let O : Set (List Bool) := {w | reply w = true}
    let G := Cited.hkmnAcceptedGrid p O
    let law := Cited.hkmnLaw M (Cited.hkmnGridBits p) O clock (hkmnLatticeWord (d := p.dimension) 0)
    (∀ w ∈ law.support, ∃ z ∈ G, w = hkmnLatticeWord z) →
    (∀ z ∈ G, ENNReal.ofReal ((1 - (p.meshAccuracy : ℝ)) / (G.ncard : ℝ)) ≤ law (hkmnLatticeWord z) ∧
      law (hkmnLatticeWord z) ≤ ENNReal.ofReal ((1 + (p.meshAccuracy : ℝ)) / (G.ncard : ℝ))) →
    ∀ x : QPoint p.dimension,
      ScoreMixture.ExpBounds (2 * p.meshAccuracy) (2 * p.meshAccuracy)
      (((MaxCut.coins clock).map (sampleHKMNTranslated M p reply center)) (some x)).toReal
      (if x ∈ (fun z : Fin p.dimension → ℤ => fun i => center i + p.mesh * (z i : ℚ)) '' G
        then 1 / (G.ncard : ℝ) else 0) := by
  classical
  intro O G law hsupport hpoint x
  let translate : (Fin p.dimension → ℤ) → QPoint p.dimension :=
    fun z i => center i + p.mesh * (z i : ℚ)
  let P := (MaxCut.coins clock).map (sampleHKMNTranslated M p reply center)
  have hγ : 0 ≤ (p.meshAccuracy : ℝ) := by exact_mod_cast hp.2.2.2.2.1.le
  change ScoreMixture.ExpBounds (2 * p.meshAccuracy) (2 * p.meshAccuracy) (P (some x)).toReal
    (if x ∈ translate '' G then 1 / (G.ncard : ℝ) else 0)
  by_cases hx : x ∈ translate '' G
  · rw [ite_eq_left hx]
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨hlo, hhi⟩ := sampleHKMNTranslated_pointwise M p hp reply center clock z _ _
      (fun w hw => by obtain ⟨a, _, ha⟩ := hsupport w hw; exact ⟨a, ha⟩) (hpoint z hz)
    have hlow := ENNReal.toReal_mono (P.apply_ne_top _) hlo
    have hhigh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rw [ENNReal.toReal_ofReal (by positivity)] at hhigh
    rw [ENNReal.toReal_ofReal (div_nonneg (by linarith : 0 ≤ 1 - (p.meshAccuracy : ℝ)) (Nat.cast_nonneg G.ncard))] at hlow
    refine ⟨?_, ?_⟩
    · calc
        _ ≤ (1 - (p.meshAccuracy : ℝ)) * (1 / (G.ncard : ℝ)) :=
          mul_le_mul_of_nonneg_right (exponential_le_one_sub hγ haccuracy) (by positivity)
        _ = _ := by ring
        _ ≤ _ := hlow
    · calc
        _ ≤ (1 + (p.meshAccuracy : ℝ)) / (G.ncard : ℝ) := hhigh
        _ = (1 + (p.meshAccuracy : ℝ)) * (1 / (G.ncard : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * (p.meshAccuracy : ℝ))])
          (by positivity)
  · rw [ite_eq_right hx]
    have hzero : P (some x) = 0 := by
      apply (P.apply_eq_zero_iff _).mpr
      intro hs
      have he : P = law.map (translateHKMNWord p.mesh center) := sampleHKMNTranslated_law M p reply center clock
      rw [he] at hs
      obtain ⟨w, hw, hword⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
      obtain ⟨z, hz, rfl⟩ := hsupport w hw
      rw [translateHKMNWord_lattice] at hword
      exact hx ⟨z, hz, Option.some.inj hword⟩
    simp [ScoreMixture.ExpBounds, hzero]

end ListDecoding
