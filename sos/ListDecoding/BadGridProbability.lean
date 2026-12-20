module

public import ListDecoding.ScoreGridRatio
public import ListDecoding.BadScoreMass
public import ListDecoding.BadScoreBudget

/-!
# Summing the pointwise bound on the actual output grid
-/

@[expose] public section

open Finset Metric
open scoped ENNReal

namespace ListDecoding

theorem pmf_grid_event_sum {A : Type} (P : PMF A) (G : Finset A) (F : Set A)
    [DecidablePred (fun x => x ∈ F)] (hp : P.support ⊆ (G : Set A)) :
    P.toOuterMeasure F = ∑ j ∈ G.filter (fun j => j ∈ F), P j := by
  classical
  let H := G.filter (fun j => j ∈ F)
  have hEq : F ∩ P.support = (H : Set A) ∩ P.support := by
    ext j
    simp only [H, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨hp h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [P.toOuterMeasure_apply_eq_of_inter_support_eq hEq, PMF.toOuterMeasure_apply_finset]

theorem pmf_grid_event_le_of_pointwise {A : Type} (P : PMF A) (G : Finset A) (F : Set A)
    [DecidablePred (fun x => x ∈ F)] (hp : P.support ⊆ (G : Set A)) (f : A → ℝ) (hf : ∀ x ∈ G, 0 ≤ f x)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ G, (P x).toReal ≤ C * f x) :
    P.toOuterMeasure F ≤ ENNReal.ofReal (C * ∑ x ∈ G.filter (fun x => x ∈ F), f x) := by
  classical
  let H := G.filter (fun x => x ∈ F)
  rw [pmf_grid_event_sum P G F hp, mul_sum]
  have hge (i : A) (hi : i ∈ H) : 0 ≤ C * f i := mul_nonneg hC (hf i (Finset.mem_filter.mp hi).1)
  rw [ENNReal.ofReal_sum_of_nonneg hge]
  apply sum_le_sum
  intro i hi
  have h := ENNReal.ofReal_le_ofReal (hb i (Finset.mem_filter.mp hi).1)
  rwa [ENNReal.ofReal_toReal (P.apply_ne_top i)] at h

private theorem ofRat_rationalGrid (p : Cited.HKMNGridParams) (hm : p.mesh ≠ 0)
    (z : Fin p.dimension → ℤ) :
    ofRat (rationalLatticeEmbedding p hm z) = latticePoint (p.mesh : ℝ) z := by
  ext i
  simp [rationalLatticeEmbedding, latticePoint, ofRat]

noncomputable def localBallGrid (p : Cited.HKMNGridParams) (hp : p.Valid)
    (c : Vec p.dimension) (η : ℝ) : Finset (QPoint p.dimension) :=
  (ballLattice_finite (show (0 : ℝ) < p.mesh by exact_mod_cast hkmnMesh_pos p hp) c η).toFinset.map
    (rationalLatticeEmbedding p (hkmnMesh_pos p hp).ne')

theorem mem_localBallGrid_ball (p : Cited.HKMNGridParams) (hp : p.Valid)
    {c : Vec p.dimension} {η : ℝ} {x : QPoint p.dimension}
    (hx : x ∈ localBallGrid p hp c η) : ofRat x ∈ closedBall c η := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
  rw [ofRat_rationalGrid]
  have hz' : z ∈ ballLattice (p.mesh : ℝ) c η := by simpa only [Set.Finite.mem_toFinset] using hz
  exact hz'

theorem localBallGrid_subset (p : Cited.HKMNGridParams) (hp : p.Valid)
    (ρ : ℚ) (c : Vec p.dimension) (η : ℝ)
    (hsub : closedBall c η ⊆ closedBall 0 (ρ : ℝ)) :
    localBallGrid p hp c η ⊆ levelMixtureGrid p hp ρ := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
  apply Finset.mem_map.mpr
  have hz' : z ∈ ballLattice (p.mesh : ℝ) c η := by simpa only [Set.Finite.mem_toFinset] using hz
  have hρ : z ∈ ballLattice (p.mesh : ℝ) (0 : Vec p.dimension) (ρ : ℝ) := hsub hz'
  refine ⟨z, ?_, rfl⟩
  simpa only [Set.Finite.mem_toFinset] using hρ

theorem localBallGrid_ratio (p : Cited.HKMNGridParams) (hp : p.Valid) (hd : 2 ≤ p.dimension)
    {ρ : ℚ} {η : ℝ} (hη : (p.innerRadius : ℝ) ≤ η) (hρ : η ≤ (ρ : ℝ))
    (c : Vec p.dimension) :
    (localBallGrid p hp c η).Nonempty ∧
      ((levelMixtureGrid p hp ρ).card : ℝ) / (localBallGrid p hp c η).card ≤
        (101 / 100) * ((ρ : ℝ) / η) ^ p.dimension := by
  have hratio := scoreGrid_ball_count_ratio hd
    (show (0 : ℝ) < p.innerRadius by exact_mod_cast hp.2.1) hη hρ
    (show (0 : ℝ) < p.meshAccuracy by exact_mod_cast hp.2.2.2.2.1) hp.2.2.2.2.2 c
  simp only [localBallGrid, levelMixtureGrid, Finset.card_map, ← Set.ncard_eq_toFinset_card,
    ← Finset.card_pos] at ⊢
  simpa only [Cited.HKMNGridParams.mesh, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using hratio

/-- The exact pointwise comparison and count ratio give the score-stage β/8 budget
in the complete algorithm, leaving another β/8 for the public signs. -/
theorem badScore_probability {A : Type} (P : PMF A) (G good : Finset A)
    (hsupp : P.support ⊆ (G : Set A)) (hsub : good ⊆ G) (hne : good.Nonempty)
    (scores : A → ℕ → ℝ) {lam err opt gap ratio β : ℝ} {m : ℕ} (hlam : 0 < lam)
    (herr : 0 ≤ err) (herr' : err ≤ 1 / 4) (hopt : 0 ≤ opt - gap)
    (hhit : ∃ j < m, ∀ x ∈ good, opt ≤ scores x (j + 1))
    (hRatio : (G.card : ℝ) / good.card ≤ (101 / 100) * ratio)
    (hβ : 0 ≤ β)
    (hBudget : (ScoreMixture.baseline lam + m) * Real.exp (-lam * gap) * ratio ≤ β / 12)
    (hApprox : ∀ x ∈ G,
      (P x).toReal ≤ Real.exp err * (ScoreMixture.density lam m (scores x) /
        ∑ z ∈ G, ScoreMixture.density lam m (scores z))) :
    P.toOuterMeasure {x | ∀ j < m, scores x (j + 1) ≤ opt - gap} ≤ ENNReal.ofReal (β / 8) := by
  classical
  let F : Set A := {x | ∀ j < m, scores x (j + 1) ≤ opt - gap}
  let bad := G.filter (fun x => x ∈ F)
  let density x := ScoreMixture.density lam m (scores x)
  let Z := ∑ z ∈ G, density z
  have hpos (x : A) : 0 < density x := by
    unfold density ScoreMixture.density
    exact add_pos_of_pos_of_nonneg (ScoreMixture.baseline_pos hlam)
      (sum_nonneg fun _ _ => Real.exp_nonneg _)
  have hd : 0 ≤ Z := sum_nonneg (fun i _ => (hpos i).le)
  have hbound := pmf_grid_event_le_of_pointwise P G F hsupp (fun x => density x / Z)
    (fun x _ => div_nonneg (hpos x).le hd) (Real.exp_nonneg err) hApprox
  have hideal := ideal_badScore_mass_le (G := G) (good := good) (bad := bad) (err := 0)
    (lam := lam) (optimum := opt) (gap := gap) hlam hopt hsub
    (filter_subset _ _) hne
    (by simpa only [sub_zero] using hhit)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  simp only [sub_zero] at hideal
  have hsum : ∑ x ∈ bad, density x / Z ≤
      (101 / 100) * (β / 12) := by
    rw [← sum_div]
    refine hideal.trans ?_
    calc
      (ScoreMixture.baseline lam + m) * Real.exp (-lam * gap) * ((G.card : ℝ) / good.card)
        ≤ (ScoreMixture.baseline lam + m) * Real.exp (-lam * gap) * ((101 / 100) * ratio) :=
          mul_le_mul_of_nonneg_left hRatio (by positivity [ScoreMixture.baseline_pos hlam])
      _ = (101 / 100) * ((ScoreMixture.baseline lam + m) * Real.exp (-lam * gap) * ratio) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by norm_num)
  have he : Real.exp err ≤ 4 / 3 := by
    calc
      _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr herr'
      _ ≤ _ := by
        have h := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          (show (1 / 4 : ℝ) < 1 by norm_num)
        norm_num at h ⊢
        exact h
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  change Real.exp err * (∑ x ∈ bad, density x / Z) ≤ β / 8
  calc
    _ ≤ Real.exp err * ((101 / 100) * (β / 12)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (4 / 3) * ((101 / 100) * (β / 12)) := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by linarith only [hβ]

end ListDecoding
