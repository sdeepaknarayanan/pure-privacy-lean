module

public import ListDecoding.GridSize
public import ListDecoding.CertificateScore
public import ListDecoding.ScoreSchedule
public import ListDecoding.FinitePrivacy

/-!
# Count accuracy at the scheduled A.69 failure budget

For a fixed choice of valid shells the checked count replays fail only with the
cited A.10 probabilities. Each allocated tape slice has the prescribed marginal,
so the simultaneous error consumes half of the public failure budget.
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace ListDecoding

theorem scoreSampler_maxCalls_ge_one (p : ScoreSamplerParameters) (hε : 0 < p.epsilon) :
    1 ≤ p.maxCalls := by
  have hl : 0 < p.lambda := div_pos hε (by norm_num)
  unfold ScoreSamplerParameters.maxCalls ScoreSamplerParameters.cap
  exact le_add_of_nonneg_right (by positivity)

theorem scoreSampler_failureBudget_bounds (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hρ : 1 ≤ p.radius) :
    0 < p.failureBudget ∧ p.failureBudget ≤ p.zeta / 4 := by
  have hm := hkmnMesh_pos p.grid hp
  have hmr := scoreSamplerGrid_mesh_le p hp hρ
  have hρ0 := zero_lt_one.trans_le hρ
  have hz : 0 < p.zeta := div_pos hε (by norm_num)
  have hrat0 : 0 < p.grid.mesh / (3 * p.radius) := div_pos hm (by positivity)
  have hrat1 : p.grid.mesh / (3 * p.radius) ≤ 1 :=
    (div_le_one₀ (by positivity)).2 (by linarith)
  have hpow :
      (p.grid.mesh / (3 * p.radius)) ^ p.dimension ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hrat0.le hrat1 p.dimension
  have htwo : (1 : ℚ) ≤ (2 : ℚ) ^ ⌈2 * p.lambda * p.levels⌉₊ :=
    one_le_pow₀ (by norm_num)
  have hdy : ((2 : ℚ) ^ ⌈2 * p.lambda * p.levels⌉₊)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htwo
  unfold ScoreSamplerParameters.failureBudget
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (p.zeta / 4 * 1) * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hpow (by positivity)) hdy (by positivity) (by positivity)
    _ = _ := by ring

/-- The actual count error parameters satisfy the numerical A.10 promises. -/
theorem scoreSampler_countTolerances (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1) (hρ : 1 ≤ p.radius) :
    0 < p.zeta / 2 ∧ p.zeta / 2 < 1 / 2 ∧
      0 < p.failureBudget / (2 * p.maxCalls) ∧ p.failureBudget / (2 * p.maxCalls) < 1 := by
  have hz : 0 < p.zeta := div_pos hε (by norm_num)
  have hz1 : p.zeta ≤ 1 / 32 := div_le_div_of_nonneg_right hε₁ (by norm_num)
  have hm := scoreSampler_maxCalls_ge_one p hε
  obtain ⟨hb, hbup⟩ := scoreSampler_failureBudget_bounds p hp hε hρ
  have hden : 0 < 2 * p.maxCalls := by linarith
  refine ⟨div_pos hz (by norm_num), by linarith, div_pos hb hden, (div_lt_one₀ hden).mpr ?_⟩
  linarith

/-- Keep the rational upper bound on the number of components, before taking the
ceiling used to allocate tape slots. -/
theorem scoreLevels_countCalls_le_rat (p : ScoreSamplerParameters) (width : ℕ)
    (L : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ)
    (offset : ℕ → List Bool) (hε : 0 < p.epsilon)
    (hL : ∀ k, 0 ≤ (L k).1) :
    ((1 + ((List.range p.levels).flatMap fun i =>
      scoreLevelComponents p width (i + 1) (L (i + 1)) (estimate (i + 1)) (offset i)).length : ℕ) : ℚ)
      ≤ p.maxCalls := by
  let b := ⌈8 * p.cap p.levels⌉₊ + 1
  let row := fun i => scoreLevelComponents p width (i + 1) (L (i + 1)) (estimate (i + 1)) (offset i)
  have hterm (i : ℕ) (hi : i ∈ List.range p.levels) : (row i).length ≤ b := by
    dsimp [row, b]
    rw [scoreLevelComponents_length, levelLastIndex]
    apply Nat.add_le_add_right (Nat.ceil_mono ?_)
    have hi' : ((i + 1 : ℕ) : ℚ) ≤ (p.levels : ℚ) := by
      exact_mod_cast Nat.succ_le_iff.mpr (List.mem_range.mp hi)
    unfold ScoreSamplerParameters.cap
    linarith [hL (i + 1)]
  have hlen (l : List ℕ) (hl : ∀ i ∈ l, (row i).length ≤ b) :
      (l.flatMap row).length ≤ l.length * b := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hl i (List.mem_cons_self ..))
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))).trans_eq (Nat.add_comm _ _)
  have hfull := Nat.add_le_add_left (hlen (List.range p.levels) hterm) 1
  rw [List.length_range] at hfull
  have hb : (b : ℚ) ≤ 8 * p.cap p.levels + 3 := by
    have hl : 0 < p.lambda := div_pos hε (by norm_num)
    have hc : 0 ≤ 8 * p.cap p.levels := by unfold ScoreSamplerParameters.cap; positivity
    have ht := Nat.ceil_lt_add_one hc
    dsimp [b]
    push_cast
    linarith
  refine (Nat.cast_le.mpr hfull).trans ?_
  unfold ScoreSamplerParameters.maxCalls
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) 1

theorem scoreSampler_countUnion_budget (p : ScoreSamplerParameters) (hε : 0 < p.epsilon)
    (hp : p.grid.Valid) (hρ : 1 ≤ p.radius) (count : ℕ) (hc : (count : ℚ) ≤ p.maxCalls) :
    (count : ℝ) * (p.failureBudget / (2 * p.maxCalls) : ℚ) ≤ (p.failureBudget : ℝ) / 2 := by
  have hd : 0 < p.maxCalls := by linarith [scoreSampler_maxCalls_ge_one p hε]
  have hβ := (scoreSampler_failureBudget_bounds p hp hε hρ).1.le
  have h : (count : ℚ) * (p.failureBudget / (2 * p.maxCalls)) ≤ p.failureBudget / 2 := calc
    _ ≤ p.maxCalls * (p.failureBudget / (2 * p.maxCalls)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp
  exact_mod_cast h

/-- The full dyadic budget and the per-count budget are small enough for the actual
capped certificate scores, without a separate bound on those scores. -/
theorem scoreSampler_failureBudget_le_certificateAtom
    (p : ScoreSamplerParameters) (hp : p.grid.Valid) (hε : 0 < p.epsilon) (hρ : 1 ≤ p.radius)
    {n d : ℕ} {ι : Type} (system : CertificateSystem n d p.grid.dimension ι) (data : QData n d)
    {point : QPoint p.grid.dimension} (hpoint : point ∈ levelMixtureGrid p.grid hp p.radius) :
    let weight := fun x : QPoint p.grid.dimension =>
      ScoreMixture.density (p.lambda : ℝ) p.levels (certificateScore system data p.lambda (ofRat x))
    let atom := weight point / ∑ x ∈ levelMixtureGrid p.grid hp p.radius, weight x
    (p.failureBudget : ℝ) ≤ (p.zeta : ℝ) / 2 * atom ∧
      ((p.failureBudget / (2 * p.maxCalls) : ℚ) : ℝ) ≤ (p.zeta : ℝ) / 4 * atom := by
  intro weight atom
  have hl : 0 < (p.lambda : ℝ) := by exact_mod_cast (div_pos hε (by norm_num) : 0 < p.lambda)
  have ht : (p.failureBudget : ℝ) ≤ (p.zeta : ℝ) / 2 * atom :=
    scoreSampler_failureBudget_le_atom p hp hε hρ hpoint
      (fun x => certificateScore system data (p.lambda : ℝ) (ofRat x))
      (fun x _ i _ => by
        simpa only [Nat.cast_succ] using certificateScore_le_level system data hl (ofRat x) (i + 1))
  have hm := scoreSampler_maxCalls_ge_one p hε
  have hpos := (scoreSampler_failureBudget_bounds p hp hε hρ).1.le
  have hβ : p.failureBudget / (2 * p.maxCalls) ≤ p.failureBudget / 2 :=
    div_le_div_of_nonneg_left hpos (by norm_num) (by linarith)
  refine ⟨ht, ?_⟩
  calc
    _ ≤ (p.failureBudget : ℝ) / 2 := by exact_mod_cast hβ
    _ ≤ ((p.zeta : ℝ) / 2 * atom) / 2 := div_le_div_of_nonneg_right ht (by norm_num)
    _ = _ := by ring

/-- The standard relative accuracy test for a decoded A.10 estimate. -/
def relativeCountGood (ζ : ℚ) (N : ℕ) (q : ℚ) : Prop :=
  (1 - (ζ : ℝ)) * (N : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (1 + (ζ : ℝ)) * (N : ℝ)

/-- Promised shells contain an accepted lattice point at the local origin. -/
theorem acceptedCount_pos (p : Cited.HKMNGridParams) (hp : p.Valid)
    {γ : ℝ} {K₁ K₂ : Set (Vec p.dimension)} {O : Set (List Bool)}
    (hbody : Cited.HKMNBodyPromise p γ K₁ K₂)
    (horacle : Cited.HKMNMembershipOracle K₁ K₂ O) :
    0 < (Cited.hkmnAcceptedGrid p O).ncard := by
  obtain ⟨_, _, _, _, hinner, _, houter, _⟩ := hbody
  have hfinite := hkmnAcceptedGrid_finite p hp K₁ K₂ O houter horacle
  apply (Set.ncard_pos hfinite).2
  refine ⟨0, ?_⟩
  unfold Cited.hkmnAcceptedGrid
  apply (horacle _).1
  apply hinner
  have hz : ofRat (fun i : Fin p.dimension => p.mesh * ((0 : Fin p.dimension → ℤ) i : ℚ)) = 0 := by
    ext i
    simp [ofRat]
  rw [hz]
  simp [Metric.mem_closedBall, (show (0 : ℝ) ≤ p.innerRadius by exact_mod_cast hp.2.1.le)]

/-- A checked count on a valid shell has the original A.10 error bound, including timeouts. -/
theorem checkedCount_relative_failure_le {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams)
    (hp : p.Valid) (ζ β₀ : ℚ) (hζ : ζ < 1) (clock : ℕ) (reply : List Bool → Bool)
    {γ : ℝ} {K₁ K₂ : Set (Vec p.dimension)}
    (hbody : Cited.HKMNBodyPromise p γ K₁ K₂)
    (horacle : Cited.HKMNMembershipOracle K₁ K₂ {w | reply w = true})
    (hcount : (Cited.hkmnLaw M (Cited.hkmnCountBits p ζ β₀) {w | reply w = true} clock
      (Encoding.encRat 0)).toOuterMeasure {w | ¬ ∃ q, w = Encoding.encRat q ∧
        relativeCountGood ζ (Cited.hkmnAcceptedGrid p {w | reply w = true}).ncard q}
        ≤ ENNReal.ofReal β₀) :
    (MaxCut.coins clock).toOuterMeasure {tape | ¬ ∃ q,
      checkedCountHKMN M p reply ζ β₀ tape = some q ∧
        relativeCountGood ζ (Cited.hkmnAcceptedGrid p {w | reply w = true}).ncard q}
      ≤ ENNReal.ofReal β₀ := by
  have hN := acceptedCount_pos p hp hbody horacle
  let Good := relativeCountGood ζ (Cited.hkmnAcceptedGrid p {w | reply w = true}).ncard
  have hzero : ¬ Good 0 := by
    intro h
    have ha : 0 < (1 - (ζ : ℝ)) := sub_pos.mpr (by exact_mod_cast hζ)
    have hb : (0 : ℝ) < (Cited.hkmnAcceptedGrid p {w | reply w = true}).ncard := by exact_mod_cast hN
    have hh := mul_pos ha hb
    exact (not_le_of_gt hh) (by simpa only [Rat.cast_zero] using h.1)
  have h := checkedCountHKMN_failure_le M p reply ζ β₀ clock Good hzero _ hcount
  rw [PMF.toOuterMeasure_map_apply] at h
  exact h

private theorem fairWindow_law (width offset total : ℕ) (h : offset + width ≤ total) :
    (MaxCut.coins total).map (fun tape => (tape.drop offset).take width) = MaxCut.coins width := by
  have hoff : offset + (total - offset) = total := by omega
  have hwidth : width + (total - offset - width) = total - offset := by omega
  have hdrop := mapCoins_split offset (total - offset) (fun _ tape => tape.take width)
  rw [hoff, PMF.bind_const] at hdrop
  have htake := mapCoins_split width (total - offset - width) (fun tape _ => tape)
  rw [hwidth] at htake
  have hpure : (fun tape => (MaxCut.coins (total - offset - width)).map (fun _ => tape)) =
      (PMF.pure : List Bool → PMF (List Bool)) :=
    funext (PMF.map_const (MaxCut.coins (total - offset - width)))
  rw [hpure, PMF.bind_pure] at htake
  exact hdrop.trans htake

/-- The successful branch of one finite count comprises a canonical accurate estimate. -/
def scoreCountAccurate {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (p : ScoreSamplerParameters)
    (reply : List Bool → Bool) (tape : List Bool) : Prop :=
  ∃ q, checkedCountHKMN M p.grid reply (p.zeta / 2)
    (p.failureBudget / (2 * p.maxCalls)) tape = some q ∧
    relativeCountGood (p.zeta / 2) (Cited.hkmnAcceptedGrid p.grid {w | reply w = true}).ncard q

/-- With the shells fixed, the exact scheduled count block consumes at most half the
public failure budget, even when it has unused slots. -/
theorem scoreSampler_countTapes_failure_le {k : ℕ} {State J : Type} [Fintype J]
    (M : Turing.MultiTapePTM k Bool State Unit) (p : ScoreSamplerParameters)
    (hp : p.grid.Valid) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1) (hρ : 1 ≤ p.radius)
    (C c slots : ℕ) (whereInTape : J → Fin slots) (reply : J → List Bool → Bool)
    (hnum : (Fintype.card J : ℚ) ≤ p.maxCalls)
    (K₁ K₂ : J → Set (Vec p.dimension))
    (hbody : ∀ j, Cited.HKMNBodyPromise p.grid (Cited.hkmnShellTolerance C c p.grid) (K₁ j) (K₂ j))
    (horacle : ∀ j, Cited.HKMNMembershipOracle (K₁ j) (K₂ j) {w | reply j w = true})
    (hcount :
      let ζ := p.zeta / 2
      let β₀ := p.failureBudget / (2 * p.maxCalls)
      let input := Cited.hkmnCountBits p.grid ζ β₀
      let clock := C * (Cited.hkmnCountSize p.grid ζ β₀ + input.length) ^ c
      ∀ j, (Cited.hkmnLaw M input {w | reply j w = true} clock
        (Encoding.encRat 0)).toOuterMeasure {w | ¬ ∃ q, w = Encoding.encRat q ∧
          relativeCountGood ζ (Cited.hkmnAcceptedGrid p.grid {w | reply j w = true}).ncard q}
          ≤ ENNReal.ofReal β₀) :
    let clock := countClock C c p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
    ((MaxCut.coins (slots * clock)).toOuterMeasure {bits | ∃ j,
      ¬ scoreCountAccurate M p (reply j) ((bits.drop ((whereInTape j).val * clock)).take clock)}).toReal
      ≤ (p.failureBudget : ℝ) / 2 := by
  classical
  let ζ := p.zeta / 2
  let β₀ := p.failureBudget / (2 * p.maxCalls)
  let clock := countClock C c p.grid ζ β₀
  let P := MaxCut.coins (slots * clock)
  let take (j : J) (tape : List Bool) := (tape.drop ((whereInTape j).val * clock)).take clock
  let B (j : J) : Set (List Bool) := {tape | ¬ scoreCountAccurate M p (reply j) (take j tape)}
  have htol := scoreSampler_countTolerances p hp hε hε₁ hρ
  have hβ : (0 : ℝ) ≤ β₀ := by exact_mod_cast htol.2.2.1.le
  have hζ₁ : ζ < 1 := htol.2.1.trans (by norm_num)
  have hclk : clock =
      C * (Cited.hkmnCountSize p.grid ζ β₀ + (Cited.hkmnCountBits p.grid ζ β₀).length) ^ c :=
    countClock_eq C c p.grid hp ζ β₀ htol.2.2.1
  have heach (j : J) : P.toOuterMeasure (B j) ≤ ENNReal.ofReal β₀ := by
    have hwin : P.map (take j) = MaxCut.coins clock := by
      apply fairWindow_law
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr (whereInTape j).isLt)
    let bad : Set (List Bool) := {tape | ¬ scoreCountAccurate M p (reply j) tape}
    have hc : (MaxCut.coins clock).toOuterMeasure bad ≤ ENNReal.ofReal β₀ := by
      apply checkedCount_relative_failure_le M p.grid hp ζ β₀ hζ₁ clock (reply j) (hbody j) (horacle j)
      rw [hclk]
      exact hcount j
    calc
      P.toOuterMeasure (B j) = (P.map (take j)).toOuterMeasure bad :=
        (PMF.toOuterMeasure_map_apply (take j) P bad).symm
      _ ≤ _ := hwin ▸ hc
  change (P.toOuterMeasure {tape | ∃ j, tape ∈ B j}).toReal ≤ _
  have heq : {tape | ∃ j, tape ∈ B j} = ⋃ j ∈ (Finset.univ : Finset J), B j := by
    ext tape
    simp
  rw [heq]
  calc
    _ ≤ ∑ j : J, (P.toOuterMeasure (B j)).toReal := by
      rw [← ENNReal.toReal_sum fun j _ => Cslib.Probability.PMF.toOuterMeasure_ne_top P (B j)]
      exact ENNReal.toReal_mono
        (ENNReal.sum_ne_top.2 fun j _ => Cslib.Probability.PMF.toOuterMeasure_ne_top P (B j))
        (MeasureTheory.measure_biUnion_finset_le _ _)
    _ ≤ ∑ j : J, (β₀ : ℝ) := Finset.sum_le_sum (fun j _ => by
      simpa only [ENNReal.toReal_ofReal hβ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (heach j))
    _ = (Fintype.card J : ℝ) * β₀ := by simp [nsmul_eq_mul]
    _ ≤ _ := scoreSampler_countUnion_budget p hε hp hρ _ hnum

end ListDecoding
