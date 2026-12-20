module

public import ListDecoding.Aggregation
public import CslibFrontier.Probability.PMF.EventBind

/-! Utility of the rational DensestBall and pruning stage. -/

@[expose] public section

namespace ListDecoding

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem ofFn_densestCoordinates {d : ℕ} {y : List ℚ} (hy : y.length = d) :
    List.ofFn (fun j : Fin d => y[j.val]!) = y := by
  apply List.ext_getElem
  · simp [hy]
  · intro j hj hj'
    rw [List.getElem_ofFn, getElem!_pos y j hj']

/-- Exact rational squared distance on lists of the prescribed equal length. -/
theorem rationalSqDistance_cast {d : ℕ} {x y : List ℚ}
    (hx : x.length = d) (hy : y.length = d) :
    (rationalSqDistance x y : ℝ) = ‖Cited.densestPoint d x - Cited.densestPoint d y‖ ^ 2 := by
  have hz : x.zipWith (fun a b => (a - b) ^ 2) y =
      List.ofFn (fun j : Fin d => (x[j.val]! - y[j.val]!) ^ 2) := by
    apply List.ext_getElem
    · simp [hx, hy]
    · intro j hj hj'
      have hjx : j < x.length := by simpa [hx, hy] using hj
      have hjy : j < y.length := by simpa [hx, hy] using hj
      simp only [List.getElem_zipWith, List.getElem_ofFn, getElem!_pos x j hjx, getElem!_pos y j hjy]
  rw [rationalSqDistance, hz, List.sum_ofFn, EuclideanSpace.real_norm_sq_eq]
  push_cast
  rfl

/-- Exact normalization of a rational coordinate list. -/
theorem densestPoint_div {d : ℕ} (b : ℚ) {y : List ℚ} (hy : y.length = d) :
    Cited.densestPoint d (y.map (· / b)) = (b : ℝ)⁻¹ • Cited.densestPoint d y := by
  apply PiLp.ext
  intro j
  have hj : j.val < y.length := hy ▸ j.isLt
  have hj' : j.val < (y.map (· / b)).length := by simp [hj]
  change ((((y.map (· / b))[j.val]! : ℚ)) : ℝ) = (b : ℝ)⁻¹ * (y[j.val]! : ℚ)
  rw [getElem!_pos y j.val hj, getElem!_pos (y.map (· / b)) j.val hj', List.getElem_map, Rat.cast_div,
    div_eq_inv_mul]

/-- Exact output rescaling of a rational coordinate list. -/
theorem densestPoint_mul {d : ℕ} (b : ℚ) {y : List ℚ} (hy : y.length = d) :
    Cited.densestPoint d (y.map (b * ·)) = (b : ℝ) • Cited.densestPoint d y := by
  apply PiLp.ext
  intro j
  have hj : j.val < y.length := hy ▸ j.isLt
  have hj' : j.val < (y.map (b * ·)).length := by simp [hj]
  change ((((y.map (b * ·))[j.val]! : ℚ)) : ℝ) = (b : ℝ) * (y[j.val]! : ℚ)
  rw [getElem!_pos y j.val hj, getElem!_pos (y.map (b * ·)) j.val hj', List.getElem_map, Rat.cast_mul]

/-- Counting a ball in the original list counts all repeated candidate records. -/
def candidateBallCount (d : ℕ) (Y : Output) (μ : Vec d) (ρ : ℝ) : ℕ := by
  classical
  exact (Y.filter fun y => decide (‖Cited.densestPoint d y - μ‖ ≤ ρ)).length

theorem candidateBallCount_mono {d : ℕ} (Y : Output) (μ : Vec d) {r r' : ℝ} (h : r ≤ r') :
    candidateBallCount d Y μ r ≤ candidateBallCount d Y μ r' := by
  classical
  induction Y with
  | nil => simp [candidateBallCount]
  | cons y Y ih =>
    by_cases hy : ‖Cited.densestPoint d y - μ‖ ≤ r
    · have hy' := hy.trans h
      simpa [candidateBallCount, hy, hy'] using ih
    · by_cases hy' : ‖Cited.densestPoint d y - μ‖ ≤ r'
      · simp [candidateBallCount, hy, hy'] at ih ⊢
        omega
      · simpa [candidateBallCount, hy, hy'] using ih

theorem AggregationParameters.ballCount_densestInput (p : AggregationParameters)
    {Y : Output} (hY : ∀ y ∈ Y, y.length = p.dimension) (hb : 0 < p.bound)
    (μ : Vec p.dimension) (r : ℝ) :
    Cited.ballCount (p.densestInput Y) ((p.bound : ℝ)⁻¹ • μ) (r / (p.bound : ℝ)) =
      candidateBallCount p.dimension Y μ r := by
  classical
  have hb' : (0 : ℝ) < (p.bound : ℝ) := by exact_mod_cast hb
  unfold Cited.ballCount AggregationParameters.densestInput candidateBallCount
  simp only [Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro y hy
  change decide (‖Cited.densestPoint p.dimension (y.map (· / p.bound)) -
    (p.bound : ℝ)⁻¹ • μ‖ ≤ r / (p.bound : ℝ)) =
      decide (‖Cited.densestPoint p.dimension y - μ‖ ≤ r)
  have hi : (0 : ℝ) < (p.bound : ℝ)⁻¹ := inv_pos.mpr hb'
  rw [densestPoint_div _ (hY y hy), ← smul_sub, norm_smul, Real.norm_of_nonneg hi.le, div_eq_inv_mul]
  exact decide_eq_decide.mpr (mul_le_mul_iff_of_pos_left hi)

private theorem pruneRadius_le {ρ Δ : ℝ} (hΔ : 0 ≤ Δ) (hρ : ρ ≤ (1 + 1 / 4000 : ℝ) * Δ) :
    (1 + 1 / 2000 : ℝ) * ρ ≤ (1 + 1 / 1000 : ℝ) * Δ := by
  have h1 := mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2000)
  nlinarith only [hΔ, h1]

private theorem prune_decide_dist (p : AggregationParameters) {y center : List ℚ}
    (hr : 0 ≤ p.radius) (hy : y.length = p.dimension) (hc : center.length = p.dimension) :
    ((1 + 1 / 2000 : ℚ) * p.radius) ^ 2 < rationalSqDistance y center ↔
      (1 + 1 / 2000 : ℝ) * (p.radius : ℝ) <
        ‖Cited.densestPoint p.dimension y - Cited.densestPoint p.dimension center‖ := by
  have hρ : (0 : ℝ) ≤ (p.radius : ℝ) := by exact_mod_cast hr
  have hcast : (((1 + 1 / 2000 : ℚ) * p.radius) ^ 2 < rationalSqDistance y center) ↔
      ((1 + 1 / 2000 : ℝ) * (p.radius : ℝ)) ^ 2 < (rationalSqDistance y center : ℝ) := by
    have hcast' : (((1 + 1 / 2000 : ℚ) * p.radius) ^ 2 < rationalSqDistance y center) ↔
        ((((1 + 1 / 2000 : ℚ) * p.radius) ^ 2 : ℚ) : ℝ) < (rationalSqDistance y center : ℝ) :=
      Rat.cast_lt.symm
    simpa only [Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_div,
      Rat.cast_ofNat] using hcast'
  rw [hcast, rationalSqDistance_cast hy hc]
  exact sq_lt_sq₀ (mul_nonneg (by norm_num) hρ) (norm_nonneg _)

theorem AggregationParameters.prune_length_add_ballCount (p : AggregationParameters)
    {Y : Output} {center : List ℚ} (hr : 0 ≤ p.radius)
    (hY : ∀ y ∈ Y, y.length = p.dimension) (hc : center.length = p.dimension) :
    (p.prune center Y).length +
      candidateBallCount p.dimension Y (Cited.densestPoint p.dimension center)
        ((1 + 1 / 2000 : ℝ) * (p.radius : ℝ)) = Y.length := by
  classical
  let keep := fun y => decide (‖Cited.densestPoint p.dimension y -
    Cited.densestPoint p.dimension center‖ ≤ (1 + 1 / 2000 : ℝ) * (p.radius : ℝ))
  have heq : p.prune center Y = Y.filter (!keep ·) := by
    unfold AggregationParameters.prune
    apply List.filter_congr
    intro y hy
    change decide (((1 + 1 / 2000 : ℚ) * p.radius) ^ 2 < rationalSqDistance y center) =
      !decide (‖Cited.densestPoint p.dimension y - Cited.densestPoint p.dimension center‖ ≤
        (1 + 1 / 2000 : ℝ) * (p.radius : ℝ))
    have hdist := prune_decide_dist p hr (hY y hy) hc
    by_cases hn : ‖Cited.densestPoint p.dimension y - Cited.densestPoint p.dimension center‖ ≤
        (1 + 1 / 2000 : ℝ) * (p.radius : ℝ)
    · have hq : ¬ ((1 + 1 / 2000 : ℚ) * p.radius) ^ 2 < rationalSqDistance y center :=
        fun h => not_lt_of_ge hn (hdist.mp h)
      simp only [decide_eq_false_iff_not.mpr hq, decide_eq_true hn, Bool.not_true]
    · have hq := hdist.mpr (lt_of_not_ge hn)
      simp only [decide_eq_true hq, decide_eq_false_iff_not.mpr hn, Bool.not_false]
  rw [heq]
  change (Y.filter (!keep ·)).length + (Y.filter keep).length = Y.length
  rw [Nat.add_comm]
  exact (List.length_eq_length_filter_add (l := Y) keep).symm

private theorem hits_of_mem_center {d : ℕ} {centers : Output}
    {center : List ℚ} {μ : Vec d} {err : ℝ} (hmem : center ∈ centers)
    (hlen : center.length = d) (hdist : ‖Cited.densestPoint d center - μ‖ ≤ err) :
    Hits centers μ err := by
  exact ⟨center, hmem, fun j => center[j.val]!, ofFn_densestCoordinates hlen, hdist⟩

private theorem noHit_cons_tail {d : ℕ} {center : List ℚ} {centers : Output}
    {μ : Vec d} {err : ℝ} (h : ¬ Hits (center :: centers) μ err) : ¬ Hits centers μ err := by
  intro hh
  obtain ⟨y, hy, v, hv, hdist⟩ := hh
  exact h ⟨y, List.mem_cons_of_mem _ hy, v, hv, hdist⟩

/-- If a round misses, exact rational pruning preserves every near candidate and its multiplicity. -/
theorem AggregationParameters.prune_preserves_near (p : AggregationParameters)
    {Y : Output} {center : List ℚ} {μ : Vec p.dimension} {Δ : ℝ}
    (hr : 0 ≤ p.radius) (hY : ∀ y ∈ Y, y.length = p.dimension) (hc : center.length = p.dimension)
    (hprune : (1 + 1 / 2000 : ℝ) * (p.radius : ℝ) ≤ (1 + 1 / 1000 : ℝ) * Δ)
    (hfar : (2 + 1 / 1000 : ℝ) * Δ < ‖Cited.densestPoint p.dimension center - μ‖) :
    candidateBallCount p.dimension (p.prune center Y) μ Δ =
      candidateBallCount p.dimension Y μ Δ := by
  classical
  let near := fun y => decide (‖Cited.densestPoint p.dimension y - μ‖ ≤ Δ)
  let keep := fun y => decide (((1 + 1 / 2000 : ℚ) * p.radius) ^ 2 < rationalSqDistance y center)
  change ((Y.filter keep).filter near).length = (Y.filter near).length
  rw [List.filter_comm]
  congr 1
  apply List.filter_eq_self.mpr
  intro y hy
  have hnear : ‖Cited.densestPoint p.dimension y - μ‖ ≤ Δ :=
    of_decide_eq_true (List.mem_filter.mp hy).2
  have htri : ‖Cited.densestPoint p.dimension center - μ‖ ≤
      ‖Cited.densestPoint p.dimension y - Cited.densestPoint p.dimension center‖ +
        ‖Cited.densestPoint p.dimension y - μ‖ := by
    rw [norm_sub_rev (Cited.densestPoint p.dimension y) (Cited.densestPoint p.dimension center)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  apply decide_eq_true
  apply (prune_decide_dist p hr (hY y (List.mem_filter.mp hy).1) hc).2
  linarith only [hnear, hfar, hprune, htri]

/-- A successful round returns a correctly encoded center and removes the required number of points. -/
def AggregationParameters.PruningRoundGood (p : AggregationParameters) (T : ℕ)
    (μ : Vec p.dimension) (Δ : ℝ) (Y : Output) (center : List ℚ) : Prop :=
  center.length = p.dimension ∧
    (candidateBallCount p.dimension Y μ Δ : ℝ) - (T : ℝ) / 4 ≤
      (Y.length : ℝ) - (p.prune center Y).length

/-- The count guarantee holds along the exact adaptive sequence of pruning rounds. -/
def AggregationParameters.PruningTraceGood (p : AggregationParameters) (T : ℕ)
    (μ : Vec p.dimension) (Δ : ℝ) : Output → Output → Prop
  | _, [] => True
  | Y, center :: centers =>
    p.PruningRoundGood T μ Δ Y center ∧
      p.PruningTraceGood T μ Δ (p.prune center Y) centers

private theorem AggregationParameters.pruning_noHit_count (p : AggregationParameters) (T : ℕ)
    (μ : Vec p.dimension) {Δ : ℝ} (hr : 0 ≤ p.radius)
    (hprune : (1 + 1 / 2000 : ℝ) * (p.radius : ℝ) ≤ (1 + 1 / 1000 : ℝ) * Δ)
    {Y centers : Output} (hY : ∀ y ∈ Y, y.length = p.dimension)
    (hgood : p.PruningTraceGood T μ Δ Y centers)
    (hno : ¬ Hits centers μ ((2 + 1 / 1000 : ℝ) * Δ)) :
    (candidateBallCount p.dimension Y μ Δ : ℝ) +
      (centers.length : ℝ) * ((candidateBallCount p.dimension Y μ Δ : ℝ) - (T : ℝ) / 4) ≤
        Y.length := by
  induction centers generalizing Y with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact_mod_cast (List.length_filter_le _ _ :
      candidateBallCount p.dimension Y μ Δ ≤ Y.length)
  | cons center centers ih =>
    obtain ⟨⟨hc, hremoved⟩, htail⟩ := hgood
    have hfar : (2 + 1 / 1000 : ℝ) * Δ < ‖Cited.densestPoint p.dimension center - μ‖ :=
      lt_of_not_ge fun hh => hno (hits_of_mem_center (List.mem_cons_self ..) hc hh)
    have hcount := p.prune_preserves_near hr hY hc hprune hfar
    have hs := ih (Y := p.prune center Y) (fun y hy => hY y (List.mem_filter.mp hy).1) htail (noHit_cons_tail hno)
    rw [hcount] at hs
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith only [hremoved, hs]

/-- The exact pruning trace must hit if the rounds have the paper's count guarantees. -/
theorem AggregationParameters.hits_of_goodPruningTrace (p : AggregationParameters) {T : ℕ}
    (hT : 0 < T) (μ : Vec p.dimension) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hr : 0 ≤ p.radius) (hρ : (p.radius : ℝ) ≤ (1 + 1 / 4000 : ℝ) * Δ)
    {Y centers : Output} (hY : ∀ y ∈ Y, y.length = p.dimension)
    (hsize : Y.length ≤ T * p.candidatesPerBlock)
    (hnear : (9 / 10 : ℝ) * T ≤ candidateBallCount p.dimension Y μ Δ)
    (hrounds : centers.length = p.rounds) (hgood : p.PruningTraceGood T μ Δ Y centers) :
    Hits centers μ ((2 + 1 / 1000 : ℝ) * Δ) := by
  by_contra hno
  have hcount := p.pruning_noHit_count T μ hr (pruneRadius_le hΔ hρ) hY hgood hno
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hcost : (T : ℝ) / 2 <
      (candidateBallCount p.dimension Y μ Δ : ℝ) - (T : ℝ) / 4 := by linarith
  have hprod := mul_le_mul_of_nonneg_left hcost.le (show (0 : ℝ) ≤ (centers.length : ℝ) by positivity)
  have hcap : (Y.length : ℝ) ≤ (T : ℝ) * (p.candidatesPerBlock : ℝ) := by exact_mod_cast hsize
  rw [hrounds, AggregationParameters.rounds, Nat.cast_mul, Nat.cast_ofNat] at hprod hcount
  nlinarith only [hcount, hprod, hcap, hnear, hT']

/-- The zero-center branch already meets the desired radius. -/
theorem AggregationParameters.aggregate_zero_hits (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ) (Y : Output) (tapes : List (List Bool))
    {μ : Vec p.dimension} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hμ : ‖μ‖ ≤ (p.bound : ℝ)) (hz : p.bound ≤ p.radius)
    (hρ : (p.radius : ℝ) ≤ (1 + 1 / 4000 : ℝ) * Δ) :
    Hits (p.aggregate choose budget Y tapes) μ ((2 + 1 / 1000 : ℝ) * Δ) := by
  rw [AggregationParameters.aggregate, ite_eq_left hz]
  apply hits_of_mem_center (center := zeroPoint p.dimension) (by simp) (by simp [zeroPoint])
  have hzero : Cited.densestPoint p.dimension (zeroPoint p.dimension) = 0 := by
    apply PiLp.ext
    intro j
    have hj : j.val < (zeroPoint p.dimension).length := by simp [zeroPoint]
    change (((zeroPoint p.dimension)[j.val]! : ℚ) : ℝ) = 0
    rw [getElem!_pos (zeroPoint p.dimension) j.val hj]
    simp [zeroPoint]
  rw [hzero, zero_sub, norm_neg]
  have hz' : (p.bound : ℝ) ≤ (p.radius : ℝ) := by exact_mod_cast hz
  linarith only [hΔ, hμ, hz', hρ]

private theorem AggregationParameters.densestInput_lengths (p : AggregationParameters)
    {Y : Output} (h : (p.densestInput Y).Valid) : ∀ y ∈ Y, y.length = p.dimension := by
  obtain ⟨_, _, _, _, _, _, _, hY⟩ := h
  intro y hy
  have hm : y.map (· / p.bound) ∈ (p.densestInput Y).points :=
    Multiset.mem_coe.mpr (List.mem_map_of_mem hy)
  simpa [AggregationParameters.densestInput] using (hY _ hm).1

theorem AggregationParameters.densestInput_subset_valid (p : AggregationParameters)
    {Y Z : Output} (hY : (p.densestInput Y).Valid) (hZY : ∀ y ∈ Z, y ∈ Y) :
    (p.densestInput Z).Valid := by
  apply withDensestPoints_valid_of_subset (a := p.densestInput Y) hY
  intro z hz
  change z ∈ (List.map (List.map (· / p.bound)) Z : Multiset (List ℚ)) at hz
  rw [Multiset.mem_coe] at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  exact Multiset.mem_coe.mpr (List.mem_map_of_mem (hZY w hw))

/-- The normalized DensestBall guarantee becomes an exact lower bound on records pruned. -/
theorem AggregationParameters.pruningRoundGood_of_densestCount (p : AggregationParameters)
    (T : ℕ) (μ : Vec p.dimension) {Δ : ℝ} {Y : Output} {center : List ℚ}
    (hb : 0 < p.bound) (hr : 0 ≤ p.radius) (hΔ : Δ ≤ (p.radius : ℝ))
    (hY : ∀ y ∈ Y, y.length = p.dimension) (hc : center.length = p.dimension)
    (hgood : (Cited.ballCount (p.densestInput Y) ((p.bound : ℝ)⁻¹ • μ)
      (p.densestInput Y).radius : ℝ) - (T : ℝ) / 4 ≤
      Cited.ballCount (p.densestInput Y) (Cited.densestPoint p.dimension center)
        ((1 + 1 / 2000 : ℝ) * ((p.densestInput Y).radius : ℝ))) :
    p.PruningRoundGood T μ Δ Y (center.map (p.bound * ·)) := by
  let c := center.map (p.bound * ·)
  have hclen : c.length = p.dimension := by simpa [c] using hc
  have hcast : ((p.densestInput Y).radius : ℝ) = (p.radius : ℝ) / (p.bound : ℝ) := Rat.cast_div _ _
  have hb' : (0 : ℝ) < (p.bound : ℝ) := by exact_mod_cast hb
  have hcenter : (p.bound : ℝ)⁻¹ • Cited.densestPoint p.dimension c =
      Cited.densestPoint p.dimension center := by
    rw [densestPoint_mul p.bound hc, smul_smul, inv_mul_cancel₀ hb'.ne', one_smul]
  have hnear := candidateBallCount_mono Y μ hΔ
  have hnear' : (candidateBallCount p.dimension Y μ Δ : ℝ) ≤
      candidateBallCount p.dimension Y μ (p.radius : ℝ) := by exact_mod_cast hnear
  have hcount := p.ballCount_densestInput hY hb μ (p.radius : ℝ)
  have hremove := p.ballCount_densestInput hY hb (Cited.densestPoint p.dimension c)
    ((1 + 1 / 2000 : ℝ) * (p.radius : ℝ))
  rw [hcenter, mul_div_assoc, ← hcast] at hremove
  rw [hcast, hcount, ← hcast, hremove] at hgood
  have hlen := congrArg (fun n : ℕ => (n : ℝ)) (p.prune_length_add_ballCount hr hY hclen)
  push_cast at hlen
  exact ⟨hclen, by linarith only [hgood, hnear', hlen]⟩

/-- Public loss in one normalized call, at the fixed approximation parameter (1/2000). -/
def AggregationParameters.densestCountLoss (p : AggregationParameters) (C : ℝ) : ℝ :=
  let a := p.densestInput []
  C * a.dimension / a.epsilon * Real.log (2 + a.dimension / ((a.beta : ℝ) * a.radius))

/-- The finite DensestBall count guarantee at the aggregation approximation parameter. -/
def DensestBallCountGuarantee (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ) (C : ℝ) : Prop :=
  ∀ a : Cited.DensestBallInput, a.Valid →
    (Cited.densestBallLaw choose budget a).toOuterMeasure
      {c | ∃ v : Vec a.dimension,
        (Cited.ballCount a v a.radius : ℝ) -
            C * a.dimension / a.epsilon * Real.log (2 + a.dimension / ((a.beta : ℝ) * a.radius)) >
          (Cited.ballCount a (Cited.densestPoint a.dimension c)
            ((1 + 1 / 2000 : ℝ) * a.radius) : ℝ)} ≤ ENNReal.ofReal a.beta

/-- The fixed finite DensestBall contract controls one mapped and rescaled call. -/
theorem AggregationParameters.roundLaw_pruningBad_le (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (budget : Cited.DensestBallInput → ℕ)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = budget a →
      (choose (a, r)).length = a.dimension)
    (C : ℝ) (hguar : DensestBallCountGuarantee choose budget C)
    (T : ℕ) (μ : Vec p.dimension) {Δ : ℝ} {Y : Output} (hY : (p.densestInput Y).Valid)
    (hb : 0 < p.bound) (hr : 0 ≤ p.radius) (hΔ : Δ ≤ (p.radius : ℝ))
    (hloss : p.densestCountLoss C ≤ (T : ℝ) / 4) :
    (p.roundLaw choose budget Y).toOuterMeasure {center | ¬ p.PruningRoundGood T μ Δ Y center} ≤
      ENNReal.ofReal ((p.densestInput Y).beta : ℝ) := by
  let a := p.densestInput Y
  rw [AggregationParameters.roundLaw, PMF.toOuterMeasure_map_apply]
  apply le_trans _ (hguar a hY)
  apply PMF.toOuterMeasure_mono
  intro c hc
  have hc' : c ∈ (Cited.densestBallLaw choose budget a).support := hc.2
  have hcLen : c.length = p.dimension := by
    unfold Cited.densestBallLaw at hc'
    obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc'
    exact hlen a hY _ (List.length_ofFn)
  refine ⟨(p.bound : ℝ)⁻¹ • μ, lt_of_not_ge ?_⟩
  intro hcount
  apply hc.1
  have hloss' : C * a.dimension / a.epsilon *
      Real.log (2 + a.dimension / ((a.beta : ℝ) * a.radius)) ≤ (T : ℝ) / 4 := hloss
  exact p.pruningRoundGood_of_densestCount T μ hb hr hΔ (p.densestInput_lengths hY)
    hcLen ((sub_le_sub_left hloss' _).trans hcount)

/-- Every outcome of the adaptive law records exactly the requested number of centers. -/
theorem AggregationParameters.roundsLaw_support_length (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (budget : Cited.DensestBallInput → ℕ)
    (rounds : ℕ) (Y centers : Output) (h : centers ∈ (p.roundsLaw choose budget rounds Y).support) :
    centers.length = rounds := by
  induction rounds generalizing Y centers with
  | zero =>
    simpa [AggregationParameters.roundsLaw] using congrArg List.length
      (show centers = [] by simpa [AggregationParameters.roundsLaw] using h)
  | succ rounds ih =>
    rw [AggregationParameters.roundsLaw] at h
    obtain ⟨c, _, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨cs, hcs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    simp [ih _ _ hcs]

/-- An adaptive union bound charges one failure budget per call along the actual trace. -/
theorem AggregationParameters.roundsLaw_pruningBad_le (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (budget : Cited.DensestBallInput → ℕ)
    (T : ℕ) (μ : Vec p.dimension) (Δ : ℝ) (δ : ℝ≥0∞)
    (hround : ∀ Y : Output, (p.densestInput Y).Valid →
      (p.roundLaw choose budget Y).toOuterMeasure {center | ¬ p.PruningRoundGood T μ Δ Y center} ≤ δ)
    (rounds : ℕ) {Y : Output} (hY : (p.densestInput Y).Valid) :
    (p.roundsLaw choose budget rounds Y).toOuterMeasure
        {centers | ¬ p.PruningTraceGood T μ Δ Y centers} ≤ (rounds : ℝ≥0∞) * δ := by
  classical
  induction rounds generalizing Y with
  | zero =>
    rw [AggregationParameters.roundsLaw, PMF.toOuterMeasure_pure_apply]
    simp [AggregationParameters.PruningTraceGood]
  | succ rounds ih =>
    rw [AggregationParameters.roundsLaw]
    let Q := fun c => (p.roundsLaw choose budget rounds (p.prune c Y)).map (List.cons c)
    let good := {c | p.PruningRoundGood T μ Δ Y c}
    let bad := {centers | ¬ p.PruningTraceGood T μ Δ Y centers}
    have hcont (c : List ℚ) (hc : c ∈ good) :
        (Q c).toOuterMeasure bad ≤ (rounds : ℝ≥0∞) * δ := by
      have hc' : p.PruningRoundGood T μ Δ Y c := hc
      change ((p.roundsLaw choose budget rounds (p.prune c Y)).map (List.cons c)).toOuterMeasure
        bad ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      apply le_trans (measure_mono (μ := (p.roundsLaw choose budget rounds (p.prune c Y)).toOuterMeasure) ?_)
        (ih (p.densestInput_subset_valid hY fun _ hy => (List.mem_filter.mp hy).1))
      intro cs hbad ht
      exact hbad ⟨hc', ht⟩
    have hfirst : (p.roundLaw choose budget Y).toOuterMeasure goodᶜ ≤ δ := hround Y hY
    change ((p.roundLaw choose budget Y).bind Q).toOuterMeasure bad ≤ _
    calc
      _ ≤ (p.roundLaw choose budget Y).toOuterMeasure goodᶜ + (rounds : ℝ≥0∞) * δ :=
        Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ Q good bad _
          (fun c _ hc => hcont c hc)
      _ ≤ δ + (rounds : ℝ≥0∞) * δ := add_le_add hfirst le_rfl
      _ = _ := by push_cast; rw [add_mul, one_mul, add_comm]

/-- The finite DensestBall and prune law fails to hit with probability at most the full budget. -/
theorem AggregationParameters.roundsLaw_hits_failure_le (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (budget : Cited.DensestBallInput → ℕ)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = budget a →
      (choose (a, r)).length = a.dimension)
    (C : ℝ) (hguar : DensestBallCountGuarantee choose budget C)
    {T : ℕ} (hT : 0 < T) (hS : 0 < p.candidatesPerBlock) (μ : Vec p.dimension)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hb : 0 < p.bound)
    (hΔle : Δ ≤ (p.radius : ℝ)) (hρ : (p.radius : ℝ) ≤ (1 + 1 / 4000 : ℝ) * Δ)
    (hloss : p.densestCountLoss C ≤ (T : ℝ) / 4)
    {Y : Output} (hY : (p.densestInput Y).Valid)
    (hsize : Y.length ≤ T * p.candidatesPerBlock)
    (hnear : (9 / 10 : ℝ) * T ≤ candidateBallCount p.dimension Y μ Δ) :
    (p.roundsLaw choose budget p.rounds Y).toOuterMeasure
      {centers | ¬ Hits centers μ ((2 + 1 / 1000 : ℝ) * Δ)} ≤ ENNReal.ofReal (p.β : ℝ) := by
  let δ := ENNReal.ofReal ((p.densestInput Y).beta : ℝ)
  have hrR : (0 : ℝ) ≤ (p.radius : ℝ) := hΔ.trans hΔle
  have hr : (0 : ℚ) ≤ p.radius := by exact_mod_cast hrR
  have hround : ∀ Z : Output, (p.densestInput Z).Valid →
      (p.roundLaw choose budget Z).toOuterMeasure {c | ¬ p.PruningRoundGood T μ Δ Z c} ≤ δ := by
    intro Z hZ
    exact p.roundLaw_pruningBad_le choose budget hlen C hguar T μ hZ hb hr hΔle hloss
  have htrace := p.roundsLaw_pruningBad_le choose budget T μ Δ δ hround p.rounds hY
  let P := p.roundsLaw choose budget p.rounds Y
  have hm : P.toOuterMeasure {centers | ¬ Hits centers μ ((2 + 1 / 1000 : ℝ) * Δ)} ≤
      P.toOuterMeasure {centers | ¬ p.PruningTraceGood T μ Δ Y centers} := by
    apply PMF.toOuterMeasure_mono
    intro centers hc hgood
    apply hc.1
    exact p.hits_of_goodPruningTrace hT μ hΔ hr hρ (p.densestInput_lengths hY) hsize
      hnear (p.roundsLaw_support_length choose budget _ _ _ hc.2) hgood
  have hδ : (p.rounds : ℝ≥0∞) * δ = ENNReal.ofReal (p.β : ℝ) := by
    dsimp only [δ]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold AggregationParameters.rounds AggregationParameters.densestInput
    push_cast
    have hS' : 0 < (p.candidatesPerBlock : ℝ) := by exact_mod_cast hS
    field_simp
  exact hm.trans (hδ ▸ htrace)

private theorem aggregationTapes_support_length (width rounds : ℕ) {tapes : List (List Bool)}
    (h : tapes ∈ (aggregationTapes width rounds).support) : tapes.length = rounds := by
  induction rounds generalizing tapes with
  | zero =>
    have he : tapes = [] := by simpa [aggregationTapes] using h
    simp [he]
  | succ rounds ih =>
    rw [aggregationTapes] at h
    obtain ⟨tape, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨tail, htail, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    simp [ih htail]

/-- The nonconstant branch of the executable aggregation has exactly the adaptive rounds law. -/
theorem AggregationParameters.aggregate_law_of_radius_lt (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (budget : Cited.DensestBallInput → ℕ)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = budget a →
      (choose (a, r)).length = a.dimension)
    (width : ℕ) {Y : Output} (hY : (p.densestInput Y).Valid)
    (hwidth : ∀ Z : Output, Z.Sublist Y → budget (p.densestInput Z) ≤ width)
    (hrad : p.radius < p.bound) :
    (aggregationTapes width p.rounds).map (p.aggregate choose budget Y) =
      p.roundsLaw choose budget p.rounds Y := by
  calc
    _ = (aggregationTapes width p.rounds).map (p.pruneAndRepeat choose budget Y) := by
      apply Cslib.Probability.PMF.map_congr_on_support
      intro tapes ht
      rw [AggregationParameters.aggregate, ite_eq_right (not_le_of_gt hrad),
        List.take_of_length_le (aggregationTapes_support_length _ _ ht).le]
    _ = _ :=
      p.pruneAndRepeat_law choose budget Y p.rounds width hwidth
        (fun Z hZY r hr => hlen (p.densestInput Z) (p.densestInput_subset_valid hY hZY.subset) r hr)

/-- The executable aggregation succeeds with the full advertised failure budget,
including when its public radius selects the constant branch. -/
theorem AggregationParameters.aggregate_tapes_failure_le (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (budget : Cited.DensestBallInput → ℕ)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = budget a →
      (choose (a, r)).length = a.dimension)
    (C : ℝ) (hguar : DensestBallCountGuarantee choose budget C)
    {T : ℕ} (hT : 0 < T) (hS : 0 < p.candidatesPerBlock) {μ : Vec p.dimension}
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hb : 0 < p.bound) (hμ : ‖μ‖ ≤ (p.bound : ℝ))
    (hΔle : Δ ≤ (p.radius : ℝ)) (hρ : (p.radius : ℝ) ≤ (1 + 1 / 4000 : ℝ) * Δ)
    (hloss : p.radius < p.bound → p.densestCountLoss C ≤ (T : ℝ) / 4)
    {Y : Output} (hY : p.radius < p.bound → (p.densestInput Y).Valid)
    (hsize : Y.length ≤ T * p.candidatesPerBlock)
    (hnear : (9 / 10 : ℝ) * T ≤ candidateBallCount p.dimension Y μ Δ)
    (width : ℕ)
    (hwidth : p.radius < p.bound →
      ∀ Z : Output, Z.Sublist Y → budget (p.densestInput Z) ≤ width) :
    ((aggregationTapes width p.rounds).map (p.aggregate choose budget Y)).toOuterMeasure
      {centers | ¬ Hits centers μ ((2 + 1 / 1000 : ℝ) * Δ)} ≤ ENNReal.ofReal (p.β : ℝ) := by
  by_cases hz : p.bound ≤ p.radius
  · rw [PMF.toOuterMeasure_map_apply]
    have hempty : p.aggregate choose budget Y ⁻¹'
        {centers | ¬ Hits centers μ ((2 + 1 / 1000 : ℝ) * Δ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro tapes ht
      exact ht (p.aggregate_zero_hits choose budget Y tapes hΔ hμ hz hρ)
    rw [hempty, measure_empty]
    exact bot_le
  · have hrad : p.radius < p.bound := lt_of_not_ge hz
    rw [p.aggregate_law_of_radius_lt choose budget hlen width (hY hrad) (hwidth hrad) hrad]
    exact p.roundsLaw_hits_failure_le choose budget hlen C hguar hT hS μ hΔ hb hΔle hρ
      (hloss hrad) (hY hrad) hsize hnear

end

end ListDecoding
