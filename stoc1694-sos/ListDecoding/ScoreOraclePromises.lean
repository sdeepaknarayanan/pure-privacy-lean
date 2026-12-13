module

public import ListDecoding.GridCountBudget
public import ListDecoding.OffsetShell
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# The convex-body promises for A.69

The good-offset condition is tested in global coordinates. The actual oracle
uses coordinates relative to a lattice-rounded lowball center. Translation
preserves volume and supplies the prescribed inner and outer radii.
-/

@[expose] public section

open MeasureTheory Metric Set Turing.MultiTapeTM
open scoped ENNReal

namespace ListDecoding

/-- One clipped deficit sublevel in the global sampling ball. -/
noncomputable def scoreGlobalBody (p : ScoreSamplerParameters) (deficit : Vec p.dimension → ℝ)
    (threshold : ℝ) : Set (Vec p.dimension) :=
  closedBall 0 (p.radius : ℝ) ∩ {x | deficit x ≤ threshold}

/-- Translate the global sublevel so the lattice center is at the origin. -/
noncomputable def scoreLocalBody (p : ScoreSamplerParameters) (deficit : Vec p.dimension → ℝ)
    (center : QPoint p.dimension) (threshold : ℝ) : Set (Vec p.dimension) :=
  (fun x => ofRat center + x) ⁻¹' scoreGlobalBody p deficit threshold

private theorem scoreGlobalBody_closed (p : ScoreSamplerParameters) {deficit : Vec p.dimension → ℝ}
    (hdef : Continuous deficit) (t : ℝ) : IsClosed (scoreGlobalBody p deficit t) :=
  isClosed_closedBall.inter (isClosed_le hdef continuous_const)

private theorem scoreLocalBody_volume (p : ScoreSamplerParameters) {deficit : Vec p.dimension → ℝ}
    (hdef : Continuous deficit) (center : QPoint p.dimension) (t : ℝ) :
    volume (scoreLocalBody p deficit center t) = volume (scoreGlobalBody p deficit t) := by
  unfold scoreLocalBody
  exact (measurePreserving_add_left (volume : Measure (Vec p.dimension)) (ofRat center)).measure_preimage
    (scoreGlobalBody_closed p hdef t).measurableSet.nullMeasurableSet

theorem jointShellTolerance_le (grid : Cited.HKMNGridParams) (hp : grid.Valid)
    (Cs cs Cc cc : ℕ) :
    (jointShellTolerance grid Cs cs Cc cc : ℝ) ≤ Cited.hkmnShellTolerance Cs cs grid ∧
    (jointShellTolerance grid Cs cs Cc cc : ℝ) ≤ Cited.hkmnShellTolerance Cc cc grid := by
  simp only [jointShellTolerance, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat,
    Cited.hkmnShellTolerance, samplerSize_eq grid hp]
  exact ⟨inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (le_max_left _ _)),
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))⟩

private theorem hkmnBodyPromise_mono {grid : Cited.HKMNGridParams} (hp : grid.Valid)
    {γ γ' : ℝ} (hγ : 0 ≤ γ) (hle : γ ≤ γ') {K₁ K₂ : Set (Vec grid.dimension)}
    (h : Cited.HKMNBodyPromise grid γ K₁ K₂) : Cited.HKMNBodyPromise grid γ' K₁ K₂ := by
  obtain ⟨hc₁, hc₂, hv₁, hv₂, hin, hnested, hout, hvol⟩ := h
  have hr : (0 : ℝ) < grid.innerRadius := by exact_mod_cast hp.2.1
  refine ⟨hc₁, hc₂, hv₁, hv₂, hin, hnested, hout, hvol.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine pow_le_pow_left₀ (by positivity) ?_ _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hr.le) (by positivity)

/-- The joint shell-volume bound suffices for both imported convex-body calls. -/
theorem jointShellPromise (grid : Cited.HKMNGridParams) (hp : grid.Valid) (Cs cs Cc cc : ℕ)
    {K₁ K₂ : Set (Vec grid.dimension)}
    (h : Cited.HKMNBodyPromise grid (jointShellTolerance grid Cs cs Cc cc : ℝ) K₁ K₂) :
    Cited.HKMNBodyPromise grid (Cited.hkmnShellTolerance Cs cs grid) K₁ K₂ ∧
    Cited.HKMNBodyPromise grid (Cited.hkmnShellTolerance Cc cc grid) K₁ K₂ := by
  have hn : (0 : ℝ) ≤ jointShellTolerance grid Cs cs Cc cc := by
    exact_mod_cast (show 0 ≤ jointShellTolerance grid Cs cs Cc cc by unfold jointShellTolerance; positivity)
  exact ⟨hkmnBodyPromise_mono hp hn (jointShellTolerance_le grid hp Cs cs Cc cc).1 h,
    hkmnBodyPromise_mono hp hn (jointShellTolerance_le grid hp Cs cs Cc cc).2 h⟩

theorem scoreInnerRadius_le_quarter (p : ScoreSamplerParameters) :
    (p.grid.innerRadius : ℝ) ≤ (p.tolerance : ℝ) / 4 := by
  have h : p.grid.innerRadius ≤ p.tolerance / 4 := by
    change min p.tolerance 1 / 4 ≤ p.tolerance / 4
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  exact_mod_cast h

theorem scoreOuterRadius_eq (p : ScoreSamplerParameters) :
    (p.grid.outerRadius : ℝ) = 2 * (p.radius : ℝ) + 2 := by
  change ((2 * p.radius + 2 : ℚ) : ℝ) = _
  push_cast
  rfl

/-- Rounding the center to the actual HKMN output lattice moves it by at most the
prescribed inner radius. -/
theorem scoreRoundedCenter_close (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (center : QPoint p.dimension) :
    ‖ofRat (fun i => nearestMesh p.grid.mesh (center i)) - ofRat center‖ ≤
      (p.grid.innerRadius : ℝ) := by
  let grid := p.grid
  have hd : (1 : ℝ) ≤ p.dimension := by exact_mod_cast hp.1
  have hd₀ : (0 : ℝ) < p.dimension := by linarith
  have hr : (0 : ℝ) < grid.innerRadius := by exact_mod_cast hp.2.1
  have hg : (0 : ℝ) < grid.meshAccuracy := by exact_mod_cast hp.2.2.2.2.1
  have hg' : (grid.meshAccuracy : ℝ) ≤ 1 := hp.2.2.2.2.2.trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ hd))
  have hD : Real.sqrt (p.dimension : ℝ) ≤ (p.dimension : ℝ) ^ 3 := by
    have hs : Real.sqrt (p.dimension : ℝ) ≤ (p.dimension : ℝ) :=
      Real.sqrt_le_iff.2 ⟨hd₀.le, by
        have h := mul_nonneg hd₀.le (sub_nonneg.mpr hd)
        nlinarith⟩
    exact hs.trans (le_self_pow₀ hd (by decide : (3 : ℕ) ≠ 0))
  have hmul : Real.sqrt (p.dimension : ℝ) * (grid.mesh : ℝ) ≤ grid.innerRadius := by
    have he : (grid.mesh : ℝ) = (grid.innerRadius : ℝ) * (grid.meshAccuracy : ℝ) /
        (p.dimension : ℝ) ^ 3 := by
      unfold Cited.HKMNGridParams.mesh
      push_cast
      rfl
    rw [he, ← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hd₀ 3)).2
    have h := mul_le_mul hD (mul_le_of_le_one_right hr.le hg')
      (mul_nonneg hr.le hg.le) (by positivity : 0 ≤ (p.dimension : ℝ) ^ 3)
    simpa only [mul_comm ((p.dimension : ℝ) ^ 3)] using h
  exact (nearestMesh_norm (hkmnMesh_pos grid hp) center).trans (by linarith)

theorem scoreLocalBodies_promised (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (deficit : Vec p.dimension → ℝ)
    (hcontinuous : Continuous deficit) (hconvex : ∀ t, Convex ℝ {x | deficit x ≤ t})
    (center : QPoint p.dimension) (m : ℚ) {lo hi γ : ℝ}
    (hlowball : closedBall (ofRat center) ((p.tolerance : ℝ) / 2) ⊆
      scoreGlobalBody p deficit ((m : ℝ) + 1 / 16))
    (hη : 0 < p.tolerance) (hlo : (m : ℝ) + 1 / 16 ≤ lo) (hle : lo ≤ hi)
    (hvol : volume (scoreGlobalBody p deficit hi) - volume (scoreGlobalBody p deficit lo) ≤
      ENNReal.ofReal ((γ * (p.grid.innerRadius : ℝ) / (6 * p.grid.dimension)) ^ p.grid.dimension)) :
    let c : QPoint p.dimension := fun i => nearestMesh p.grid.mesh (center i)
    Cited.HKMNBodyPromise p.grid γ (scoreLocalBody p deficit c lo) (scoreLocalBody p deficit c hi) := by
  intro c
  have hround : ‖ofRat c - ofRat center‖ ≤ (p.grid.innerRadius : ℝ) :=
    scoreRoundedCenter_close p hp center
  have hr := scoreInnerRadius_le_quarter p
  have hri : (p.grid.innerRadius : ℝ) ≤ 1 := by exact_mod_cast hp.2.2.1.le
  have hcenter : ‖ofRat center‖ ≤ (p.radius : ℝ) := by
    have hc : ofRat center ∈ closedBall (ofRat center) ((p.tolerance : ℝ) / 2) :=
      mem_closedBall_self (by positivity)
    exact (mem_closedBall_zero_iff.mp (hlowball hc).1)
  have hc : ‖ofRat c‖ ≤ (p.radius : ℝ) + p.grid.innerRadius := by
    have ht := norm_add_le (ofRat c - ofRat center) (ofRat center)
    rw [sub_add_cancel] at ht
    linarith only [ht, hround, hcenter]
  have hin : closedBall (0 : Vec p.dimension) (p.grid.innerRadius : ℝ) ⊆
      scoreLocalBody p deficit c lo := by
    intro x hx
    have hxn := mem_closedBall_zero_iff.mp hx
    have hlocal : ofRat c + x ∈ closedBall (ofRat center) ((p.tolerance : ℝ) / 2) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith only [hround, hxn, hr])
    exact ⟨(hlowball hlocal).1, (hlowball hlocal).2.trans hlo⟩
  have hnested : scoreLocalBody p deficit c lo ⊆ scoreLocalBody p deficit c hi :=
    fun _ hx => ⟨hx.1, hx.2.trans hle⟩
  have hout : scoreLocalBody p deficit c hi ⊆ closedBall 0 (p.grid.outerRadius : ℝ) := by
    intro x hx
    have hxn : ‖ofRat c + x‖ ≤ (p.radius : ℝ) := mem_closedBall_zero_iff.mp hx.1
    have ht := norm_sub_le (ofRat c + x) (ofRat c)
    rw [add_sub_cancel_left] at ht
    rw [mem_closedBall_zero_iff, scoreOuterRadius_eq]
    linarith only [ht, hxn, hc, hri]
  have hclosed (t : ℝ) : IsClosed (scoreLocalBody p deficit c t) :=
    (scoreGlobalBody_closed p hcontinuous t).preimage (continuous_const.add continuous_id)
  have hcv (t : ℝ) : Convex ℝ (scoreLocalBody p deficit c t) :=
    ((convex_closedBall (0 : Vec p.dimension) (p.radius : ℝ)).inter
      (hconvex t)).translate_preimage_right (ofRat c)
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset (hclosed lo) (hnested.trans hout),
    (isCompact_closedBall _ _).of_isClosed_subset (hclosed hi) hout,
    hcv lo, hcv hi, hin, hnested, hout, ?_⟩
  change volume (α := Vec p.dimension) (scoreLocalBody p deficit c hi) -
    volume (α := Vec p.dimension) (scoreLocalBody p deficit c lo) ≤ _
  rw [scoreLocalBody_volume p hcontinuous, scoreLocalBody_volume p hcontinuous]
  exact hvol

/-- The offset index read from the exact finite coin prefix. -/
def scoreOffsetIndex (width : ℕ) (tape : List Bool) : ℕ :=
  ofBits (tape.take width)

/-- The offset in the schedule, including its first positive mesh step. -/
def scoreOffset (width : ℕ) (tape : List Bool) : ℚ :=
  offsetMesh width * ((scoreOffsetIndex width tape : ℚ) + 1)

theorem scoreOffset_bounds (width : ℕ) (tape : List Bool) :
    offsetMesh width ≤ scoreOffset width tape ∧ scoreOffset width tape ≤ 1 / 8 := by
  have ho := offsetMesh_pos width
  have hbound : scoreOffsetIndex width tape < 2 ^ width :=
    (ofBits_lt_two_pow (tape.take width)).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  have hc : (scoreOffsetIndex width tape : ℚ) + 1 ≤ (2 : ℚ) ^ width := by
    exact_mod_cast Nat.succ_le_of_lt hbound
  refine ⟨?_, ?_⟩
  · unfold scoreOffset
    exact le_mul_of_one_le_right ho.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · calc
      scoreOffset width tape ≤ offsetMesh width * (2 : ℚ) ^ width :=
        mul_le_mul_of_nonneg_left hc ho.le
      _ = 1 / 8 := by unfold offsetMesh; field_simp

/-- The event tests the actual shell in global coordinates at the offset of the component. -/
noncomputable def scoreOffsetShell (p : ScoreSamplerParameters) (deficit : Vec p.dimension → ℝ)
    (m : ℚ) (j width : ℕ) (tape : List Bool) : Set (Vec p.dimension) :=
  offsetShell (closedBall 0 (p.radius : ℝ)) deficit ((m : ℝ) + 1 / 16 + (j : ℝ) / 8)
    (offsetMesh width : ℝ) (scoreOffsetIndex width tape)

theorem scoreOffsetShell_volume (p : ScoreSamplerParameters) (deficit : Vec p.dimension → ℝ)
    (hcont : Continuous deficit) (m : ℚ) (j width : ℕ) (tape : List Bool) :
    let T := levelThreshold m (scoreOffset width tape) j
    let δ := offsetMesh width
    volume (scoreOffsetShell p deficit m j width tape) =
      volume (scoreGlobalBody p deficit ((T : ℝ) + δ)) -
      volume (scoreGlobalBody p deficit ((T : ℝ) - δ)) := by
  intro T δ
  have hδ : 0 < (δ : ℝ) := by exact_mod_cast offsetMesh_pos width
  have hfinite : volume (closedBall (0 : Vec p.dimension) (p.radius : ℝ)) ≠ ∞ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  unfold scoreOffsetShell
  rw [offsetShell_measure_eq_sub isClosed_closedBall.measurableSet hcont.measurable hfinite _ _ hδ.le]
  have ht : offsetThreshold ((m : ℝ) + 1 / 16 + (j : ℝ) / 8) (offsetMesh width : ℝ)
      (scoreOffsetIndex width tape) = (T : ℝ) := by
    unfold offsetThreshold T levelThreshold scoreOffset
    push_cast
    ring
  rw [ht]
  rfl

/-- A raw estimate at the rounded query is accurate on the original sampling ball after
charging the mesh error through the deficit Lipschitz bound. -/
theorem scoreRoundedEstimate_close (p : ScoreSamplerParameters)
    (hd : 0 < p.dimension) (hν : 0 < p.slack) (width : ℕ)
    (deficit : Vec p.dimension → ℝ) (estimate : QPoint p.dimension → ℚ)
    (hlip : ∀ x y, |deficit x - deficit y| ≤ ‖x - y‖ / (p.slack : ℝ))
    (hest : ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      let q := fun i => nearestMesh (p.queryMesh width) (x i)
      |(estimate q : ℝ) - deficit (ofRat q)| ≤ (offsetMesh width : ℝ) / 2) :
    ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      |(estimate (fun i => nearestMesh (p.queryMesh width) (x i)) : ℝ) - deficit (ofRat x)|
        ≤ (offsetMesh width : ℝ) := by
  intro x hx
  let q := fun i => nearestMesh (p.queryMesh width) (x i)
  have hm : 0 < p.queryMesh width := by unfold ScoreSamplerParameters.queryMesh; positivity
  have hmR : (0 : ℝ) < p.queryMesh width := by exact_mod_cast hm
  have hδ : (0 : ℝ) < offsetMesh width := by exact_mod_cast offsetMesh_pos width
  have hνR : (0 : ℝ) < p.slack := by exact_mod_cast hν
  have hsq : (p.queryMesh width : ℝ) ^ 2 * (p.dimension : ℝ) ≤
      ((p.slack : ℝ) * (offsetMesh width : ℝ)) ^ 2 := by
    exact_mod_cast scoreQueryMesh_sq_le p width hd hν
  have hs : Real.sqrt (p.dimension : ℝ) * (p.queryMesh width : ℝ) ≤
      (p.slack : ℝ) * (offsetMesh width : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simpa only [mul_comm (p.dimension : ℝ)] using hsq
  have hr := nearestMesh_norm hm x
  have hb := hlip (ofRat q) (ofRat x)
  have hgap : |deficit (ofRat q) - deficit (ofRat x)| ≤ (offsetMesh width : ℝ) / 2 :=
    hb.trans ((div_le_iff₀ hνR).2 (by linarith only [hr, hs]))
  linarith only [abs_sub_le (estimate q : ℝ) (deficit (ofRat q)) (deficit (ofRat x)), hgap, hest x hx]

private theorem ofRat_rationalLatticeEmbedding (grid : Cited.HKMNGridParams) (hm : grid.mesh ≠ 0)
    (z : Fin grid.dimension → ℤ) :
    ofRat (rationalLatticeEmbedding grid hm z) = latticePoint (grid.mesh : ℝ) z := by
  ext i
  simp [rationalLatticeEmbedding, latticePoint, ofRat]

/-- The exact radial and score checks identify the translated accepted grid, with no
additional points introduced by rounding the center. -/
theorem translatedLevelAccepted_eq (grid : Cited.HKMNGridParams) (hp : grid.Valid)
    {radius threshold : ℚ} (hr : 0 ≤ radius)
    (center : QPoint grid.dimension) (estimate : QPoint grid.dimension → ℚ)
    (hlattice : ∃ v : Fin grid.dimension → ℤ, ∀ i, center i = grid.mesh * (v i : ℚ)) :
    (fun z : Fin grid.dimension → ℤ => fun i => center i + grid.mesh * (z i : ℚ)) ''
        Cited.hkmnAcceptedGrid grid {w | levelOracle radius threshold center estimate w = true} =
      {x | x ∈ levelMixtureGrid grid hp radius ∧ estimate x ≤ threshold} := by
  classical
  obtain ⟨c, hc⟩ := hlattice
  let hm := (hkmnMesh_pos grid hp).ne'
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hball, hestimate⟩ := (levelOracle_spec hr center (fun i => grid.mesh * (z i : ℚ)) estimate).mp hz
    refine ⟨?_, hestimate⟩
    let zg := fun i => c i + z i
    have heq : rationalLatticeEmbedding grid hm zg = fun i => center i + grid.mesh * (z i : ℚ) := by
      funext i
      change grid.mesh * ((c i + z i : ℤ) : ℚ) = _
      push_cast
      rw [hc i, mul_add]
    have hmem : zg ∈ ballLattice (grid.mesh : ℝ) (0 : Vec grid.dimension) (radius : ℝ) := by
      change latticePoint (grid.mesh : ℝ) zg ∈ closedBall 0 (radius : ℝ)
      rw [← ofRat_rationalLatticeEmbedding grid hm zg, heq]
      exact hball
    simp only [levelMixtureGrid, Finset.mem_map, Set.Finite.mem_toFinset]
    exact ⟨zg, hmem, heq⟩
  · rintro ⟨hmem, he⟩
    simp only [levelMixtureGrid, Finset.mem_map, Set.Finite.mem_toFinset] at hmem
    obtain ⟨zg, hgrid, rfl⟩ := hmem
    let z := fun i => zg i - c i
    have hz : (fun i => center i + grid.mesh * (z i : ℚ)) = rationalLatticeEmbedding grid hm zg := by
      funext i
      change center i + grid.mesh * ((zg i - c i : ℤ) : ℚ) = grid.mesh * (zg i : ℚ)
      rw [hc i]
      push_cast
      ring
    refine ⟨z, ?_, hz⟩
    apply (levelOracle_spec hr center (fun i => grid.mesh * (z i : ℚ)) estimate).2
    rw [hz, ofRat_rationalLatticeEmbedding]
    exact ⟨hgrid, he⟩

theorem translatedLevelAccepted_count (grid : Cited.HKMNGridParams) (hp : grid.Valid)
    {radius threshold : ℚ} (hr : 0 ≤ radius)
    (center : QPoint grid.dimension) (estimate : QPoint grid.dimension → ℚ)
    (hlattice : ∃ v : Fin grid.dimension → ℤ, ∀ i, center i = grid.mesh * (v i : ℚ)) :
    ({x | x ∈ levelMixtureGrid grid hp radius ∧ estimate x ≤ threshold} : Set (QPoint grid.dimension)).ncard =
      (Cited.hkmnAcceptedGrid grid {w | levelOracle radius threshold center estimate w = true}).ncard := by
  rw [← translatedLevelAccepted_eq grid hp hr center estimate hlattice,
    Set.ncard_image_of_injective _ (translatedLattice_injective (hkmnMesh_pos grid hp).ne' center)]

/-- The scheduled component uses the lattice-rounded lowball center and exact rational threshold. -/
theorem scoreLevelComponents_center_reply (p : ScoreSamplerParameters) (width k : ℕ)
    (lowBall : ℚ × QPoint p.dimension) (estimate : QPoint p.dimension → ℚ) (tape : List Bool)
    (j : ℕ) (hj : j < (scoreLevelComponents p width k lowBall estimate tape).length) :
    let component := (scoreLevelComponents p width k lowBall estimate tape)[j]
    let c := fun i => nearestMesh p.grid.mesh (lowBall.2 i)
    let T := levelThreshold lowBall.1 (scoreOffset width tape) j
    component.center = c ∧
      component.reply = levelOracle p.radius T c
        (fun x => estimate (fun i => nearestMesh (p.queryMesh width) (x i))) := by
  simp [scoreLevelComponents, scoreOffset, scoreOffsetIndex]

/-- Every nonbaseline component at a good offset satisfies both imported body promises
and the exact radial/grid check used after the sampler returns. -/
theorem scoreLevelComponent_promises {width k j : ℕ} (p : ScoreSamplerParameters)
    (hd : 0 < p.dimension) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hρ : 1 ≤ p.radius) (hη : 0 < p.tolerance) (Cs cs Cc cc : ℕ)
    (lowBall : ℚ × QPoint p.dimension) (deficit : Vec p.dimension → ℝ)
    (estimate : QPoint p.dimension → ℚ) (tape : List Bool)
    (hj : j < (scoreLevelComponents p width k lowBall estimate tape).length)
    (hcontinuous : Continuous deficit) (hconvex : ∀ t, Convex ℝ {x | deficit x ≤ t})
    (hLow : closedBall (ofRat lowBall.2) ((p.tolerance : ℝ) / 2) ⊆
      scoreGlobalBody p deficit ((lowBall.1 : ℝ) + 1 / 16))
    (hEstimate : ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      |(estimate (fun i => nearestMesh (p.queryMesh width) (x i)) : ℝ) - deficit (ofRat x)|
        ≤ (offsetMesh width : ℝ))
    (hgood : volume (scoreOffsetShell p deficit lowBall.1 j width tape) ≤
      ENNReal.ofReal (p.shellVolume Cs cs Cc cc : ℝ)) :
    let component := (scoreLevelComponents p width k lowBall estimate tape)[j]
    let T := levelThreshold lowBall.1 (scoreOffset width tape) j
    let δ := offsetMesh width
    let K₁ := scoreLocalBody p deficit component.center ((T : ℝ) - δ)
    let K₂ := scoreLocalBody p deficit component.center ((T : ℝ) + δ)
    let O := {w | component.reply w = true}
    Cited.HKMNBodyPromise p.grid (Cited.hkmnShellTolerance Cs cs p.grid) K₁ K₂ ∧
    Cited.HKMNBodyPromise p.grid (Cited.hkmnShellTolerance Cc cc p.grid) K₁ K₂ ∧
    Cited.HKMNMembershipOracle K₁ K₂ O ∧
    ∀ z ∈ Cited.hkmnAcceptedGrid p.grid O,
      inLevelMixtureGrid p.grid p.radius (fun i => component.center i + p.grid.mesh * (z i : ℚ)) =
        true := by
  intro component T δ K₁ K₂ O
  obtain ⟨hp, _⟩ := scoreSamplerGrid_valid p hd hε hε₁ hρ hη
  have hr : 0 ≤ p.radius := zero_le_one.trans hρ
  let c : QPoint p.dimension := fun i => nearestMesh p.grid.mesh (lowBall.2 i)
  let rounded : QPoint p.dimension → ℚ := fun x => estimate (fun i => nearestMesh (p.queryMesh width) (x i))
  obtain ⟨hcenter, hreply⟩ := scoreLevelComponents_center_reply p width k lowBall estimate tape j hj
  change component.center = c at hcenter
  change component.reply = levelOracle p.radius T c rounded at hreply
  have hδ : (0 : ℝ) < δ := by exact_mod_cast offsetMesh_pos width
  have hmin : (lowBall.1 : ℝ) + 1 / 16 ≤ (T : ℝ) - δ := by
    have ho : (δ : ℝ) ≤ scoreOffset width tape := by exact_mod_cast (scoreOffset_bounds width tape).1
    dsimp only [T, levelThreshold]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hvol : volume (scoreGlobalBody p deficit ((T : ℝ) + δ)) -
      volume (scoreGlobalBody p deficit ((T : ℝ) - δ)) ≤
      ENNReal.ofReal (((jointShellTolerance p.grid Cs cs Cc cc : ℝ) *
        (p.grid.innerRadius : ℝ) / (6 * p.grid.dimension)) ^ p.grid.dimension) := by
    rw [← scoreOffsetShell_volume p deficit hcontinuous lowBall.1 j width tape]
    convert hgood using 2
    unfold ScoreSamplerParameters.shellVolume
    push_cast
    rfl
  have hPromise := scoreLocalBodies_promised p hp deficit hcontinuous hconvex lowBall.2 lowBall.1
    hLow hη hmin (by linarith : (T : ℝ) - δ ≤ (T : ℝ) + δ) hvol
  have hBoth := jointShellPromise p.grid hp Cs cs Cc cc hPromise
  have hmember := levelOracle_membership (threshold := T) hr c rounded deficit (δ : ℝ) hEstimate
  have hlattice : ∃ v : Fin p.grid.dimension → ℤ, ∀ i, c i = p.grid.mesh * (v i : ℚ) :=
    ⟨fun i => ⌈lowBall.2 i / p.grid.mesh - 1 / 2⌉, fun _ => rfl⟩
  dsimp only [K₁, K₂, O]
  rw [hcenter, hreply]
  refine ⟨hBoth.1, hBoth.2, hmember, ?_⟩
  intro z hz
  apply (mem_levelMixtureGrid_iff p.grid hp p.radius hr _).1
  let c' : QPoint p.grid.dimension := c
  let rounded' : QPoint p.grid.dimension → ℚ := rounded
  let x : QPoint p.grid.dimension := fun i => c' i + p.grid.mesh * (z i : ℚ)
  have heq := translatedLevelAccepted_eq p.grid hp (threshold := T) hr c' rounded' hlattice
  have haccepted : x ∈ (fun z : Fin p.grid.dimension → ℤ =>
      fun i => c' i + p.grid.mesh * (z i : ℚ)) ''
        Cited.hkmnAcceptedGrid p.grid {w | levelOracle p.radius T c' rounded' w = true} :=
    ⟨z, hz, rfl⟩
  have h := Eq.mp (congrArg (fun S : Set (QPoint p.grid.dimension) => x ∈ S) heq) haccepted
  exact h.1

/-- The baseline is the whole sampling ball with no shell, using the same exact radius check. -/
theorem scoreBaseComponent_promises (p : ScoreSamplerParameters) (hp : p.grid.Valid) (hρ : 1 ≤ p.radius)
    (γ : ℝ) :
    let Θ := closedBall (0 : Vec p.dimension) (p.radius : ℝ)
    let O := {w | (scoreBaseComponent p).reply w = true}
    Cited.HKMNBodyPromise p.grid γ Θ Θ ∧
      Cited.HKMNMembershipOracle Θ Θ O ∧
      (fun z : Fin p.grid.dimension → ℤ => fun i => p.grid.mesh * (z i : ℚ)) ''
        Cited.hkmnAcceptedGrid p.grid O = (levelMixtureGrid p.grid hp p.radius : Set (QPoint p.grid.dimension)) := by
  intro Θ O
  have hr : 0 ≤ p.radius := zero_le_one.trans hρ
  have hρR : (1 : ℝ) ≤ p.radius := by exact_mod_cast hρ
  have hin : closedBall (0 : Vec p.dimension) (p.grid.innerRadius : ℝ) ⊆ Θ :=
    closedBall_subset_closedBall
      ((show (p.grid.innerRadius : ℝ) ≤ 1 by exact_mod_cast hp.2.2.1.le).trans hρR)
  have hout : Θ ⊆ closedBall 0 (p.grid.outerRadius : ℝ) := by
    apply closedBall_subset_closedBall
    rw [scoreOuterRadius_eq]
    linarith
  have hc : IsCompact Θ := isCompact_closedBall _ _
  have hv : Convex ℝ Θ := convex_closedBall _ _
  refine ⟨⟨hc, hc, hv, hv, hin, Subset.rfl, hout, by simp⟩, ?_, ?_⟩
  · intro x
    have hh := levelOracle_spec hr (threshold := 0) (0 : QPoint p.dimension) x (fun _ => 0)
    have htest : hkmnPointWord x ∈ O ↔ ofRat x ∈ Θ := by
      change levelOracle p.radius 0 (0 : QPoint p.dimension) (fun _ => 0) (hkmnPointWord x) = true ↔ _
      simpa [Θ] using hh
    exact ⟨htest.2, htest.1⟩
  · have hh := translatedLevelAccepted_eq p.grid hp hr (threshold := 0)
      (fun _ : Fin p.grid.dimension => (0 : ℚ)) (fun _ => 0)
      (⟨fun _ => 0, fun _ => by simp⟩)
    simp only [zero_add, le_refl, and_true] at hh
    exact hh

/-- The chosen dyadic sampler precision is also below the mixture's error allocation. -/
theorem scoreMeshAccuracy_le_zeta_quarter (p : ScoreSamplerParameters)
    (hd : 0 < p.dimension) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hρ : 1 ≤ p.radius) (hη : 0 < p.tolerance) :
    (p.grid.meshAccuracy : ℝ) ≤ (p.zeta : ℝ) / 4 := by
  obtain ⟨hp, hm⟩ := scoreSamplerGrid_valid p hd hε hε₁ hρ hη
  have hr : (0 : ℝ) < p.grid.innerRadius := by exact_mod_cast hp.2.1
  have hr₁ : (p.grid.innerRadius : ℝ) ≤ 1 / 4 := by
    have hh : p.grid.innerRadius ≤ 1 / 4 := by
      change min p.tolerance 1 / 4 ≤ 1 / 4
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h := (Rat.cast_le (K := ℝ)).mpr hh
    norm_num at h ⊢
    exact h
  have hρ' : (4 : ℝ) ≤ p.grid.outerRadius := by
    rw [scoreOuterRadius_eq]
    linarith only [show (1 : ℝ) ≤ p.radius by exact_mod_cast hρ]
  have hx : (16 : ℝ) ≤ (p.grid.outerRadius : ℝ) / p.grid.innerRadius :=
    (le_div_iff₀ hr).2 (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (2 : ℝ) ≤ Real.log ((p.grid.outerRadius : ℝ) / p.grid.innerRadius) := calc
    _ ≤ 4 * Real.log 2 := by linarith
    _ = Real.log 16 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    _ ≤ _ := Real.log_le_log (by norm_num) hx
  have hdim : (1 : ℝ) ≤ p.grid.dimension := by exact_mod_cast hp.1
  have hden : (2 : ℝ) ≤ (p.grid.dimension : ℝ) ^ 100 *
      Real.log ((p.grid.outerRadius : ℝ) / p.grid.innerRadius) := by
    simpa only [one_mul] using mul_le_mul (one_le_pow₀ hdim (n := 100)) hlog
      (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
  calc
    _ ≤ ((p.zeta / 2 : ℚ) : ℝ) / ((p.grid.dimension : ℝ) ^ 100 *
        Real.log ((p.grid.outerRadius : ℝ) / p.grid.innerRadius)) := hm
    _ ≤ ((p.zeta / 2 : ℚ) : ℝ) / 2 := by
      apply div_le_div_of_nonneg_left _ (by norm_num) hden
      exact_mod_cast (show 0 ≤ p.zeta / 2 from by unfold ScoreSamplerParameters.zeta; positivity)
    _ = _ := by push_cast; ring

/-- The actual public input satisfies the sampling and counting numerical conditions. -/
theorem scoreSampler_inputs_valid (p : ScoreSamplerParameters)
    (hd : 0 < p.dimension) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hρ : 1 ≤ p.radius) (hη : 0 < p.tolerance) :
    p.grid.Valid ∧ 0 < p.zeta / 2 ∧ p.zeta / 2 < 1 / 2 ∧
      0 < p.failureBudget / (2 * p.maxCalls) ∧ p.failureBudget / (2 * p.maxCalls) < 1 ∧
      (p.grid.meshAccuracy : ℝ) ≤ ((p.zeta / 2 : ℚ) : ℝ) /
        ((p.grid.dimension : ℝ) ^ 100 * Real.log ((p.grid.outerRadius : ℝ) / p.grid.innerRadius)) := by
  obtain ⟨hgrid, hmesh⟩ := scoreSamplerGrid_valid p hd hε hε₁ hρ hη
  obtain ⟨hζ₀, hζ₁, hβ₀, hβ₁⟩ := scoreSampler_countTolerances p hgrid hε hε₁ hρ
  exact ⟨hgrid, hζ₀, hζ₁, hβ₀, hβ₁, hmesh⟩

/-- Both HKMN calls on a scheduled component use the same accepted set. Each accepted
point survives the exact grid check when translated back into global coordinates. -/
def ScoreComponentPromises (p : ScoreSamplerParameters) (Cs cs Cc cc : ℕ)
    (component : LevelMixtureComponent p.dimension) : Prop :=
  ∃ K₁ K₂ : Set (Vec p.dimension),
    Cited.HKMNBodyPromise p.grid (Cited.hkmnShellTolerance Cs cs p.grid) K₁ K₂ ∧
    Cited.HKMNBodyPromise p.grid (Cited.hkmnShellTolerance Cc cc p.grid) K₁ K₂ ∧
    Cited.HKMNMembershipOracle K₁ K₂ {w | component.reply w = true} ∧
    ∀ z ∈ Cited.hkmnAcceptedGrid p.grid {w | component.reply w = true},
      inLevelMixtureGrid p.grid p.radius (fun i => component.center i + p.grid.mesh * (z i : ℚ)) = true

/-- The actual index family of `runScoreSampler` satisfies the two HKMN promises on
every coin tuple in the good-offset event. The baseline always satisfies the promises. -/
theorem scoreSampler_allComponentPromises {width : ℕ} (p : ScoreSamplerParameters)
    (hd : 0 < p.dimension) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hρ : 1 ≤ p.radius) (hη : 0 < p.tolerance) (Cs cs Cc cc : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (deficit : ℕ → Vec p.dimension → ℝ)
    (estimate : ℕ → QPoint p.dimension → ℚ) (offsetTape : ℕ → List Bool)
    (hcont : ∀ i < p.levels, Continuous (deficit (i + 1)))
    (hconv : ∀ i < p.levels, ∀ t, Convex ℝ {x | deficit (i + 1) x ≤ t})
    (hLow : ∀ i < p.levels, closedBall (ofRat (lowBall (i + 1)).2) ((p.tolerance : ℝ) / 2) ⊆
      scoreGlobalBody p (deficit (i + 1)) (((lowBall (i + 1)).1 : ℝ) + 1 / 16))
    (hEstimate : ∀ i < p.levels, ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      |(estimate (i + 1) (fun l => nearestMesh (p.queryMesh width) (x l)) : ℝ) - deficit (i + 1) (ofRat x)|
        ≤ (offsetMesh width : ℝ))
    (hgood : ∀ i < p.levels, ∀ j < (scoreLevelComponents p width (i + 1) (lowBall (i + 1))
      (estimate (i + 1)) (offsetTape i)).length,
      volume (scoreOffsetShell p (deficit (i + 1)) (lowBall (i + 1)).1 j width (offsetTape i)) ≤
        ENNReal.ofReal (p.shellVolume Cs cs Cc cc : ℝ)) :
    let components := (List.range p.levels).flatMap fun i =>
      scoreLevelComponents p width (i + 1) (lowBall (i + 1)) (estimate (i + 1)) (offsetTape i)
    ∀ idx : Option (Fin components.length), ScoreComponentPromises p Cs cs Cc cc
        (idx.elim (scoreBaseComponent p) (fun i => components[i.val])) := by
  intro components idx
  obtain ⟨hp, _⟩ := scoreSamplerGrid_valid p hd hε hε₁ hρ hη
  have hr : 0 ≤ p.radius := zero_le_one.trans hρ
  cases idx with
  | none =>
    let Θ := closedBall (0 : Vec p.dimension) (p.radius : ℝ)
    have hs := scoreBaseComponent_promises p hp hρ (Cited.hkmnShellTolerance Cs cs p.grid)
    have hc := scoreBaseComponent_promises p hp hρ (Cited.hkmnShellTolerance Cc cc p.grid)
    refine ⟨Θ, Θ, hs.1, hc.1, hs.2.1, ?_⟩
    intro z hz
    let x : QPoint p.grid.dimension := fun l => p.grid.mesh * (z l : ℚ)
    have h' : x ∈ (fun z : Fin p.grid.dimension → ℤ => fun l => p.grid.mesh * (z l : ℚ)) ''
        Cited.hkmnAcceptedGrid p.grid {w | (scoreBaseComponent p).reply w = true} := ⟨z, hz, rfl⟩
    have hx := Eq.mp (congrArg (fun S : Set (QPoint p.grid.dimension) => x ∈ S) hs.2.2) h'
    have h := (mem_levelMixtureGrid_iff p.grid hp p.radius hr x).1 hx
    have heq : (fun l : Fin p.grid.dimension =>
        (scoreBaseComponent p).center l + p.grid.mesh * (z l : ℚ)) = x := by
      funext l
      change (0 : ℚ) + p.grid.mesh * (z l : ℚ) = _
      exact zero_add _
    change inLevelMixtureGrid p.grid p.radius _ = true
    exact (congrArg (inLevelMixtureGrid p.grid p.radius) heq).trans h
  | some index =>
    let row := fun i => scoreLevelComponents p width (i + 1) (lowBall (i + 1))
      (estimate (i + 1)) (offsetTape i)
    have hmem : components[index.val] ∈ (List.range p.levels).flatMap row :=
      List.getElem_mem index.isLt
    obtain ⟨i, hi, hjmem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hjmem
    have hi' := List.mem_range.mp hi
    change ScoreComponentPromises p Cs cs Cc cc components[index.val]
    rw [← heq]
    exact ⟨_, _, scoreLevelComponent_promises p hd hε hε₁ hρ hη Cs cs Cc cc
      (lowBall (i + 1)) (deficit (i + 1)) (estimate (i + 1)) (offsetTape i) hj
      (hcont i hi') (hconv i hi') (hLow i hi') (hEstimate i hi') (hgood i hi' j hj)⟩

end ListDecoding
