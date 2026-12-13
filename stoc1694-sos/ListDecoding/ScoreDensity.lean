module

public import ListDecoding.ScoreFirstStage
public import ListDecoding.ScoreThreshold

/-! Exact coefficient and accepted-grid identities for the scheduled A.69 density. -/

@[expose] public section

namespace ListDecoding

open scoped BigOperators
open Set Metric

/-- The deterministic input to the level enumeration, after the offset coins are fixed. -/
structure ScoreDensitySchedule (p : ScoreSamplerParameters) where
  width : ℕ
  lowBall : ℕ → ℚ × QPoint p.dimension
  estimate : ℕ → QPoint p.dimension → ℚ
  offset : List Bool

namespace ScoreDensitySchedule

variable {p : ScoreSamplerParameters} (s : ScoreDensitySchedule p)

def components : List (LevelMixtureComponent p.dimension) :=
  scoreScheduledComponents p s.width s.lowBall s.estimate s.offset

abbrev Index := Option (Fin s.components.length)

def component (idx : s.Index) : LevelMixtureComponent p.dimension :=
  idx.elim (scoreBaseComponent p) (fun i => s.components[i.val])

def last (i : ℕ) : ℕ := levelLastIndex (s.lowBall (i + 1)).1 (p.cap (i + 1))

def center (i : ℕ) : QPoint p.dimension :=
  fun l => nearestMesh p.grid.mesh ((s.lowBall (i + 1)).2 l)

def threshold (i j : ℕ) : ℚ :=
  levelThreshold (s.lowBall (i + 1)).1 (scoreOffset s.width (scoreOffsetTape s.width s.offset i)) j

def roundedEstimate (i : ℕ) (x : QPoint p.dimension) : ℚ :=
  s.estimate (i + 1) (fun l => nearestMesh (p.queryMesh s.width) (x l))

def componentAt (key : ℕ × ℕ) : LevelMixtureComponent p.dimension :=
  ⟨s.center key.1, levelOracle p.radius (s.threshold key.1 key.2) (s.center key.1) (s.roundedEstimate key.1),
    ScoreMixture.thresholdWeight (p.zeta / 8) p.lambda p.zeta (s.threshold key.1 key.2) (key.1 + 1)
      (key.2 == s.last key.1)⟩

def keys : List (ℕ × ℕ) :=
  (List.range p.levels).flatMap fun i => (List.range (s.last i + 1)).map fun j => (i, j)

theorem components_eq_map : s.components = s.keys.map s.componentAt := by
  simp [components, scoreScheduledComponents, keys, List.map_flatMap, List.map_map, scoreLevelComponents,
    componentAt, threshold, last, scoreOffset, scoreOffsetIndex, Function.comp_def]
  rfl

def key (idx : Fin s.components.length) : ℕ × ℕ :=
  s.keys[idx.val]'(by simpa only [s.components_eq_map, List.length_map] using idx.isLt)

theorem key_bounds (idx : Fin s.components.length) :
    (s.key idx).1 < p.levels ∧ (s.key idx).2 ≤ s.last (s.key idx).1 := by
  have hmem : s.key idx ∈ s.keys := List.getElem_mem _
  obtain ⟨i, hi, hrow⟩ := List.mem_flatMap.mp hmem
  obtain ⟨j, hj, heq⟩ := List.mem_map.mp hrow
  rw [← heq]
  exact ⟨List.mem_range.mp hi, Nat.lt_succ_iff.mp (List.mem_range.mp hj)⟩

theorem component_some (idx : Fin s.components.length) :
    s.component (some idx) = s.componentAt (s.key idx) := by
  change s.components[idx.val] = _
  simp only [key, s.components_eq_map, List.getElem_map]

noncomputable def idealExp (i j : ℕ) : ℝ :=
  Real.exp ((p.lambda : ℝ) * ((i + 1 : ℕ) - (s.threshold i j : ℝ)))

noncomputable def coefficientAt (key : ℕ × ℕ) : ℝ :=
  ScoreMixture.tailCoefficient (s.idealExp key.1) (s.last key.1) key.2

noncomputable def idealCoefficient (idx : s.Index) : ℝ :=
  idx.elim (ScoreMixture.baseline (p.lambda : ℝ)) (fun i => s.coefficientAt (s.key i))

private theorem idealExp_succ (i j : ℕ) :
    s.idealExp i (j + 1) = s.idealExp i j * Real.exp (-(p.zeta : ℝ)) := by
  have hstep : (s.threshold i (j + 1) : ℝ) = (s.threshold i j : ℝ) + 1 / 8 := by
    unfold threshold levelThreshold
    push_cast
    ring
  unfold idealExp
  rw [hstep, ← Real.exp_add]
  congr 1
  unfold ScoreSamplerParameters.lambda ScoreSamplerParameters.zeta
  push_cast
  ring

theorem coefficientAt_eq (i j : ℕ) (hj : j ≤ s.last i) :
    s.coefficientAt (i, j) =
      s.idealExp i j * (if j == s.last i then 1 else 1 - Real.exp (-(p.zeta : ℝ))) := by
  unfold coefficientAt ScoreMixture.tailCoefficient
  by_cases he : j = s.last i
  · subst j
    simp
  · have hlt := lt_of_le_of_ne hj he
    simp only [hlt, ite_true, beq_iff_eq, he, ite_false]
    rw [s.idealExp_succ]
    ring

private theorem baselineWeight_bounds (p : ScoreSamplerParameters) (hε : 0 < p.epsilon)
    (hε₁ : p.epsilon ≤ 1) :
    ScoreMixture.ExpBounds ((p.zeta : ℝ) / 8) ((p.zeta : ℝ) / 8)
      (ScoreMixture.baselineWeight (p.zeta / 8) p.lambda : ℝ) (ScoreMixture.baseline (p.lambda : ℝ)) := by
  have hl : 0 < p.lambda := div_pos hε (by norm_num)
  have hl₁ : p.lambda ≤ 1 := (div_le_div_of_nonneg_right hε₁ (by norm_num : (0 : ℚ) ≤ 4)).trans (by norm_num)
  have hz : 0 < p.zeta := div_pos hε (by norm_num)
  have hz₁ : p.zeta / 8 ≤ 1 := by unfold ScoreSamplerParameters.zeta; linarith
  have h := ScoreMixture.oneMinusExpWeight_bounds (a := p.zeta / 8) (y := p.lambda)
    (by positivity) hz₁ hl hl₁
  have hlR : (0 : ℝ) < p.lambda := by exact_mod_cast hl
  have hden : 0 < 1 - Real.exp (-(p.lambda : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h₁ : ScoreMixture.ExpBounds 0 0 1 1 := by simp [ScoreMixture.ExpBounds]
  have ht := h₁.div h (by norm_num) hden
  simpa [ScoreMixture.baselineWeight, ScoreMixture.baseline, one_div] using ht

theorem coefficient_bounds (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1) (idx : s.Index) :
    ScoreMixture.ExpBounds ((p.zeta : ℝ) / 8) ((p.zeta : ℝ) / 8)
      ((s.component idx).coefficient : ℝ) (s.idealCoefficient idx) := by
  cases idx with
  | none => exact baselineWeight_bounds p hε hε₁
  | some idx =>
    have hz : 0 < p.zeta := div_pos hε (by norm_num)
    have hz₁ : p.zeta ≤ 1 := by unfold ScoreSamplerParameters.zeta; linarith
    rcases he : s.key idx with ⟨i, j⟩
    have hkey := s.key_bounds idx
    rw [he] at hkey
    rw [s.component_some, idealCoefficient]
    change ScoreMixture.ExpBounds _ _ _ (s.coefficientAt (s.key idx))
    rw [he, s.coefficientAt_eq i j hkey.2]
    have h := ScoreMixture.thresholdWeight_bounds (a := p.zeta / 8) (lam := p.lambda)
      (ζ := p.zeta) (T := s.threshold i j) (by positivity) (by linarith) hz hz₁
      (i + 1) (j == s.last i)
    simpa only [componentAt, idealExp, Rat.cast_div, Rat.cast_ofNat] using h

theorem idealCoefficient_pos (hε : 0 < p.epsilon) (idx : s.Index) :
    0 < s.idealCoefficient idx := by
  have hlam : 0 < (p.lambda : ℝ) := by
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 4)
  have hz : 0 < (p.zeta : ℝ) := by
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 32)
  cases idx with
  | none => exact ScoreMixture.baseline_pos hlam
  | some idx =>
    rcases he : s.key idx with ⟨i, j⟩
    have hb := s.key_bounds idx
    rw [he] at hb
    change 0 < s.coefficientAt (s.key idx)
    rw [he, s.coefficientAt_eq i j hb.2]
    apply mul_pos (Real.exp_pos _)
    split
    · exact zero_lt_one
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

/-- Every accepted set is a finite subset of the same public rational grid. -/
noncomputable def acceptedAt (hp : p.grid.Valid) (key : ℕ × ℕ) : Finset (QPoint p.grid.dimension) := by
  classical
  exact (levelMixtureGrid p.grid hp p.radius).filter
    (fun x : QPoint p.grid.dimension => s.roundedEstimate key.1 x ≤ s.threshold key.1 key.2)

theorem mem_acceptedAt (hp : p.grid.Valid) (key : ℕ × ℕ) (x : QPoint p.grid.dimension) :
    x ∈ s.acceptedAt hp key ↔ x ∈ levelMixtureGrid p.grid hp p.radius ∧
      s.roundedEstimate key.1 x ≤ s.threshold key.1 key.2 := by
  classical
  exact Finset.mem_filter

noncomputable def accepted (hp : p.grid.Valid) (idx : s.Index) : Finset (QPoint p.grid.dimension) :=
  idx.elim (levelMixtureGrid p.grid hp p.radius) (fun i => s.acceptedAt hp (s.key i))

theorem accepted_subset (hp : p.grid.Valid) (idx : s.Index) :
    s.accepted hp idx ⊆ levelMixtureGrid p.grid hp p.radius := by
  cases idx with
  | none => exact Finset.Subset.rfl
  | some idx => exact fun x hx => ((s.mem_acceptedAt hp (s.key idx) x).mp hx).1

theorem accepted_eq (hp : p.grid.Valid) (hρ : 1 ≤ p.radius) (idx : s.Index) :
    (fun z : Fin p.grid.dimension → ℤ => fun l : Fin p.grid.dimension =>
      (s.component idx).center l + p.grid.mesh * (z l : ℚ)) ''
      Cited.hkmnAcceptedGrid p.grid {w | (s.component idx).reply w = true} =
        (s.accepted hp idx : Set (QPoint p.grid.dimension)) := by
  cases idx with
  | none =>
    have h := (scoreBaseComponent_promises p hp hρ 0).2.2
    have he : (fun z : Fin p.grid.dimension → ℤ => fun l : Fin p.grid.dimension =>
        (s.component none).center l + p.grid.mesh * (z l : ℚ)) =
        fun z l => p.grid.mesh * (z l : ℚ) := by
      funext z l
      change (0 : ℚ) + p.grid.mesh * (z l : ℚ) = _
      exact zero_add _
    rw [he]
    exact h
  | some idx =>
    let k := s.key idx
    change _ = (s.acceptedAt hp k : Set (QPoint p.grid.dimension))
    rw [s.component_some]
    let c : QPoint p.grid.dimension := s.center k.1
    have hc : ∃ v : Fin p.grid.dimension → ℤ, ∀ l, c l = p.grid.mesh * (v l : ℚ) :=
      ⟨fun l => ⌈(s.lowBall (k.1 + 1)).2 l / p.grid.mesh - 1 / 2⌉, fun _ => rfl⟩
    have h := translatedLevelAccepted_eq p.grid hp (threshold := s.threshold k.1 k.2)
      (zero_le_one.trans hρ) c (s.roundedEstimate k.1) hc
    have hn : {x : QPoint p.grid.dimension | x ∈ levelMixtureGrid p.grid hp p.radius ∧
          s.roundedEstimate k.1 x ≤ s.threshold k.1 k.2} = (s.acceptedAt hp k : Set (QPoint p.grid.dimension)) := by
      ext x
      exact (s.mem_acceptedAt hp k x).symm
    exact h.trans hn

theorem accepted_card (hp : p.grid.Valid) (hρ : 1 ≤ p.radius) (idx : s.Index) :
    (Cited.hkmnAcceptedGrid p.grid {w | (s.component idx).reply w = true}).ncard =
      (s.accepted hp idx).card := by
  rw [← Set.ncard_coe_finset, ← s.accepted_eq hp hρ idx]
  let center : QPoint p.grid.dimension := (s.component idx).center
  exact (Set.ncard_image_of_injective _ (translatedLattice_injective (hkmnMesh_pos p.grid hp).ne' center)).symm

private theorem sum_key (f : ℕ × ℕ → ℝ) :
    (∑ idx : Fin s.components.length, f (s.key idx)) =
      ∑ i ∈ Finset.range p.levels, ∑ j ∈ Finset.range (s.last i + 1), f (i, j) := by
  have hlen : s.components.length = s.keys.length := by rw [s.components_eq_map, List.length_map]
  let keyIndex := Fin.castOrderIso hlen
  calc
    _ = ∑ idx : Fin s.keys.length, f s.keys[idx.val] :=
      Fintype.sum_equiv keyIndex.toEquiv _ _ (fun _ => rfl)
    _ = (s.keys.map f).sum := by rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
    _ = _ := by
      unfold keys
      rw [List.map_flatMap]
      simp_rw [List.map_map, Function.comp_def]
      change (((List.range p.levels).map fun i => (List.range (s.last i + 1)).map
        fun j => f (i, j)).flatten).sum = _
      rw [List.sum_flatten, List.map_map]
      simp_rw [Function.comp_def, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

noncomputable def roundedDensity (hp : p.grid.Valid) (x : QPoint p.grid.dimension) : ℝ :=
  ∑ idx : s.Index, if x ∈ s.accepted hp idx then s.idealCoefficient idx else 0

noncomputable def idealDensity (p : ScoreSamplerParameters) (deficit : ℕ → Vec p.dimension → ℝ)
    (x : QPoint p.grid.dimension) : ℝ :=
  ScoreMixture.density (p.lambda : ℝ) p.levels (fun k => (k : ℝ) - deficit k (ofRat x))

theorem idealDensity_pos (hε : 0 < p.epsilon) (deficit : ℕ → Vec p.dimension → ℝ)
    (x : QPoint p.grid.dimension) : 0 < idealDensity p deficit x := by
  have hlam : 0 < (p.lambda : ℝ) := by
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 4)
  unfold idealDensity ScoreMixture.density
  exact add_pos_of_pos_of_nonneg (ScoreMixture.baseline_pos hlam)
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)

theorem roundedDensity_bounds (hp : p.grid.Valid) (hε : 0 < p.epsilon)
    (deficit : ℕ → Vec p.dimension → ℝ) {x : QPoint p.grid.dimension}
    (hx : x ∈ levelMixtureGrid p.grid hp p.radius)
    (hlow : ∀ i < p.levels, ((s.lowBall (i + 1)).1 : ℝ) ≤ deficit (i + 1) (ofRat x) + 1 / 32)
    (hcap : ∀ i < p.levels, s.roundedEstimate i x ≤ p.cap (i + 1))
    (hest : ∀ i < p.levels, |(s.roundedEstimate i x : ℝ) - deficit (i + 1) (ofRat x)| ≤
      (offsetMesh s.width : ℝ)) :
    ScoreMixture.ExpBounds (2 * (p.zeta : ℝ)) (p.zeta : ℝ) (s.roundedDensity hp x)
      (idealDensity p deficit x) := by
  classical
  have hz : 0 ≤ (p.zeta : ℝ) := by
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 32).le
  have hlam : 0 ≤ (p.lambda : ℝ) := by
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 4).le
  have hscale : (p.lambda : ℝ) * (1 / 8) = p.zeta := by
    unfold ScoreSamplerParameters.lambda ScoreSamplerParameters.zeta
    push_cast
    ring
  have hδ : 0 < offsetMesh s.width := offsetMesh_pos s.width
  have hδR : 0 < (offsetMesh s.width : ℝ) := by exact_mod_cast hδ
  have hδ₁ : (offsetMesh s.width : ℝ) ≤ 1 / 8 := by
    have h := (scoreOffset_bounds s.width []).1.trans (scoreOffset_bounds s.width []).2
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    norm_num at h' ⊢
    exact h'
  have hrow (i : ℕ) (hi : i < p.levels) :
      ScoreMixture.ExpBounds (2 * (p.zeta : ℝ)) (p.zeta : ℝ)
        (∑ j ∈ Finset.range (s.last i + 1), if x ∈ s.acceptedAt hp (i, j) then s.coefficientAt (i, j) else 0)
        (Real.exp ((p.lambda : ℝ) * ((i + 1 : ℕ) - deficit (i + 1) (ofRat x)))) := by
    let off := scoreOffset s.width (scoreOffsetTape s.width s.offset i)
    have ho := scoreOffset_bounds s.width (scoreOffsetTape s.width s.offset i)
    obtain ⟨j, hj, haccept, hlo, hhi⟩ := firstLevelThreshold_bounds (s.lowBall (i + 1)).1
      (p.cap (i + 1)) off (s.roundedEstimate i x) (deficit (i + 1) (ofRat x))
      (offsetMesh s.width : ℝ) (hδ.trans_le ho.1) ho.2 (hcap i hi) (hlow i hi) hδR.le hδ₁ (hest i hi)
    have hsum := ScoreMixture.sum_accepted_tail (s.idealExp i)
      (fun j => x ∈ s.acceptedAt hp (i, j)) (show j ≤ s.last i from hj)
      (fun l _ => by rw [s.mem_acceptedAt hp (i, l) x, and_iff_right hx]; exact haccept l)
    change (∑ l ∈ Finset.range (s.last i + 1), if x ∈ s.acceptedAt hp (i, l)
      then s.coefficientAt (i, l) else 0) = s.idealExp i j at hsum
    rw [hsum]
    change (s.threshold i j : ℝ) ≤ deficit (i + 1) (ofRat x) + 1 / 4 at hhi
    exact ScoreMixture.rounded_deficit_bounds hlam hscale hδ₁ hlo (by linarith only [hhi])
  have hbase : ScoreMixture.ExpBounds (2 * (p.zeta : ℝ)) (p.zeta : ℝ)
      (ScoreMixture.baseline (p.lambda : ℝ)) (ScoreMixture.baseline (p.lambda : ℝ)) := by
    have hb := (ScoreMixture.baseline_pos (show 0 < (p.lambda : ℝ) by
      exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 4))).le
    have ht : ScoreMixture.ExpBounds 0 0 (ScoreMixture.baseline (p.lambda : ℝ))
        (ScoreMixture.baseline (p.lambda : ℝ)) := by simp [ScoreMixture.ExpBounds]
    exact ht.mono hb (by positivity) hz
  have hactual : s.roundedDensity hp x = ScoreMixture.baseline (p.lambda : ℝ) +
      ∑ i ∈ Finset.range p.levels, ∑ j ∈ Finset.range (s.last i + 1),
        if x ∈ s.acceptedAt hp (i, j) then s.coefficientAt (i, j) else 0 := by
    rw [roundedDensity, Fintype.sum_option]
    have h0 : x ∈ s.accepted hp none := hx
    rw [ite_eq_left h0]
    exact congrArg (ScoreMixture.baseline (p.lambda : ℝ) + ·)
      (s.sum_key (fun key => if x ∈ s.acceptedAt hp key then s.coefficientAt key else 0))
  rw [hactual]
  unfold idealDensity ScoreMixture.density
  have hh := ScoreMixture.ExpBounds.sum (fun i hi => hrow i (Finset.mem_range.mp hi))
  constructor
  · rw [mul_add]
    exact add_le_add hbase.1 hh.1
  · rw [mul_add]
    exact add_le_add hbase.2 hh.2

theorem roundedDensity_total (hp : p.grid.Valid) :
    ∑ x ∈ levelMixtureGrid p.grid hp p.radius, s.roundedDensity hp x =
      ∑ idx : s.Index, s.idealCoefficient idx * (s.accepted hp idx).card := by
  classical
  unfold roundedDensity
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro idx _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (s.accepted_subset hp idx),
    Finset.sum_const, nsmul_eq_mul, mul_comm]

end ScoreDensitySchedule

end ListDecoding
