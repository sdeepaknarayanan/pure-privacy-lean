module

public import ListDecoding.PublicRoots

@[expose] public section

namespace ListDecoding

private theorem rpow_recip_degree {a : ℝ} (ha : 0 < a) {t : ℕ} (ht : 0 < t) (j : ℝ) :
    (a ^ (-j / (t : ℝ))) ^ t = (a ^ j)⁻¹ := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha.le, div_mul_cancel₀ _ ht',
    Real.rpow_neg ha.le]

private theorem sqrt_degree_pow {t : ℕ} (he : Even t) :
    (Real.sqrt (t : ℝ)) ^ t = (t : ℝ) ^ (t / 2) := by
  obtain ⟨k, hk⟩ := he
  have htk : t = 2 * k := by omega
  rw [show t / 2 = k by omega]
  conv_lhs => rw [htk, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [htk]

noncomputable def modelMomentScale (p : Parameters) : ℝ :=
  Real.sqrt p.t * (p.α : ℝ) ^ (-(if p.model = .additive then 0 else 1) / (p.t : ℝ))

theorem modelMomentScale_pow (p : Parameters) (ht : 0 < p.t) (he : Even p.t) (ha : 0 < p.α) :
    (modelMomentScale p) ^ p.t = (finiteModelMomentPower p : ℝ) := by
  have ha' : (0 : ℝ) < p.α := by exact_mod_cast ha
  unfold modelMomentScale finiteModelMomentPower
  rw [mul_pow, sqrt_degree_pow he, rpow_recip_degree ha' ht]
  push_cast
  split <;> simp [Real.rpow_one, div_eq_mul_inv]

theorem errorFactor_eq_modelMomentScale (p : Parameters) (ha : 0 < p.α) (_ht : 0 < p.t) :
    errorFactor p.model p.t p.α = modelMomentScale p * (p.α : ℝ) ^ (-1 / (p.t : ℝ)) := by
  have ha' : (0 : ℝ) < p.α := by exact_mod_cast ha
  unfold errorFactor modelMomentScale
  rw [mul_assoc, ← Real.rpow_add ha']
  congr 2
  split <;> ring

private theorem errorFactor_pow (p : Parameters) (ht : 0 < p.t) (he : Even p.t) (ha : 0 < p.α) :
    (errorFactor p.model p.t p.α) ^ p.t = ((finiteModelMomentPower p / p.α : ℚ) : ℝ) := by
  have ha' : (0 : ℝ) < p.α := by exact_mod_cast ha
  rw [errorFactor_eq_modelMomentScale p ha ht, mul_pow, modelMomentScale_pow p ht he ha,
    rpow_recip_degree ha' ht]
  simp [div_eq_mul_inv]

theorem errorFactor_one_le (p : Parameters) (ht : 2 ≤ p.t) (ha : 0 < p.α) (ha₁ : p.α ≤ 1) :
    1 ≤ errorFactor p.model p.t p.α := by
  have ha' : (0 : ℝ) < p.α := by exact_mod_cast ha
  have ha₁' : (p.α : ℝ) ≤ 1 := by exact_mod_cast ha₁
  have hs : (1 : ℝ) ≤ Real.sqrt (p.t : ℝ) := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ p.t by omega))
  unfold errorFactor
  have he : -(if p.model = .additive then 1 else 2) / (p.t : ℝ) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
    apply neg_nonpos.mpr
    split <;> norm_num
  have hr : 1 ≤ (p.α : ℝ) ^ (-(if p.model = .additive then 1 else 2) / (p.t : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_nonpos ha' ha₁' he
  simpa using mul_le_mul hs hr (by norm_num : (0 : ℝ) ≤ 1) (Real.sqrt_nonneg _)

/-- The implemented aggregation radius rounds the positive power root upward. -/
theorem finiteAggregationRadius_bounds (p : Parameters) (ht : 2 ≤ p.t) (he : Even p.t)
    (ha : 0 < p.α) (ha₁ : p.α ≤ 1) :
    let Δ := 41 * errorFactor p.model p.t p.α
    Δ ≤ (finiteAggregationRadius p : ℝ) ∧
      (finiteAggregationRadius p : ℝ) ≤ (1 + 1 / 4000 : ℝ) * Δ := by
  intro Δ
  have ht' : 0 < p.t := by omega
  have hΔ : 1 ≤ Δ := by dsimp [Δ]; nlinarith [errorFactor_one_le p ht ha ha₁]
  let value : ℚ := (4000 * 41 : ℚ) ^ p.t * finiteModelMomentPower p / p.α
  have hp : 0 < value := by dsimp [value, finiteModelMomentPower]; split <;> positivity
  have heq : (4000 * Δ) ^ p.t = (value : ℝ) := by
    dsimp [Δ, value]
    push_cast
    rw [← mul_assoc, mul_pow, errorFactor_pow p ht' he ha, Rat.cast_div, mul_div_assoc]
  have hroot := ceilPowerRoot_of_real ht' hp (show 0 ≤ 4000 * Δ by linarith) heq
  unfold finiteAggregationRadius
  change Δ ≤ (((ceilPowerRoot p.t value : ℚ) / 4000 : ℚ) : ℝ) ∧
    (((ceilPowerRoot p.t value : ℚ) / 4000 : ℚ) : ℝ) ≤ (1 + 1 / 4000 : ℝ) * Δ
  push_cast
  rw [hroot]
  have hlow := Nat.le_ceil (4000 * Δ)
  have hup := Nat.ceil_lt_add_one (show 0 ≤ 4000 * Δ by linarith)
  constructor
  · linarith
  · linarith

end ListDecoding
