module

public import ListDecoding.LevelSampling
public import ListDecoding.ScoreSampler

/-!
# A data-independent lower mass for the score law
-/

@[expose] public section

namespace ListDecoding

/-- The grid in a centered ball injects into the integer box obtained by rounding
its coordinate radius down. -/
theorem ballLattice_card_le {d : ℕ} {h R : ℝ} (hh : 0 < h) (hR : h ≤ R) :
    ((ballLattice (d := d) h 0 R).ncard : ℝ) ≤ (3 * R / h) ^ d := by
  classical
  let G := ballLattice (d := d) h 0 R
  let b : ℤ := ⌊R / h⌋
  let m := (2 * b + 1).toNat
  let : Fintype G := (ballLattice_finite hh (0 : Vec d) R).fintype
  have hratio : 1 ≤ R / h := (one_le_div hh).mpr hR
  have hb : 0 ≤ b := Int.floor_nonneg.mpr (by linarith)
  have hm : (m : ℤ) = 2 * b + 1 := Int.toNat_of_nonneg (by omega)
  have hcoord (z : G) (i : Fin d) : -b ≤ z.val i ∧ z.val i ≤ b := by
    have hn : ‖latticePoint h z.val‖ ≤ R := by
      have hz : dist (latticePoint h z.val) 0 ≤ R := z.property
      rwa [dist_zero_right] at hz
    have hp := (PiLp.norm_apply_le (latticePoint h z.val) i).trans hn
    change ‖h * (z.val i : ℝ)‖ ≤ R at hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh, mul_comm] at hp
    have hq := abs_le.mp ((le_div_iff₀ hh).mpr hp)
    refine ⟨?_, Int.le_floor.mpr hq.2⟩
    have hl : (-(z.val i) : ℝ) ≤ R / h := by linarith [hq.1]
    have hli := Int.le_floor.mpr (show ((-(z.val i) : ℤ) : ℝ) ≤ R / h by exact_mod_cast hl)
    omega
  let encode (z : G) (i : Fin d) : Fin m :=
    ⟨(z.val i + b).toNat, by
      obtain ⟨hl, hu⟩ := hcoord z i
      have hcast : ((z.val i + b).toNat : ℤ) = z.val i + b := Int.toNat_of_nonneg (by omega)
      omega⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hE := congrArg (fun f : Fin d → Fin m => (f i).val) hxy
    have hx : ((x.val i + b).toNat : ℤ) = x.val i + b :=
      Int.toNat_of_nonneg (by linarith [(hcoord x i).1])
    have hy : ((y.val i + b).toNat : ℤ) = y.val i + b :=
      Int.toNat_of_nonneg (by linarith [(hcoord y i).1])
    change (x.val i + b).toNat = (y.val i + b).toNat at hE
    omega
  have hsize := Fintype.card_le_of_injective encode hinj
  rw [Set.fintypeCard_eq_ncard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsize
  have hmR : (m : ℝ) ≤ 3 * R / h := by
    have hmc : (m : ℝ) = 2 * (b : ℝ) + 1 := by exact_mod_cast hm
    have hbc : (b : ℝ) ≤ R / h := Int.floor_le _
    rw [hmc, mul_div_assoc]
    linarith
  calc
    (G.ncard : ℝ) ≤ (m : ℝ) ^ d := by exact_mod_cast hsize
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hmR _

/-- The dyadic factor in `β₀` is bounded by the corresponding exponential. -/
theorem dyadic_negative_ceil_le_exp {x : ℚ} (hx : 0 ≤ x) :
    ((2 : ℝ) ^ (⌈2 * x⌉₊ : ℕ))⁻¹ ≤ Real.exp (- (x : ℝ)) := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    norm_num at h ⊢
    linarith
  have hc : (2 : ℝ) * x ≤ ⌈2 * x⌉₊ := by exact_mod_cast Nat.le_ceil (2 * x)
  have hmul : (x : ℝ) ≤ (⌈2 * x⌉₊ : ℝ) * Real.log 2 := by
    have hh := mul_le_mul hc hl (by norm_num) (Nat.cast_nonneg _)
    linarith
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The lattice point constructor, in the rational coordinates returned by the executable law. -/
def rationalLatticeEmbedding (p : Cited.HKMNGridParams) (hm : p.mesh ≠ 0) :
    (Fin p.dimension → ℤ) ↪ QPoint p.dimension where
  toFun z i := p.mesh * (z i : ℚ)
  inj' := by
    have h := translatedLattice_injective hm (0 : QPoint p.dimension)
    simpa using h

/-- The exact global grid in A.69, including the public sampling-ball restriction. -/
noncomputable def levelMixtureGrid (p : Cited.HKMNGridParams) (hp : p.Valid) (radius : ℚ) :
    Finset (QPoint p.dimension) :=
  (ballLattice_finite (show (0 : ℝ) < p.mesh by exact_mod_cast hkmnMesh_pos p hp)
    (0 : Vec p.dimension) (radius : ℝ)).toFinset.map
      (rationalLatticeEmbedding p (hkmnMesh_pos p hp).ne')

private theorem ballLattice_sq_iff (p : Cited.HKMNGridParams) (r : ℚ) (hr : 0 ≤ r)
    (z : Fin p.dimension → ℤ) :
    z ∈ ballLattice (p.mesh : ℝ) (0 : Vec p.dimension) (r : ℝ) ↔
      (∑ i, (p.mesh * (z i : ℚ)) ^ 2) ≤ r ^ 2 := by
  change dist (latticePoint (p.mesh : ℝ) z) 0 ≤ (r : ℝ) ↔ _
  rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hr), EuclideanSpace.real_norm_sq_eq]
  change (∑ i, ((p.mesh : ℝ) * (z i : ℝ)) ^ 2) ≤ (r : ℝ) ^ 2 ↔ _
  exact_mod_cast (Iff.rfl : ((∑ i, (p.mesh * (z i : ℚ)) ^ 2) ≤ r ^ 2) ↔ _)

/-- The finite grid and the executable rational membership test have the same elements. -/
theorem mem_levelMixtureGrid_iff (p : Cited.HKMNGridParams) (hp : p.Valid) (r : ℚ) (hr : 0 ≤ r)
    (x : QPoint p.dimension) : x ∈ levelMixtureGrid p hp r ↔ inLevelMixtureGrid p r x = true := by
  classical
  let hm := (hkmnMesh_pos p hp).ne'
  rw [inLevelMixtureGrid, decide_eq_true_eq]
  simp only [levelMixtureGrid, Finset.mem_map, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(ballLattice_sq_iff p r hr z).mp hz, ?_⟩
    intro i
    change (p.mesh * (z i : ℚ) / p.mesh).den = 1
    rw [mul_div_cancel_left₀ _ hm]
    simp
  · rintro ⟨hnorm, hden⟩
    let z (i : Fin p.dimension) : ℤ := (x i / p.mesh).num
    have hz (i : Fin p.dimension) : p.mesh * (z i : ℚ) = x i := by
      have hh := Rat.num_div_den (x i / p.mesh)
      rw [hden i, Nat.cast_one, div_one] at hh
      dsimp only [z]
      rw [hh, mul_div_cancel₀ _ hm]
    refine ⟨z, (ballLattice_sq_iff p r hr z).mpr ?_, ?_⟩
    · simpa only [hz] using hnorm
    · exact funext hz

/-- The grid actually tested by the program has the A.69 cardinality bound. -/
theorem levelMixtureGrid_card_le (p : Cited.HKMNGridParams) (hp : p.Valid) (radius : ℚ)
    (hsmall : p.mesh ≤ radius) :
    ((levelMixtureGrid p hp radius).card : ℝ) ≤ (3 * (radius : ℝ) / p.mesh) ^ p.dimension := by
  have hm : (0 : ℝ) < p.mesh := by exact_mod_cast hkmnMesh_pos p hp
  have hf := ballLattice_finite hm (0 : Vec p.dimension) (radius : ℝ)
  unfold levelMixtureGrid
  rw [Finset.card_map, ← Set.ncard_eq_toFinset_card _ hf]
  exact ballLattice_card_le hm (by exact_mod_cast hsmall)

private theorem gridMesh_le_one (p : Cited.HKMNGridParams) (hp : p.Valid) : p.mesh ≤ 1 := by
  obtain ⟨hd, _, hri, _, hγ, hγle⟩ := hp
  have hdR : (1 : ℝ) ≤ p.dimension := by exact_mod_cast hd
  have hdQ : (1 : ℚ) ≤ p.dimension := by exact_mod_cast hd
  have ht : (1 : ℝ) ≤ (p.dimension : ℝ) ^ 100 := one_le_pow₀ hdR
  have hinv : ((p.dimension : ℝ) ^ 100)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hγ1 : p.meshAccuracy ≤ 1 := by exact_mod_cast hγle.trans hinv
  have hprod : p.innerRadius * p.meshAccuracy ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hri.le hγ.le
    linarith
  exact (div_le_one₀ (pow_pos (by positivity : 0 < (p.dimension : ℚ)) 3)).2
    (hprod.trans (one_le_pow₀ hdQ))

theorem scoreSamplerGrid_valid (p : ScoreSamplerParameters)
    (hd : 0 < p.dimension) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hρ : 1 ≤ p.radius) (hη : 0 < p.tolerance) :
    p.grid.Valid ∧
      (p.grid.meshAccuracy : ℝ) ≤ ((p.zeta / 2 : ℚ) : ℝ) /
        ((p.grid.dimension : ℝ) ^ 100 * Real.log ((p.grid.outerRadius : ℝ) / p.grid.innerRadius)) := by
  obtain ⟨hv, hm⟩ := scoreGridParams_valid hd hε hε₁ hρ hη
  refine ⟨hv, ?_⟩
  have hz : (((p.zeta / 2 : ℚ) : ℝ)) = (p.epsilon : ℝ) / 64 := by
    norm_num [ScoreSamplerParameters.zeta, div_div]
  rw [hz]
  exact hm

theorem scoreSamplerGrid_mesh_le (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hρ : 1 ≤ p.radius) : p.grid.mesh ≤ p.radius :=
  (gridMesh_le_one p.grid hp).trans hρ

/-- A.69's concrete dyadic bad-event budget is small enough to absorb any point of the ideal law. -/
theorem scoreSampler_failureBudget_le_atom (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hρ : 1 ≤ p.radius)
    {point : QPoint p.grid.dimension}
    (hpoint : point ∈ levelMixtureGrid p.grid hp p.radius)
    (score : QPoint p.grid.dimension → ℕ → ℝ)
    (hscore : ∀ x ∈ levelMixtureGrid p.grid hp p.radius, ∀ i < p.levels,
      score x (i + 1) ≤ (i : ℝ) + 1) :
    (p.failureBudget : ℝ) ≤ (p.zeta : ℝ) / 2 *
      (ScoreMixture.density (p.lambda : ℝ) p.levels (score point) /
        ∑ x ∈ levelMixtureGrid p.grid hp p.radius,
          ScoreMixture.density (p.lambda : ℝ) p.levels (score x)) := by
  let G : ℝ := (3 * (p.radius : ℝ) / p.grid.mesh) ^ p.dimension
  have hlQ : 0 < p.lambda := div_pos hε (by norm_num)
  have hl : 0 < (p.lambda : ℝ) := by exact_mod_cast hlQ
  have hζ : 0 < (p.zeta : ℝ) := by exact_mod_cast (div_pos hε (by norm_num) : 0 < p.zeta)
  have hcard : ((levelMixtureGrid p.grid hp p.radius).card : ℝ) ≤ G :=
    levelMixtureGrid_card_le p.grid hp p.radius (scoreSamplerGrid_mesh_le p hp hρ)
  have hlo := ScoreMixture.ideal_atom_lower hl p.levels score hpoint hcard hscore
  have hm : (0 : ℝ) < p.grid.mesh := by exact_mod_cast hkmnMesh_pos p.grid hp
  have hρR : (0 : ℝ) < p.radius := by exact_mod_cast (zero_lt_one.trans_le hρ)
  have hdya := dyadic_negative_ceil_le_exp (x := p.lambda * p.levels) (by positivity)
  have hdy : ((2 : ℝ) ^ ⌈2 * p.lambda * p.levels⌉₊)⁻¹ ≤
      Real.exp (- ((p.lambda : ℝ) * (p.levels : ℝ))) := by
    rw [mul_assoc]
    simpa only [Rat.cast_mul, Rat.cast_natCast] using hdya
  have hG : ((p.grid.mesh : ℝ) / (3 * p.radius)) ^ p.dimension = G⁻¹ := by
    unfold G
    rw [← inv_pow, inv_div]
  calc
    (p.failureBudget : ℝ) =
        (p.zeta : ℝ) / 4 * ((p.grid.mesh : ℝ) / (3 * p.radius)) ^ p.dimension *
          ((2 : ℝ) ^ ⌈2 * p.lambda * p.levels⌉₊)⁻¹ := by
      unfold ScoreSamplerParameters.failureBudget
      push_cast
      rfl
    _ ≤ (p.zeta : ℝ) / 4 * G⁻¹ * Real.exp (- ((p.lambda : ℝ) * (p.levels : ℝ))) := by
      rw [hG]
      exact mul_le_mul_of_nonneg_left hdy (by dsimp [G]; positivity)
    _ = (p.zeta : ℝ) / 2 * (1 / (2 * G * Real.exp ((p.lambda : ℝ) * (p.levels : ℝ)))) := by
      rw [Real.exp_neg]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

end ListDecoding
