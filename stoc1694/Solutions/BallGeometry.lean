import Solutions.KSBallWalk

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

namespace PurePrivacy1694.BallWalk

open PurePrivacy1694.Cited

variable {d : ℕ}

/-!
# Volume estimates for Euclidean balls

Three estimates used for the conductance of the lazy Metropolis ball walk
(`Solutions/KSBallWalk.lean`):

* `slab_volume_le`: a slab of half-width `s` through the centre of a ball of
  radius `r` in `ℝᵈ` has at most a `2 s √d / r` fraction of the ball's volume;
* `ball_inter_support_ge`: a proposal ball of radius `ℓ ≤ R / (10 √d)` about a
  point of `B(0, R)` has at least a quarter of its volume inside `B(0, R)`;
* `ball_inter_ball_ge`: two balls of radius `ℓ` whose centres are at most
  `ℓ / (4 √d)` apart share at least half of their volume.

Method. Write `ℝⁿ⁺¹ = ℝ × ℝⁿ` by a volume-preserving map (`ballGeom_split`).
Rotating `e` to the first basis vector by a Householder reflection, the slab
lies in the cylinder `[-s, s] × Bⁿ(0, r)`, so its volume is at most
`2 s vol(Bⁿ(0, r))`. The ball `Bⁿ⁺¹(0, r)` contains the cylinder
`[-a, a] × Bⁿ(0, b)` for `a = r / √(n+1)` and `b = r √(n / (n+1))`, and
`(n / (n+1))^(n/2) ≥ e^(-1/2) ≥ 1/2`; this gives
`vol(Bⁿ(0, r)) ≤ (√(n+1) / r) vol(Bⁿ⁺¹(0, r))` (`ballGeom_ball_ratio`).
The other two estimates follow from the slab bound and the point reflection
of a ball through its centre (`ballGeom_halfball`).
-/

/-- The volume-preserving splitting `ℝⁿ⁺¹ → ℝ × ℝⁿ`, `z ↦ (z₀, (z₁, …, zₙ))`. -/
private noncomputable def ballGeom_split (n : ℕ) : E (n + 1) → ℝ × E n :=
  fun z => (z 0, WithLp.toLp 2 (fun j : Fin n => z j.succ))

private lemma ballGeom_split_mp (n : ℕ) :
    MeasurePreserving (ballGeom_split n) volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
  have h3 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin n → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (E n))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))
  have hf : ballGeom_split n = Prod.map (id : ℝ → ℝ) (@WithLp.toLp 2 (Fin n → ℝ)) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ∘ WithLp.ofLp := by
    funext z
    ext <;> simp [ballGeom_split, Fin.tail]
  rw [hf]
  exact h3.comp (h2.comp h1)

private lemma ballGeom_split_norm (n : ℕ) (z : E (n + 1)) :
    ‖z‖ ^ 2 = (ballGeom_split n z).1 ^ 2 + ‖(ballGeom_split n z).2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp [ballGeom_split]

private lemma ballGeom_exists_rot (n : ℕ) (e : E (n + 1)) (he : ‖e‖ = 1) :
    ∃ ρ : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1), ∀ z, ⟪z, e⟫ = ρ z 0 := by
  let e₀ : E (n + 1) := EuclideanSpace.single 0 1
  have hn : ‖e‖ = ‖e₀‖ := by simp [e₀, he]
  refine ⟨Submodule.reflection (ℝ ∙ (e - e₀))ᗮ, fun z => ?_⟩
  have h1 := Submodule.reflection_sub hn
  rw [← LinearIsometryEquiv.inner_map_map (Submodule.reflection (ℝ ∙ (e - e₀))ᗮ) z e, h1]
  simp [e₀, EuclideanSpace.inner_single_right]

private lemma ballGeom_slab_std (n : ℕ) (r s : ℝ) :
    volume {v : E (n + 1) | ‖v‖ ≤ r ∧ |v 0| ≤ s} ≤
      ENNReal.ofReal (2 * s) * volume (closedBall (0 : E n) r) := by
  have hsub : {v : E (n + 1) | ‖v‖ ≤ r ∧ |v 0| ≤ s} ⊆
      ballGeom_split n ⁻¹' (Set.Icc (-s) s ×ˢ closedBall (0 : E n) r) := by
    rintro v ⟨hv1, hv2⟩
    refine ⟨abs_le.mp hv2, ?_⟩
    have h := ballGeom_split_norm n v
    rw [mem_closedBall_zero_iff]
    have hr0 : 0 ≤ r := (norm_nonneg v).trans hv1
    have h2 : ‖(ballGeom_split n v).2‖ ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (ballGeom_split n v).1, norm_nonneg v]
    nlinarith [norm_nonneg (ballGeom_split n v).2]
  calc volume {v : E (n + 1) | ‖v‖ ≤ r ∧ |v 0| ≤ s}
      ≤ volume (ballGeom_split n ⁻¹' (Set.Icc (-s) s ×ˢ closedBall (0 : E n) r)) :=
        measure_mono hsub
    _ = volume (Set.Icc (-s) s ×ˢ closedBall (0 : E n) r) :=
        (ballGeom_split_mp n).measure_preimage
          (measurableSet_Icc.prod measurableSet_closedBall).nullMeasurableSet
    _ = ENNReal.ofReal (2 * s) * volume (closedBall (0 : E n) r) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        ring_nf

private lemma ballGeom_cyl_le (n : ℕ) {r a b : ℝ} (hr : 0 ≤ r)
    (hab : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    ENNReal.ofReal (2 * a) * volume (closedBall (0 : E n) b) ≤
      volume (closedBall (0 : E (n + 1)) r) := by
  have hsub : ballGeom_split n ⁻¹' (Set.Icc (-a) a ×ˢ closedBall (0 : E n) b) ⊆
      closedBall (0 : E (n + 1)) r := by
    rintro v ⟨⟨h1, h2⟩, h3⟩
    rw [mem_closedBall_zero_iff] at h3 ⊢
    have h := ballGeom_split_norm n v
    have h4 : (ballGeom_split n v).1 ^ 2 ≤ a ^ 2 := by nlinarith
    have h5 : ‖(ballGeom_split n v).2‖ ^ 2 ≤ b ^ 2 := by
      nlinarith [norm_nonneg (ballGeom_split n v).2]
    have h6 : ‖v‖ ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith [norm_nonneg v]
  calc ENNReal.ofReal (2 * a) * volume (closedBall (0 : E n) b)
      = volume (Set.Icc (-a) a ×ˢ closedBall (0 : E n) b) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        ring_nf
    _ = volume (ballGeom_split n ⁻¹' (Set.Icc (-a) a ×ˢ closedBall (0 : E n) b)) :=
        ((ballGeom_split_mp n).measure_preimage
          (measurableSet_Icc.prod measurableSet_closedBall).nullMeasurableSet).symm
    _ ≤ _ := measure_mono hsub

private lemma ballGeom_pow_ge_half (n : ℕ) : 1 / 2 ≤ (Real.sqrt n / Real.sqrt (n + 1)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set β := Real.sqrt n / Real.sqrt (n + 1) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ2 : β ^ 2 = n / (n + 1) := by
    rw [hβ, div_pow, Real.sq_sqrt hn'.le, Real.sq_sqrt (by linarith)]
  have hexp : Real.exp (-(1 / (n : ℝ))) ≤ n / (n + 1) := by
    have h := Real.add_one_le_exp (1 / (n : ℝ))
    rw [Real.exp_neg]
    have h' : (n : ℝ) / (n + 1) = (1 / (n : ℝ) + 1)⁻¹ := by field_simp; ring
    rw [h']
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 h
  have h4 : Real.exp (-1) ≤ ((n : ℝ) / (n + 1)) ^ n := by
    have := pow_le_pow_left₀ (Real.exp_pos _).le hexp n
    rwa [← Real.exp_nat_mul, show (n : ℝ) * (-(1 / (n : ℝ))) = -1 by field_simp] at this
  have h5 := Real.exp_neg_one_gt_d9
  have h6 : (β ^ n) ^ 2 = ((n : ℝ) / (n + 1)) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, hβ2]
  nlinarith [pow_nonneg hβ0 n]

/-- `vol(Bⁿ(0, r)) ≤ (√(n+1) / r) vol(Bⁿ⁺¹(0, r))`. -/
lemma ballGeom_ball_ratio (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (closedBall (0 : E n) r) ≤
      ENNReal.ofReal (Real.sqrt (n + 1) / r) * volume (closedBall (0 : E (n + 1)) r) := by
  set β := Real.sqrt n / Real.sqrt (n + 1) with hβ
  have hs1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hβ0 : 0 ≤ β := by positivity
  have hβ2 : β ^ 2 = n / (n + 1) := by
    rw [hβ, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)]
  have hcyl := ballGeom_cyl_le n (r := r) (a := r / Real.sqrt (n + 1)) (b := β * r) hr.le (by
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, hβ2]
    field_simp
    ring_nf
    exact le_refl _)
  rw [Measure.addHaar_closedBall_mul volume 0 hβ0 hr.le, finrank_euclideanSpace_fin] at hcyl
  have key : 1 ≤ Real.sqrt (n + 1) / r * (2 * (r / Real.sqrt (n + 1))) * β ^ n := by
    have h := ballGeom_pow_ge_half n
    have : Real.sqrt (n + 1) / r * (2 * (r / Real.sqrt (n + 1))) = 2 := by field_simp
    rw [this]
    linarith
  calc volume (closedBall (0 : E n) r)
      = 1 * volume (closedBall (0 : E n) r) := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.sqrt (n + 1) / r * (2 * (r / Real.sqrt (n + 1))) * β ^ n) *
          volume (closedBall (0 : E n) r) := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal (Real.sqrt (n + 1) / r) * (ENNReal.ofReal (2 * (r / Real.sqrt (n + 1))) *
          (ENNReal.ofReal (β ^ n) * volume (closedBall (0 : E n) r))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ _ := by gcongr

/-- A slab of half-width `s` through the centre of a ball of radius `r` has at
most a `2 s √d / r` fraction of its volume. -/
theorem slab_volume_le (hd : 1 ≤ d) (c e : E d) (he : ‖e‖ = 1) {r s : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) :
    volume {z ∈ closedBall c r | |⟪z - c, e⟫| ≤ s} ≤
      ENNReal.ofReal (2 * s * Real.sqrt d / r) * volume (closedBall c r) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨ρ, hρ⟩ := ballGeom_exists_rot n e he
  have hmp : MeasurePreserving (fun z : E (n + 1) => ρ (z - c)) volume volume :=
    ρ.measurePreserving.comp (measurePreserving_sub_right volume c)
  have hset : {z ∈ closedBall c r | |⟪z - c, e⟫| ≤ s} =
      (fun z : E (n + 1) => ρ (z - c)) ⁻¹' {v : E (n + 1) | ‖v‖ ≤ r ∧ |v 0| ≤ s} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_closedBall, dist_eq_norm,
      LinearIsometryEquiv.norm_map, hρ]
  have hclosed : IsClosed {v : E (n + 1) | ‖v‖ ≤ r ∧ |v 0| ≤ s} :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le ((PiLp.continuous_apply 2 _ 0).abs) continuous_const)
  rw [hset, hmp.measure_preimage hclosed.measurableSet.nullMeasurableSet,
    Measure.addHaar_closedBall_center]
  calc volume {v : E (n + 1) | ‖v‖ ≤ r ∧ |v 0| ≤ s}
      ≤ ENNReal.ofReal (2 * s) * volume (closedBall (0 : E n) r) := ballGeom_slab_std n r s
    _ ≤ ENNReal.ofReal (2 * s) * (ENNReal.ofReal (Real.sqrt (n + 1) / r) *
          volume (closedBall (0 : E (n + 1)) r)) := by
        gcongr
        exact ballGeom_ball_ratio n hr
    _ = ENNReal.ofReal (2 * s * Real.sqrt ↑(n + 1) / r) *
          volume (closedBall (0 : E (n + 1)) r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        push_cast
        ring


/-- Point reflection through `c` and the slab bound: the ball `B(c, ℓ)` is covered by
two congruent caps `{σ < ±⟪z - c, u⟫}` and the slab `{|⟪z - c, u⟫| ≤ σ}`. -/
lemma ballGeom_halfball (hd : 1 ≤ d) (c u : E d) (hu : ‖u‖ = 1) {ℓ σ : ℝ} (hℓ : 0 < ℓ)
    (hσ : 0 ≤ σ) :
    volume (closedBall c ℓ) ≤ 2 * volume {z ∈ closedBall c ℓ | σ < ⟪z - c, u⟫} +
      ENNReal.ofReal (2 * σ * Real.sqrt d / ℓ) * volume (closedBall c ℓ) := by
  set A := {z ∈ closedBall c ℓ | σ < ⟪z - c, u⟫} with hA
  set A' := {z ∈ closedBall c ℓ | ⟪z - c, u⟫ < -σ} with hA'
  set S := {z ∈ closedBall c ℓ | |⟪z - c, u⟫| ≤ σ} with hS
  have hcont : Continuous fun z : E d => ⟪z - c, u⟫ := by fun_prop
  have hAmeas : MeasurableSet A :=
    measurableSet_closedBall.inter (measurableSet_lt measurable_const hcont.measurable)
  have hrefl : volume A' = volume A := by
    have hmp : MeasurePreserving (fun z : E d => -z + (c + c)) volume volume :=
      (measurePreserving_add_right volume (c + c)).comp (Measure.measurePreserving_neg volume)
    have : A' = (fun z : E d => -z + (c + c)) ⁻¹' A := by
      ext z
      simp only [hA, hA', Set.mem_preimage, Set.mem_ofPred_eq, mem_closedBall, dist_eq_norm]
      have h1 : -z + (c + c) - c = -(z - c) := by abel
      rw [h1, norm_neg, inner_neg_left]
      constructor <;> rintro ⟨h2, h3⟩ <;> exact ⟨h2, by linarith⟩
    rw [this, hmp.measure_preimage hAmeas.nullMeasurableSet]
  have hcover : closedBall c ℓ ⊆ A ∪ A' ∪ S := by
    intro z hz
    by_cases h1 : σ < ⟪z - c, u⟫
    · exact Or.inl (Or.inl ⟨hz, h1⟩)
    by_cases h2 : ⟪z - c, u⟫ < -σ
    · exact Or.inl (Or.inr ⟨hz, h2⟩)
    exact Or.inr ⟨hz, abs_le.2 ⟨not_lt.1 h2, not_lt.1 h1⟩⟩
  calc volume (closedBall c ℓ) ≤ volume (A ∪ A' ∪ S) := measure_mono hcover
    _ ≤ volume (A ∪ A') + volume S := measure_union_le _ _
    _ ≤ volume A + volume A' + volume S := add_le_add_left (measure_union_le _ _) _
    _ ≤ volume A + volume A + ENNReal.ofReal (2 * σ * Real.sqrt d / ℓ) *
          volume (closedBall c ℓ) := by
        rw [hrefl]
        gcongr
        exact slab_volume_le hd c u hu hℓ hσ
    _ = _ := by rw [← two_mul]

private lemma ballGeom_frac_aux {V a : ℝ≥0∞} {q k : ℝ} (hV : V ≠ ∞) (hq : 0 ≤ q)
    (hk : 0 ≤ k) (hkq : k ≤ (1 - q) / 2) (h : V ≤ 2 * a + ENNReal.ofReal q * V) :
    ENNReal.ofReal k * V ≤ a := by
  by_cases ha : a = ∞
  · simp [ha]
  have hR : 2 * a + ENNReal.ofReal q * V ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) ha, ENNReal.mul_ne_top (by simp) hV⟩
  have h' := ENNReal.toReal_mono hR h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ha) (ENNReal.mul_ne_top (by simp) hV),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at h'
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul hk]
  apply ENNReal.ofReal_le_ofReal
  have hV0 := ENNReal.toReal_nonneg (a := V)
  norm_num at h'
  nlinarith

private lemma ballGeom_one_le_sqrt (hd : 1 ≤ d) : 1 ≤ Real.sqrt d := by
  rw [Real.one_le_sqrt]
  exact_mod_cast hd

/-- A proposal ball of radius `ℓ ≤ R / (10 √d)` about a point of `B(0, R)` has at
least a quarter of its volume inside `B(0, R)`. -/
theorem ball_inter_support_ge (hd : 1 ≤ d) {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hℓR : ℓ ≤ R / (10 * Real.sqrt d)) {x : E d} (hx : x ∈ closedBall (0 : E d) R) :
    (1 / 4 : ℝ≥0∞) * volume (closedBall x ℓ) ≤
      volume (closedBall x ℓ ∩ closedBall (0 : E d) R) := by
  have hsd := ballGeom_one_le_sqrt hd
  have hsd0 : 0 < Real.sqrt d := by linarith
  have hℓsd : ℓ * (10 * Real.sqrt d) ≤ R := (le_div_iff₀ (by positivity)).1 hℓR
  have hℓR' : ℓ ≤ R / 10 := by nlinarith
  rw [mem_closedBall_zero_iff] at hx
  have hV : volume (closedBall x ℓ) ≠ ∞ := measure_closedBall_lt_top.ne
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  by_cases hin : ‖x‖ ≤ R - ℓ
  · have hsub : closedBall x ℓ ⊆ closedBall (0 : E d) R := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hz
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ R := by linarith
    rw [Set.inter_eq_left.2 hsub]
    calc (1 / 4 : ℝ≥0∞) * volume (closedBall x ℓ) ≤ 1 * volume (closedBall x ℓ) := by
          gcongr
          norm_num
      _ = volume (closedBall x ℓ) := one_mul _
  have hin' : R - ℓ < ‖x‖ := lt_of_not_ge hin
  have hxpos : 0 < ‖x‖ := by linarith
  set u : E d := -(‖x‖⁻¹ • x) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  set σ := ℓ ^ 2 / R with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσR : σ * R = ℓ ^ 2 := by rw [hσ]; field_simp
  have hsubA : {z ∈ closedBall x ℓ | σ < ⟪z - x, u⟫} ⊆
      closedBall x ℓ ∩ closedBall (0 : E d) R := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨hz1, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hz1
    rw [mem_closedBall_zero_iff]
    have hinner : ⟪z - x, u⟫ = -(‖x‖⁻¹ * ⟪z - x, x⟫) := by
      rw [hu_def, inner_neg_right, real_inner_smul_right]
    have hzx : ⟪z - x, x⟫ < -(‖x‖ * σ) := by
      rw [hinner] at hz2
      have := mul_lt_mul_of_pos_left hz2 hxpos
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul] at this
      linarith
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪z - x, x⟫ + ‖z - x‖ ^ 2 := by
      have : z = x + (z - x) := by abel
      conv_lhs => rw [this]
      rw [norm_add_sq_real, real_inner_comm]
    have h1 : ‖z - x‖ ^ 2 ≤ ℓ ^ 2 := by nlinarith [norm_nonneg (z - x)]
    have h2 : 0 ≤ (R - ‖x‖) * (R + ‖x‖) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ σ * (2 * ‖x‖ - R) := mul_nonneg hσ0 (by linarith)
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith
    nlinarith [norm_nonneg z]
  have hq : 2 * σ * Real.sqrt d / ℓ ≤ 1 / 5 := by
    rw [div_le_iff₀ hℓ, hσ]
    have : 2 * (ℓ ^ 2 / R) * Real.sqrt d = 2 * ℓ * (ℓ * Real.sqrt d) / R := by ring
    rw [this, div_le_iff₀ hR]
    nlinarith [mul_le_mul_of_nonneg_left hℓsd hℓ.le]
  have hhalf := ballGeom_halfball hd x u hu hℓ hσ0
  have key := ballGeom_frac_aux hV (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by linarith) hhalf
  rw [h14]
  exact key.trans (measure_mono hsubA)

/-- Two balls of radius `ℓ` whose centres are at most `ℓ / (4 √d)` apart share at
least half of their volume. -/
theorem ball_inter_ball_ge (hd : 1 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) {x y : E d}
    (hxy : dist x y ≤ ℓ / (4 * Real.sqrt d)) :
    (1 / 2 : ℝ≥0∞) * volume (closedBall x ℓ) ≤
      volume (closedBall x ℓ ∩ closedBall y ℓ) := by
  have hsd := ballGeom_one_le_sqrt hd
  have hsd0 : 0 < Real.sqrt d := by linarith
  have hV : volume (closedBall x ℓ) ≠ ∞ := measure_closedBall_lt_top.ne
  by_cases hxy0 : x = y
  · subst hxy0
    rw [Set.inter_self]
    calc (1 / 2 : ℝ≥0∞) * volume (closedBall x ℓ) ≤ 1 * volume (closedBall x ℓ) := by
          gcongr
          norm_num
      _ = volume (closedBall x ℓ) := one_mul _
  set h := dist x y with hh
  have hpos : 0 < h := dist_pos.2 hxy0
  set u : E d := h⁻¹ • (y - x) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, ← dist_eq_norm, dist_comm,
      ← hh, inv_mul_cancel₀ hpos.ne']
  have hyx : y - x = h • u := by
    rw [hu_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  set σ := h / 2 with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set A := {z ∈ closedBall x ℓ | σ < ⟪z - x, u⟫} with hA_def
  set A' := {z ∈ closedBall y ℓ | σ < ⟪z - y, -u⟫} with hA'_def
  have hzy : ∀ z : E d, z - y = (z - x) - h • u := by
    intro z
    rw [← hyx]
    abel
  have hA : A ⊆ closedBall x ℓ ∩ closedBall y ℓ := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨hz1, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hz1 ⊢
    have hsq : ‖z - y‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * h * ⟪z - x, u⟫ + h ^ 2 := by
      rw [hzy z, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu,
        Real.norm_of_nonneg hpos.le]
      ring
    have : ‖z - y‖ ^ 2 ≤ ℓ ^ 2 := by nlinarith [norm_nonneg (z - x)]
    nlinarith [norm_nonneg (z - y)]
  have hA' : A' ⊆ closedBall x ℓ ∩ closedBall y ℓ := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨?_, hz1⟩
    rw [mem_closedBall, dist_eq_norm] at hz1 ⊢
    have hzx : z - x = (z - y) - h • (-u) := by
      rw [hzy z, smul_neg, sub_neg_eq_add, sub_add_cancel]
    have hsq : ‖z - x‖ ^ 2 = ‖z - y‖ ^ 2 - 2 * h * ⟪z - y, -u⟫ + h ^ 2 := by
      rw [hzx, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_neg, hu,
        Real.norm_of_nonneg hpos.le]
      ring
    have : ‖z - x‖ ^ 2 ≤ ℓ ^ 2 := by nlinarith [norm_nonneg (z - y)]
    nlinarith [norm_nonneg (z - x)]
  have hdisj : Disjoint A A' := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hz1⟩ ⟨_, hz2⟩
    have : ⟪z - y, -u⟫ = h - ⟪z - x, u⟫ := by
      rw [hzy z, inner_neg_right, inner_sub_left, real_inner_smul_left, huu]
      ring
    linarith
  have hcont : Continuous fun z : E d => ⟪z - y, -u⟫ := by fun_prop
  have hA'meas : MeasurableSet A' :=
    measurableSet_closedBall.inter (measurableSet_lt measurable_const hcont.measurable)
  have hq : 2 * σ * Real.sqrt d / ℓ ≤ 1 / 4 := by
    have h4 : h * (4 * Real.sqrt d) ≤ ℓ := (le_div_iff₀ (by positivity)).1 hxy
    rw [div_le_iff₀ hℓ, hσ]
    nlinarith
  have hVy : volume (closedBall y ℓ) = volume (closedBall x ℓ) := by
    rw [Measure.addHaar_closedBall_center volume y, Measure.addHaar_closedBall_center volume x]
  have h1 := ballGeom_frac_aux hV (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by linarith) (ballGeom_halfball hd x u hu hℓ hσ0)
  have h2 := ballGeom_frac_aux (hVy ▸ hV) (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by linarith) (ballGeom_halfball hd y (-u) (by rw [norm_neg, hu]) hℓ hσ0)
  rw [hVy] at h2
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  calc (1 / 2 : ℝ≥0∞) * volume (closedBall x ℓ)
      = ENNReal.ofReal (1 / 4) * volume (closedBall x ℓ) +
          ENNReal.ofReal (1 / 4) * volume (closedBall x ℓ) := by rw [h12, add_mul]
    _ ≤ volume A + volume A' := add_le_add h1 h2
    _ = volume (A ∪ A') := (measure_union hdisj hA'meas).symm
    _ ≤ volume (closedBall x ℓ ∩ closedBall y ℓ) := measure_mono (Set.union_subset hA hA')

end PurePrivacy1694.BallWalk
