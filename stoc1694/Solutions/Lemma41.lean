import Solutions.Lemma41Statement

set_option autoImplicit false

/-! Proof of privacy amplification by Gaussian smoothing and flattening. -/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

universe u

namespace PurePrivacy1694

open PrivacyAmplification KSUtility KS.Powered

noncomputable section

private theorem smoothingScale_pos (n : ℕ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    0 < smoothingScale n α β := by
  unfold smoothingScale
  exact mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)))
    (zero_lt_one.trans_le (le_max_left _ _))

private theorem measurable_direction (n : ℕ) : Measurable (direction (n := n)) :=
  measurable_norm.inv.smul measurable_id

private theorem amp_real_apply {n : ℕ} (hn : 0 < n) (α β : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (P : UnitBallLaw n) (A : Set (Vec n))
    (hA : MeasurableSet A) :
    (amp hn α β hα0 hα1 P : Measure (Vec n)).real A =
      (flattenedSmoothedLaw (P.1 : Measure (Vec n)) (α / 2) (smoothingScale n α β)).real
        (direction ⁻¹' A) := by
  exact congrArg ENNReal.toReal
    (Measure.map_apply
      (μ := flattenedSmoothedLaw (P.1 : Measure (Vec n)) (α / 2) (smoothingScale n α β))
      (measurable_direction n) hA)

section Privacy

private theorem measure_le_exp_smul {n : ℕ} {D : Type*} {adj : D → D → Prop} {ε : ℝ}
    {P : D → ProbabilityMeasure (Vec n)} (hpriv : PureDP adj ε P)
    {d d' : D} (hdd' : adj d d') :
    (P d : Measure (Vec n)) ≤ ENNReal.ofReal (Real.exp ε) • (P d' : Measure (Vec n)) := by
  refine Measure.le_iff.2 fun A hA => ?_
  have h := ENNReal.ofReal_le_ofReal (hpriv d d' hdd' A hA)
  rw [Measure.smul_apply, smul_eq_mul]
  simpa only [Measure.real, ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ENNReal.ofReal_toReal (measure_ne_top (P d : Measure (Vec n)) A),
    ENNReal.ofReal_toReal (measure_ne_top (P d' : Measure (Vec n)) A)] using h

private theorem poweredSmoothing_compare {n : ℕ} (P Q : Measure (Vec n)) (ε θ κ : ℝ)
    (hθ : 0 ≤ θ) (hPQ : P ≤ ENNReal.ofReal (Real.exp ε) • Q) (y : Vec n) :
    smoothedDensity P κ y ^ θ ≤
      ENNReal.ofReal (Real.exp (ε * θ)) * smoothedDensity Q κ y ^ θ := by
  have h : smoothedDensity P κ y ≤ ENNReal.ofReal (Real.exp ε) * smoothedDensity Q κ y := by
    unfold smoothedDensity
    exact (lintegral_mono' hPQ le_rfl).trans_eq (lintegral_smul_measure _ _)
  calc
    smoothedDensity P κ y ^ θ ≤ (ENNReal.ofReal (Real.exp ε) * smoothedDensity Q κ y) ^ θ :=
      ENNReal.rpow_le_rpow h hθ
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos ε).le hθ, Real.exp_mul]

private theorem normalization_nonzero_finite {n : ℕ} (hn : 0 < n)
    (P : ProbabilityMeasure (Vec n)) (hP : ∀ᵐ u ∂(P : Measure (Vec n)), ‖u‖ ≤ 1)
    (θ σ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) :
    let Z := densityNormalizer volume
      (fun y => smoothedDensity (P : Measure (Vec n)) ((n : ℝ) / σ ^ 2) y ^ θ)
    Z ≠ 0 ∧ Z ≠ ∞ := by
  dsimp only
  let _ := flattenedSmoothedLaw_isProbability hn (P : Measure (Vec n)) hP θ σ hθ hθ1 hσ
  have h := measure_univ (μ := flattenedSmoothedLaw (P : Measure (Vec n)) θ σ)
  rw [flattenedSmoothedLaw_apply _ _ _ _ MeasurableSet.univ, Measure.restrict_univ]
    at h
  exact ⟨fun hz => by rw [densityNormalizer] at hz; rw [hz, mul_zero] at h; exact zero_ne_one h,
    fun hz => by rw [densityNormalizer] at hz; rw [hz, ENNReal.inv_top, zero_mul] at h; exact zero_ne_one h⟩

private theorem flattened_privacy_event {n : ℕ} (hn : 0 < n) (P Q : UnitBallLaw n)
    (ε θ σ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ)
    (hPQ : (P.1 : Measure (Vec n)) ≤ ENNReal.ofReal (Real.exp ε) • (Q.1 : Measure (Vec n)))
    (hQP : (Q.1 : Measure (Vec n)) ≤ ENNReal.ofReal (Real.exp ε) • (P.1 : Measure (Vec n)))
    (A : Set (Vec n)) (hA : MeasurableSet A) :
    (flattenedSmoothedLaw (P.1 : Measure (Vec n)) θ σ).real A ≤
      Real.exp (2 * (ε * θ)) * (flattenedSmoothedLaw (Q.1 : Measure (Vec n)) θ σ).real A := by
  obtain ⟨hP0, hPt⟩ := normalization_nonzero_finite hn P.1 P.2 θ σ hθ0 hθ1 hσ
  obtain ⟨hQ0, hQt⟩ := normalization_nonzero_finite hn Q.1 Q.2 θ σ hθ0 hθ1 hσ
  exact normalizedDensity_real_event_le volume
    (fun y => smoothedDensity (P.1 : Measure (Vec n)) ((n : ℝ) / σ ^ 2) y ^ θ)
    (fun y => smoothedDensity (Q.1 : Measure (Vec n)) ((n : ℝ) / σ ^ 2) y ^ θ)
    (ε * θ) hP0 hPt hQ0 hQt
    (Filter.Eventually.of_forall (poweredSmoothing_compare _ _ ε θ _ hθ0.le hPQ))
    (Filter.Eventually.of_forall (poweredSmoothing_compare _ _ ε θ _ hθ0.le hQP)) A hA

end Privacy

section Parameters

private theorem log_inv_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    0 < Real.log (1 / β) :=
  Real.log_pos ((one_lt_div₀ hβ0).2 (by linarith))

private theorem min_div_square (n L : ℝ) (hn : 0 < n) (hL : 0 < L) :
    (min 1 (L / n)) ^ 2 = min 1 (L ^ 2 / n ^ 2) := by
  by_cases h : n ≤ L
  · have h' : 1 ≤ L ^ 2 / n ^ 2 := (one_le_div₀ (by positivity)).2 (by nlinarith)
    rw [min_eq_left ((one_le_div₀ hn).2 h), min_eq_left h', one_pow]
  · have h' : L ≤ n := le_of_not_ge h
    have h'' : L ^ 2 / n ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    rw [min_eq_right ((div_le_one hn).2 h'), min_eq_right h'', div_pow]

private theorem parameter_bounds (n : ℕ) (hn : 0 < n) (α β a : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    let θ := α / 2
    let σ := smoothingScale n α β
    let L := Real.log (1 / β)
    a / 8 * min 1 (Real.sqrt θ / σ) = 1 / 256 * a * α * min (L / n) 1 ∧
      θ * n * a ^ 2 / (8 * σ ^ 2) = 1 / 8192 * a ^ 2 * α ^ 2 * (n : ℝ) * min 1 (L ^ 2 / (n : ℝ) ^ 2) ∧
      (1 + β / (1 - β) * Real.exp (8 * n / σ ^ 2 * max 1 (σ / Real.sqrt θ))) ^ θ ≤ 2 := by
  let θ := α / 2
  let σ := smoothingScale n α β
  let L := Real.log (1 / β)
  let M := max 1 ((n : ℝ) / L)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : 0 < L := log_inv_pos hβ0 hβ1
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 1 / 2 := by dsimp [θ]; linarith
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hσ : 0 < σ := smoothingScale_pos n hα β
  have hsq : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ.le
  have hscale : σ * Real.sqrt θ = 16 * M := by
    change (16 / Real.sqrt θ * M) * Real.sqrt θ = _
    field_simp
  have hInv : M⁻¹ = min 1 (L / n) := by
    by_cases h : (n : ℝ) ≤ L
    · rw [show M = 1 from max_eq_left ((div_le_one hL).2 h),
        min_eq_left ((one_le_div₀ hn').2 h), inv_one]
    · have h' : L ≤ (n : ℝ) := le_of_not_ge h
      rw [show M = (n : ℝ) / L from max_eq_right ((one_le_div₀ hL).2 h'),
        min_eq_right ((div_le_one hn').2 h'), inv_div]
  have hratio : Real.sqrt θ / σ = θ / (16 * M) := by
    apply (div_eq_div_iff hσ.ne' (by positivity)).2
    calc
      Real.sqrt θ * (16 * M) = Real.sqrt θ * (σ * Real.sqrt θ) := by rw [hscale]
      _ = θ * σ := by rw [show Real.sqrt θ * (σ * Real.sqrt θ) = (Real.sqrt θ) ^ 2 * σ by ring, hsq]
  have hratio1 : Real.sqrt θ / σ ≤ 1 := by
    rw [hratio, div_le_one (by positivity)]
    linarith
  have hrev : 1 ≤ σ / Real.sqrt θ := by
    rwa [one_le_div₀ hs, ← div_le_one hσ]
  have hvar : θ * σ ^ 2 = 256 * M ^ 2 := by
    calc
      θ * σ ^ 2 = (σ * Real.sqrt θ) ^ 2 := by rw [mul_pow, hsq, mul_comm]
      _ = 256 * M ^ 2 := by rw [hscale]; ring
  change a / 8 * min 1 (Real.sqrt θ / σ) = 1 / 256 * a * α * min (L / n) 1 ∧
    θ * n * a ^ 2 / (8 * σ ^ 2) = 1 / 8192 * a ^ 2 * α ^ 2 * (n : ℝ) * min 1 (L ^ 2 / (n : ℝ) ^ 2) ∧
    (1 + β / (1 - β) * Real.exp (8 * n / σ ^ 2 * max 1 (σ / Real.sqrt θ))) ^ θ ≤ 2
  constructor
  · rw [min_eq_right hratio1, hratio, min_comm (L / n) 1, ← hInv]
    dsimp only [θ]
    ring
  constructor
  · have hInv2 := min_div_square (n : ℝ) L hn' hL
    rw [← hInv] at hInv2
    rw [← hInv2]
    have hNum : θ * (n : ℝ) * a ^ 2 / (8 * σ ^ 2) =
        θ ^ 2 * a ^ 2 / 2048 * ((n : ℝ) * M⁻¹ ^ 2) := by
      have hθσ : σ ^ 2 = 256 * M ^ 2 / θ := by
        apply (eq_div_iff hθ.ne').2
        simpa only [mul_comm] using hvar
      rw [hθσ]
      field_simp; ring
    rw [hNum]
    dsimp only [θ]
    ring
  · have he : 8 * (n : ℝ) / σ ^ 2 * max 1 (σ / Real.sqrt θ) ≤ L := by
      rw [max_eq_right hrev]
      calc
        8 * (n : ℝ) / σ ^ 2 * (σ / Real.sqrt θ) = 8 * (n : ℝ) / (σ * Real.sqrt θ) := by
          field_simp
        _ = (n : ℝ) / (2 * M) := by rw [hscale]; ring
        _ ≤ L := by
          have hmax : (n : ℝ) / L ≤ M := le_max_right _ _
          have hmax' := (div_le_iff₀ hL).1 hmax
          apply (div_le_iff₀ (by positivity : 0 < 2 * M)).2
          nlinarith [mul_nonneg hL.le hM.le]
    have hβ' : 0 < 1 - β := by linarith
    have hExp : Real.exp L = 1 / β := Real.exp_log (one_div_pos.2 hβ0)
    have hterm : β / (1 - β) *
        Real.exp (8 * (n : ℝ) / σ ^ 2 * max 1 (σ / Real.sqrt θ)) ≤ 2 := by
      calc
        β / (1 - β) * Real.exp (8 * (n : ℝ) / σ ^ 2 * max 1 (σ / Real.sqrt θ)) ≤
            (β / (1 - β)) * Real.exp L :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (div_nonneg hβ0.le hβ'.le)
        _ = 1 / (1 - β) := by rw [hExp]; field_simp
        _ ≤ 2 := (div_le_iff₀ hβ').2 (by linarith)
    have hbase : 0 ≤ 1 + β / (1 - β) *
        Real.exp (8 * (n : ℝ) / σ ^ 2 * max 1 (σ / Real.sqrt θ)) := by positivity
    calc
      _ ≤ (3 : ℝ) ^ θ := Real.rpow_le_rpow hbase (by linarith) hθ.le
      _ ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ'
      _ ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

end Parameters

/-- Lemma 4.1, with the constants `1/256` and `1/8192` from its proof. -/
theorem lemma4_1 : PrivacyAmplification.Lemma41.{u} := by
  refine ⟨1 / 256, 1 / 8192, by norm_num, by norm_num, ?_⟩
  intro n hn ε α β _hε hα0 hα1 hβ0 hβ1 D adj P hpriv
  let θ := α / 2
  let σ := smoothingScale n α β
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hσ : 0 < σ := smoothingScale_pos n hα0 β
  constructor
  · intro d d' hdd' A hA
    simp only [amp_real_apply _ _ _ _ _ _ _ hA]
    have hdd'' : Adjacent adj d' d := hdd'.symm
    have h := flattened_privacy_event hn (P d) (P d') ε θ σ hθ0 hθ1 hσ
      (measure_le_exp_smul hpriv hdd') (measure_le_exp_smul hpriv hdd'')
      (direction ⁻¹' A) (measurable_direction n hA)
    rw [show 2 * (ε * θ) = α * ε by dsimp [θ]; ring] at h
    exact h
  · intro d v₀ hv₀ a ha _ha₁ hgood
    obtain ⟨hthreshold, hexponent, hbad⟩ := parameter_bounds n hn α β a hα0 hα1 hβ0 hβ1
    let T := 1 / 256 * a * α * min (Real.log (1 / β) / (n : ℝ)) 1
    let G : Set (Vec n) := {v | T ≤ |⟪v, v₀⟫|}
    let μ := flattenedSmoothedLaw ((P d).1 : Measure (Vec n)) θ σ
    have hG : MeasurableSet G := measurableSet_le measurable_const
      (continuous_id.inner continuous_const).measurable.abs
    let _ : IsProbabilityMeasure μ :=
      flattenedSmoothedLaw_isProbability hn ((P d).1 : Measure (Vec n)) (P d).2 θ σ hθ0 hθ1 hσ
    have hNeg : -(θ * (n : ℝ) * a ^ 2) / (8 * σ ^ 2) =
        -(1 / 8192) * a ^ 2 * α ^ 2 * (n : ℝ) *
          min 1 (Real.log (1 / β) ^ 2 / (n : ℝ) ^ 2) := by
      rw [neg_div, hexponent]
      ring
    have util := lemma4_2_normalized hn ((P d).1 : Measure (Vec n)) (P d).2 v₀ hv₀ a β θ σ
      ha hβ0.le (by linarith) hθ0 hθ1 hσ hgood
    change μ.real {y | |⟪direction y, v₀⟫| < a / 8 * min 1 (Real.sqrt θ / σ)} ≤ _ at util
    change a / 8 * min 1 (Real.sqrt θ / σ) = T at hthreshold
    rw [hthreshold, hNeg] at util
    have hcompl : {y : Vec n | |⟪direction y, v₀⟫| < T} = (direction ⁻¹' G)ᶜ := by
      ext y
      simp [G]
    rw [hcompl, probReal_compl_eq_one_sub (measurable_direction _ hG)] at util
    have hfactor := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbad (by norm_num : (0 : ℝ) ≤ 2))
      (Real.exp_pos (-(1 / 8192) * a ^ 2 * α ^ 2 * (n : ℝ) *
        min 1 (Real.log (1 / β) ^ 2 / (n : ℝ) ^ 2))).le
    change _ ≤ (amp hn α β hα0 hα1 (P d) : Measure (Vec n)).real G
    rw [amp_real_apply _ _ _ _ _ _ _ hG]
    change _ ≤ μ.real (direction ⁻¹' G)
    linarith only [util, hfactor]

/-- The exponential utility guarantee when the input failure probability is `exp (-b * n)`. -/
theorem lemma4_1_exponential : PrivacyAmplification.ExponentialUtility.{u} := by
  intro a b α ha0 ha1 hb hα0 hα1
  obtain ⟨c₀, c₁, hc₀, hc₁, hmain⟩ := lemma4_1.{u}
  let threshold := c₀ * a * α * min b 1
  let k := c₁ * a ^ 2 * α ^ 2 * min 1 (b ^ 2)
  let rate := min 1 k / 2
  have hthreshold : 0 < threshold := by
    dsimp [threshold]
    exact mul_pos (by positivity) (lt_min hb zero_lt_one)
  have hk : 0 < k := by
    dsimp [k]
    exact mul_pos (by positivity) (lt_min zero_lt_one (by positivity))
  have hmin : 0 < min 1 k := lt_min zero_lt_one hk
  have hrate : 0 < rate := div_pos hmin (by norm_num)
  have hrate1 : 2 * rate ≤ 1 := by
    have h := min_le_left (1 : ℝ) k
    dsimp [rate]
    linarith
  have hratek : 2 * rate ≤ k := by
    have h := min_le_right (1 : ℝ) k
    dsimp [rate]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (max (Real.log 2 / b) (Real.log 5 / rate))
  refine ⟨threshold, rate, hthreshold, hrate, N, ?_⟩
  intro n hn hnN ε hε D adj P hpriv d v₀ hv₀ hgood
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hlog2 : Real.log 2 ≤ b * (n : ℝ) := by
    have h := (div_le_iff₀ hb).1 ((le_max_left _ _).trans (hN.trans hNn))
    simpa only [mul_comm] using h
  have hlog5 : Real.log 5 ≤ rate * (n : ℝ) := by
    have h := (div_le_iff₀ hrate).1 ((le_max_right _ _).trans (hN.trans hNn))
    simpa only [mul_comm] using h
  have hβ1 : Real.exp (-b * (n : ℝ)) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hlog : Real.log (1 / Real.exp (-b * (n : ℝ))) = b * (n : ℝ) := by
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  have hdiv : b * (n : ℝ) / (n : ℝ) = b := by field_simp
  have hdivsq : (b * (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 = b ^ 2 := by
    rw [← div_pow, hdiv]
  have hutility := (hmain n hn ε α (Real.exp (-b * (n : ℝ))) hε hα0 hα1
    (Real.exp_pos _) hβ1 D adj P hpriv).2 d v₀ hv₀ a ha0 ha1 hgood
  rw [hlog, hdiv, hdivsq,
    show -c₁ * a ^ 2 * α ^ 2 * (n : ℝ) * min 1 (b ^ 2) = -k * (n : ℝ) by dsimp [k]; ring]
    at hutility
  have htail₁ : Real.exp (-(n : ℝ)) ≤ Real.exp (-(2 * rate * (n : ℝ))) := by
    exact Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hrate1 hn0.le])
  have htail₂ : Real.exp (-k * (n : ℝ)) ≤ Real.exp (-(2 * rate * (n : ℝ))) := by
    exact Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hratek hn0.le])
  have htail : Real.exp (-(n : ℝ)) + 4 * Real.exp (-k * (n : ℝ)) ≤
      Real.exp (-rate * (n : ℝ)) := by
    calc
      _ ≤ 5 * Real.exp (-(2 * rate * (n : ℝ))) := by linarith
      _ = Real.exp (Real.log 5 - 2 * rate * (n : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  change 1 - Real.exp (-(n : ℝ)) - 4 * Real.exp (-k * (n : ℝ)) ≤
    (amp hn α (Real.exp (-b * (n : ℝ))) hα0 hα1 (P d) : Measure (Vec n)).real
      {v | threshold ≤ |⟪v, v₀⟫|} at hutility
  linarith only [hutility, htail]

end

end PurePrivacy1694
