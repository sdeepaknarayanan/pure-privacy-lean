module

public import ListDecoding.FiniteParameters
public import ListDecoding.FiniteParameterBounds
public import ListDecoding.CertificateUtility

/-! Public coefficient and residual budgets for the main score certificate. -/

@[expose] public section

namespace ListDecoding

/-- An envelope for the coordinate coefficients and all public scales in
the raw certificate proof. -/
noncomputable def utilityEnvelope (n d : ℕ) (Rbar : ℝ) : ℝ :=
  ((n : ℝ) * (d : ℝ) * Rbar) ^ 4

/-- The paper's numerical certificate error with the sufficient SoS
exponent 88. -/
noncomputable def utilityNumericalError (n d t : ℕ) (Rbar ν Bmax : ℝ) : ℝ :=
  2 * (n : ℝ) * ν * Bmax * ((n : ℝ) * (d : ℝ) * Rbar) ^ (88 * t)

theorem utilityEnvelope_bounds {n d t : ℕ} (hn : 0 < n) (hd : 0 < d)
    {Rbar α η K : ℝ} (hR : 3 ≤ Rbar) (ht : (t : ℝ) ≤ Rbar ^ 2)
    (hα : 0 < α) (hm : 1 ≤ α * (n : ℝ))
    (hη : 0 < η) (hηlo : 1 / (12 * (n : ℝ)) ≤ η) (hηhi : η ≤ 2 * (t : ℝ) * (n : ℝ))
    (hK : K ≤ 2 * (t : ℝ) * (n : ℝ)) :
    let A := utilityEnvelope n d Rbar
    2 ≤ A ∧ (n : ℝ) ≤ A ∧ (d : ℝ) + 1 ≤ A ∧ (d : ℝ) + (t : ℝ) ≤ A ∧
      (t : ℝ) ≤ A ∧ Rbar ≤ A ∧ α⁻¹ ≤ A ∧ η⁻¹ ≤ A ∧ η ≤ A ∧ K ≤ A := by
  intro A
  let q := (n : ℝ) * (d : ℝ) * Rbar
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hqN : 3 * (n : ℝ) ≤ q := by
    unfold q
    calc
      _ = (n : ℝ) * 1 * 3 := by ring
      _ ≤ _ := by gcongr
  have hqD : 3 * (d : ℝ) ≤ q := by
    unfold q
    calc
      _ = 1 * (d : ℝ) * 3 := by ring
      _ ≤ _ := by gcongr
  have hqR : Rbar ≤ q := by
    unfold q
    calc
      _ = (1 : ℝ) * 1 * Rbar := by ring
      _ ≤ _ := by gcongr
  have hq3 : 3 ≤ q := by linarith only [hqN, hnR]
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : 1 ≤ q := by linarith
  have hq2 : q ≤ q ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hq₁ (show 1 ≤ 2 by decide)
  have hq4 : q ≤ A := by
    change q ≤ q ^ 4
    simpa only [pow_one] using pow_le_pow_right₀ hq₁ (show 1 ≤ 4 by decide)
  have hnq : (n : ℝ) ≤ q := by linarith only [hqN, hnR]
  have hdq : (d : ℝ) + 1 ≤ q := by linarith only [hqD, hdR]
  have htq : (t : ℝ) ≤ q ^ 2 := ht.trans (pow_le_pow_left₀ (by linarith) hqR 2)
  have hQuad : (2 : ℝ) * q ^ 2 ≤ A := by
    change 2 * q ^ 2 ≤ q ^ 4
    have h2 : (2 : ℝ) ≤ q ^ 2 := by linarith only [hq3, hq2]
    have h := mul_le_mul_of_nonneg_right h2 (sq_nonneg q)
    nlinarith only [h]
  have h12 : 12 * (n : ℝ) ≤ A := by
    have h4 : (4 : ℝ) ≤ q ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hq3 3
      norm_num at h
      linarith only [h]
    calc
      _ ≤ 4 * q := by linarith only [hqN]
      _ ≤ q ^ 3 * q := mul_le_mul_of_nonneg_right h4 hq₀
      _ = _ := by change _ = q ^ 4; ring
  have htn : 2 * (t : ℝ) * (n : ℝ) ≤ A := by
    calc
      _ ≤ 2 * q ^ 2 * q := by gcongr
      _ ≤ q * q ^ 2 * q := by gcongr; linarith only [hq3]
      _ = _ := by change _ = q ^ 4; ring
  have hαI : α⁻¹ ≤ (n : ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ hα).mpr (by linarith only [hm])
  have hηI : η⁻¹ ≤ 12 * (n : ℝ) := by
    have h := (div_le_iff₀ (by positivity : 0 < 12 * (n : ℝ))).mp hηlo
    rw [← one_div]
    exact (div_le_iff₀ hη).mpr (by linarith only [h])
  exact ⟨(by linarith only [hq3] : (2 : ℝ) ≤ q).trans hq4, hnq.trans hq4, hdq.trans hq4,
    by linarith only [hdq, htq, hq2, hQuad], by linarith only [htq, hQuad, sq_nonneg q],
    hqR.trans hq4, hαI.trans (hnq.trans hq4), hηI.trans h12, hηhi.trans htn, hK.trans htn⟩

/-- The exact strong Gram multiplier is bounded by an extra factor n.
This estimate covers the additive multiplier as well. -/
theorem utilityGramScale_le {n d t : ℕ} {A G : ℝ}
    (ht : 0 < t) (hA : 2 ≤ A) (hn : (n : ℝ) ≤ A)
    (hd : (d : ℝ) + (t : ℝ) ≤ A) (hOrder : (t : ℝ) ≤ A)
    (hG : G ≤ (n : ℝ) * ((t : ℝ) * ((d : ℝ) + (t : ℝ))) ^ (t / 2)) :
    G ≤ A ^ (2 * t) := by
  have hA₁ : 1 ≤ A := by linarith
  have hScale : ((t : ℝ) * ((d : ℝ) + (t : ℝ))) ^ (t / 2) ≤ A ^ t := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (t : ℝ) * ((d : ℝ) + (t : ℝ)))
      (show (t : ℝ) * ((d : ℝ) + (t : ℝ)) ≤ A ^ 2 by rw [pow_two]; gcongr) (t / 2)
    rw [← pow_mul] at h
    exact h.trans (pow_le_pow_right₀ hA₁ (by omega))
  calc
    _ ≤ _ := hG
    _ ≤ A * A ^ t := by gcongr
    _ = A ^ (t + 1) := (pow_succ' A t).symm
    _ ≤ _ := pow_le_pow_right₀ hA₁ (by omega)

theorem utilityBudget_of_cap {n d t : ℕ} (hn : 0 < n) (hd : 0 < d)
    {Rbar ν Bmax δ : ℝ} (hR : 3 ≤ Rbar) (hδ : 0 ≤ δ) (hCap : δ ≤ ν * Bmax) :
    δ * utilityEnvelope n d Rbar ^ (22 * t) ≤ utilityNumericalError n d t Rbar ν Bmax := by
  let q := (n : ℝ) * (d : ℝ) * Rbar
  have hq : 0 ≤ q := by positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : 0 ≤ ν * Bmax := hδ.trans hCap
  unfold utilityEnvelope utilityNumericalError
  rw [← pow_mul, show 4 * (22 * t) = 88 * t by omega]
  change δ * q ^ (88 * t) ≤ 2 * (n : ℝ) * ν * Bmax * q ^ (88 * t)
  calc
    _ ≤ (ν * Bmax) * q ^ (88 * t) := mul_le_mul_of_nonneg_right hCap (by positivity)
    _ ≤ (2 * (n : ℝ)) * ((ν * Bmax) * q ^ (88 * t)) := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * n by linarith)
        (by positivity : 0 ≤ (ν * Bmax) * q ^ (88 * t))
      simpa only [one_mul] using h
    _ = _ := by ring

/-- With the source error budget at exponent 88, a precision multiplier
of 100 suffices for N3. The privacy input is the first-stage allocation. -/
theorem utilityNumericalError_N3 {n d t : ℕ} (hn : 0 < n) (hd : 0 < d) (ht : 2 ≤ t)
    {Rbar α ε η ν Bmax : ℝ} (hR : 3 ≤ Rbar) (hm : 1 ≤ α * (n : ℝ))
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hν₀ : 0 ≤ ν)
    (hB : Bmax ≤ 5 * (n : ℝ) / ε)
    (hν : ν ≤ (ε * min η 1 / ((n : ℝ) * (d : ℝ) * Rbar)) ^ (100 * t)) :
    utilityNumericalError n d t Rbar ν Bmax ≤
      (α * min η 1 / (100 * (d : ℝ) * Rbar ^ 2)) ^ t := by
  let q := (n : ℝ) * (d : ℝ) * Rbar
  let θ := min η 1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR₀ : 0 < Rbar := by linarith
  have hq₀ : 0 < q := by unfold q; positivity
  have hθ₀ : 0 ≤ θ := le_min hη.le zero_le_one
  have hθ₁ : θ ≤ 1 := min_le_right _ _
  have hqN : 3 * (n : ℝ) ≤ q := by
    unfold q
    calc _ = (n : ℝ) * 1 * 3 := by ring
         _ ≤ _ := by gcongr
  have hqR : Rbar ≤ q := by
    unfold q
    calc _ = (1 : ℝ) * 1 * Rbar := by ring
         _ ≤ _ := by gcongr
  have hq3 : 3 ≤ q := by linarith only [hqN, hnR]
  have hq₁ : 1 ≤ q := by linarith
  have hPower : (ε * θ) ^ (100 * t) ≤ ε * θ ^ t := by
    rw [mul_pow]
    have he : ε ^ (100 * t) ≤ ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε₁ (show 1 ≤ 100 * t by omega)
    have hθ := pow_le_pow_of_le_one hθ₀ hθ₁ (show t ≤ 100 * t by omega)
    exact mul_le_mul he hθ (by positivity) hε.le
  have hνq : ν * q ^ (88 * t) ≤ (ε * θ ^ t) / q ^ (12 * t) := by
    calc
      _ ≤ (ε * θ / q) ^ (100 * t) * q ^ (88 * t) :=
        mul_le_mul_of_nonneg_right hν (by positivity)
      _ = (ε * θ) ^ (100 * t) / q ^ (12 * t) := by
        rw [div_pow, show q ^ (100 * t) = q ^ (88 * t) * q ^ (12 * t) by
          rw [← pow_add]; congr 2; omega]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hPower (by positivity)
  have hErr : utilityNumericalError n d t Rbar ν Bmax ≤
      (10 * (n : ℝ) ^ 2) * θ ^ t / q ^ (12 * t) := by
    unfold utilityNumericalError
    change 2 * (n : ℝ) * ν * Bmax * q ^ (88 * t) ≤ _
    calc
      _ = (2 * (n : ℝ)) * (Bmax * (ν * q ^ (88 * t))) := by ring
      _ ≤ (2 * (n : ℝ)) * ((5 * (n : ℝ) / ε) * ((ε * θ ^ t) / q ^ (12 * t))) := by gcongr
      _ = _ := by field_simp; ring
  have hCount : 10 * (n : ℝ) ^ 2 ≤ q ^ (2 * t) := by
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * (n : ℝ)) hqN 2
    have h3 : 10 * (n : ℝ) ^ 2 ≤ q ^ 3 := by
      have h := mul_le_mul hq3 h2 (by positivity : 0 ≤ (3 * (n : ℝ)) ^ 2) hq₀.le
      nlinarith only [h, sq_nonneg (n : ℝ)]
    exact h3.trans (pow_le_pow_right₀ hq₁ (by omega))
  have hErr' : utilityNumericalError n d t Rbar ν Bmax ≤ θ ^ t / q ^ (10 * t) := by
    refine hErr.trans ?_
    calc
      _ ≤ q ^ (2 * t) * θ ^ t / q ^ (12 * t) := by gcongr
      _ = _ := by
        rw [show q ^ (12 * t) = q ^ (2 * t) * q ^ (10 * t) by rw [← pow_add]; congr 2; omega]
        field_simp
  have h100 : (100 : ℝ) ≤ q ^ 5 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hq3 5
    norm_num at hh
    linarith only [hh]
  have hDenom : 100 * (n : ℝ) * (d : ℝ) * Rbar ^ 2 ≤ q ^ 7 := by
    calc
      _ = 100 * q * Rbar := by unfold q; ring
      _ ≤ q ^ 5 * q * q := by gcongr
      _ = _ := by ring
  have hRatio : θ / q ^ 7 ≤ α * θ / (100 * (d : ℝ) * Rbar ^ 2) := by
    have hαN : 1 / (n : ℝ) ≤ α :=
      (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr hm
    calc
      _ ≤ θ / (100 * (n : ℝ) * (d : ℝ) * Rbar ^ 2) :=
        div_le_div_of_nonneg_left hθ₀ (by positivity) hDenom
      _ = ((1 / (n : ℝ)) * θ) / (100 * (d : ℝ) * Rbar ^ 2) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ θ ^ t / q ^ (10 * t) := hErr'
    _ ≤ θ ^ t / q ^ (7 * t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hq₁ (by omega))
    _ = (θ / q ^ 7) ^ t := by rw [div_pow, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hRatio t

/-- The actual dyadic precision in the public parameters supplies the
positive numerical error, N3, and the uniform raw-certificate budget. -/
theorem chooseFinitePrecision (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) (hMass : 1 ≤ (p.α : ℝ) * (n : ℝ))
    (hPrec : 100 ≤ c.precisionMultiplier) :
    let cfg := chooseFiniteParameters c p n d T ell
    let Bmax := (cfg.score.cap cfg.score.levels : ℝ)
    let e := utilityNumericalError n d p.t (cfg.Rbar : ℝ) (cfg.certificate.nu : ℝ) Bmax
    let A := utilityEnvelope n d (cfg.Rbar : ℝ)
    0 < (cfg.certificate.nu : ℝ) ∧ 0 < e ∧
    e ≤ ((p.α : ℝ) * min (cfg.eta : ℝ) 1 / (100 * (d : ℝ) * (cfg.Rbar : ℝ) ^ 2)) ^ p.t ∧
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ Bmax → 0 ≤ (cfg.certificate.nu : ℝ) * τ ∧
      (cfg.certificate.nu : ℝ) * τ * A ^ (22 * p.t) ≤ e := by
  intro cfg Bmax e A
  obtain ⟨hn, hd, ht, _, hα, hα₁, hε, hε₁, _, _, hR, hmEq⟩ := hv
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hα₁R : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have hRR : (1 : ℝ) ≤ p.R := by exact_mod_cast hR
  have hηL := (finiteSketchTolerance_bounds hαR hα₁R ht hRR).1
  have hηR : 0 < (cfg.eta : ℝ) := (by positivity : 0 < (p.α : ℝ) / 6).trans_le hηL
  have hRbar : 3 ≤ (cfg.Rbar : ℝ) := (finiteFarBound_limits hn hR ht).1
  let ε : ℝ := (p.ε : ℝ) / 2
  let q := (n : ℝ) * (d : ℝ) * (cfg.Rbar : ℝ)
  let θ := min (cfg.eta : ℝ) 1
  have hεR : 0 < ε := by
    unfold ε
    have h : (0 : ℝ) < p.ε := by exact_mod_cast hε
    positivity
  have hε₁R : ε ≤ 1 := by
    unfold ε
    have h : (p.ε : ℝ) ≤ 1 := by exact_mod_cast hε₁
    linarith only [h]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq₁ : 1 ≤ q := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hnR hdR)
    (by linarith only [hRbar])
  have hq₀ : 0 < q := zero_lt_one.trans_le hq₁
  have hθ₀ : 0 < θ := lt_min hηR zero_lt_one
  have hθ₁ : θ ≤ 1 := min_le_right _ _
  let input : ℚ := ((p.ε / 2) * min cfg.eta 1 / ((n : ℚ) * (d : ℚ) * cfg.Rbar)) ^
    (c.precisionMultiplier * p.t)
  have hInput : (input : ℝ) = (ε * θ / q) ^ (c.precisionMultiplier * p.t) := by
    unfold input ε θ q
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_natCast, cast_min_rat,
      Rat.cast_one]
  have hInput₀ : 0 < input := by
    exact_mod_cast (show (0 : ℝ) < input by rw [hInput]; positivity)
  have hFloor := rationalPowerFloor_one_le hInput₀
  change 0 < cfg.certificate.nu ∧ cfg.certificate.nu ≤ input at hFloor
  have hNu₀ : 0 < (cfg.certificate.nu : ℝ) := by exact_mod_cast hFloor.1
  have hNu : (cfg.certificate.nu : ℝ) ≤ (ε * θ / q) ^ (100 * p.t) := by
    have hRatio : ε * θ / q ≤ 1 := by
      apply (div_le_one₀ hq₀).mpr
      exact (mul_le_mul hε₁R hθ₁ hθ₀.le zero_le_one).trans (by simpa only [mul_one] using hq₁)
    have hh : (cfg.certificate.nu : ℝ) ≤ input := by exact_mod_cast hFloor.2
    rw [hInput] at hh
    exact hh.trans (pow_le_pow_of_le_one (by positivity) hRatio (Nat.mul_le_mul_right _ hPrec))
  have hCap : Bmax = (p.α : ℝ) * (n : ℝ) + 4 / ε := by
    unfold Bmax ScoreSamplerParameters.cap ScoreSamplerParameters.lambda
    change (((((inlierCount p.α n : ℕ) : ℚ) + 1 / ((p.ε / 2) / 4)) : ℚ) : ℝ) = _
    push_cast
    rw [hmEq]
    unfold ε
    ring
  have hCap₀ : 0 < Bmax := by rw [hCap]; positivity
  have hmN : (p.α : ℝ) * (n : ℝ) ≤ n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hα₁R (Nat.cast_nonneg n)
  have hB : Bmax ≤ 5 * (n : ℝ) / ε := by
    rw [hCap]
    apply (le_div_iff₀ hεR).mpr
    rw [add_mul, div_mul_cancel₀ _ hεR.ne']
    have h := mul_le_mul hε₁R hmN (by positivity : 0 ≤ (p.α : ℝ) * (n : ℝ)) zero_le_one
    nlinarith only [h, hnR]
  have he₀ : 0 < e := by unfold e utilityNumericalError; positivity
  refine ⟨hNu₀, he₀, utilityNumericalError_N3 hn hd ht hRbar hMass hεR hε₁R hηR hNu₀.le hB hNu, ?_⟩
  intro τ hτ hτB
  exact ⟨mul_nonneg hNu₀.le hτ, utilityBudget_of_cap hn hd hRbar (mul_nonneg hNu₀.le hτ)
    (mul_le_mul_of_nonneg_left hτB hNu₀.le)⟩

/-- N3 also bounds the linear defect required by the sketch and overlap
arguments. -/
theorem utilityDefect_small {d t : ℕ} (hd : 0 < d) (ht : 0 < t) {Rbar α η A δ e : ℝ}
    (hR : 1 ≤ Rbar) (hα : 0 < α) (hα₁ : α ≤ 1) (hη : 0 < η) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (he : δ * A ^ (22 * t) ≤ e)
    (hN3 : e ≤ (α * min η 1 / (100 * (d : ℝ) * Rbar ^ 2)) ^ t) :
    δ ≤ η / 100 ∧ δ ≤ α / 100 := by
  let x := α * min η 1 / (100 * (d : ℝ) * Rbar ^ 2)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (100 : ℝ) ≤ 100 * (d : ℝ) * Rbar ^ 2 := by
    calc _ = 100 * (1 : ℝ) * 1 ^ 2 := by ring
         _ ≤ _ := by gcongr
  have hθ := le_min hη.le (zero_le_one : (0 : ℝ) ≤ 1)
  have hx₁ : x ≤ α / 100 := by
    have hN := mul_le_mul_of_nonneg_left (min_le_right η 1) hα.le
    unfold x
    refine (div_le_div_of_nonneg_left (mul_nonneg hα.le hθ) (by norm_num) hD).trans ?_
    exact div_le_div_of_nonneg_right (by simpa only [mul_one] using hN) (by norm_num)
  have hxη : x ≤ η / 100 := by
    have hN := mul_le_mul hα₁ (min_le_left η 1) hθ zero_le_one
    unfold x
    refine (div_le_div_of_nonneg_left (mul_nonneg hα.le hθ) (by norm_num) hD).trans ?_
    exact div_le_div_of_nonneg_right (by simpa only [one_mul] using hN) (by norm_num)
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := hx₁.trans (by linarith only [hα₁])
  have hxt : x ^ t ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx₀ hx1 ht
  have hδe : δ ≤ e := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hA (n := 22 * t)) hδ
    exact (by simpa only [mul_one] using h : δ ≤ δ * A ^ (22 * t)).trans he
  have hδx : δ ≤ x := hδe.trans (hN3.trans hxt)
  exact ⟨hδx.trans hxη, hδx.trans hx₁⟩

/-- The executable precision supplies both the sketch and overlap slack
requirements, including the maximum threshold used by the score sampler. -/
theorem chooseFinitePrecision_small (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) (hMass : 1 ≤ (p.α : ℝ) * (n : ℝ))
    (hPrec : 100 ≤ c.precisionMultiplier) :
    let cfg := chooseFiniteParameters c p n d T ell
    let ν := (cfg.certificate.nu : ℝ)
    let Bmax := (cfg.score.cap cfg.score.levels : ℝ)
    0 < ν ∧ ν ≤ 1 ∧ ν * Bmax ≤ (cfg.eta : ℝ) / 100 ∧
      ν * ((p.α : ℝ) * (n : ℝ) + 1) ≤ (p.α : ℝ) / 30 := by
  intro cfg ν Bmax
  have hPrecision := chooseFinitePrecision c p n d T ell hv hMass hPrec
  obtain ⟨hn, hd, ht, _, hα, hα₁, hε, hε₁, _, _, hR, hmEq⟩ := hv
  obtain ⟨hν, _, hN3, hBudget⟩ := hPrecision
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hα₁R : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have hRR : (1 : ℝ) ≤ p.R := by exact_mod_cast hR
  have hη := (finiteSketchTolerance_bounds hαR hα₁R ht hRR).1
  have hη₀ : 0 < (cfg.eta : ℝ) := (by positivity : 0 < (p.α : ℝ) / 6).trans_le hη
  have hRbar : 3 ≤ (cfg.Rbar : ℝ) := (finiteFarBound_limits hn hR ht).1
  have hεR : 0 < (p.ε : ℝ) / 2 := by
    have h : (0 : ℝ) < p.ε := by exact_mod_cast hε
    positivity
  have hε₁R : (p.ε : ℝ) / 2 ≤ 1 := by
    have h : (p.ε : ℝ) ≤ 1 := by exact_mod_cast hε₁
    linarith only [h]
  have hCap : Bmax = (p.α : ℝ) * (n : ℝ) + 4 / ((p.ε : ℝ) / 2) := by
    unfold Bmax ScoreSamplerParameters.cap ScoreSamplerParameters.lambda
    change (((((inlierCount p.α n : ℕ) : ℚ) + 1 / ((p.ε / 2) / 4)) : ℚ) : ℝ) = _
    push_cast
    rw [hmEq]
    ring
  have hMinCap : (p.α : ℝ) * (n : ℝ) + 1 ≤ Bmax := by
    rw [hCap]
    have h := (le_div_iff₀ hεR).mpr (show (1 : ℝ) * ((p.ε : ℝ) / 2) ≤ 4 by linarith only [hε₁R])
    linarith only [h]
  have hCap₁ : 1 ≤ Bmax := by linarith only [hMass, hMinCap]
  have hA : 1 ≤ utilityEnvelope n d (cfg.Rbar : ℝ) := by
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hR : (1 : ℝ) ≤ cfg.Rbar := by linarith only [hRbar]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hD) hR)
  obtain ⟨hδ, hδe⟩ := hBudget Bmax (zero_le_one.trans hCap₁) le_rfl
  have ⟨hSketch, hSmall⟩ := utilityDefect_small hd (by omega : 0 < p.t)
    ((by norm_num : (1 : ℝ) ≤ 3).trans hRbar) hαR hα₁R hη₀ hA hδ hδe hN3
  have hνSmall : ν ≤ (p.α : ℝ) / 100 := by
    have h := mul_le_mul_of_nonneg_left hCap₁ (show 0 ≤ ν from hν.le)
    exact (by simpa only [mul_one] using h : ν ≤ ν * Bmax).trans hSmall
  refine ⟨hν, by linarith only [hνSmall, hα₁R], hSketch, ?_⟩
  exact (mul_le_mul_of_nonneg_left hMinCap (show 0 ≤ ν from hν.le)).trans
    (hSmall.trans (by linarith only [hαR]))

/-- The lower and upper cardinality localizers use the same defect
as the normalized moments, with the public coefficient factor. -/
theorem utilityCountDefect {A m level δ : ℝ} (hA : 2 ≤ A) (hm : m ≤ A)
    (hLo : 0 ≤ level) (hHi : level ≤ m) (hδ : 0 ≤ δ) :
    0 ≤ (1 + m - level) * δ ∧ (1 + m - level) * δ ≤ δ * A ^ 2 := by
  have hh : 1 + m - level ≤ A ^ 2 := by
    nlinarith only [hA, hm, hLo, sq_nonneg (A - 1)]
  refine ⟨mul_nonneg (by linarith only [hHi]) hδ, ?_⟩
  simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hh hδ)

/-- All scales, degree bounds, and reconstruction ranks used by the
trace-decoder utility proof follow from the executable public choices. -/
theorem chooseFiniteTraceDecoder (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) (hMass : 1 ≤ (p.α : ℝ) * (n : ℝ))
    (hDegree : 6 ≤ c.degreeMultiplier) :
    let cfg := chooseFiniteParameters c p n d T ell
    let A := utilityEnvelope n d (cfg.Rbar : ℝ)
    let K := utilityTraceCap p
    let μ := finiteUtilityVariance p
    let j := utilityExponent p.model
    let Q := utilityTailCoefficient p.model
    let s := finiteRecoveryRank p
    let G := (cfg.certificate.momentGramScale : ℝ)
    let M := (cfg.certificate.momentUpper : ℝ)
    let κ := (cfg.certificate.covarianceUpper : ℝ)
    let m := (cfg.certificate.inliers : ℝ)
    6 * p.t ≤ cfg.certificate.degree ∧ 1 ≤ (cfg.Rbar : ℝ) ∧ 0 < (cfg.eta : ℝ) ∧
    2 ≤ A ∧ (n : ℝ) ≤ A ∧ (d : ℝ) + 1 ≤ A ∧ (p.t : ℝ) ≤ A ∧ (cfg.Rbar : ℝ) ≤ A ∧
    (p.α : ℝ)⁻¹ ≤ A ∧ (cfg.eta : ℝ)⁻¹ ≤ A ∧ (cfg.eta : ℝ) ≤ A ∧
    1 ≤ m ∧ m ≤ A ∧ m = (p.α : ℝ) * (n : ℝ) ∧
    0 ≤ G ∧ G ≤ A ^ (2 * p.t) ∧
    M = K ^ (p.t / 2) ∧ 1 ≤ K ∧ K ≤ A ∧ K ≤ μ ∧
    M = (p.t : ℝ) ^ ((p.t : ℝ) / 2) * (p.α : ℝ) ^ (1 - j) ∧
    0 ≤ j ∧ j ≤ 2 ∧ 2 ≤ μ ∧ 0 ≤ κ ∧ κ ≤ μ ∧ 9 ≤ Q ∧
    6 * (cfg.eta : ℝ) ≤ (p.α : ℝ) * CertificateUtility.errorScale (p.α : ℝ) p.t j ∧
    μ ≤ (101 / 100 : ℝ) * (p.t : ℝ) * (p.α : ℝ) ^ (-(2 * (j - 1)) / (p.t : ℝ)) ∧
    (Q + 3) * (p.α : ℝ) ^ (-2 + 2 / (p.t : ℝ)) ≤ (cfg.rank : ℝ) ∧
    (2 * Q) ^ 2 * (p.α : ℝ) ^ (-4 + 4 / (p.t : ℝ)) ≤ (s : ℝ) := by
  intro cfg A K μ j Q s G M κ m
  have hGramScale := chooseFiniteGramScale_limits c p n d T ell hv hMass
  obtain ⟨hn, hd, ht, hEven, hα, hα₁, _, _, _, _, hR, hm⟩ := hv
  have ht₀ : 0 < p.t := by omega
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hα₁R : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have hRR : (1 : ℝ) ≤ p.R := by exact_mod_cast hR
  have hFar : 3 ≤ (cfg.Rbar : ℝ) ∧ (p.t : ℝ) ≤ (cfg.Rbar : ℝ) ^ 2 :=
    finiteFarBound_limits hn hR ht
  obtain ⟨hRbar, htR⟩ := hFar
  have ⟨hηlo, hη', _, hηhi⟩ := finiteSketchTolerance_bounds hαR hα₁R ht hRR
  have hη : 0 < (cfg.eta : ℝ) := (by positivity : 0 < (p.α : ℝ) / 6).trans_le hηlo
  have hαn : (1 / (n : ℝ)) ≤ (p.α : ℝ) := (div_le_iff₀ (by positivity)).mpr hMass
  have hηL : 1 / (12 * (n : ℝ)) ≤ (cfg.eta : ℝ) := by
    calc
      _ ≤ 1 / (6 * (n : ℝ)) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr; norm_num)
      _ = (1 / (n : ℝ)) / 6 := by ring
      _ ≤ (p.α : ℝ) / 6 := div_le_div_of_nonneg_right hαn (by norm_num)
      _ ≤ _ := hηlo
  have hInv : (p.α : ℝ)⁻¹ ≤ n := by
    rw [← one_div]
    exact (div_le_iff₀ hαR).mpr (by linarith only [hMass])
  have htInv : (p.t : ℝ) * (p.α : ℝ)⁻¹ ≤ 2 * (p.t : ℝ) * (n : ℝ) := by
    calc _ ≤ (p.t : ℝ) * (n : ℝ) := by gcongr
         _ ≤ _ := by linarith only [show (0 : ℝ) ≤ (p.t : ℝ) * (n : ℝ) by positivity]
  have ⟨hK₁, hKhi⟩ := utilityTraceCap_bounds hαR hα₁R ht
  have ⟨hA, hN, hDim, hDT, hT, hRA, hαI, hηI, hηA, hKA⟩ :=
    utilityEnvelope_bounds hn hd hRbar htR hαR hMass hη hηL (hηhi.trans htInv) (hKhi.trans htInv)
  have hm' : m = (p.α : ℝ) * (n : ℝ) := by
    change (inlierCount p.α n : ℝ) = _
    exact_mod_cast hm
  have hmA : m ≤ A := by
    rw [hm']
    exact (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hα₁R (Nat.cast_nonneg n) : (p.α : ℝ) * (n : ℝ) ≤ n).trans hN
  obtain ⟨hG₀, hGS⟩ := hGramScale
  have hG := utilityGramScale_le ht₀ hA hN hDT hT hGS
  have ⟨hMK, hM⟩ := finiteMomentCaps hα ht₀ hEven
  have ⟨hκ₀, hκμ, hKμ, hμ, hμS⟩ := finiteCovarianceBound_limits hαR hα₁R ht
  have ⟨hr, hs⟩ := finiteRanks_lower hα ht₀
  have hJ : 0 ≤ j ∧ j ≤ 2 := by unfold j utilityExponent; split <;> norm_num
  have hQ : 9 ≤ Q := by unfold Q utilityTailCoefficient; split <;> norm_num
  have hηEq : (p.t : ℝ) * (p.α : ℝ) ^ (1 - 2 * j / (p.t : ℝ)) =
      (p.α : ℝ) * CertificateUtility.errorScale (p.α : ℝ) p.t j := by
    unfold CertificateUtility.errorScale
    rw [show 1 - 2 * j / (p.t : ℝ) = 1 + (-(2 * j) / (p.t : ℝ)) by ring,
      Real.rpow_add hαR, Real.rpow_one]
    ring
  have hηS : 6 * (cfg.eta : ℝ) ≤ (p.α : ℝ) * CertificateUtility.errorScale (p.α : ℝ) p.t j :=
    hη'.trans hηEq.le
  exact ⟨Nat.mul_le_mul_right _ hDegree, (by norm_num : (1 : ℝ) ≤ 3).trans hRbar, hη, hA, hN, hDim, hT, hRA,
    hαI, hηI, hηA, hm'.symm ▸ hMass, hmA, hm', hG₀, hG, hMK, (by norm_num : (1 : ℝ) ≤ 2).trans hK₁, hKA, hKμ,
    hM, hJ.1, hJ.2, hμ, hκ₀, hκμ, hQ, hηS, hμS, hr, hs⟩

end ListDecoding
