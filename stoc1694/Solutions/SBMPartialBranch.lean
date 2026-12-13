import Solutions.SBMPartialEmpirical
import Solutions.SBMGatedComposition
import Solutions.SBMSpectralPower

set_option autoImplicit false

/-!
# Degree scale and deterministic branch guarantees for private SBM recovery

The gate and degree estimate are the rational computations already defined
in `SBM.Gated`. The square root below is used solely in the analysis.
This file verifies `sha:lem:test-degree`, `sha:lem:test-outcomes`, and their
numerical score-loss substitutions in `sha:prop:finite-current`.
-/

open MeasureTheory
open scoped BigOperators Matrix
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.SBMPartial

variable {n : ℕ}

/-- The analysis scale (B_n=n(r+(C_0+1)/\varepsilon_0)) for the rational gate. -/
noncomputable def gateScale (n : ℕ) (C₀ ε₀ releasedEdges : ℚ) : ℝ :=
  n * (Real.sqrt (SBM.Gated.estimatedDegree n releasedEdges) + ((C₀ : ℝ) + 1) / ε₀)

theorem a21Accept_iff_threshold (hn : 0 < n) {C₀ α₀ ε₀ : ℚ} (hα₀ : 0 < α₀)
    (released : ℚ × ℚ) :
    SBM.Gated.a21Accept n C₀ α₀ ε₀ released = true ↔
      2048 * gateScale n C₀ ε₀ released.1 / (α₀ : ℝ) ≤ released.2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hαR : (0 : ℝ) < α₀ := by exact_mod_cast hα₀
  let a := SBM.Gated.gateScore n C₀ α₀ ε₀ released.2
  let d := SBM.Gated.estimatedDegree n released.1
  have hcast : (0 ≤ a ∧ d ≤ a ^ 2) ↔ (0 ≤ (a : ℝ) ∧ (d : ℝ) ≤ (a : ℝ) ^ 2) := by
    norm_cast
  unfold SBM.Gated.a21Accept
  rw [decide_eq_true_iff]
  change (0 ≤ a ∧ d ≤ a ^ 2) ↔ _
  rw [hcast, ← Real.sqrt_le_iff]
  unfold gateScale
  dsimp [a, SBM.Gated.gateScore, d]
  push_cast
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2048 * (n : ℝ)), div_le_iff₀ hαR]
  constructor <;> intro h <;> convert h using 1 <;> ring

private theorem estimatedDegree_coe (n : ℕ) (releasedEdges : ℚ) :
    (SBM.Gated.estimatedDegree n releasedEdges : ℝ) =
      min (n : ℝ) (max 1 (2 * (releasedEdges : ℝ) / ((n : ℝ) - 1))) := by
  unfold SBM.Gated.estimatedDegree
  push_cast
  rfl

/-- The clamped released degree, and its square root, approximate the true
degree uniformly in the planted labeling on the two relevant good events. -/
theorem degreeScaleBounds (hn : 3 ≤ n) {d γ : ℝ} (hd : (10 : ℝ) ^ 6 ≤ d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    (G : Graph n) {ε₀ : ℚ} (hε₀ : 0 < ε₀) (hepsd : (10 : ℝ) ^ 6 ≤ (ε₀ : ℝ) * d)
    (releasedEdges : ℚ)
    (hnoise : noiseSup d γ x G ≤ 9 * n * Real.sqrt d)
    (hscalar : |(releasedEdges : ℝ) - edgeCount G| ≤ 4 * n / (ε₀ : ℝ)) :
    let d₀ : ℝ := SBM.Gated.estimatedDegree n releasedEdges
    d / 4 ≤ d₀ ∧ d₀ ≤ 3 * d ∧ Real.sqrt d / 2 ≤ Real.sqrt d₀ ∧
      Real.sqrt d₀ ≤ 2 * Real.sqrt d := by
  let μ := sbmMeasure d γ x
  let mean := ∫ H, edgeCount H ∂μ
  let raw := 2 * (releasedEdges : ℝ) / ((n : ℝ) - 1)
  let d₀ : ℝ := SBM.Gated.estimatedDegree n releasedEdges
  let s := Real.sqrt d
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  have hn₂ : 2 ≤ n := by omega
  have hd₀ : 0 < d := by linarith
  have hεR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  have hγ₀ : 0 ≤ γ := hγ.1
  have he := integral_empirical_degree hn₂ hd₀ hγ x hsize
  rw [integral_div, integral_const_mul] at he
  change 2 * mean / ((n : ℝ) - 1) = d * (1 + γ * pairBias x) at he
  have hPop : d / 2 ≤ d * (1 + γ * pairBias x) ∧ d * (1 + γ * pairBias x) ≤ 2 * d := by
    have hlo := mul_le_mul_of_nonneg_left (pairBias_lower hn x) hγ₀
    have hhi := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_pairBias_le x)) hγ₀
    constructor
    · have h : (1 / 2 : ℝ) ≤ 1 + γ * pairBias x := by linarith [hγ.2]
      nlinarith only [mul_le_mul_of_nonneg_left h hd₀.le]
    · have h : 1 + γ * pairBias x ≤ 2 := by linarith [hγ.2]
      nlinarith only [mul_le_mul_of_nonneg_left h hd₀.le]
  have hM : |(releasedEdges : ℝ) - mean| ≤ 9 * n * s + 4 * n / (ε₀ : ℝ) := by
    have hcount : |edgeCount G - mean| ≤ 9 * n * s := (edgeCount_noise d γ x G).trans hnoise
    exact (abs_sub_le _ (edgeCount G) _).trans (by linarith)
  have hratio : 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ 3 := (div_le_iff₀ hn₁).mpr (by linarith)
  have hraw : |raw - d * (1 + γ * pairBias x)| ≤ 27 * s + 12 / (ε₀ : ℝ) := by
    rw [← he, show raw - 2 * mean / ((n : ℝ) - 1) =
      (2 / ((n : ℝ) - 1)) * ((releasedEdges : ℝ) - mean) by dsimp [raw]; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / ((n : ℝ) - 1))]
    calc
      _ ≤ (2 / ((n : ℝ) - 1)) * (9 * n * s + 4 * n / (ε₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = (2 * (n : ℝ) / ((n : ℝ) - 1)) * (9 * s + 4 / (ε₀ : ℝ)) := by ring
      _ ≤ 3 * (9 * s + 4 / (ε₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right hratio (by dsimp [s]; positivity)
      _ = _ := by ring
  have hs : s ^ 2 = d := Real.sq_sqrt hd₀.le
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hslarge : (1000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by norm_num at hd ⊢; exact hd)
  have h₁ : 27 * s ≤ d / 8 := by nlinarith [mul_nonneg hs₀ (show 0 ≤ s - 216 by linarith)]
  have h₂ : 12 / (ε₀ : ℝ) ≤ d / 8 := by
    apply (div_le_iff₀ hεR).mpr
    nlinarith
  have hbound := abs_le.mp (hraw.trans (show 27 * s + 12 / (ε₀ : ℝ) ≤ d / 4 by linarith))
  have hnD : d ≤ n := by nlinarith [mul_nonneg hd₀.le hγ₀]
  have hc₀ : d / 4 ≤ d₀ := by
    dsimp [d₀]
    rw [estimatedDegree_coe]
    exact le_min (by linarith) ((show d / 4 ≤ raw by linarith [hPop.1, hbound.1]).trans
      (le_max_right _ _))
  have hc₁ : d₀ ≤ 3 * d := by
    dsimp [d₀]
    rw [estimatedDegree_coe]
    exact (min_le_right _ _).trans (max_le (by linarith) (by linarith [hPop.2, hbound.2]))
  have hslo : s / 2 ≤ Real.sqrt d₀ :=
    Real.le_sqrt_of_sq_le (by rw [div_pow, hs]; norm_num; exact hc₀)
  have hshi : Real.sqrt d₀ ≤ 2 * s :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  exact ⟨hc₀, hc₁, hslo, hshi⟩

private theorem gateScale_pos (hn : 0 < n) {C₀ ε₀ : ℚ} (hC₀ : 0 ≤ C₀) (hε₀ : 0 < ε₀)
    (releasedEdges : ℚ) : 0 < gateScale n C₀ ε₀ releasedEdges := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCR : (0 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
  have hεR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  unfold gateScale
  positivity

/-- Noise and released-score errors fit the analysis scale used by both arms
of the test. The score-loss term uses the finite sampler's broader constant. -/
theorem gateScale_errors (hn : 3 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    (G : Graph n) {C₀ ε₀ : ℚ} (hC₀ : 0 ≤ C₀) (hε₀ : 0 < ε₀) (released : ℚ × ℚ)
    (hnoise : noiseSup d γ x G ≤ 9 * n * Real.sqrt d)
    (hdegree : Real.sqrt d / 2 ≤ Real.sqrt (SBM.Gated.estimatedDegree n released.1))
    (hscalar : |(released.2 : ℝ) - empiricalOpt G| ≤ 8 * n / (ε₀ : ℝ))
    {u : ℝ} (hloss : u ≤ 24 * ((C₀ : ℝ) + 1) * n / (ε₀ : ℝ)) :
    |(released.2 : ℝ) - populationOpt d γ x| ≤ 36 * gateScale n C₀ ε₀ released.1 ∧
      6 * (u + 4 * noiseSup d γ x G) ≤ 432 * gateScale n C₀ ε₀ released.1 := by
  let r := Real.sqrt (SBM.Gated.estimatedDegree n released.1)
  let K := ((C₀ : ℝ) + 1) / ε₀
  have hn₂ : 2 ≤ n := by omega
  have hnR : (0 : ℝ) ≤ n := by positivity
  have hCR : (0 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
  have hεR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT : noiseSup d γ x G ≤ 18 * n * r := by
    have h : Real.sqrt d ≤ 2 * r := by linarith
    nlinarith only [hnoise, mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 9 * n by positivity)]
  have hSc : |(released.2 : ℝ) - populationOpt d γ x| ≤
      8 * n / (ε₀ : ℝ) + 2 * noiseSup d γ x G :=
    (abs_sub_le _ (empiricalOpt G) _).trans
      (add_le_add hscalar (empiricalOpt_noise hn₂ hd hγ x hsize G))
  have hpub : 8 * (n : ℝ) / (ε₀ : ℝ) ≤ 36 * n * K := by
    have h : (8 : ℝ) ≤ 36 * ((C₀ : ℝ) + 1) := by linarith
    dsimp [K]
    exact (by simpa [mul_div_assoc, mul_assoc, mul_left_comm, mul_comm] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hnR) hεR.le)
  change |(released.2 : ℝ) - populationOpt d γ x| ≤ 36 * (n * (r + K)) ∧
    6 * (u + 4 * noiseSup d γ x G) ≤ 432 * (n * (r + K))
  constructor
  · nlinarith only [hSc, hpub, hT]
  · have hU : u ≤ 24 * n * K := by
      simpa [K, mul_div_assoc, mul_assoc, mul_left_comm, mul_comm] using hloss
    nlinarith [hU, hT, mul_nonneg hnR hK]

/-- If the rational test accepts, the population optimum is large enough for
the sketch-based recovery argument. -/
theorem accepting_population_bound (hn : 0 < n) {C₀ α₀ ε₀ : ℚ}
    (hC₀ : 0 ≤ C₀) (hα₀ : 0 < α₀) (hαhalf : α₀ < 1 / 2) (hε₀ : 0 < ε₀)
    (released : ℚ × ℚ) {P : ℝ}
    (hgate : SBM.Gated.a21Accept n C₀ α₀ ε₀ released = true)
    (herror : |(released.2 : ℝ) - P| ≤ 36 * gateScale n C₀ ε₀ released.1) :
    1024 * gateScale n C₀ ε₀ released.1 / (α₀ : ℝ) ≤ P ∧ 0 < P := by
  let B := gateScale n C₀ ε₀ released.1
  have hB : 0 < B := gateScale_pos hn hC₀ hε₀ _
  have hαR : (0 : ℝ) < α₀ := by exact_mod_cast hα₀
  have hαR' : (α₀ : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hαhalf
    norm_num at h ⊢
    exact h
  have hgate' := (a21Accept_iff_threshold hn hα₀ _).mp hgate
  change 2048 * B / (α₀ : ℝ) ≤ released.2 at hgate'
  have hdev : (released.2 : ℝ) ≤ P + 36 * B := by linarith [(abs_le.mp herror).2]
  have hlow : 1024 * B / (α₀ : ℝ) ≤ P := by
    apply (div_le_iff₀ hαR).mpr
    nlinarith only [(div_le_iff₀ hαR).mp hgate',
      mul_le_mul_of_nonneg_right hdev hαR.le,
      mul_nonneg hB.le (show 0 ≤ 1024 - 36 * (α₀ : ℝ) by linarith)]
  exact ⟨hlow, (by positivity : 0 < 1024 * B / (α₀ : ℝ)).trans_le hlow⟩

/-- If the rational test rejects, the population optimum is small. -/
theorem rejecting_population_bound (hn : 0 < n) {C₀ α₀ ε₀ : ℚ}
    (hC₀ : 0 ≤ C₀) (hα₀ : 0 < α₀) (hαhalf : α₀ < 1 / 2) (hε₀ : 0 < ε₀)
    (released : ℚ × ℚ) {P : ℝ}
    (hgate : SBM.Gated.a21Accept n C₀ α₀ ε₀ released = false)
    (herror : |(released.2 : ℝ) - P| ≤ 36 * gateScale n C₀ ε₀ released.1) :
    P < 4096 * gateScale n C₀ ε₀ released.1 / (α₀ : ℝ) := by
  let B := gateScale n C₀ ε₀ released.1
  have hB : 0 < B := gateScale_pos hn hC₀ hε₀ _
  have hαR : (0 : ℝ) < α₀ := by exact_mod_cast hα₀
  have hαR' : (α₀ : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hαhalf
    norm_num at h ⊢
    exact h
  have hgate' : (released.2 : ℝ) < 2048 * B / (α₀ : ℝ) := by
    apply lt_of_not_ge
    intro h
    have ht := (a21Accept_iff_threshold hn hα₀ _).mpr h
    rw [hgate] at ht
    contradiction
  have hdev : P ≤ (released.2 : ℝ) + 36 * B := by linarith [(abs_le.mp herror).1]
  apply (lt_div_iff₀ hαR).mpr
  nlinarith only [(lt_div_iff₀ hαR).mp hgate',
    mul_le_mul_of_nonneg_right hdev hαR.le,
    mul_nonneg hB.le (show 0 ≤ 2048 - 36 * (α₀ : ℝ) by linarith)]

/-- Under the two numerical signal thresholds of the paper, rejection means
the all-one fallback has the required recovery error. -/
theorem rejecting_error (hn : 3 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    {C₀ α₀ ε₀ : ℚ} (hC₀ : 0 ≤ C₀) (hα₀ : 0 < α₀)
    (hαhalf : α₀ < 1 / 2) (hε₀ : 0 < ε₀) (released : ℚ × ℚ)
    (hgate : SBM.Gated.a21Accept n C₀ α₀ ε₀ released = false)
    (hdegree : Real.sqrt (SBM.Gated.estimatedDegree n released.1) ≤ 2 * Real.sqrt d)
    (herror : |(released.2 : ℝ) - populationOpt d γ x| ≤
      36 * gateScale n C₀ ε₀ released.1)
    (hsigD : 32768 / (α₀ : ℝ) ^ 2 ≤ γ * Real.sqrt d)
    (hsigE : 16384 * ((C₀ : ℝ) + 1) / (α₀ : ℝ) ^ 2 ≤ (ε₀ : ℝ) * γ * d) :
    error (fun _ => true) x ≤ (α₀ : ℝ) := by
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hαR : (0 : ℝ) < α₀ := by exact_mod_cast hα₀
  have hεR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  have hγ' : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1.le, hγ.2⟩
  have hγ₀ : 0 < γ := hγ.1
  have hlo := rejecting_population_bound hn₀ hC₀ hα₀ hαhalf hε₀ released hgate herror
  have ha : 8192 * Real.sqrt d ≤ (α₀ : ℝ) ^ 2 * γ * d / 4 := by
    have hs := (div_le_iff₀ (sq_pos_of_pos hαR)).mp hsigD
    have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg d)
    calc
      _ ≤ (γ * (Real.sqrt d) ^ 2 * (α₀ : ℝ) ^ 2) / 4 := by nlinarith only [hh]
      _ = _ := by rw [Real.sq_sqrt hd.le]; ring
  have hb : 4096 * ((C₀ : ℝ) + 1) / (ε₀ : ℝ) ≤ (α₀ : ℝ) ^ 2 * γ * d / 4 := by
    have hs := (div_le_iff₀ (sq_pos_of_pos hαR)).mp hsigE
    apply (div_le_iff₀ hεR).mpr
    nlinarith only [hs]
  have hB : gateScale n C₀ ε₀ released.1 ≤
      n * (2 * Real.sqrt d + ((C₀ : ℝ) + 1) / ε₀) := by
    unfold gateScale
    exact mul_le_mul_of_nonneg_left (by linarith [hdegree]) hnR.le
  have hhi : populationOpt d γ x < (α₀ : ℝ) * γ * d * n / 2 := calc
    _ < 4096 * gateScale n C₀ ε₀ released.1 / (α₀ : ℝ) := hlo
    _ ≤ 4096 * (n * (2 * Real.sqrt d + ((C₀ : ℝ) + 1) / ε₀)) / (α₀ : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hαR.le
    _ = (n / (α₀ : ℝ)) * (8192 * Real.sqrt d + 4096 * ((C₀ : ℝ) + 1) / ε₀) := by ring
    _ ≤ (n / (α₀ : ℝ)) * ((α₀ : ℝ) ^ 2 * γ * d / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [ha, hb]
    _ = _ := by field_simp [hαR.ne']
  have hminor := (populationOpt_range hn hd hγ' x hsize).1
  change communityFraction x ≤ (α₀ : ℝ)
  apply le_of_lt
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ γ * d * n / 2 by positivity)
  nlinarith only [hminor, hhi]

/-- On acceptance, the witnessed empirical score and the RIP decoding transfer
give the planted quadratic deficit used by finite spectral rounding. -/
theorem accepting_quadraticDeficit (hn : 3 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    (G : Graph n) {C₀ α₀ ε₀ : ℚ} (hC₀ : 0 ≤ C₀) (hα₀ : 0 < α₀)
    (hαhalf : α₀ < 1 / 2) (hε₀ : 0 < ε₀) (released : ℚ × ℚ)
    (hgate : SBM.Gated.a21Accept n C₀ α₀ ε₀ released = true)
    (herror : |(released.2 : ℝ) - populationOpt d γ x| ≤
      36 * gateScale n C₀ ε₀ released.1) {u : ℝ}
    (hbudget : 6 * (u + 4 * noiseSup d γ x G) ≤ 432 * gateScale n C₀ ε₀ released.1)
    (hsizeα : 12 / (α₀ : ℝ) ≤ n)
    {X Xhat : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n)
    (hloss : empiricalOpt G - u ≤ empiricalScore G X)
    (htransfer : 1 - plantedQuadratic x Xhat / (n : ℝ) ^ 2 ≤
      3 * (1 - plantedQuadratic x X / (n : ℝ) ^ 2) + 6 / n) :
    1 - plantedQuadratic x Xhat / (n : ℝ) ^ 2 ≤ (59 / 64 : ℝ) * α₀ := by
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hαR : (0 : ℝ) < α₀ := by exact_mod_cast hα₀
  have hp := accepting_population_bound hn₀ hC₀ hα₀ hαhalf hε₀ released hgate herror
  have hP := (div_le_iff₀ hαR).mp hp.1
  have hx := witness_planted_deficit hn hd hγ x hsize G hX hp.2 hloss
  have hu : 6 * (u + 4 * noiseSup d γ x G) / populationOpt d γ x ≤ (27 / 64 : ℝ) * α₀ := by
    apply (div_le_iff₀ hp.2).mpr
    nlinarith only [hbudget, mul_le_mul_of_nonneg_left hP (show (0 : ℝ) ≤ 27 / 64 by norm_num)]
  have hsmall : 6 / (n : ℝ) ≤ (α₀ : ℝ) / 2 := by
    apply (div_le_iff₀ hnR).mpr
    nlinarith only [(div_le_iff₀ hαR).mp hsizeα]
  calc
    _ ≤ 3 * (1 - plantedQuadratic x X / (n : ℝ) ^ 2) + 6 / n := htransfer
    _ ≤ 3 * (2 * (u + 4 * noiseSup d γ x G) / populationOpt d γ x) + 6 / n :=
      add_le_add_left (mul_le_mul_of_nonneg_left hx (by norm_num)) _
    _ = 6 * (u + 4 * noiseSup d γ x G) / populationOpt d γ x + 6 / n := by ring
    _ ≤ _ := by linarith only [hu, hsmall]

/-- The rational A.20 rounding consumes only the decoded matrix and the public
error parameter. The accepted deficit gives error at most twice that parameter. -/
theorem accepted_rounding_error (hn : 2 ≤ n) {α₀ : ℚ}
    (hα₀ : 0 < α₀) (hαquarter : α₀ < 1 / 4) (x : Label n)
    (Xhat : Matrix (Fin n) (Fin n) ℚ) (hXhat : spectralRealMatrix Xhat ∈ elliptope n)
    (hdeficit : 1 - plantedQuadratic x (spectralRealMatrix Xhat) /
        (n : ℝ) ^ 2 ≤ (59 / 64 : ℝ) * α₀) :
    error (spectralRound Xhat α₀) x ≤ 2 * (α₀ : ℝ) := by
  have hαR : (0 : ℝ) < α₀ := by exact_mod_cast hα₀
  have hdiag (i : Fin n) : Xhat i i = 1 := by
    have h := hXhat.2 i
    change (Xhat i i : ℝ) = 1 at h
    exact_mod_cast h
  have htrace : Xhat.trace = (n : ℚ) := by simp [Matrix.trace, Matrix.diag, hdiag]
  rw [plantedQuadratic_eq_dotProduct] at hdeficit
  have hhigh : 1 - (59 / 64 : ℝ) * α₀ ≤
      ((fun i => sign (x i)) ⬝ᵥ (spectralRealMatrix Xhat *ᵥ
        fun i => sign (x i))) / (n : ℝ) ^ 2 := by linarith
  have hround := spectralRound_accuracy hn Xhat hXhat.1 htrace
    hα₀ hαquarter x (by positivity : 0 ≤ (59 / 64 : ℝ) * α₀)
    (by linarith : (59 / 64 : ℝ) * α₀ ≤ α₀) hhigh
  linarith

/-- Consequences of the paper's working signal conditions with the explicit
constant (C_* = \max\{2^{30},2^{14}(C_0+1)\}). -/
theorem gateSignalConsequences {d γ α₀ ε₀ C₀ : ℝ}
    (hd : 0 < d) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε₀ : 0 < ε₀)
    (hsize : d * (1 + γ) ≤ n)
    (hstat : max ((2 : ℝ) ^ 30) (2 ^ 14 * (C₀ + 1)) / α₀ ^ 4 ≤ γ ^ 2 * d)
    (hpriv : max ((2 : ℝ) ^ 30) (2 ^ 14 * (C₀ + 1)) / α₀ ^ 2 ≤ ε₀ * γ * d) :
    (10 : ℝ) ^ 6 ≤ d ∧ (10 : ℝ) ^ 6 ≤ ε₀ * d ∧ 3 ≤ n ∧ 12 / α₀ ≤ n ∧
      32768 / α₀ ^ 2 ≤ γ * Real.sqrt d ∧
      16384 * (C₀ + 1) / α₀ ^ 2 ≤ ε₀ * γ * d := by
  let C : ℝ := max (2 ^ 30) (2 ^ 14 * (C₀ + 1))
  have hc : (2 : ℝ) ^ 30 ≤ C := le_max_left _ _
  have hc' : (2 : ℝ) ^ 14 * (C₀ + 1) ≤ C := le_max_right _ _
  have hc₀ : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 2 ^ 30).trans hc
  have hα : 0 < α₀ := hα₀.1
  have hα1 : α₀ ≤ 1 := by linarith [hα₀.2]
  have hp₃ : α₀ ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hα.le hα1 3
  have hp₄ : α₀ ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ hα.le hα1 4
  have hp₂ : α₀ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hα.le hα1 2
  have hγ0 : 0 < γ := hγ.1
  have hγ2 : γ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hγ0.le hγ.2 2
  have hstat' : C / α₀ ^ 4 ≤ d := hstat.trans (mul_le_of_le_one_left hd.le hγ2)
  have hpriv' : C / α₀ ^ 2 ≤ ε₀ * d := hpriv.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε₀.le hγ.2) hd.le)
  have hdN : d ≤ n := by nlinarith [mul_nonneg hd.le hγ0.le]
  have hC₆ : (10 : ℝ) ^ 6 ≤ C := (by norm_num : (10 : ℝ) ^ 6 ≤ 2 ^ 30).trans hc
  have hd₆ : (10 : ℝ) ^ 6 ≤ d := calc
    _ ≤ C := hC₆
    _ ≤ C / α₀ ^ 4 := (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right hc₀ hp₄)
    _ ≤ _ := hstat'
  have he₆ : (10 : ℝ) ^ 6 ≤ ε₀ * d := calc
    _ ≤ C := hC₆
    _ ≤ C / α₀ ^ 2 := (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right hc₀ hp₂)
    _ ≤ _ := hpriv'
  have hn₃ : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hαsize : 12 / α₀ ≤ n := calc
    _ = (12 * α₀ ^ 3) / α₀ ^ 4 := by field_simp [hα.ne'] <;> ring
    _ ≤ C / α₀ ^ 4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ d := hstat'
    _ ≤ n := hdN
  have hD : 32768 / α₀ ^ 2 ≤ γ * Real.sqrt d := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = (2 : ℝ) ^ 30 / α₀ ^ 4 := by norm_num [div_pow, ← pow_mul]
      _ ≤ C / α₀ ^ 4 := div_le_div_of_nonneg_right hc (by positivity)
      _ ≤ γ ^ 2 * d := hstat
      _ = _ := by rw [mul_pow, Real.sq_sqrt hd.le]
  have hE : 16384 * (C₀ + 1) / α₀ ^ 2 ≤ ε₀ * γ * d := by
    apply le_trans _ hpriv
    apply div_le_div_of_nonneg_right _ (by positivity)
    change (16384 : ℝ) * (C₀ + 1) ≤ C
    norm_num at hc'
    exact hc'
  exact ⟨hd₆, he₆, hn₃, hαsize, hD, hE⟩

end PurePrivacy1694.SBMPartial
