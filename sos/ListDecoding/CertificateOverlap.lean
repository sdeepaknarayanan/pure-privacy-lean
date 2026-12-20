module

public import MaxCut.LinAlg

/-!
# Quantitative overlap for certificates

Lemma A63 (`CertificateOverlap`). The proof uses only the scalar cardinality
and spread tests, the score comparisons, and infeasibility of a mixed
functional below the minimum threshold. In particular it applies to the
finite vector of first moments of an approximate certificate.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace ListDecoding.CertificateOverlap

variable {n : ℕ}

noncomputable def gap (α : ℝ) (n : ℕ) : ℝ := α ^ 3 * n / 1024

noncomputable def spreadLimit (ν T : ℝ) : ℝ := (16 + ν) * T * (1 + ν * T)

noncomputable def spread (w : Fin n → ℝ) : ℝ := ∑ i, (w i) ^ 2

noncomputable def mix (α : ℝ) (I : Finset (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (α / 8) * (if i ∈ I then 1 else 0) + (1 - α / 8) * w i

theorem spread_nonneg (w : Fin n → ℝ) : 0 ≤ spread w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem spread_mix (α : ℝ) (I : Finset (Fin n)) (w : Fin n → ℝ) :
    spread (mix α I w) = (α / 8) ^ 2 * (I.card : ℝ) + (1 - α / 8) ^ 2 * spread w +
      2 * (α / 8) * (1 - α / 8) * ∑ i ∈ I, w i := by
  have h (i : Fin n) : (mix α I w i) ^ 2 =
      (α / 8) ^ 2 * (if i ∈ I then 1 else 0) + (1 - α / 8) ^ 2 * w i ^ 2 +
        (2 * (α / 8) * (1 - α / 8)) * (if i ∈ I then w i else 0) := by
    by_cases hi : i ∈ I <;> simp only [mix, hi, ite_true, ite_false] <;> ring
  unfold spread
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A feasible point-mass certificate with threshold at most `αn/16` gives the
paper's lower bound on the globally best score. -/
theorem bestScore_lower {α T Sbest : ℝ}
    (hT : T ≤ α * n / 16) (hbest : α * n - T ≤ Sbest) :
    15 / 16 * α * n ≤ Sbest := by linarith

private theorem gap_le {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    gap α n ≤ α * n / 1024 := by
  have hα₂ : α ^ 2 ≤ 1 := (sq_le_sq₀ hα zero_le_one).mpr hα₁ |>.trans_eq (by norm_num)
  have hα₃ : α ^ 3 ≤ α := by
    calc
      α ^ 3 = α * α ^ 2 := by ring
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hα₂ hα
      _ = α := mul_one _
  unfold gap
  gcongr

theorem nearOptimal_level {α k σ Sbest : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hσ : 0 ≤ σ) (hbest : 15 / 16 * α * n ≤ Sbest)
    (hnear : Sbest - gap α n < k - σ) :
    959 / 1024 * α * n ≤ k := by
  linarith [gap_le (n := n) hα hα₁]

theorem nearOptimal_deficit {α k σ Sbest B T₀ : ℝ}
    (hbestLevel : k - min B T₀ ≤ Sbest)
    (hnear : Sbest - gap α n < k - σ) :
    σ < T₀ + gap α n := by
  linarith [min_le_right B T₀]

theorem nearOptimal_below_clamp (hn : 0 < n) {α k σ Sbest B : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hkB : k ≤ B)
    (hbest : 15 / 16 * α * n ≤ Sbest) (hnear : Sbest - gap α n < k - σ) :
    σ < B := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  linarith only [hbest, hnear, hkB, gap_le (n := n) hα.le hα₁, mul_pos hα hnR]

/-- The cardinality coefficient can be replaced by its upper bound `αn`. -/
theorem cardinalitySlack {α ν T k c : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (hc : c ≤ α * n) {w : Fin n → ℝ}
    (hw : k - c * ν * T ≤ ∑ i, w i) :
    k - (α * n) * ν * T ≤ ∑ i, w i :=
  (sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hν) hT) _).trans hw

private theorem mass_lower_spread (w : Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hMass : q ≤ ∑ i, w i) : q ^ 2 ≤ (n : ℝ) * spread w := by
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    at hC
  unfold spread
  exact ((sq_le_sq₀ hq (hq.trans hMass)).mpr hMass).trans (by simpa [mul_comm] using hC)

private theorem n2_bounds {α ν : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hν : 0 ≤ ν)
    (hN₂ : ν * (α * n + 1) ≤ α / 30) : ν ≤ 1 / 30 ∧ ν * (α * n) ≤ 1 / 30 := by
  have hM : 0 ≤ α * (n : ℝ) := mul_nonneg hα (Nat.cast_nonneg _)
  have hh : 0 ≤ ν * (α * (n : ℝ)) := mul_nonneg hν hM
  constructor <;> nlinarith only [hN₂, hα₁, hh, hν]

private theorem level_mass {α ν k T c : ℝ} (hα : 0 ≤ α)
    (hνT : ν * T ≤ c) {w : Fin n → ℝ}
    (hCard : k - (α * n) * ν * T ≤ ∑ i, w i) :
    k - (α * n) * c ≤ ∑ i, w i := by
  have hh := mul_le_mul_of_nonneg_left hνT (mul_nonneg hα (Nat.cast_nonneg n))
  nlinarith only [hh, hCard]

/-- A functional attaining the unclamped minimum spread threshold supplies the
paper's `0.0533 α²n` lower bound on that threshold. -/
theorem minimumThreshold_lower (hn : 0 < n) {α ν k T₀ : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hν : 0 ≤ ν)
    (hN₂ : ν * (α * n + 1) ≤ α / 30)
    (hk : 959 / 1024 * α * n ≤ k) (hT₀ : 0 ≤ T₀) (hT₀max : T₀ ≤ α * n / 16)
    (w₀ : Fin n → ℝ)
    (hCard : k - (α * n) * ν * T₀ ≤ ∑ i, w₀ i)
    (hSpread : spread w₀ ≤ spreadLimit ν T₀) :
    533 / 10000 * α ^ 2 * n ≤ T₀ := by
  obtain ⟨hν₁, hνm⟩ := n2_bounds hα.le hα₁ hν hN₂
  have hm : 0 ≤ α * (n : ℝ) := by positivity
  have hk₀ : 0 ≤ k := (by positivity : 0 ≤ 959 / 1024 * α * (n : ℝ)).trans hk
  have hνT : ν * T₀ ≤ 1 / 480 := by
    have hh := mul_le_mul_of_nonneg_left hT₀max hν
    linarith only [hh, hνm]
  have hMass := level_mass hα.le hνT hCard
  have h99 : 99 / 100 * k ≤ ∑ i, w₀ i := by linarith only [hMass, hk, hm]
  have hC := mass_lower_spread w₀ (by positivity : 0 ≤ 99 / 100 * k) h99
  have hcoeff : (16 + ν) * (1 + ν * T₀) ≤ (161 / 10 : ℝ) := by
    calc
      _ ≤ (16 + 1 / 30) * (1 + 1 / 480) :=
        mul_le_mul (add_le_add_right hν₁ _) (add_le_add_right hνT _) (by positivity) (by positivity)
      _ ≤ _ := by norm_num
  have hS : spread w₀ ≤ (161 / 10) * T₀ := by
    refine hSpread.trans ?_
    unfold spreadLimit
    calc
      _ = ((16 + ν) * (1 + ν * T₀)) * T₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hT₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNS := mul_le_mul_of_nonneg_left hS hnR.le
  have hk₂ : (959 / 1024 * α * (n : ℝ)) ^ 2 ≤ k ^ 2 :=
    (sq_le_sq₀ (by positivity) hk₀).mpr hk
  have h0 : (98 / 100 : ℝ) * k ^ 2 ≤ (99 / 100 * k) ^ 2 := by
    nlinarith only [sq_nonneg k]
  have h1 : (98 / 100 : ℝ) * (959 / 1024 * α * (n : ℝ)) ^ 2 ≤ 161 / 10 * T₀ * n := by
    calc
      _ ≤ (98 / 100 : ℝ) * k ^ 2 := mul_le_mul_of_nonneg_left hk₂ (by norm_num)
      _ ≤ (99 / 100 * k) ^ 2 := h0
      _ ≤ (n : ℝ) * spread w₀ := hC
      _ ≤ (n : ℝ) * (161 / 10 * T₀) := hNS
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hnR
  nlinarith only [h1, sq_nonneg (α * (n : ℝ))]

private theorem nominalSpread_lower (hn : 0 < n) {α ν k σ : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hν : 0 ≤ ν)
    (hN₂ : ν * (α * n + 1) ≤ α / 30)
    (hk : 959 / 1024 * α * n ≤ k) (hσmax : σ ≤ α * n / 2)
    (w : Fin n → ℝ) (hCard : k - (α * n) * ν * σ ≤ ∑ i, w i) :
    (4 / 5 : ℝ) * α ^ 2 * n ≤ spread w := by
  have hm : 0 ≤ α * (n : ℝ) := by positivity
  have hk₀ : 0 ≤ k := (by positivity : 0 ≤ 959 / 1024 * α * (n : ℝ)).trans hk
  have hνm := (n2_bounds hα.le hα₁ hν hN₂).2
  have hνσ : ν * σ ≤ 1 / 60 := by
    have hh := mul_le_mul_of_nonneg_left hσmax hν
    linarith only [hh, hνm]
  have hMass := level_mass hα.le hνσ hCard
  have h96 : 24 / 25 * k ≤ ∑ i, w i := by linarith only [hMass, hk, hm]
  have hC := mass_lower_spread w (by positivity : 0 ≤ 24 / 25 * k) h96
  have hk₂ : (959 / 1024 * α * (n : ℝ)) ^ 2 ≤ k ^ 2 :=
    (sq_le_sq₀ (by positivity) hk₀).mpr hk
  have h0 : (92 / 100 : ℝ) * k ^ 2 ≤ (24 / 25 * k) ^ 2 := by
    nlinarith only [sq_nonneg k]
  have h1 : (92 / 100 : ℝ) * (959 / 1024 * α * (n : ℝ)) ^ 2 ≤ (n : ℝ) * spread w :=
    (mul_le_mul_of_nonneg_left hk₂ (by norm_num : (0 : ℝ) ≤ 92 / 100)).trans (h0.trans hC)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0 : ℝ) < n)
  nlinarith only [h1, sq_nonneg (α * (n : ℝ))]

private theorem nominalSpread_upper {α ν σ : ℝ} (hα : 0 ≤ α)
    (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) (hσ : 0 ≤ σ) (hσmax : σ ≤ α * n / 2)
    (w : Fin n → ℝ) (hSpread : spread w ≤ spreadLimit ν σ) :
    spread w ≤ 16 * (1 + ν * (α * n + 1)) * σ := by
  have hνσ := mul_le_mul_of_nonneg_left hσmax hν
  have hmν : 0 ≤ ν * (α * (n : ℝ)) := by positivity
  have hcoeff := mul_le_mul (show 16 + ν ≤ 17 by linarith) hνσ (mul_nonneg hν hσ)
    (by norm_num : (0 : ℝ) ≤ 17)
  have hcoeff' : (16 + ν) * (1 + ν * σ) ≤ 16 * (1 + ν * (α * n + 1)) := by
    nlinarith only [hν, hmν, hcoeff]
  refine hSpread.trans ?_
  unfold spreadLimit
  calc
    _ = ((16 + ν) * (1 + ν * σ)) * σ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff' hσ

/-- Feasibility of the mixture would contradict a threshold below the true minimum. -/
theorem mixtureSpread_lower {α ν σ T₀ : ℝ} (hν : 0 ≤ ν)
    (hScaled : (1 - α / 8) * σ < T₀)
    (I : Finset (Fin n)) (w : Fin n → ℝ)
    (hMix : ∀ T : ℝ, 0 ≤ T → (1 - α / 8) * σ ≤ T →
      spread (mix α I w) ≤ spreadLimit ν T → T₀ ≤ T) :
    16 * T₀ ≤ spread (mix α I w) := by
  by_contra! hlt
  let T := max ((1 - α / 8) * σ) (spread (mix α I w) / 16)
  have hT : 0 ≤ T := (div_nonneg (spread_nonneg _) (by norm_num)).trans (le_max_right _ _)
  have hTlt : T < T₀ := max_lt hScaled (by linarith)
  have hspread : spread (mix α I w) ≤ 16 * T := by
    have h : spread (mix α I w) / 16 ≤ T := le_max_right _ _
    linarith
  have hlimit : 16 * T ≤ spreadLimit ν T := by
    unfold spreadLimit
    calc
      16 * T ≤ (16 + ν) * T := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith only [mul_nonneg hν hT])
  exact (not_lt_of_ge (hMix T hT (le_max_left _ _) (hspread.trans hlimit))) hTlt

/-- The overlap estimate for a certificate near the unclamped minimum threshold.
The weights may be arbitrary real first moments. -/
theorem overlap_of_near_minimum (hn : 0 < n) {α ν k T₀ σ : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hν : 0 ≤ ν)
    (hN₂ : ν * (α * n + 1) ≤ α / 30)
    (hk : 959 / 1024 * α * n ≤ k) (hT₀ : 0 ≤ T₀) (hT₀max : T₀ ≤ α * n / 16)
    (hσ : 0 ≤ σ) (hnear : σ < T₀ + gap α n) (w₀ w : Fin n → ℝ)
    (h₀Card : k - (α * n) * ν * T₀ ≤ ∑ i, w₀ i)
    (h₀Spread : spread w₀ ≤ spreadLimit ν T₀)
    (hCard : k - (α * n) * ν * σ ≤ ∑ i, w i)
    (hSpread : spread w ≤ spreadLimit ν σ)
    (I : Finset (Fin n)) (hI : (I.card : ℝ) = α * n)
    (hMix : ∀ T : ℝ, 0 ≤ T → (1 - α / 8) * σ ≤ T →
      spread (mix α I w) ≤ spreadLimit ν T → T₀ ≤ T) :
    α / 2 < (∑ i ∈ I, w i) / (α * n) := by
  have hT₀min := minimumThreshold_lower hn hα hα₁ hν hN₂ hk hT₀ hT₀max w₀ h₀Card h₀Spread
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmass : 0 < α ^ 2 * (n : ℝ) := by positivity
  have hgap := gap_le (n := n) hα.le hα₁
  have hgap₀ : 0 ≤ gap α n := by unfold gap; positivity
  have hσmax : σ ≤ α * n / 2 := by
    linarith only [hT₀max, hnear, hgap, mul_nonneg hα.le hnR.le]
  let q := α / 8
  let b := ν * (α * n + 1)
  let K := α ^ 2 * (n : ℝ)
  let S := spread w
  let O := ∑ i ∈ I, w i
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q ≤ 1 / 8 := by unfold q; linarith
  have hq' : 0 < 1 - q := by linarith
  have hb : 0 ≤ b := by unfold b; positivity
  have hbq : b ≤ (4 / 15) * q := by unfold b q; linarith
  have hb₁ : b ≤ 1 := by linarith
  have hScale : (1 - q) * σ < T₀ := by
    have hδq : gap α n < q * T₀ := by
      calc
        gap α n < q * (533 / 10000 * α ^ 2 * n) := by
          unfold gap q
          nlinarith only [mul_pos (pow_pos hα 3) hnR]
        _ ≤ q * T₀ := mul_le_mul_of_nonneg_left hT₀min hq.le
    have h := mul_lt_mul_of_pos_left hnear hq'
    nlinarith only [h, hδq, mul_nonneg hq.le hgap₀]
  have hMixLower := mixtureSpread_lower hν hScale I w hMix
  have hSlo : (4 / 5 : ℝ) * K ≤ S := by
    simpa only [K, S, mul_assoc] using nominalSpread_lower hn hα hα₁ hν hN₂ hk hσmax w hCard
  have hSupper : S ≤ 16 * (1 + b) * σ :=
    nominalSpread_upper hα.le hν ((n2_bounds hα.le hα₁ hν hN₂).1.trans (by norm_num))
      hσ hσmax w hSpread
  have hShrink : (1 - b) * S ≤ 16 * σ := by
    calc
      _ ≤ (1 - b) * (16 * (1 + b) * σ) := mul_le_mul_of_nonneg_left hSupper (sub_nonneg.mpr hb₁)
      _ = 16 * σ - 16 * b ^ 2 * σ := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hσ)
  have hExpand : spread (mix α I w) = q ^ 2 * (α * n) + (1 - q) ^ 2 * S + 2 * q * (1 - q) * O := by
    simpa only [hI, q, S, O] using spread_mix α I w
  have hM : (1 - b) * S - 16 * gap α n < spread (mix α I w) :=
    (by linarith only [hShrink, hnear] : (1 - b) * S - 16 * gap α n < 16 * T₀).trans_le hMixLower
  have hPenalty : q ^ 2 * (α * n) + 16 * gap α n = q * (K / 4) := by
    unfold q K gap
    ring
  have hMain : (q * (2 - q) - b) * S - q * (K / 4) < q * (2 * (1 - q) * O) := by
    nlinarith only [hM, hExpand, hPenalty]
  let c : ℝ := 15 / 8 - 4 / 15
  have hc : 0 ≤ c := by norm_num [c]
  have hCoef : q * c ≤ q * (2 - q) - b := by
    have h := mul_le_mul_of_nonneg_left (show (15 / 8 : ℝ) ≤ 2 - q by linarith) hq.le
    dsimp [c]
    nlinarith only [hbq, h]
  have hSmall : q * c * ((4 / 5) * K) ≤ (q * (2 - q) - b) * S :=
    (mul_le_mul_of_nonneg_left hSlo (mul_nonneg hq.le hc)).trans
      (mul_le_mul_of_nonneg_right hCoef (spread_nonneg _))
  have hStrong : (103 / 100 : ℝ) * K < 2 * (1 - q) * O := by
    apply (mul_lt_mul_iff_right₀ hq).mp
    have hpos : 0 ≤ q * K := mul_nonneg hq.le hmass.le
    unfold c at hSmall
    nlinarith only [hMain, hSmall, hpos]
  have hO : K / 2 < O := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq'.le)
    nlinarith only [hStrong, hh, hmass, mul_nonneg hq.le hmass.le]
  apply (lt_div_iff₀ (mul_pos hα hnR)).mpr
  calc
    α / 2 * (α * n) = K / 2 := by unfold K; ring
    _ < _ := hO

/-- The level and overlap conclusions of A63 from its numerical certificate data. -/
theorem certificateOverlap (hn : 0 < n) {α ν k T₀ σ Sbest B : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hν : 0 ≤ ν)
    (hN₂ : ν * (α * n + 1) ≤ α / 30)
    (hbest : 15 / 16 * α * n ≤ Sbest) (hbestLevel : k - min B T₀ ≤ Sbest)
    (hNear : Sbest - gap α n < k - σ)
    (hT₀ : 0 ≤ T₀) (hT₀max : T₀ ≤ α * n / 16) (hσ : 0 ≤ σ) (w₀ w : Fin n → ℝ)
    (h₀Card : k - (α * n) * ν * T₀ ≤ ∑ i, w₀ i)
    (h₀Spread : spread w₀ ≤ spreadLimit ν T₀)
    (hCard : k - (α * n) * ν * σ ≤ ∑ i, w i)
    (hSpread : spread w ≤ spreadLimit ν σ)
    (I : Finset (Fin n)) (hI : (I.card : ℝ) = α * n)
    (hMix : ∀ T : ℝ, 0 ≤ T → (1 - α / 8) * σ ≤ T →
      spread (mix α I w) ≤ spreadLimit ν T → T₀ ≤ T) :
    959 / 1024 * α * n ≤ k ∧ α / 2 < (∑ i ∈ I, w i) / (α * n) := by
  have hk := nearOptimal_level hα.le hα₁ hσ hbest hNear
  have hnear' := nearOptimal_deficit hbestLevel hNear
  exact ⟨hk, overlap_of_near_minimum hn hα hα₁ hν hN₂ hk hT₀ hT₀max hσ hnear' w₀ w
    h₀Card h₀Spread hCard hSpread I hI hMix⟩

end ListDecoding.CertificateOverlap
