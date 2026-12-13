module

public import ListDecoding.FiniteParameterBounds

/-! The sample threshold supplies the mass used by the numerical decoder. -/

@[expose] public section

namespace ListDecoding

/-- Even the individual failure-log term of A.73 forces more than two
units of normalized inlier mass. -/
theorem preciseSamples_mass {p : Parameters} {n d T : ℕ} {C_RIP c_RIP C : ℝ}
    (hv : p.Valid n d 1) (h : PreciseSamples C_RIP c_RIP C p n d T) :
    2 ≤ (p.α : ℝ) ^ 2 * (n : ℝ) := by
  obtain ⟨_, _, ht, _, hα, hα₁, hε, hε₁, hβ, hβ₁, hR, _⟩ := hv
  let α : ℝ := p.α
  let ε : ℝ := p.ε
  let β : ℝ := p.β
  let R : ℝ := p.R
  let η := sketchTolerance p
  have hα₀ : 0 < α := by unfold α; exact_mod_cast hα
  have ha : α ≤ 1 := by unfold α; exact_mod_cast hα₁
  have he : 0 < ε := by unfold ε; exact_mod_cast hε
  have he₁ : ε ≤ 1 := by unfold ε; exact_mod_cast hε₁
  have hb : 0 < β := by unfold β; exact_mod_cast hβ
  have hb₁ : β ≤ 1 / 2 := by
    unfold β
    have hh := (Rat.cast_le (K := ℝ)).mpr hβ₁
    norm_num at hh ⊢
    exact hh
  have hR₁ : 1 ≤ R := by unfold R; exact_mod_cast hR
  have hη : 0 < η := by
    have hi := (finiteSketchTolerance_bounds hα₀ ha ht hR₁).1
    rw [finiteSketchTolerance_eq p (by omega) hα (by linarith only [hR])] at hi
    exact (by positivity : 0 < α / 6).trans_le hi
  have hD₀ : 0 < ε * α ^ 2 := by positivity
  have hD₁ : ε * α ^ 2 ≤ 1 := by
    calc _ ≤ 1 * (1 : ℝ) ^ 2 := by gcongr
         _ = _ := by norm_num
  have hne : 0 ≤ Real.log ((2 * R ^ 2 + η) / η) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hη).2
    nlinarith only [sq_nonneg R]
  have hnb : 1 ≤ Real.log (12 / β) := by
    have h4 : (4 : ℝ) ≤ 12 / β := (le_div_iff₀ hb).2 (by linarith only [hb₁])
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    calc
      _ ≤ Real.log (4 : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith only [hl2]
      _ ≤ _ := Real.log_le_log (by norm_num) h4
  have hna : 0 ≤ Real.log (32768 / (ε * α ^ 2)) := by
    exact Real.log_nonneg ((le_div_iff₀ hD₀).2 (by linarith only [hD₁]))
  have hsum : 1 ≤ (sketchDimension C_RIP c_RIP p d : ℝ) * Real.log ((2 * R ^ 2 + η) / η) +
      Real.log (12 / β) + Real.log (32768 / (ε * α ^ 2)) := by
    have hd₀ : (0 : ℝ) ≤ (sketchDimension C_RIP c_RIP p d : ℝ) := Nat.cast_nonneg _
    linarith only [hnb, hna, mul_nonneg hd₀ hne]
  have hsize : 32768 / (ε * α ^ 3) ≤ (n : ℝ) := by
    have hs := h.1
    change 32768 / (ε * α ^ 3) * ((sketchDimension C_RIP c_RIP p d : ℝ) *
      Real.log ((2 * R ^ 2 + η) / η) + Real.log (12 / β) + Real.log (32768 / (ε * α ^ 2))) ≤ n at hs
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 32768 / (ε * α ^ 3))
    rw [mul_one] at hm
    exact hm.trans hs
  have hprod : ε * α ≤ 1 := by
    simpa only [mul_one] using mul_le_mul he₁ ha hα₀.le zero_le_one
  change 2 ≤ α ^ 2 * (n : ℝ)
  calc
    _ ≤ 32768 / (ε * α) := (le_div_iff₀ (by positivity)).2 (by linarith only [hprod])
    _ = α ^ 2 * (32768 / (ε * α ^ 3)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize (sq_nonneg _)

end ListDecoding
