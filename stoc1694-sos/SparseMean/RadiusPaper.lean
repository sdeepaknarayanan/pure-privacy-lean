import SparseMean.Radius
import SparseMean.SampleSize

/-!
# Lemma 10.13 with the sample-size condition (10.12)

`radius_select` proves Lemma 10.13 under the two slack conditions of its proof. Here they are
derived from (10.12), `n ≥ C ((log R + log(1/β))/ε + (log(1/δ₀) + log(1/β))/(εη))`, with an
absolute constant `C` (it depends only on `C_rob`, which is absolute).
-/

open scoped BigOperators

noncomputable section

namespace SparseMean

variable {F : CertFamily} {n d m : ℕ}

open Classical in
/-- **Lemma 10.13** (`lem:sparse-radius`), utility statement with the sample-size condition
(10.12). Privacy of the two runs is `coarseMass_le` and `fineMass_le`. -/
theorem lemma10_13 {Crob : ℝ} (hC : 0 < Crob) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} {R η ε β : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {μs : Vec d}
      {X : Fin n → Vec d}, 1 ≤ k → 2 ≤ R → 0 < η → η ≤ 1 / 64 → 0 < ε → 0 < β → β ≤ 1 / 2 →
      delta0 Crob η ≤ 1 → SoundConclusions F k R η Crob A μs X → IsSparse k μs → ‖μs‖ ≤ R →
      C * ((Real.log R + Real.log (1 / β)) / ε +
        (Real.log (1 / delta0 Crob η) + Real.log (1 / β)) / (ε * η)) ≤ n →
      ∑ q ∈ Finset.univ.filter (fun q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1) =>
          ¬ RadiusGood F k R η Crob A μs X (radiusOf k Crob η q.1 q.2)),
        coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2 ≤ β := by
  set K0 := Real.log (4 + constC0 Crob) / Real.log 2
  have hC0 : 0 ≤ constC0 Crob := mul_nonneg hC.le (psi_nonneg (by norm_num))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K0 := div_nonneg (Real.log_nonneg (by linarith)) hl2.le
  refine ⟨2048 + 16 * (K0 + 2), by positivity, ?_⟩
  intro k R η ε β A μs X hk hR hη hη64 hε hβ hβ2 hδ1 hsound hμ hμR hn
  set δ0 := delta0 Crob η
  have hδ0 : 0 < δ0 := mul_pos hC (psi_pos (by linarith) (by linarith))
  set lb := Real.log (1 / β)
  have hlb2 : Real.log 2 ≤ lb := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hβ]; linarith)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hlδ : 0 ≤ Real.log (1 / δ0) := log_inv_nonneg hδ0 hδ1
  set P := (Real.log R + lb) / ε
  set Q := (Real.log (1 / δ0) + lb) / (ε * η)
  have hP : 0 ≤ P := div_nonneg (by linarith) hε.le
  have hQ : 0 ≤ Q := div_nonneg (by linarith) (by positivity)
  have h2β : Real.log (1 / (β / 2)) ≤ 2 * lb := by
    rw [show 1 / (β / 2) = 2 * (1 / β) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    linarith
  refine radius_select hk (by linarith) hη hη64 hε hβ hβ2 hC hsound hμ hμR ?_ ?_
  · -- coarse slack
    have hJ : (coarseJ R : ℝ) + 1 ≤ 2 * R := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R)
      unfold coarseJ; linarith
    have h1 := log_le_two_log hR (by positivity) hJ
    have h2048 : 2048 * P ≤ n := by
      have := mul_le_mul_of_nonneg_right (show (2048 : ℝ) ≤ 2048 + 16 * (K0 + 2) by
        nlinarith) hP
      have := mul_nonneg (show (0 : ℝ) ≤ 2048 + 16 * (K0 + 2) by positivity) hQ
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have : P * ε = Real.log R + lb := by simp only [P]; field_simp
    nlinarith
  · -- fine slack
    have hJ : (fineJ Crob η : ℝ) + 1 ≤ (4 + constC0 Crob) / δ0 := by
      unfold fineJ
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 + constC0 Crob) / δ0)
      push_cast
      have h3 : 3 ≤ 3 / δ0 := by rw [le_div_iff₀ hδ0]; linarith
      have : (4 + constC0 Crob) / δ0 = (1 + constC0 Crob) / δ0 + 3 / δ0 := by ring
      rw [this]; linarith
    have h1 : Real.log ((fineJ Crob η : ℝ) + 1) ≤ Real.log (4 + constC0 Crob) +
        Real.log (1 / δ0) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by rw [mul_one_div]; exact hJ)
    have hK0lb : Real.log (4 + constC0 Crob) ≤ K0 * lb := by
      simp only [K0]
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlb2 (Real.log_nonneg (by linarith))
    have hQn : 16 * (K0 + 2) * Q ≤ n := by
      have := mul_le_mul_of_nonneg_right (show 16 * (K0 + 2) ≤ 2048 + 16 * (K0 + 2) by
        linarith) hQ
      have := mul_nonneg (show (0 : ℝ) ≤ 2048 + 16 * (K0 + 2) by positivity) hP
      nlinarith
    have hQe : Q * (ε * η) = Real.log (1 / δ0) + lb := by simp only [Q]; field_simp
    rw [div_le_iff₀ (by positivity)]
    have : (Real.log ((fineJ Crob η : ℝ) + 1) + Real.log (1 / (β / 2))) ≤
        (K0 + 2) * (Real.log (1 / δ0) + lb) := by nlinarith
    nlinarith [mul_pos hε hη]

end SparseMean
