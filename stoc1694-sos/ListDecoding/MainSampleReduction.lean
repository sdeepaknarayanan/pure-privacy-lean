module

public import ListDecoding.MainThresholdChoice
public import ListDecoding.MainSubspaceThreshold

@[expose] public section

namespace ListDecoding

/-- The frozen main sample threshold suffices for the full precise threshold on the
publicly truncated and rescaled input. -/
theorem exists_main_sample_reduction (C_RIP c_RIP C : ℝ)
    (hCRIP : 0 ≤ C_RIP) (hcRIP : 0 < c_RIP) (hC : 0 ≤ C) :
    ∃ K : ℕ, (4 : ℝ) ≤ K ∧ ∀ (p : Parameters) (n d : ℕ), p.Valid n d 2 →
      mainThreshold K p d ≤ n →
      let T := mainPublicBlockCount C p n d
      let n' := T * (n / T)
      let p' : Parameters := {p with α := preprocessedAlpha p.α n'}
      n' ≤ n ∧ (7 : ℝ) * n / 8 ≤ n' ∧ (n : ℝ) - n' ≤ (p.α : ℝ) * n / 8 ∧
      16 ≤ (p.α : ℝ) * n ∧ (p.α : ℝ) / 2 ≤ p'.α ∧
      p'.Valid n' d 1 ∧ BlockShape p' n' T ∧ PreciseSamples C_RIP c_RIP C p' n' d T := by
  let J := 262144 * (14 * (100360 * C_RIP + 2 + 22 / c_RIP) + 50)
  obtain ⟨B, hB, hblock⟩ := exists_main_block_choice C hC
  obtain ⟨K, hK⟩ := exists_nat_gt (max (B : ℝ) (2 * J))
  have hBK : (B : ℝ) ≤ K := (le_max_left _ _).trans hK.le
  have hJK : 2 * J ≤ K := (le_max_right _ _).trans hK.le
  refine ⟨K, hB.trans hBK, ?_⟩
  intro p n d hv hs T n' p'
  have hScale : 0 ≤ mainScale p d := (by norm_num : (0 : ℝ) ≤ 4).trans (mainScale_bounds hv).1
  have hSampleBlock : mainThreshold B p d ≤ n := by
    simp only [mainThreshold_eq_mul_scale] at hs ⊢
    exact (mul_le_mul_of_nonneg_right hBK hScale).trans hs
  obtain ⟨hnle, hnratio, hdrop, hmass, hαlo, hval, hshape, hf, hg⟩ := hblock p n d hv hSampleBlock
  refine ⟨hnle, hnratio, hdrop, hmass, hαlo, hval, hshape, ?_, hf, hg⟩
  have hα' : (p'.α : ℝ) ≤ 1 := by exact_mod_cast hval.2.2.2.2.2.1
  have hsub := subspaceThreshold_le_mainScale hv hαlo hα' hCRIP hcRIP
  change subspaceThreshold C_RIP c_RIP p' d ≤ _
  calc
    _ ≤ J * mainScale p d := hsub
    _ ≤ (K : ℝ) * mainScale p d / 2 := by
      have := mul_le_mul_of_nonneg_right hJK hScale
      linarith
    _ ≤ (n : ℝ) / 2 := by
      rw [← mainThreshold_eq_mul_scale]
      gcongr
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) n]

end ListDecoding
