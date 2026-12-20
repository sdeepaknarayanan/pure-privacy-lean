module

public import ListDecoding.GridSize

/-!
# Comparing the two ball counts in the score utility proof
-/

@[expose] public section

open MeasureTheory Metric Set Finset
open scoped ENNReal

namespace ListDecoding

theorem scoreGrid_ball_count_ratio {d : ℕ} (hd : 2 ≤ d) {r η ρ γ : ℝ}
    (hr : 0 < r) (hη : r ≤ η) (hρ : η ≤ ρ) (hγ : 0 < γ)
    (hγmax : γ ≤ ((d : ℝ) ^ 100)⁻¹) (c : Vec d) :
    let h := r * γ / (d : ℝ) ^ 3
    let small := ballLattice h c η
    let large := ballLattice h (0 : Vec d) ρ
    0 < small.ncard ∧ (large.ncard : ℝ) / small.ncard ≤ (101 / 100) * (ρ / η) ^ d := by
  intro h small large
  let V := (volume (closedBall c η)).toReal
  let W := (volume (closedBall (0 : Vec d) ρ)).toReal
  have hd0 : 0 < d := by omega
  letI : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  have hh : 0 < h := by dsimp only [h]; positivity
  have hη' : 0 < η := hr.trans_le hη
  have hρ' : 0 < ρ := hη'.trans_le hρ
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_closedBall_pos volume c hη').ne' measure_closedBall_lt_top.ne
  have hvol : W = (ρ / η) ^ d * V := by
    have hu : 0 ≤ ρ / η := by positivity
    have hscale : (ρ / η) * η = ρ := div_mul_cancel₀ _ hη'.ne'
    have hset : volume (closedBall (0 : Vec d) ρ) =
        ENNReal.ofReal ((ρ / η) ^ d) * volume (closedBall c η) := by
      conv_lhs => rw [← hscale]
      simp only [EuclideanSpace.volume_closedBall (Fin d), Fintype.card_fin,
        ENNReal.ofReal_mul hu, mul_pow, ENNReal.ofReal_pow hu, mul_assoc]
    dsimp only [W]
    rw [hset, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hpos : 0 ≤ r * γ / (d : ℝ) ^ 3 := by positivity
  have hmin := (ballLattice_volume_hkmn hd hr hη hγ hγmax c).1
  have hmax := (ballLattice_volume_hkmn hd hr (hη.trans hρ) hγ hγmax (0 : Vec d)).2
  have hmin' : (399 / 400 : ℝ) * V ≤ (small.ncard : ℝ) * h ^ d := by
    have hval := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hmin
    simpa only [V, h, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (399 / 400 : ℝ)), ENNReal.toReal_ofReal hpos] using hval
  have hmax' : (large.ncard : ℝ) * h ^ d ≤ (401 / 400 : ℝ) * W := by
    have hval := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_closedBall_lt_top.ne) hmax
    simpa only [W, h, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (401 / 400 : ℝ)), ENNReal.toReal_ofReal hpos] using hval
  have hsmall : (0 : ℝ) < small.ncard := by
    by_contra! hzero
    have hx := mul_nonpos_of_nonpos_of_nonneg hzero (pow_nonneg hh.le d)
    linarith only [hx, hmin', hV]
  refine ⟨by exact_mod_cast hsmall, (div_le_iff₀ hsmall).mpr ?_⟩
  refine le_of_mul_le_mul_right ?_ (pow_pos hh d)
  calc
    _ ≤ (401 / 400 : ℝ) * W := hmax'
    _ = (401 / 399 : ℝ) * (ρ / η) ^ d * ((399 / 400 : ℝ) * V) := by rw [hvol]; ring
    _ ≤ (401 / 399 : ℝ) * (ρ / η) ^ d * ((small.ncard : ℝ) * h ^ d) :=
      mul_le_mul_of_nonneg_left hmin' (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (show (401 / 399 : ℝ) ≤ 101 / 100 by norm_num)
        (show 0 ≤ (ρ / η) ^ d * ((small.ncard : ℝ) * h ^ d) by positivity)
      simpa only [mul_assoc] using h

end ListDecoding
