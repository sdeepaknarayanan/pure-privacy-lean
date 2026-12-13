module

public import ListDecoding.Statement
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Lattice counts and volumes of Euclidean balls

Half-open coordinate cells partition space and all have the same volume. The cells
attached to lattice points in a ball lie between concentric balls with the radius
increased or decreased by the cell displacement bound.
-/

@[expose] public section

open MeasureTheory Metric Set Finset
open scoped ENNReal

namespace ListDecoding

noncomputable section

/-- The Euclidean point of the lattice with mesh `h` and integer coordinates `z`. -/
def latticePoint {d : ℕ} (h : ℝ) (z : Fin d → ℤ) : Vec d :=
  WithLp.toLp 2 (fun j ↦ h * (z j : ℝ))

/-- The lattice sites in a closed Euclidean ball. -/
def ballLattice {d : ℕ} (h : ℝ) (c : Vec d) (R : ℝ) : Set (Fin d → ℤ) :=
  {z | latticePoint h z ∈ closedBall c R}

private def latticeCell {d : ℕ} (h : ℝ) (z : Fin d → ℤ) : Set (Vec d) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ (fun j ↦ Ico (h * (z j : ℝ)) (h * (z j : ℝ) + h))

private theorem latticeCell_mem_iff {d : ℕ} {h : ℝ} (hh : 0 < h)
    (z : Fin d → ℤ) (x : Vec d) :
    x ∈ latticeCell h z ↔ ∀ j, ⌊x j / h⌋ = z j := by
  simp only [latticeCell, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ico, Int.floor_eq_iff]
  constructor <;> intro h' j
  · refine ⟨(le_div_iff₀ hh).2 ?_, (div_lt_iff₀ hh).2 ?_⟩
    · simpa only [mul_comm] using (h' j).1
    · simpa only [add_mul, one_mul, mul_comm (↑(z j) : ℝ) h] using (h' j).2
  · refine ⟨?_, ?_⟩
    · simpa only [mul_comm] using (le_div_iff₀ hh).1 (h' j).1
    · simpa only [add_mul, one_mul, mul_comm (↑(z j) : ℝ) h] using
        (div_lt_iff₀ hh).1 (h' j).2

private theorem latticeCell_pairwise {d : ℕ} {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint (latticeCell (d := d) h)) := by
  intro z w hzw
  refine Set.disjoint_left.2 fun x hxz hxw ↦ hzw (funext fun j ↦ ?_)
  exact ((latticeCell_mem_iff hh z x).1 hxz j).symm.trans
    ((latticeCell_mem_iff hh w x).1 hxw j)

private theorem measurableSet_latticeCell {d : ℕ} (h : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (latticeCell h z) := by
  apply MeasurableSet.preimage _ (PiLp.volume_preserving_ofLp (Fin d)).measurable
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ ↦ measurableSet_Ico)

private theorem volume_latticeCell {d : ℕ} (h : ℝ) (z : Fin d → ℤ) :
    volume (latticeCell h z) = ENNReal.ofReal h ^ d := by
  unfold latticeCell
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.pi (Set.to_countable _) (fun _ _ ↦ measurableSet_Ico)).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem latticeCell_dist_le {d : ℕ} {h : ℝ} (hh : 0 < h)
    {z : Fin d → ℤ} {x : Vec d} (hx : x ∈ latticeCell h z) :
    dist x (latticePoint h z) ≤ h * Real.sqrt d := by
  have hx' : ∀ j, h * (z j : ℝ) ≤ x j ∧ x j < h * (z j : ℝ) + h := by
    simpa only [latticeCell, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ico] using hx
  let y := x - latticePoint h z
  have hj (j : Fin d) : 0 ≤ y j ∧ y j ≤ h := by
    change 0 ≤ x j - h * (z j : ℝ) ∧ x j - h * (z j : ℝ) ≤ h
    exact ⟨by linarith [(hx' j).1], by linarith [(hx' j).2]⟩
  have hsq : ‖y‖ ^ 2 ≤ (h * Real.sqrt d) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _j : Fin d, h ^ 2 := sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (hj j).1 (hj j).2 2
      _ = _ := by simp [mul_comm]
  rw [dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Positive mesh gives a finite grid in every bounded ball. -/
theorem ballLattice_finite {d : ℕ} {h : ℝ} (hh : 0 < h) (c : Vec d) (R : ℝ) :
    (ballLattice h c R).Finite := by
  let B := (R + ‖c‖) / h
  let b := (⌈B⌉ : ℤ)
  refine (Set.Finite.pi (fun _ : Fin d ↦
    (Set.finite_Icc (-b) b))).subset ?_
  intro z hz j _
  have hdist : ‖latticePoint h z - c‖ ≤ R := by
    rw [← dist_eq_norm]
    exact hz
  have hnorm : ‖latticePoint h z‖ ≤ R + ‖c‖ := calc
    _ = ‖(latticePoint h z - c) + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖latticePoint h z - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left hdist _
  have hcoord := (PiLp.norm_apply_le (latticePoint h z) j).trans hnorm
  change ‖h * (z j : ℝ)‖ ≤ R + ‖c‖ at hcoord
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh] at hcoord
  have hAbs : |(z j : ℝ)| ≤ B := by
    show |(z j : ℝ)| ≤ (R + ‖c‖) / h
    exact (le_div_iff₀ hh).2 (by simpa only [mul_comm] using hcoord)
  have hb : B ≤ (b : ℝ) := Int.le_ceil B
  have hzB := abs_le.mp (hAbs.trans hb)
  refine ⟨?_, ?_⟩
  · exact_mod_cast hzB.1
  · exact_mod_cast hzB.2

/-- Lattice cell count, multiplied by one cell's volume, is sandwiched between the
volumes of the balls shrunk and enlarged by a mesh times the square root of dimension. -/
theorem ballLattice_volume_sandwich {d : ℕ} {h : ℝ} (hh : 0 < h) (c : Vec d) (R : ℝ) :
    let δ := h * Real.sqrt d
    let mass := ((ballLattice h c R).ncard : ℝ≥0∞) * ENNReal.ofReal h ^ d
    volume (closedBall c (R - δ)) ≤ mass ∧ mass ≤ volume (closedBall c (R + δ)) := by
  intro δ mass
  let hG := ballLattice_finite hh c R
  let G := hG.toFinset
  let K : Set (Vec d) := ⋃ z ∈ G, latticeCell h z
  have hK : volume K = mass := by
    unfold K
    rw [measure_biUnion_finset ((latticeCell_pairwise hh).set_pairwise (G : Set (Fin d → ℤ)))
      (fun z _ ↦ measurableSet_latticeCell h z)]
    simp only [volume_latticeCell, sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ hG]
  have hlo : closedBall c (R - δ) ⊆ K := by
    intro x hx
    let z : Fin d → ℤ := fun j ↦ ⌊x j / h⌋
    have hxz : x ∈ latticeCell h z :=
      (latticeCell_mem_iff hh z x).2 (fun _ ↦ rfl)
    have hzx := latticeCell_dist_le hh hxz
    have hz : z ∈ G := by
      apply hG.mem_toFinset.2
      change dist (latticePoint h z) c ≤ R
      have hTriangle := dist_triangle (latticePoint h z) x c
      rw [dist_comm (latticePoint h z) x] at hTriangle
      exact hTriangle.trans (by linarith [show dist x c ≤ R - δ from hx])
    exact Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨hz, hxz⟩⟩
  have hhi : K ⊆ closedBall c (R + δ) := by
    intro x hx
    obtain ⟨z, hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hz, hxz⟩ := Set.mem_iUnion.1 hx
    have hzc : dist (latticePoint h z) c ≤ R := hG.mem_toFinset.1 hz
    have hzx := latticeCell_dist_le hh hxz
    exact (dist_triangle x (latticePoint h z) c).trans (by linarith)
  rw [← hK]
  exact ⟨measure_mono hlo, measure_mono hhi⟩

private theorem closedBall_scale_radius {d : ℕ} (hd : 0 < d) (c : Vec d)
    (R u : ℝ) (hu : 0 ≤ u) :
    volume (closedBall c (u * R)) = ENNReal.ofReal (u ^ d) * volume (closedBall c R) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simp only [EuclideanSpace.volume_closedBall (Fin d), Fintype.card_fin,
    ENNReal.ofReal_mul hu, mul_pow, ENNReal.ofReal_pow hu, mul_assoc]

/-- Relative lattice-volume estimate with the constants used in Appendix A.70.
The mesh condition is weaker than the mesh prescribed in Appendix A.6. -/
theorem ballLattice_volume_relative {d : ℕ} (hd : 0 < d) {h R : ℝ}
    (hh : 0 < h) (hR : 0 < R) (hsmall : h * (d : ℝ) ^ 2 ≤ R / 1000) (c : Vec d) :
    let V := volume (closedBall c R)
    let L := ((ballLattice h c R).ncard : ℝ≥0∞) * ENNReal.ofReal h ^ d
    ENNReal.ofReal (399 / 400) * V ≤ L ∧ L ≤ ENNReal.ofReal (401 / 400) * V := by
  intro V L
  let δ := h * Real.sqrt d
  let u := δ / R
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hu : 0 ≤ u := div_nonneg hδ hR.le
  have hsqrt : Real.sqrt (d : ℝ) ≤ d :=
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hδd : δ * (d : ℝ) ≤ R / 1000 := by
    calc
      _ = h * (Real.sqrt d * (d : ℝ)) := by dsimp [δ]; ring
      _ ≤ h * ((d : ℝ) * d) := by gcongr
      _ = h * (d : ℝ) ^ 2 := by ring
      _ ≤ _ := hsmall
  have hdu : (d : ℝ) * u ≤ 1 / 1000 := by
    change (d : ℝ) * (δ / R) ≤ _
    rw [← mul_div_assoc, mul_comm (d : ℝ), div_le_iff₀ hR]
    linarith
  have huSmall : u ≤ 1 / 1000 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd' hu :
      u ≤ (d : ℝ) * u).trans hdu
  have hδeq : δ = u * R := (div_mul_cancel₀ _ hR.ne').symm
  have hneg : 0 ≤ 1 - u := by linarith
  have hpos : 0 ≤ 1 + u := by positivity
  have hlo : (399 / 400 : ℝ) ≤ (1 - u) ^ d := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) d
    rw [← sub_eq_add_neg] at hbern
    rw [mul_neg, ← sub_eq_add_neg] at hbern
    exact (by linarith : (399 / 400 : ℝ) ≤ 1 - (d : ℝ) * u).trans hbern
  have hhi : (1 + u) ^ d ≤ (401 / 400 : ℝ) := calc
    _ ≤ (Real.exp u) ^ d := pow_le_pow_left₀ hpos (by simpa only [add_comm] using Real.add_one_le_exp u) _
    _ = Real.exp ((d : ℝ) * u) := by rw [Real.exp_natCast_mul]
    _ ≤ Real.exp (1 / 1000) := Real.exp_le_exp.mpr hdu
    _ ≤ 1 / (1 - 1 / 1000 : ℝ) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ ≤ _ := by norm_num
  obtain ⟨hL, hU⟩ := ballLattice_volume_sandwich hh c R
  have heqL : R - δ = (1 - u) * R := by rw [hδeq]; ring
  have heqU : R + δ = (1 + u) * R := by rw [hδeq]; ring
  rw [heqL, closedBall_scale_radius hd c R _ hneg] at hL
  rw [heqU, closedBall_scale_radius hd c R _ hpos] at hU
  exact ⟨(by gcongr :
      ENNReal.ofReal (399 / 400) * V ≤ ENNReal.ofReal ((1 - u) ^ d) * V).trans hL,
    hU.trans (by gcongr)⟩

/-- The public mesh of the sampler meets the relative estimate for any radius
at least the public inner radius. -/
theorem ballLattice_volume_hkmn {d : ℕ} (hd : 2 ≤ d) {r R γ : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hγ : 0 < γ) (hγmax : γ ≤ ((d : ℝ) ^ 100)⁻¹) (c : Vec d) :
    let h := r * γ / (d : ℝ) ^ 3
    let V := volume (closedBall c R)
    let L := ((ballLattice h c R).ncard : ℝ≥0∞) * ENNReal.ofReal h ^ d
    ENNReal.ofReal (399 / 400) * V ≤ L ∧ L ≤ ENNReal.ofReal (401 / 400) * V := by
  intro h V L
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpow : (2 : ℝ) ^ 100 ≤ (d : ℝ) ^ 100 :=
    pow_le_pow_left₀ (by norm_num) hd' _
  have hγsmall : γ ≤ 1 / 1000 := by
    exact hγmax.trans ((inv_le_inv₀ (by positivity) (by positivity)).2 hpow |>.trans (by norm_num))
  refine ballLattice_volume_relative (by omega) (by dsimp [h]; positivity)
    (hr.trans_le hR) ?_ c
  calc
    h * (d : ℝ) ^ 2 = r * γ / (d : ℝ) := by
      dsimp [h]
      field_simp
    _ ≤ r * γ := (div_le_iff₀ hd0).2 (by nlinarith [mul_nonneg hr.le hγ.le])
    _ ≤ r * (1 / 1000) := mul_le_mul_of_nonneg_left hγsmall hr.le
    _ ≤ R / 1000 := by linarith

end

end ListDecoding
