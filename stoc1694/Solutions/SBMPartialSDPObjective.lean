import Solutions.SBMPartialSDPGeometry
import Solutions.SBMPartialSDPRepair

/-! Certified score and decoder consequences of the cited weak optimizer. -/

namespace PurePrivacy1694.SBMPartial.A18

open Matrix KST81
open scoped BigOperators

variable {N n p : ℕ}

/-- The affine objective on the off-diagonal coordinates and the height. -/
def liftedObjective (a : Fin N → ℚ) (weight : ℚ) : Fin (N + 1) → ℚ :=
  Fin.lastCases (-weight) a

/-- Rational upper bound for the objective norm used in the public tolerance. -/
def objectiveScale (a : Fin N → ℚ) (weight : ℚ) : ℚ :=
  1 + ∑ k, |liftedObjective a weight k|

def optimizerTolerance (n p : ℕ) (a : Fin N → ℚ) (weight ξ : ℚ) : ℚ :=
  sdpTolerance (innerRadius n p) (2 * heightCap n p) (objectiveScale a weight) ξ

/-- Approximate rational optimizer after the exact feasibility repair. -/
def repairOutput (n p : ℕ) (a : Fin N → ℚ) (weight ξ : ℚ) (q : Fin (N + 1) → ℚ) :
    Fin (N + 1) → ℚ :=
  sdpRepairPoint (center n p N) (innerRadius n p) (optimizerTolerance n p a weight ξ) q

/-- The value that is actually returned as the lower endpoint. -/
def objectiveValue (a : Fin N → ℚ) (weight : ℚ) (z : Fin (N + 1) → ℚ) : ℚ :=
  ∑ k, liftedObjective a weight k * z k

/-- The score on upper triangular matrix entries. -/
noncomputable def chartScore (index : Fin N ≃ KSMain.Edge n)
    (a : Fin N → ℚ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k, (a k : ℝ) * X (index k).val.1 (index k).val.2

private theorem objectiveValue_cast (a : Fin N → ℚ) (weight : ℚ) (z : Fin (N + 1) → ℚ) :
    (objectiveValue a weight z : ℝ) = Cited.pairing (liftedObjective a weight) (Cited.toReal z) := by
  simp only [objectiveValue, Rat.cast_sum, Rat.cast_mul, Cited.pairing, Cited.toReal]

theorem liftedObjective_pairing (index : Fin N ≃ KSMain.Edge n)
    (a : Fin N → ℚ) (weight : ℚ) (z : Fin (N + 1) → ℝ) :
    Cited.pairing (liftedObjective a weight) z =
      chartScore index a (corrMatrix index z) - (weight : ℝ) * height z := by
  unfold Cited.pairing
  rw [Fin.sum_univ_castSucc]
  have hsum : (∑ k : Fin N, (liftedObjective a weight k.castSucc : ℝ) * z k.castSucc) =
      chartScore index a (corrMatrix index z) := by
    unfold chartScore
    apply Finset.sum_congr rfl
    intro k _
    rw [corrMatrix_off index z (index k).property, index.symm_apply_apply]
    simp [liftedObjective]
  rw [hsum]
  simp [liftedObjective, height, sub_eq_add_neg]

private theorem center_cast_eq (n p N : ℕ) :
    Cited.toReal (center n p N) = Pi.single (Fin.last N) ((heightCap n p : ℝ) / 2) := by
  funext i
  by_cases h : i = Fin.last N <;> simp [center, Cited.toReal, h]

private theorem innerRadius_le_one (hn : 1 ≤ n) (hp : 0 < p) : innerRadius n p ≤ 1 := by
  have hnQ : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hpQ : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hn₂ : (1 : ℚ) ≤ (n : ℚ) ^ 2 := one_le_pow₀ hnQ
  have hmul : (n : ℚ) ^ 2 ≤ (p : ℚ) * (n : ℚ) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hpQ (sq_nonneg (n : ℚ))
  have hden : (1 : ℚ) ≤ 16 * (p : ℚ) * (n : ℚ) ^ 2 := by nlinarith
  unfold innerRadius
  rw [div_le_one (zero_lt_one.trans_le hden)]
  exact hden

theorem optimizerTolerance_pos (hn : 1 ≤ n) (hp : 0 < p)
    (a : Fin N → ℚ) (weight : ℚ) {ξ : ℚ} (hξ : 0 < ξ) :
    0 < optimizerTolerance n p a weight ξ := by
  have hr : 0 < innerRadius n p := by unfold innerRadius; positivity
  have hU : 0 ≤ 2 * heightCap n p := by unfold heightCap; positivity
  have hrU : innerRadius n p ≤ 2 * heightCap n p + 1 :=
    (innerRadius_le_one hn hp).trans (le_add_of_nonneg_left hU)
  have hB : 1 ≤ objectiveScale a weight := by
    unfold objectiveScale
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => abs_nonneg _)
  exact (sdpTolerance_spec hr hU hrU hB hξ).1

/-- The rational chart maps to the same real matrix as the analytic chart. -/
theorem corrMatrix_ratCast (index : Fin N ≃ KSMain.Edge n) (z : Fin (N + 1) → ℚ) :
    (corrMatrix index z).map (Rat.castHom ℝ) = corrMatrix index (Cited.toReal z) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℝ) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]
  rw [← corrPencil_eq index z, psdPencil_ratCast, h1]
  simp only [corrCoefficients_ratCast, corrPencil_eq]

/-- The continuous objective encoded by the lifted SDP. A half-unit shift gives
the penalized score and shift zero gives the unshifted residual. -/
noncomputable def reducedObjective (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ) (shift : ℝ)
    (a : Fin N → ℚ) (weight : ℚ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  chartScore index a X - (weight : ℝ) * leastHeight T w shift X

/-- A weak optimum at the public tolerance yields a feasible rational output
whose exact objective value bounds the reduced objective on the elliptope
to the requested additive tolerance. -/
theorem repaired_lifted_objective (hn : 1 ≤ n) (hp : 0 < p)
    (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) {shift : ℚ} (hshift : 0 ≤ shift)
    (hT : ∀ l i j, |(T l i j : ℝ)| ≤ 1)
    (hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3)
    (a : Fin N → ℚ) {weight ξ : ℚ} (hweight : 0 ≤ weight) (hξ : 0 < ξ)
    (o : Option (Fin (N + 1) → ℚ))
    (hOpt : Cited.WOPTValid
      (body index (realSketch T) (Cited.toReal w) (shift : ℝ) (heightCap n p : ℝ))
      (liftedObjective a weight) (optimizerTolerance n p a weight ξ) o) :
    ∃ q, o = some q ∧
      let z := repairOutput n p a weight ξ q
      let X := corrMatrix index (Cited.toReal z)
      let F := reducedObjective index (realSketch T) (Cited.toReal w) (shift : ℝ) a weight
      X ∈ elliptope n ∧ (objectiveValue a weight z : ℝ) ≤ F X ∧
        ∀ Y ∈ elliptope n, F Y ≤ (objectiveValue a weight z : ℝ) + (ξ : ℝ) := by
  let K := body index (realSketch T) (Cited.toReal w) (shift : ℝ) (heightCap n p : ℝ)
  let r := innerRadius n p
  let H := heightCap n p
  let U := 2 * H
  let b := center n p N
  let B := objectiveScale a weight
  have hr : 0 < r := by dsimp [r, innerRadius]; positivity
  have hH : 0 < H := by dsimp [H, heightCap]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hrU : r ≤ U + 1 := (innerRadius_le_one hn hp).trans (by linarith)
  have hB : 1 ≤ B := by
    dsimp [B, objectiveScale]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have hcoef : (∑ k, |(liftedObjective a weight k : ℝ)|) ≤ (B : ℝ) := by
    dsimp [B, objectiveScale]
    push_cast
    linarith
  have hshiftR : (0 : ℝ) ≤ shift := by exact_mod_cast hshift
  have hball : ∀ z, Cited.eNorm (z - Cited.toReal b) ≤ (r : ℝ) → z ∈ K :=
    innerBall_subset_body hn hp index _ _ hshiftR hT hw
  have houter : ∀ z ∈ K, Cited.eNorm (z - Cited.toReal b) ≤ (U : ℝ) := by
    intro z hz
    have hhalf : 0 ≤ (H : ℝ) / 2 := by positivity
    have hhalfH : (H : ℝ) / 2 ≤ H := by linarith
    rw [show Cited.toReal b = Pi.single (Fin.last N) ((H : ℝ) / 2) from center_cast_eq n p N]
    have he := outerBall_body hn hp index (realSketch T) (Cited.toReal w) (shift : ℝ)
      ((H : ℝ) / 2) hhalf hhalfH hz
    simpa [U] using he
  obtain ⟨q, hq, hmem, hgood⟩ :=
    sdpRepair_wopt_precision (body_convex index _ _ _ _) b (liftedObjective a weight)
      hr hU hrU hB hξ hcoef hball houter o hOpt
  let z := repairOutput n p a weight ξ q
  have hz : Cited.toReal z ∈ K := hmem
  have hval := objectiveValue_cast a weight z
  rw [liftedObjective_pairing index] at hval
  refine ⟨q, hq, ⟨hz.1, corrMatrix_diag index (Cited.toReal z)⟩, ?_, ?_⟩
  · have hleast := leastHeight_le_of_mem hp index _ _ _ _ hz
    rw [hval, reducedObjective]
    have hweightR : (0 : ℝ) ≤ weight := by exact_mod_cast hweight
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hleast hweightR) _
  · intro Y hY
    let y := pointOf index Y (leastHeight (realSketch T) (Cited.toReal w) (shift : ℝ) Y)
    have hy : y ∈ K := pointOf_leastHeight_mem hn hp index _ _ hshiftR hT hw hY
    have h := hgood y hy
    change Cited.pairing (liftedObjective a weight) y ≤
      Cited.pairing (liftedObjective a weight) (Cited.toReal z) + (ξ : ℝ) at h
    rw [liftedObjective_pairing index a weight y, ← objectiveValue_cast a weight z] at h
    have hs : Y.IsSymm := Matrix.IsSymm.ext fun i j => by
      simpa only [star_trivial] using hY.1.isHermitian.apply i j
    have hmap : corrMatrix index y = Y := corrMatrix_pointOf index Y hs hY.2 _
    rw [hmap, show height y = leastHeight (realSketch T) (Cited.toReal w) (shift : ℝ) Y from
      height_pointOf index Y _] at h
    exact h

/-- The interval consequence applies to any attained maximum of the continuous score. -/
theorem certified_lifted_interval (hn : 1 ≤ n) (hp : 0 < p)
    (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) {shift : ℚ} (hshift : 0 ≤ shift)
    (hT : ∀ l i j, |(T l i j : ℝ)| ≤ 1) (hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3)
    (a : Fin N → ℚ) {weight ξ : ℚ} (hweight : 0 ≤ weight) (hξ : 0 < ξ)
    (o : Option (Fin (N + 1) → ℚ))
    (hOpt : Cited.WOPTValid
      (body index (realSketch T) (Cited.toReal w) (shift : ℝ) (heightCap n p : ℝ))
      (liftedObjective a weight) (optimizerTolerance n p a weight ξ) o)
    (V : ℝ) (hV : IsGreatest
      (reducedObjective index (realSketch T) (Cited.toReal w) (shift : ℝ) a weight '' elliptope n) V) :
    ∃ q, o = some q ∧
      let v := objectiveValue a weight (repairOutput n p a weight ξ q)
      (v : ℝ) ≤ V ∧ V ≤ ((v + ξ : ℚ) : ℝ) := by
  obtain ⟨q, hq, hX, hlo, hhi⟩ :=
    repaired_lifted_objective hn hp index T w hshift hT hw a hweight hξ o hOpt
  refine ⟨q, hq, hlo.trans (hV.2 (Set.mem_image_of_mem _ hX)), ?_⟩
  obtain ⟨X, hXin, hxeq⟩ := hV.1
  rw [← hxeq, Rat.cast_add]
  exact hhi X hXin

/-- At zero shift and objective minus the height, the actually repaired matrix
has exactly unit diagonal, is PSD, and is within `ξ` of every competing residual. -/
theorem repaired_decoder (hn : 1 ≤ n) (hp : 0 < p) (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ)
    (hT : ∀ l i j, |(T l i j : ℝ)| ≤ 1) (hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3)
    {ξ : ℚ} (hξ : 0 < ξ) (o : Option (Fin (N + 1) → ℚ))
    (hOpt : Cited.WOPTValid
      (body index (realSketch T) (Cited.toReal w) 0 (heightCap n p : ℝ))
      (liftedObjective (0 : Fin N → ℚ) 1)
      (optimizerTolerance n p (0 : Fin N → ℚ) 1 ξ) o) :
    ∃ q, o = some q ∧
      let Xq := (corrMatrix index (repairOutput n p (0 : Fin N → ℚ) 1 ξ q)).map (Rat.castHom ℝ)
      Xq ∈ elliptope n ∧ ∀ X ∈ elliptope n,
        Cited.eNorm (sketch (realSketch T) Xq - Cited.toReal w) / Real.sqrt p ≤
          Cited.eNorm (sketch (realSketch T) X - Cited.toReal w) / Real.sqrt p + (ξ : ℝ) := by
  have hOpt' : Cited.WOPTValid
      (body index (realSketch T) (Cited.toReal w) ((0 : ℚ) : ℝ) (heightCap n p : ℝ))
      (liftedObjective (0 : Fin N → ℚ) 1)
      (optimizerTolerance n p (0 : Fin N → ℚ) 1 ξ) o := by simpa only [Rat.cast_zero] using hOpt
  obtain ⟨q, hq, hX, hlo, hhi⟩ := repaired_lifted_objective hn hp index T w
    (shift := 0) le_rfl hT hw (0 : Fin N → ℚ) (by norm_num : (0 : ℚ) ≤ 1) hξ o hOpt'
  let z := repairOutput n p (0 : Fin N → ℚ) 1 ξ q
  let Xq := corrMatrix index (Cited.toReal z)
  let d := fun X : Matrix (Fin n) (Fin n) ℝ =>
    Cited.eNorm (sketch (realSketch T) X - Cited.toReal w) / Real.sqrt p
  have hf (X : Matrix (Fin n) (Fin n) ℝ) :
      reducedObjective index (realSketch T) (Cited.toReal w) ((0 : ℚ) : ℝ) 0 1 X = -d X := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hd : 0 ≤ d X := by dsimp [d, Cited.eNorm]; positivity
    simp only [reducedObjective, chartScore, leastHeight, Pi.zero_apply, Rat.cast_zero,
      zero_mul, Finset.sum_const_zero, sub_zero, Rat.cast_one, one_mul, zero_sub]
    exact congrArg Neg.neg (max_eq_right hd)
  refine ⟨q, hq, ?_⟩
  dsimp only
  rw [corrMatrix_ratCast]
  refine ⟨hX, fun X hXin => ?_⟩
  have hlo' : (objectiveValue (0 : Fin N → ℚ) 1 z : ℝ) ≤ -d Xq := by
    simpa only [hf] using hlo
  have hhi' : -d X ≤ (objectiveValue (0 : Fin N → ℚ) 1 z : ℝ) + ξ := by
    simpa only [hf] using hhi X hXin
  change d Xq ≤ d X + ξ
  linarith

end PurePrivacy1694.SBMPartial.A18
