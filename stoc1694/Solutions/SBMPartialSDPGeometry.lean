import Solutions.SBMPartialSDPChart
import Solutions.SBMPartialNoise
import Solutions.KSA27Lift
import Mathlib.Algebra.Order.Chebyshev

/-! An explicit interior ball for the normalized A.18 SDP bodies. -/

namespace PurePrivacy1694.SBMPartial.A18

open Matrix KST81
open scoped BigOperators Matrix

variable {N n p : ℕ}

/-- The height cap in the two lifted bodies of the finite algorithm. -/
def heightCap (n p : ℕ) : ℚ := 8 * (p : ℚ) * (n : ℚ) ^ 3 + 8

/-- The certified interior radius from the finite implementation. -/
def innerRadius (n p : ℕ) : ℚ := 1 / (16 * (p : ℚ) * (n : ℚ) ^ 2)

/-- Identity matrix at half the public height cap in the off-diagonal chart. -/
def center (n p N : ℕ) : Fin (N + 1) → ℚ :=
  Pi.single (Fin.last N) (heightCap n p / 2)

private theorem qfAbs_le_of_entry {r : ℝ} (hr : 0 ≤ r)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, |A i j| ≤ r) (u : Fin n → ℝ) :
    |A24.qf A u| ≤ r * n * (∑ i, u i ^ 2) := by
  have hc : (∑ i, |u i|) ^ 2 ≤ (n : ℝ) * (∑ i, u i ^ 2) := by
    simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |u i|))
  unfold A24.qf
  calc
    _ ≤ ∑ i, ∑ j, |u i * A i j * u j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |u i| * r * |u j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg _))
        (abs_nonneg _)
    _ = r * (∑ i, |u i|) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      rw [show (∑ i, |u i| * r) = r * (∑ i, |u i|) by rw [Finset.mul_sum]; simp [mul_comm], pow_two]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hc hr

private theorem identityPerturb_psd {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    {r : ℝ} (hr : 0 ≤ r) (hrn : r * n ≤ 1)
    (hentry : ∀ i j, |(X - 1) i j| ≤ r) : X.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.IsHermitian.ext fun i j => by simpa using hX.apply i j
  intro u
  have hq := (abs_le.mp (qfAbs_le_of_entry hr (X - 1) hentry u)).1
  have hOne : A24.qf (1 : Matrix (Fin n) (Fin n) ℝ) u = ∑ i, u i ^ 2 := by
    calc
      _ = u ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) := by
        simp [A24.qf, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = _ := by simp [dotProduct, pow_two]
  have hlin : A24.qf X u =
      A24.qf (1 : Matrix (Fin n) (Fin n) ℝ) u + A24.qf (X - 1) u := by
    simp only [A24.qf, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hmul : (r * (n : ℝ)) * (∑ i, u i ^ 2) ≤ 1 * (∑ i, u i ^ 2) :=
    mul_le_mul_of_nonneg_right hrn (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
  have hp : 0 ≤ A24.qf X u := by rw [hlin, hOne]; linarith
  simpa [A24.qf, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hp

/-- On the elliptope a sign sketch has normalized residual at most
`n²+n³` at every point in the public box. -/
theorem normalizedResidual_le (hp : 0 < p) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ elliptope n) (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ)
    (hT : ∀ l i j, |T l i j| ≤ 1) (hw : ∀ l, |w l| ≤ (n : ℝ) ^ 3) :
    Cited.eNorm (sketch T X - w) / Real.sqrt p ≤ (n : ℝ) ^ 2 + (n : ℝ) ^ 3 := by
  let S := (n : ℝ) ^ 2 + (n : ℝ) ^ 3
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsk (l : Fin p) : |sketch T X l| ≤ (n : ℝ) ^ 2 := by
    change |∑ i, ∑ j, T l i j * X i j| ≤ _
    calc
      _ ≤ ∑ i, ∑ j, |T l i j * X i j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_mul (hT l i j) (elliptope_abs_entry hX i j) (abs_nonneg _) zero_le_one).trans
          (by norm_num)
      _ = _ := by simp [pow_two]
  have hcoord (l : Fin p) : |(sketch T X - w) l| ≤ S :=
    (abs_sub _ _).trans (add_le_add (hsk l) (hw l))
  have hsq : ∑ l, (sketch T X - w) l ^ 2 ≤ (p : ℝ) * S ^ 2 := by
    calc
      _ ≤ ∑ _l : Fin p, S ^ 2 := Finset.sum_le_sum fun l _ => by
        rw [← sq_abs ((sketch T X - w) l)]
        exact (sq_le_sq₀ (abs_nonneg _) hS).mpr (hcoord l)
      _ = _ := by simp
  rw [div_le_iff₀ (Real.sqrt_pos.2 hpR)]
  change Cited.eNorm (sketch T X - w) ≤ S * Real.sqrt p
  apply (sq_le_sq₀ (A27.eNorm_nonneg _) (by positivity)).mp
  unfold Cited.eNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun l _ => sq_nonneg _), mul_pow, Real.sq_sqrt hpR.le]
  simpa only [mul_comm] using hsq

private theorem center_height (n p N : ℕ) :
    height (Cited.toReal (center n p N)) = (((heightCap n p / 2 : ℚ)) : ℝ) := by
  simp [height, center, Cited.toReal]

private theorem center_off (n p : ℕ) (k : Fin N) :
    Cited.toReal (center n p N) k.castSucc = 0 := by
  simp [center, Cited.toReal, Fin.castSucc_ne_last]

/-- The stated ball around the identity is contained in each lifted body
for either nonnegative shift. -/
theorem innerBall_subset_body (hn : 1 ≤ n) (hp : 0 < p) (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ) {shift : ℝ} (hshift : 0 ≤ shift)
    (hT : ∀ l i j, |T l i j| ≤ 1) (hw : ∀ l, |w l| ≤ (n : ℝ) ^ 3)
    (z : Fin (N + 1) → ℝ)
    (hz : Cited.eNorm (z - Cited.toReal (center n p N)) ≤ (innerRadius n p : ℝ)) :
    z ∈ body index T w shift (heightCap n p : ℝ) := by
  let H := (heightCap n p : ℝ)
  let r := (innerRadius n p : ℝ)
  let b := Cited.toReal (center n p N)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hnR
  have hpr : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hpR
  have hrEq : r = 1 / (16 * (p : ℝ) * (n : ℝ) ^ 2) := by
    simp [r, innerRadius]
  have hHEq : H = 8 * (p : ℝ) * (n : ℝ) ^ 3 + 8 := by
    simp [H, heightCap]
  have hr : 0 < r := by rw [hrEq]; positivity
  have hscale : r * n ≤ 1 := by
    rw [hrEq, mul_comm, mul_one_div]
    apply (div_le_one (show (0 : ℝ) < 16 * p * (n : ℝ) ^ 2 by positivity)).2
    calc
      (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      _ ≤ (p : ℝ) * (n : ℝ) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hpR (sq_nonneg (n : ℝ))
      _ ≤ _ := by nlinarith [mul_nonneg hpr.le (sq_nonneg (n : ℝ))]
  have hr1 : r ≤ 1 := by
    exact (by simpa using mul_le_mul_of_nonneg_left hnR hr.le : r ≤ r * n).trans hscale
  have hheight : |height z - H / 2| ≤ r := by
    have h := (A27.abs_coord_le_eNorm (z - b) (Fin.last N)).trans hz
    change |height z - height b| ≤ r at h
    simpa [b, center_height, H, Rat.cast_div] using h
  have hmid : 4 * (n : ℝ) ^ 3 + 4 ≤ H / 2 := by
    rw [hHEq]
    nlinarith [mul_le_mul_of_nonneg_right hpR (pow_nonneg hnr.le 3)]
  have hheightlo : 2 * (n : ℝ) ^ 3 ≤ height z := by
    have hl := (abs_le.mp hheight).1
    linarith [pow_nonneg hnr.le 3]
  have hheightHi : height z ≤ H := by
    have hh := (abs_le.mp hheight).2
    linarith [pow_nonneg hnr.le 3]
  have hoff (k : Fin N) : |z k.castSucc| ≤ r := by
    have h := (A27.abs_coord_le_eNorm (z - b) k.castSucc).trans hz
    simpa only [Pi.sub_apply, b, center_off, sub_zero] using h
  let X := corrMatrix index z
  have hs := corrMatrix_isSymm index z
  have hentry (i j : Fin n) : |(X - 1) i j| ≤ r := by
    rcases lt_trichotomy i j with h | h | h
    · simp only [Matrix.sub_apply, X, corrMatrix_off index z h, Matrix.one_apply_ne h.ne, sub_zero]
      exact hoff _
    · subst j
      simp [X, corrMatrix_diag, hr.le]
    · rw [Matrix.sub_apply, show X i j = X j i from hs.apply j i,
        Matrix.one_apply_ne (Ne.symm h.ne), sub_zero]
      rw [show X j i = z (index.symm ⟨(j, i), h⟩).castSucc from corrMatrix_off index z h]
      exact hoff _
  have hX : X.PosSemidef := identityPerturb_psd hs hr.le hscale hentry
  have hEll : X ∈ elliptope n := ⟨hX, corrMatrix_diag index z⟩
  have hrBound := normalizedResidual_le hp hEll T w hT hw
  have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    simpa only [pow_succ', one_mul] using mul_le_mul_of_nonneg_right hnR (sq_nonneg (n : ℝ))
  apply (mem_body_iff hp index T w shift H z).2
  exact ⟨hX, by linarith [pow_nonneg hnr.le 3], hheightHi, by
    change Cited.eNorm (sketch T X - w) / Real.sqrt p ≤ height z + shift
    linarith⟩

private theorem psdPencil_blend {D m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (L : Fin D → Matrix (Fin m) (Fin m) ℝ) (a b : ℝ) (hab : a + b = 1)
    (x y : Fin D → ℝ) :
    psdPencil B L (a • x + b • y) = a • psdPencil B L x + b • psdPencil B L y := by
  ext i j
  simp only [psdPencil, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have he : (∑ k, (a * x k + b * y k) * L k i j) =
      a * (∑ k, x k * L k i j) + b * (∑ k, y k * L k i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he]
  linear_combination -B i j * hab

theorem body_convex (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → ℝ)
    (w : Fin p → ℝ) (shift H : ℝ) : Convex ℝ (body index T w shift H) := by
  intro x hx y hy a b ha hb hab
  have hc : corrMatrix index (a • x + b • y) =
      a • corrMatrix index x + b • corrMatrix index y := by
    simpa only [corrPencil_eq] using
      psdPencil_blend (1 : Matrix (Fin n) (Fin n) ℝ) (corrCoefficients index) a b hab x y
  have hs : coneMatrix index T w shift (a • x + b • y) =
      a • coneMatrix index T w shift x + b • coneMatrix index T w shift y := by
    simpa only [conePencil_eq] using
      psdPencil_blend (coneConstant T w shift) (coneCoefficients index T) a b hab x y
  change (corrMatrix index (a • x + b • y)).PosSemidef ∧
    0 ≤ height (a • x + b • y) ∧ height (a • x + b • y) ≤ H ∧
    (coneMatrix index T w shift (a • x + b • y)).PosSemidef
  rw [hc, hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_, ?_,
    (hx.2.2.2.smul ha).add (hy.2.2.2.smul hb)⟩
  · exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
  · calc
      _ ≤ a * H + b * H := add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha)
        (mul_le_mul_of_nonneg_left hy.2.2.1 hb)
      _ = H := by rw [← add_mul, hab, one_mul]

private theorem pencil_continuous {D m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (L : Fin D → Matrix (Fin m) (Fin m) ℝ) : Continuous (psdPencil B L) :=
  continuous_const.add (continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const)

theorem body_closed (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → ℝ)
    (w : Fin p → ℝ) (shift H : ℝ) : IsClosed (body index T w shift H) := by
  have hc : Continuous (corrMatrix (R := ℝ) index) := by
    have he : psdPencil (1 : Matrix (Fin n) (Fin n) ℝ) (corrCoefficients index) =
        corrMatrix index := funext (corrPencil_eq index)
    rw [← he]
    exact pencil_continuous _ _
  have hs : Continuous (coneMatrix index T w shift) := by
    have he : psdPencil (coneConstant T w shift) (coneCoefficients index T) =
        coneMatrix index T w shift := funext (conePencil_eq index T w shift)
    rw [← he]
    exact pencil_continuous _ _
  have hh : Continuous (height (R := ℝ) (N := N)) := continuous_apply _
  exact (KS1694SDPExistence.isClosed_posSemidef.preimage hc).inter
    ((isClosed_le continuous_const hh).inter ((isClosed_le hh continuous_const).inter
      (KS1694SDPExistence.isClosed_posSemidef.preimage hs)))

private theorem chartDim_le (index : Fin N ≃ KSMain.Edge n) : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hc := Fintype.card_le_of_injective (fun i : Fin N => (index i).val)
    (Subtype.val_injective.comp index.injective)
  simp only [Fintype.card_fin, Fintype.card_prod] at hc
  exact_mod_cast (show N ≤ n ^ 2 by simpa [pow_two] using hc)

private theorem heightCap_real (n p : ℕ) :
    (heightCap n p : ℝ) = 8 * (p : ℝ) * (n : ℝ) ^ 3 + 8 := by simp [heightCap]

/-- Every feasible point is within radius `2H` of the identity at any
reference height between zero and `H`, in particular zero and `H/2`. -/
theorem outerBall_body (hn : 1 ≤ n) (hp : 0 < p) (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ) (shift : ℝ)
    (t : ℝ) (ht0 : 0 ≤ t) (htH : t ≤ (heightCap n p : ℝ))
    {z : Fin (N + 1) → ℝ} (hz : z ∈ body index T w shift (heightCap n p : ℝ)) :
    Cited.eNorm (z - Pi.single (Fin.last N) t) ≤ 2 * (heightCap n p : ℝ) := by
  let H := (heightCap n p : ℝ)
  let q := z - Pi.single (Fin.last N) t
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hN0 : (0 : ℝ) ≤ n := zero_le_one.trans hnR
  have hnH : (n : ℝ) ≤ H := by
    have hnPow : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      simpa using (pow_le_pow_right₀ hnR (show 1 ≤ (3 : ℕ) by decide))
    calc
      _ ≤ (n : ℝ) ^ 3 := hnPow
      _ ≤ (p : ℝ) * (n : ℝ) ^ 3 := by
        simpa using mul_le_mul_of_nonneg_right hpR (pow_nonneg hN0 3)
      _ ≤ _ := by
        dsimp [H]
        rw [heightCap_real]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by positivity) (pow_nonneg hN0 3)]
  have hH : 0 ≤ H := hN0.trans hnH
  have hzX : corrMatrix index z ∈ elliptope n := ⟨hz.1, corrMatrix_diag index z⟩
  have hbase (k : Fin N) : |A27.basePoint q k| ≤ 1 := by
    have hk := elliptope_abs_entry hzX (index k).val.1 (index k).val.2
    rw [corrMatrix_off index z (index k).property, index.symm_apply_apply] at hk
    simpa [q, A27.basePoint, Fin.castSucc_ne_last] using hk
  have hbase2 : Cited.eNorm (A27.basePoint q) ^ 2 ≤ (n : ℝ) ^ 2 := by
    unfold Cited.eNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        have h := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hbase k)
        simpa only [sq_abs, one_pow] using h
      _ = (N : ℝ) := by simp
      _ ≤ _ := chartDim_le index
  have hheight : |A27.height q| ≤ H := by
    have h0 : 0 ≤ height z := hz.2.1
    have h1 : height z ≤ H := hz.2.2.1
    change |z (Fin.last N) - (Pi.single (Fin.last N) t : Fin (N + 1) → ℝ) (Fin.last N)| ≤ H
    simp only [Pi.single_eq_same, abs_le]
    change -H ≤ height z - t ∧ height z - t ≤ H
    exact ⟨by linarith, by linarith⟩
  change Cited.eNorm q ≤ 2 * H
  apply (sq_le_sq₀ (A27.eNorm_nonneg _) (by positivity)).mp
  rw [A27.eNorm_sq_split]
  have hb := (sq_le_sq₀ hN0 hH).mpr hnH
  have hh := (sq_le_sq₀ (abs_nonneg _) hH).mpr hheight
  rw [sq_abs] at hh
  nlinarith [sq_nonneg H]

/-- The specified data form a circumscribed body for the cited GLS oracle. -/
theorem body_circumscribed (hn : 1 ≤ n) (hp : 0 < p) (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ) {shift : ℝ} (hshift : 0 ≤ shift)
    (hT : ∀ l i j, |T l i j| ≤ 1) (hw : ∀ l, |w l| ≤ (n : ℝ) ^ 3) :
    Cited.CircumscribedBody (body index T w shift (heightCap n p : ℝ)) (2 * heightCap n p) := by
  let H := (heightCap n p : ℝ)
  have hH : 0 < H := by dsimp [H]; rw [heightCap_real]; positivity
  have houter : ∀ z ∈ body index T w shift H, Cited.eNorm z ≤ 2 * H := by
    intro z hz
    simpa only [Pi.single_zero, sub_zero] using
      outerBall_body hn hp index T w shift 0 le_rfl hH.le hz
  have hcomp : IsCompact (body index T w shift H) := by
    apply (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin (N + 1) => -(2 * H))
      (fun _ : Fin (N + 1) => 2 * H))).of_isClosed_subset (body_closed index T w shift H)
    intro z hz
    exact ⟨fun k => (abs_le.mp ((A27.abs_coord_le_eNorm z k).trans (houter z hz))).1,
      fun k => (abs_le.mp ((A27.abs_coord_le_eNorm z k).trans (houter z hz))).2⟩
  have hr : (0 : ℝ) < innerRadius n p := by
    unfold innerRadius
    norm_cast
    positivity
  have hInt := A27.mem_interior_of_eNorm_ball hr
    (innerBall_subset_body hn hp index T w hshift hT hw)
  refine ⟨body_convex index T w shift H, hcomp, ⟨_, hInt⟩, ?_, ?_⟩
  · unfold heightCap
    positivity
  · intro z hz
    change Cited.eNorm z ≤ ((2 * heightCap n p : ℚ) : ℝ)
    push_cast
    exact houter z hz

/-- The least feasible height at the given matrix. It is the ordinary residual
for the decoder and the positive part after shifting for the score. -/
noncomputable def leastHeight (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ)
    (shift : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max 0 (Cited.eNorm (sketch T X - w) / Real.sqrt p - shift)

theorem leastHeight_le_of_mem (hp : 0 < p) (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ) (shift H : ℝ)
    {z : Fin (N + 1) → ℝ} (hz : z ∈ body index T w shift H) :
    leastHeight T w shift (corrMatrix index z) ≤ height z := by
  obtain ⟨_, hlo, _, hres⟩ := (mem_body_iff hp index T w shift H z).mp hz
  exact max_le hlo (by linarith)

theorem pointOf_leastHeight_mem (hn : 1 ≤ n) (hp : 0 < p)
    (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ)
    {shift : ℝ} (hshift : 0 ≤ shift)
    (hT : ∀ l i j, |T l i j| ≤ 1) (hw : ∀ l, |w l| ≤ (n : ℝ) ^ 3)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) :
    pointOf index X (leastHeight T w shift X) ∈ body index T w shift (heightCap n p : ℝ) := by
  have hs : X.IsSymm := Matrix.IsSymm.ext fun i j => by
    simpa only [star_trivial] using hX.1.isHermitian.apply i j
  have hr := normalizedResidual_le hp hX T w hT hw
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    simpa only [pow_succ', one_mul] using mul_le_mul_of_nonneg_right hn1 (sq_nonneg (n : ℝ))
  have hBound := mul_le_mul_of_nonneg_right hpR (pow_nonneg hnR 3)
  have hH : 0 ≤ (heightCap n p : ℝ) := by rw [heightCap_real]; positivity
  apply (mem_body_iff hp index T w shift _ _).2
  rw [corrMatrix_pointOf index X hs hX.2, height_pointOf]
  refine ⟨hX.1, le_max_left _ _, max_le hH ?_, ?_⟩
  · rw [heightCap_real]
    have hP : 0 ≤ (p : ℝ) * (n : ℝ) ^ 3 :=
      mul_nonneg (zero_le_one.trans hpR) (pow_nonneg hnR 3)
    nlinarith only [hr, hshift, hn3, hBound, hP]
  · exact (sub_le_iff_le_add.mp (le_max_right _
      (Cited.eNorm (sketch T X - w) / Real.sqrt p - shift)))

end PurePrivacy1694.SBMPartial.A18
