import Solutions.KSA27Lift
import Mathlib.Tactic

/-! Feasibility repair and objective comparison for the rational weak optima in A.18. -/

namespace PurePrivacy1694.SBMPartial

open scoped BigOperators

private theorem sdp_eNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    Cited.eNorm (c • x) = |c| * Cited.eNorm x := by
  unfold Cited.eNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem sdp_eNorm_sub_comm {n : ℕ} (x y : Fin n → ℝ) :
    Cited.eNorm (x - y) = Cited.eNorm (y - x) := by
  unfold Cited.eNorm
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private def blend {n : ℕ} (a : ℝ) (x b : Fin n → ℝ) : Fin n → ℝ :=
  (1 - a) • x + a • b

/-- Move an approximate rational optimizer toward the known interior point. -/
def sdpRepairPoint {n : ℕ} (b : Fin n → ℚ) (r δ : ℚ) (q : Fin n → ℚ) : Fin n → ℚ :=
  let θ := δ / (r + δ)
  (1 - θ) • q + θ • b

private theorem sdpRepairPoint_cast {n : ℕ} (b q : Fin n → ℚ) (r δ : ℚ) :
    Cited.toReal (sdpRepairPoint b r δ q) =
      blend ((δ : ℝ) / ((r : ℝ) + δ)) (Cited.toReal q) (Cited.toReal b) := by
  funext i
  simp [sdpRepairPoint, Cited.toReal, blend]

private theorem sdp_mem_inner {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    {b x : Fin n → ℝ} {r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hball : ∀ y, Cited.eNorm (y - b) ≤ r → y ∈ K) (hx : x ∈ K) :
    blend (δ / r) x b ∈ Cited.innerNbhd K δ := by
  let θ := δ / r
  have hr := hδ.trans_le hδr
  have hθ : 0 < θ := div_pos hδ hr
  have hθone : θ ≤ 1 := (div_le_one hr).2 hδr
  let z := blend θ x b
  change ∀ w, Cited.eNorm (z - w) ≤ δ → w ∈ K
  intro w hw
  let v := b + θ⁻¹ • (w - z)
  have hv : v ∈ K := by
    apply hball
    rw [show v - b = θ⁻¹ • (w - z) by dsimp [v]; abel,
      sdp_eNorm_smul, abs_of_pos (inv_pos.mpr hθ), sdp_eNorm_sub_comm]
    calc
      _ ≤ θ⁻¹ * δ := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hθ.le)
      _ = r := by dsimp [θ]; field_simp
  have he : blend θ x v = w := by
    funext i
    simp only [blend, v, z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [← he]
  exact hK hx hv (sub_nonneg.mpr hθone) hθ.le (by ring)

/-- The repaired point is in the original body, using its exact interior ball. -/
theorem sdpRepairPoint_mem {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (b q : Fin n → ℚ) {r δ : ℚ} (hr : 0 < r) (hδ : 0 < δ)
    (hball : ∀ y, Cited.eNorm (y - Cited.toReal b) ≤ (r : ℝ) → y ∈ K)
    (hq : Cited.toReal q ∈ Cited.outerNbhd K (δ : ℝ)) :
    Cited.toReal (sdpRepairPoint b r δ q) ∈ K := by
  obtain ⟨x, hx, hxq⟩ := hq
  let rR := (r : ℝ)
  let δR := (δ : ℝ)
  let θ := δR / (rR + δR)
  have hrR : 0 < rR := Rat.cast_pos.mpr hr
  have hδR : 0 < δR := Rat.cast_pos.mpr hδ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθone : θ ≤ 1 := by
    apply (div_le_one (show 0 < rR + δR by positivity)).2
    linarith
  let c := Cited.toReal b
  let y := Cited.toReal q
  let v := c + (rR / δR) • (y - x)
  have hv : v ∈ K := by
    apply hball
    rw [show v - c = (rR / δR) • (y - x) by dsimp [v]; abel,
      sdp_eNorm_smul, abs_of_pos (div_pos hrR hδR)]
    calc
      _ ≤ (rR / δR) * δR := mul_le_mul_of_nonneg_left hxq (div_nonneg hrR.le hδR.le)
      _ = rR := div_mul_cancel₀ _ hδR.ne'
  have he : blend θ y c = blend θ x v := by
    funext i
    simp only [blend, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [θ]
    field_simp
    ring
  rw [sdpRepairPoint_cast]
  change blend θ y c ∈ K
  rw [he]
  exact hK hx hv (sub_nonneg.mpr hθone) hθ.le (by ring)

private theorem pairing_blend {n : ℕ} (a : Fin n → ℚ) (θ : ℝ) (x b : Fin n → ℝ) :
    Cited.pairing a (blend θ x b) =
      Cited.pairing a x - θ * (Cited.pairing a x - Cited.pairing a b) := by
  simp only [blend, Cited.pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem pairing_sub_of_bound {n : ℕ} (a : Fin n → ℚ) (x b : Fin n → ℝ) (U B : ℝ)
    (hU : 0 ≤ U) (hB : (∑ i, |(a i : ℝ)|) ≤ B) (h : ∀ i, |x i - b i| ≤ U) :
    Cited.pairing a x - Cited.pairing a b ≤ B * U := by
  unfold Cited.pairing
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |(a i : ℝ)| * U := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = (a i : ℝ) * (x i - b i) := by ring
        _ ≤ |(a i : ℝ) * (x i - b i)| := le_abs_self _
        _ = |(a i : ℝ)| * |x i - b i| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hB hU

/-- A cited weak optimum produces a rational repaired point. The three losses
are the weak-optimization tolerance, erosion of a feasible point, and repair. -/
theorem sdpRepair_wopt {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (b a : Fin n → ℚ) {r δ : ℚ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r)
    {U B : ℝ} (hU : 0 ≤ U) (hB : (∑ i, |(a i : ℝ)|) ≤ B)
    (hball : ∀ y, Cited.eNorm (y - Cited.toReal b) ≤ (r : ℝ) → y ∈ K)
    (hOuter : ∀ x ∈ K, Cited.eNorm (x - Cited.toReal b) ≤ U)
    (o : Option (Fin n → ℚ)) (ho : Cited.WOPTValid K a δ o) :
    ∃ q, o = some q ∧ Cited.toReal (sdpRepairPoint b r δ q) ∈ K ∧
      ∀ x ∈ K, Cited.pairing a x ≤ Cited.pairing a (Cited.toReal (sdpRepairPoint b r δ q)) +
        (δ : ℝ) + ((δ : ℝ) / r) * (B * U) +
        ((δ : ℝ) / ((r : ℝ) + δ)) * (B * (U + δ)) := by
  let c := Cited.toReal b
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hδrR : (δ : ℝ) ≤ r := by exact_mod_cast hδr
  cases o with
  | none =>
    have hc : c ∈ Cited.innerNbhd K (δ : ℝ) := by
      intro x hx
      apply hball
      rw [sdp_eNorm_sub_comm x c]
      exact hx.trans hδrR
    have he : Cited.innerNbhd K (δ : ℝ) = ∅ := ho
    rw [he] at hc
    exact False.elim hc
  | some q =>
    have hq : Cited.toReal q ∈ Cited.outerNbhd K (δ : ℝ) := ho.1
    refine ⟨q, rfl, sdpRepairPoint_mem hK b q hr hδ hball hq, ?_⟩
    obtain ⟨y, hy, hqy⟩ := hq
    intro x hx
    let f := Cited.pairing a
    let θ := (δ : ℝ) / ((r : ℝ) + δ)
    let η := (δ : ℝ) / (r : ℝ)
    have hz : blend η x c ∈ Cited.innerNbhd K (δ : ℝ) :=
      sdp_mem_inner hK hδR hδrR hball hx
    have hzq := ho.2 _ hz
    rw [pairing_blend] at hzq
    have hxB : f x - f c ≤ B * U :=
      pairing_sub_of_bound a x c U B hU hB fun i =>
        (KST81.A27.abs_coord_le_eNorm (x - c) i).trans (hOuter x hx)
    have hqB : f (Cited.toReal q) - f c ≤ B * (U + δ) := by
      apply pairing_sub_of_bound a _ c _ _ (by linarith) hB
      intro i
      have h1 := (KST81.A27.abs_coord_le_eNorm (Cited.toReal q - y) i).trans hqy
      have h2 := (KST81.A27.abs_coord_le_eNorm (y - c) i).trans (hOuter y hy)
      exact (abs_sub_le (Cited.toReal q i) (y i) (c i)).trans (by
        change |Cited.toReal q i - y i| ≤ (δ : ℝ) at h1
        change |y i - c i| ≤ U at h2
        linarith only [h1, h2])
    have h1 := mul_le_mul_of_nonneg_left hxB (show 0 ≤ η by positivity)
    have h2 := mul_le_mul_of_nonneg_left hqB (show 0 ≤ θ by positivity)
    rw [sdpRepairPoint_cast, pairing_blend]
    change f x ≤ f (Cited.toReal q) - θ * (f (Cited.toReal q) - f c) +
      δ + η * (B * U) + θ * (B * (U + δ))
    change f x - η * (f x - f c) ≤ f (Cited.toReal q) + δ at hzq
    linarith

/-- The rational tolerance prescribed by the proof of the certified optimizer. -/
def sdpTolerance (r U B ξ : ℚ) : ℚ :=
  min (r / 2) (min 1 (ξ * r / (8 * B * (U + 1))))

theorem sdpTolerance_spec {r U B ξ : ℚ} (hr : 0 < r) (hU : 0 ≤ U)
    (hrU : r ≤ U + 1) (hB : 1 ≤ B) (hξ : 0 < ξ) :
    let δ := sdpTolerance r U B ξ
    0 < δ ∧ δ ≤ r ∧
      δ + (δ / r) * (B * U) + (δ / (r + δ)) * (B * (U + δ)) ≤ ξ := by
  dsimp only
  generalize hδdef : sdpTolerance r U B ξ = δ
  have hδ : 0 < δ := by rw [← hδdef]; unfold sdpTolerance; positivity
  have hδr : δ ≤ r := by
    rw [← hδdef]
    exact (min_le_left _ _).trans (by linarith only [hr])
  have hδ1 : δ ≤ 1 := by
    rw [← hδdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hpos : 0 < 8 * B * (U + 1) := by positivity
  have hδξ : δ ≤ ξ * r / (8 * B * (U + 1)) := by
    rw [← hδdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hfrac : δ / (r + δ) ≤ δ / r :=
    div_le_div_of_nonneg_left hδ.le hr (le_add_of_nonneg_right hδ.le)
  have hBU : B * U ≤ B * (U + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hBd : B * (U + δ) ≤ B * (U + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ1) (by positivity)
  have hrB : r ≤ B * (U + 1) := by
    calc
      _ ≤ 1 * (U + 1) := by simpa using hrU
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
  refine ⟨hδ, hδr, ?_⟩
  calc
    _ ≤ δ + (δ / r) * (B * U) + (δ / r) * (B * (U + δ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hfrac (by positivity))
    _ = (δ / r) * (r + B * U + B * (U + δ)) := by field_simp
    _ ≤ (δ / r) * (8 * B * (U + 1)) :=
      mul_le_mul_of_nonneg_left (by
        have hNonNeg : 0 ≤ B * (U + 1) := by positivity
        linarith only [hNonNeg, hrB, hBU, hBd]) (by positivity)
    _ ≤ ξ := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hr).2 ((le_div_iff₀ hpos).1 hδξ)

/-- With the prescribed rational tolerance, the repaired point loses at most
the requested objective accuracy. -/
theorem sdpRepair_wopt_precision {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (b a : Fin n → ℚ) {r U B ξ : ℚ} (hr : 0 < r) (hU : 0 ≤ U)
    (hrU : r ≤ U + 1) (hB : 1 ≤ B) (hξ : 0 < ξ)
    (hcoef : (∑ i, |(a i : ℝ)|) ≤ (B : ℝ))
    (hball : ∀ y, Cited.eNorm (y - Cited.toReal b) ≤ (r : ℝ) → y ∈ K)
    (hOuter : ∀ x ∈ K, Cited.eNorm (x - Cited.toReal b) ≤ (U : ℝ))
    (o : Option (Fin n → ℚ)) (ho : Cited.WOPTValid K a (sdpTolerance r U B ξ) o) :
    let δ := sdpTolerance r U B ξ
    ∃ q, o = some q ∧ Cited.toReal (sdpRepairPoint b r δ q) ∈ K ∧
      ∀ x ∈ K,
        Cited.pairing a x ≤ Cited.pairing a (Cited.toReal (sdpRepairPoint b r δ q)) + (ξ : ℝ) := by
  let δ := sdpTolerance r U B ξ
  obtain ⟨hδ, hδr, hδξ⟩ := sdpTolerance_spec hr hU hrU hB hξ
  obtain ⟨q, hq, hmem, hobj⟩ := sdpRepair_wopt hK b a hr hδ hδr
    (by exact_mod_cast hU) hcoef hball hOuter o ho
  refine ⟨q, hq, hmem, fun x hx => (hobj x hx).trans ?_⟩
  have hc : (δ : ℝ) + ((δ : ℝ) / r) * ((B : ℝ) * U) +
      ((δ : ℝ) / ((r : ℝ) + δ)) * ((B : ℝ) * ((U : ℝ) + δ)) ≤ (ξ : ℝ) := by
    exact_mod_cast hδξ
  linarith

end PurePrivacy1694.SBMPartial
