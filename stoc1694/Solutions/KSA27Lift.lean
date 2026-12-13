import Solutions.KSA24Oracle

set_option autoImplicit false

/-! Geometry of adding the residual epigraph coordinate to the A.24 body. -/

namespace PurePrivacy1694.KST81.A27

open MeasureTheory Set Metric
open scoped BigOperators

variable {N : ℕ}

/-- The original coordinates of a lifted point. -/
def basePoint {F : Type} (x : Fin (N + 1) → F) : Fin N → F :=
  fun i => x i.castSucc

/-- The additional epigraph coordinate. -/
def height {F : Type} (x : Fin (N + 1) → F) : F := x (Fin.last N)

@[simp] theorem basePoint_snoc {F : Type} (x : Fin N → F) (v : F) :
    basePoint (Fin.snoc x v) = x := by
  funext i
  simp [basePoint]

@[simp] theorem height_snoc {F : Type} (x : Fin N → F) (v : F) :
    height (Fin.snoc x v) = v := by
  simp [height]

theorem eNorm_sq_split (x : Fin (N + 1) → ℝ) :
    Cited.eNorm x ^ 2 = Cited.eNorm (basePoint x) ^ 2 + height x ^ 2 := by
  unfold Cited.eNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i)),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (basePoint x i)),
    Fin.sum_univ_castSucc]
  rfl

theorem eNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ Cited.eNorm x :=
  Real.sqrt_nonneg _

theorem basePoint_eNorm_le (x : Fin (N + 1) → ℝ) :
    Cited.eNorm (basePoint x) ≤ Cited.eNorm x := by
  rw [← sq_le_sq₀ (eNorm_nonneg _) (eNorm_nonneg _), eNorm_sq_split]
  linarith [sq_nonneg (height x)]

theorem abs_height_le_eNorm (x : Fin (N + 1) → ℝ) : |height x| ≤ Cited.eNorm x := by
  rw [← sq_le_sq₀ (abs_nonneg _) (eNorm_nonneg _), sq_abs, eNorm_sq_split]
  linarith [sq_nonneg (Cited.eNorm (basePoint x))]

theorem abs_coord_le_eNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ Cited.eNorm x := by
  unfold Cited.eNorm
  rw [Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg (x j)), sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private theorem continuous_basePoint : Continuous (@basePoint N ℝ) :=
  continuous_pi fun _ => continuous_apply _

/-- The bounded epigraph of the residual on the base body. -/
def liftBody (K : Set (Fin N → ℝ)) (f : (Fin N → ℝ) → ℝ) (U : ℝ) :
    Set (Fin (N + 1) → ℝ) :=
  {x | basePoint x ∈ K ∧ f (basePoint x) ≤ height x ∧ height x ≤ U}

theorem liftBody_convex {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} {U : ℝ}
    (hK : Convex ℝ K) (hf : ConvexOn ℝ K f) :
    Convex ℝ (liftBody K f U) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxK, hxlo, hxhi⟩ := hx
  obtain ⟨hyK, hylo, hyhi⟩ := hy
  change a • basePoint x + b • basePoint y ∈ K ∧
    f (a • basePoint x + b • basePoint y) ≤ a * height x + b * height y ∧
    a * height x + b * height y ≤ U
  refine ⟨hK hxK hyK ha hb hab, ?_, ?_⟩
  · exact (hf.2 hxK hyK ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hxlo ha) (mul_le_mul_of_nonneg_left hylo hb))
  · calc
      _ ≤ a * U + b * U :=
        add_le_add (mul_le_mul_of_nonneg_left hxhi ha) (mul_le_mul_of_nonneg_left hyhi hb)
      _ = U := by rw [← add_mul, hab, one_mul]

theorem liftBody_subset_eBall {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} {R U : ℝ}
    (hK : K ⊆ Cited.eBall N R) (hf : ∀ x ∈ K, 0 ≤ f x) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ liftBody K f U) : x ∈ Cited.eBall (N + 1) (R + U) := by
  obtain ⟨hbase, hlo, hhi⟩ := hx
  have hb : Cited.eNorm (basePoint x) ≤ R := hK hbase
  have h0 := eNorm_nonneg (basePoint x)
  have hv := (hf _ hbase).trans hlo
  change Cited.eNorm x ≤ R + U
  rw [← sq_le_sq₀ (eNorm_nonneg _) (by linarith)]
  have hBs := (sq_le_sq₀ h0 (h0.trans hb)).mpr hb
  have hVs := (sq_le_sq₀ hv (hv.trans hhi)).mpr hhi
  rw [eNorm_sq_split]
  nlinarith [mul_nonneg (h0.trans hb) (hv.trans hhi)]

theorem liftBody_isCompact {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} {R U : ℝ}
    (hK : IsClosed K) (hB : K ⊆ Cited.eBall N R) (hf0 : ∀ x ∈ K, 0 ≤ f x)
    (hf : Continuous f) (hRU : 0 ≤ R + U) : IsCompact (liftBody K f U) := by
  have hh : Continuous (@height N ℝ) := continuous_apply _
  have hclosed : IsClosed (liftBody K f U) :=
    (hK.preimage continuous_basePoint).inter
      ((isClosed_le (hf.comp continuous_basePoint) hh).inter (isClosed_le hh continuous_const))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (isBounded_closedBall (x := (0 : Fin (N + 1) → ℝ)) (r := R + U)).subset ?_
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRU]
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_coord_le_eNorm x i).trans (liftBody_subset_eBall hB hf0 hx)

theorem liftBody_ball_subset {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    {c : Fin N → ℝ} {r M : ℝ} (hr : r ≤ 1)
    (hK : ∀ x, Cited.eNorm (x - c) ≤ r → x ∈ K) (hM : ∀ x ∈ K, f x ≤ M)
    {x : Fin (N + 1) → ℝ} (hx : Cited.eNorm (x - Fin.snoc c (M + 1)) ≤ r) :
    x ∈ liftBody K f (M + 2) := by
  let y : Fin (N + 1) → ℝ := x - Fin.snoc c (M + 1)
  have he : Cited.eNorm y ≤ r := hx
  have hb : Cited.eNorm (basePoint x - c) ≤ r := by
    have eb : basePoint y = basePoint x - c := by
      change basePoint x - basePoint (Fin.snoc c (M + 1)) = _
      rw [basePoint_snoc]
    rw [← eb]
    exact (basePoint_eNorm_le (N := N) y).trans he
  have hbase := hK _ hb
  have hh : |height x - (M + 1)| ≤ r := by
    have eh : height y = height x - (M + 1) := by
      change height x - height (Fin.snoc c (M + 1)) = _
      rw [height_snoc]
    rw [← eh]
    exact (abs_height_le_eNorm (N := N) y).trans he
  rw [abs_le] at hh
  exact ⟨hbase, (hM _ hbase).trans (by linarith [hh.1]), by linarith [hh.2]⟩

/-- A positive Euclidean ball around a point certifies interior in the product topology. -/
theorem mem_interior_of_eNorm_ball {n : ℕ} {K : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hK : ∀ x, Cited.eNorm (x - c) ≤ r → x ∈ K) : c ∈ interior K := by
  let s : ℝ := r / ((n : ℝ) + 1)
  have hs : 0 < s := div_pos hr (by positivity)
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds c hs) fun x hx => hK x ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hs] at hx
  rw [Cited.eNorm, Real.sqrt_le_left hr.le]
  have hnc : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hexact : ((n : ℝ) + 1) * s = r := by
    unfold s
    field_simp
  calc
    ∑ i, ((x - c) i) ^ 2 ≤ ∑ _i : Fin n, s ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hx i
      rw [Real.dist_eq] at hi
      simpa only [Pi.sub_apply, sq_abs] using (sq_le_sq₀ (abs_nonneg _) hs.le).mpr hi.le
    _ = (n : ℝ) * s ^ 2 := by simp
    _ ≤ ((n : ℝ) + 1) ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ)]) (sq_nonneg _)
    _ = r ^ 2 := by rw [← mul_pow, hexact]

/-- The residual epigraph is a circumscribed body for the cited weak optimizer. -/
theorem liftBody_circumscribed {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ}
    {R M : ℚ} {c : Fin N → ℝ} {r : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hr : 0 < r) (hr1 : r ≤ 1)
    (hK : Convex ℝ K) (hc : IsCompact K) (hf : ConvexOn ℝ K f) (hfc : Continuous f)
    (hB : K ⊆ Cited.eBall N (R : ℝ))
    (hball : ∀ x, Cited.eNorm (x - c) ≤ r → x ∈ K)
    (hF : ∀ x ∈ K, 0 ≤ f x ∧ f x ≤ (M : ℝ)) :
    Cited.CircumscribedBody (liftBody K f ((M : ℝ) + 2)) (R + (M + 2)) := by
  have hp : (0 : ℝ) ≤ (R : ℝ) + ((M : ℝ) + 2) := by positivity
  refine ⟨liftBody_convex hK hf, liftBody_isCompact hc.isClosed hB (fun x hx => (hF x hx).1)
    hfc hp, ⟨Fin.snoc c ((M : ℝ) + 1), mem_interior_of_eNorm_ball hr ?_⟩,
    by positivity, ?_⟩
  · intro x hx
    exact liftBody_ball_subset hr1 hball (fun z hz => (hF z hz).2) hx
  · intro x hx
    simpa only [Rat.cast_add, Rat.cast_ofNat] using
      liftBody_subset_eBall hB (fun z hz => (hF z hz).1) hx

end PurePrivacy1694.KST81.A27
