import Solutions.KSA27Lift

set_option autoImplicit false

/-! Quantitative conversion of the cited weak optimum to a score approximation. -/

namespace PurePrivacy1694.KST81.A27

open Set

private theorem pairing_sub_le {N : ℕ} (a : Fin N → ℚ) (x y : Fin N → ℝ) (U : ℝ)
    (h : ∀ i, |x i - y i| ≤ U) :
    Cited.pairing a x - Cited.pairing a y ≤ (A24.bOne a : ℝ) * U := by
  have e : Cited.pairing a x - Cited.pairing a y = ∑ i, (a i : ℝ) * (x i - y i) := by
    simp only [Cited.pairing, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, A24.bOne]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => calc
    (a i : ℝ) * (x i - y i) ≤ |(a i : ℝ) * (x i - y i)| := le_abs_self _
    _ = |(a i : ℝ)| * |x i - y i| := abs_mul _ _
    _ ≤ |(a i : ℝ)| * U := mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

private theorem eNorm_smul {N : ℕ} (a : ℝ) (x : Fin N → ℝ) :
    Cited.eNorm (a • x) = |a| * Cited.eNorm x := by
  unfold Cited.eNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

private theorem eNorm_sub_comm {N : ℕ} (x y : Fin N → ℝ) :
    Cited.eNorm (x - y) = Cited.eNorm (y - x) := by
  unfold Cited.eNorm
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

/-- Shrinking a feasible point by a fraction `e/r` toward the centre leaves an entire
radius-`e` ball inside the body. -/
private theorem shrink_mem_inner {N : ℕ} {K : Set (Fin N → ℝ)} (hK : Convex ℝ K)
    {c x : Fin N → ℝ} {r e : ℝ} (he : 0 < e) (her : e ≤ r) (hx : x ∈ K)
    (hball : ∀ v, Cited.eNorm (v - c) ≤ r → v ∈ K) :
    (1 - e / r) • x + (e / r) • c ∈ Cited.innerNbhd K e := by
  let θ : ℝ := e / r
  have hr : 0 < r := he.trans_le her
  have hθ0 : 0 < θ := div_pos he hr
  have hθ1 : θ ≤ 1 := (div_le_one hr).mpr her
  let p := (1 - θ) • x + θ • c
  change ∀ y, Cited.eNorm (p - y) ≤ e → y ∈ K
  intro y hy
  let v := c + θ⁻¹ • (y - p)
  have hv : v ∈ K := by
    apply hball
    rw [show v - c = θ⁻¹ • (y - p) by unfold v; abel,
      eNorm_smul, abs_of_pos (inv_pos.mpr hθ0), eNorm_sub_comm y p]
    calc θ⁻¹ * Cited.eNorm (p - y) ≤ θ⁻¹ * e :=
            mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hθ0.le)
      _ = r := by unfold θ; field_simp
  have hy' : (1 - θ) • x + θ • v = y := by
    funext i
    simp only [v, p, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
  rw [← hy']
  exact hK hx hv (sub_nonneg.mpr hθ1) hθ0.le (by ring)

/-- An answer at a positive tolerance below the interior radius exists and approximates the
linear optimum. The error terms are the two losses for evaluated weak optima. -/
theorem wopt_score_error {N : ℕ} {K : Set (Fin N → ℝ)} (hK : Convex ℝ K)
    {c xStar : Fin N → ℝ} {r R τ : ℝ} {eps : ℚ} (he : 0 < eps) (her : (eps : ℝ) ≤ r)
    (hball : ∀ x, Cited.eNorm (x - c) ≤ r → x ∈ K) (hR : K ⊆ Cited.eBall N R)
    (hxStar : xStar ∈ K) (a : Fin N → ℚ)
    (hmax : ∀ x ∈ K, Cited.pairing a x ≤ Cited.pairing a xStar)
    (hupper : (A24.bOne a : ℝ) * eps ≤ τ)
    (hlower : (eps : ℝ) + ((eps : ℝ) / r) * ((A24.bOne a : ℝ) * (2 * R)) ≤ τ)
    (o : Option (Fin N → ℚ)) (hopt : Cited.WOPTValid K a eps o) :
    ∃ y : Fin N → ℚ, o = some y ∧
      |Cited.pairing a (Cited.toReal y) - Cited.pairing a xStar| ≤ τ := by
  have heR : (0 : ℝ) < eps := by exact_mod_cast he
  have hr : 0 < r := heR.trans_le her
  have hc : c ∈ K := hball c (by simp [Cited.eNorm, hr.le])
  cases o with
  | none =>
    have hcenter : c ∈ Cited.innerNbhd K eps := by
      intro x hx
      apply hball
      rw [eNorm_sub_comm x c]
      exact hx.trans her
    rw [hopt] at hcenter
    exact False.elim hcenter
  | some y =>
    refine ⟨y, rfl, ?_⟩
    obtain ⟨⟨x, hx, hdist⟩, hwopt⟩ := hopt
    have hhi := pairing_sub_le a (Cited.toReal y) x (eps : ℝ)
      (fun i => (abs_coord_le_eNorm (Cited.toReal y - x) i).trans hdist)
    let θ := (eps : ℝ) / r
    let p := (1 - θ) • xStar + θ • c
    have hp : p ∈ Cited.innerNbhd K eps := shrink_mem_inner hK heR her hxStar hball
    have hplo := hwopt p hp
    have hθ : 0 ≤ θ := div_nonneg heR.le hr.le
    have hdistC : ∀ i, |xStar i - c i| ≤ 2 * R := by
      intro i
      have h1 := (abs_coord_le_eNorm xStar i).trans (hR hxStar)
      have h2 := (abs_coord_le_eNorm c i).trans (hR hc)
      exact (abs_sub _ _).trans (by linarith)
    have hM := mul_le_mul_of_nonneg_left (pairing_sub_le a xStar c (2 * R) hdistC) hθ
    have hpPair : Cited.pairing a p =
        Cited.pairing a xStar - θ * (Cited.pairing a xStar - Cited.pairing a c) := by
      simp only [p, Cited.pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpPair] at hplo
    rw [abs_le]
    constructor
    · change (eps : ℝ) + θ * ((A24.bOne a : ℝ) * (2 * R)) ≤ τ at hlower
      linarith
    · linarith [hmax x hx]

end PurePrivacy1694.KST81.A27
