import Solutions.KSA28CertificateBound
import Mathlib.Analysis.InnerProductSpace.Rayleigh

set_option autoImplicit false

/-! Accuracy of the shifted power iteration for the oriented component chart. -/

namespace PurePrivacy1694.KST81.A27

open Metric KS1694RIP KS1694Latent KSCompare KSField
  PurePrivacy1694KSScoreSensitivity KS1694ActualUsefulGraph PurePrivacy1694KSCertifiedDepth
open scoped RealInnerProductSpace

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem projector_sign {n : ℕ} (s : ℝ) (hs : s * s = 1) (w : E n) :
    projector (s • w) = projector w := by
  ext i j
  simp only [projector_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    s * w i * (s * w j) = (s * s) * (w i * w j) := by ring
    _ = w i * w j := by rw [hs, one_mul]

private theorem projector_norm_sq {n : ℕ} (q : E n) :
    ‖flat (projector q)‖ ^ 2 = ‖q‖ ^ 4 := by
  rw [← real_inner_self_eq_norm_sq, flat_projector_inner, real_inner_self_eq_norm_sq]
  ring

private theorem anchor_inner_abs {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2000) (hRIP : RankTwoRIP A.toLinearMap r)
    (q w : E n) (hw : ‖w‖ = 1)
    (hc : ‖A (flat (projector q)) - A (flat (projector w))‖ < r / 50) :
    1 / 2 ≤ |⟪q, w⟫| := by
  have hX := hRIP (projector q - projector w)
    ((projector_hermitian q).sub (projector_hermitian w))
    (by simpa [sub_eq_add_neg] using projector_add_smul_rank q w (-1))
  simp only [ContinuousLinearMap.coe_coe, flat_sub, map_sub] at hX
  have hnorm : ‖flat (projector q) - flat (projector w)‖ ^ 2 =
      ‖q‖ ^ 4 + 1 - 2 * ⟪q, w⟫ ^ 2 := by
    rw [norm_sub_sq_real, flat_projector_inner, projector_norm_sq,
      flat_projector_norm w hw]
    ring
  rw [hnorm] at hX
  have h1 := (abs_le.mp hX).1
  have h2 : ‖A (flat (projector q)) - A (flat (projector w))‖ ^ 2 < (r / 50) ^ 2 :=
    pow_lt_pow_left₀ hc (norm_nonneg _) two_ne_zero
  have hr2 : (r / 50) ^ 2 ≤ (1 / 100000) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hs : 1 / 3 ≤ ⟪q, w⟫ ^ 2 := by
    by_contra hlt
    push Not at hlt
    set s := ‖q‖ ^ 4 + 1 - 2 * ⟪q, w⟫ ^ 2 with hdef
    have hs1 : 1 / 3 < s := by rw [hdef]; linarith [show 0 ≤ ‖q‖ ^ 4 by positivity]
    have hprod : 1999 / 2000 * (1 / 3) ≤ (1 - r) * s :=
      mul_le_mul (by linarith) hs1.le (by norm_num) (by linarith)
    nlinarith
  by_contra h
  push Not at h
  nlinarith [abs_nonneg ⟪q, w⟫, sq_abs ⟪q, w⟫]

private theorem orientedChart_alignment {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2000) (hRIP : RankTwoRIP A.toLinearMap r)
    (q w : E n) (hq : ‖q‖ ≤ 1) (hw : ‖w‖ = 1)
    (hc : ‖A (flat (projector q)) - A (flat (projector w))‖ < r / 50)
    {z : E m} (hz : z ∈ closedBall (A (flat (projector q))) (r / 2)) :
    1 / 4 ≤ ⟪q, orientedChart A q z⟫ := by
  let s : ℝ := if 0 ≤ ⟪q, w⟫ then 1 else -1
  have hs2 : s * s = 1 := by unfold s; split_ifs <;> norm_num
  have hsabs : |s| = 1 := by unfold s; split_ifs <;> norm_num
  have hsq : s * ⟪q, w⟫ = |⟪q, w⟫| := by
    unfold s
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]
      ring
  let w' := s • w
  have hw' : ‖w'‖ = 1 := by rw [show w' = s • w from rfl, norm_smul,
    Real.norm_eq_abs, hsabs, hw, one_mul]
  have hproj : projector w' = projector w := projector_sign s hs2 w
  obtain ⟨u, -, hu⟩ := KSEigen.lemma8_13 A hr0.le le_rfl hr0 hr hRIP w' hw'
  rw [hproj] at hu
  have hsub : z ∈ closedBall (A (flat (projector w))) r := by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    calc
      ‖z - A (flat (projector w))‖ =
          ‖(z - A (flat (projector q))) +
            (A (flat (projector q)) - A (flat (projector w)))‖ := by congr 1; abel
      _ ≤ ‖z - A (flat (projector q))‖ +
          ‖A (flat (projector q)) - A (flat (projector w))‖ := norm_add_le _ _
      _ ≤ r := by linarith
  obtain ⟨hn1, -, hdist, heig, -⟩ := hu z hsub
  have hgap := gapped_of_lemma8_13 A z (u z) hn1 heig
  have hqu : 1 / 4 ≤ ⟪q, u z⟫ := by
    have e : ⟪q, u z⟫ = s * ⟪q, w⟫ + ⟪q, u z - w'⟫ := by
      rw [inner_sub_right, show w' = s • w from rfl, real_inner_smul_right]
      ring
    have hb : |⟪q, u z - w'⟫| ≤ ‖q‖ * ‖u z - w'‖ := abs_real_inner_le_norm _ _
    have hb2 : ‖q‖ * ‖u z - w'‖ ≤ 3 * r := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hq (norm_nonneg (u z - w'))).trans (by
          simpa only [one_mul] using hdist.le)
    rw [e, hsq]
    linarith [(abs_le.mp (hb.trans hb2)).1, anchor_inner_abs A hr0 hr hRIP q w hw hc]
  have hne : u z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn1
    exact zero_ne_one hn1
  have : Nontrivial (E n) := nontrivial_of_ne (u z) 0 hne
  have hT := adjointFamily_symmetric A z
  have htop := (topEigvec_spec _ hT).1
  have hchart : orientedChart A q z = u z := by
    rw [orientedChart_eq]
    unfold orientedTop
    rcases eq_or_eq_neg_of_gapped hT (by norm_num) hgap htop with h | h
    · rw [h, if_pos (by linarith : 0 ≤ ⟪q, u z⟫)]
    · rw [h, inner_neg_right, if_neg (not_le.mpr (by linarith)), neg_neg]
  rwa [hchart]

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- A certified chart's rational anchor lies in the unit ball and has positive top projection.
The same localization bounds the norm of the adjoint input by (n+1). -/
theorem componentOf_anchor_alignment (P : KSParams.KSPublicParams d γ ε K L η RIPConst)
    {n : ℕ} (hn : P.n0 ≤ n) (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) {G : KSMain.Graph n} {lV lW : ℚ}
    (hG : CertifiedGraph P (Q G) (Xbar G) lV lW)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) {z : E (KSParams.sketchDim P.CT n)}
    (hz : z ∈ closedBall (componentOf P Q Xbar G T).c (componentOf P Q Xbar G T).ρ) :
    ‖KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r)‖ ≤ 1 ∧
      1 / 4 ≤ ⟪KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r),
        (componentOf P Q Xbar G T).u z⟫ ∧ ‖z‖ ≤ (n : ℝ) + 1 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by have := P.four_le_n0; omega) hn
  have hΓ1 : (1 : ℝ) ≤ P.Γ := by
    have h := P.Γ_ge_two
    exact_mod_cast (show (1 : ℚ) ≤ P.Γ by linarith)
  obtain ⟨⟨Y, hY, hYv⟩, hub⟩ := value_isGreatest hn0 (P.Γ : ℝ) (η : ℝ) hΓ1 (Q G)
  have hopt : ∀ X ∈ feasibleSet (P.Γ : ℝ),
      penalizedScore (η : ℝ) (Q G) X ≤ penalizedScore (η : ℝ) (Q G) Y := by
    intro X hX
    rw [hYv]
    exact hub ⟨X, hX, rfl⟩
  have hsize : 1 / (n : ℝ) ≤ 1 - (P.ν : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (P.spectral_cap_margin n hn)
    push_cast at h
    linarith
  have hW := cappedValue_isGreatest hn0 (P.Γ : ℝ) (P.ν : ℝ) (η : ℝ) hΓ1 hsize (Q G)
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max hY.1.isHermitian.eigenvalues
  have hV : CertifiedLower (penalizedScore (η : ℝ) (Q G) Y) lV
      (certificateTolerance n P.Δ P.h) := by
    rw [hYv]
    exact hG.lowerV
  obtain ⟨hq, hcen, -, -, -, -⟩ := KSLocal.lemmaA26_params P n (KSGlue.signSketchCLM T)
    (KSGlue.rankTwoRIP_bridge hT) (Q G) Y hY hopt _ hW j hj lV lW hV hG.lowerW hG.depth
    (Xbar G) hG.feasible hG.near
  have hr0 : (0 : ℝ) < P.r := by exact_mod_cast P.r_pos
  have hr : (P.r : ℝ) ≤ 1 / 2000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr P.r_le
    push_cast at h
    linarith
  let q := KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r)
  let A := KSGlue.signSketchCLM T
  have hz' : z ∈ closedBall (A (flat (projector q))) ((P.r : ℝ) / 2) := hz
  refine ⟨hq, orientedChart_alignment A hr0 hr (KSGlue.rankTwoRIP_bridge hT) q _
    hq (hY.1.isHermitian.eigenvectorBasis.orthonormal.1 j) hcen hz', ?_⟩
  have hcenter : ‖A (flat (projector q))‖ ≤ (n : ℝ) := by
    refine A28.signSketch_flat_norm_le T _ ?_
    rw [projector_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg q) hq 4).trans_eq (by norm_num)
  rw [mem_closedBall, dist_eq_norm] at hz'
  calc
    ‖z‖ = ‖(z - A (flat (projector q))) + A (flat (projector q))‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖z - A (flat (projector q))‖ + ‖A (flat (projector q))‖ := norm_add_le _ _
    _ ≤ (n : ℝ) + 1 := by linarith

/-- On the localization ball every sketch's symmetric adjoint has norm at most (n(n+1)). -/
theorem signSketch_adjoint_norm_le {n m : ℕ} (T : Fin m → Fin n → Fin n → Bool)
    {z : E m} (hz : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖KSEigen.adjointFamily (KSGlue.signSketchCLM T) z‖ ≤ (n : ℝ) * (n + 1) := by
  rw [KSEigen.adjointFamily_apply]
  refine operator_norm_le_of_unit_quadratic _ (symmetricAdjoint_hermitian _ _) _
    (by positivity) fun v hv => ?_
  rw [symmetricAdjoint_quadratic]
  have hsketch : ‖KSGlue.signSketchCLM T (flat (projector v))‖ ≤ (n : ℝ) := by
    apply A28.signSketch_flat_norm_le T
    rw [flat_projector_norm v hv]
    norm_num
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hz hsketch (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _))

/-- A public shift at least twice the bound on the symmetric adjoint. -/
def chartShift (n : ℕ) : ℕ := 2 * (n * (n + 1) + 1)

/-- Iterations for chart error at most (2^{-k}). -/
def chartIterations (S k : ℕ) : ℕ := 4 * S * (k + 4)

/-- Bisection steps for an upper approximation to the norm of the power iterate. -/
def chartSqrtSteps (S k : ℕ) : ℕ := 2 * chartIterations S k + k + 4

section Power

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The bounded positive shift of the symmetric operator used in the chart iteration. -/
def shiftedOp (S : ℝ) (H : V →L[ℝ] V) : V →L[ℝ] V :=
  (2 * S)⁻¹ • (S • ContinuousLinearMap.id ℝ V + H)

/-- Action of the shifted operator on a vector. -/
theorem shiftedOp_apply (S : ℝ) (H : V →L[ℝ] V) (x : V) :
    shiftedOp S H x = (2 * S)⁻¹ • (S • x + H x) := rfl

private theorem shiftedOp_symmetric (S : ℝ) {H : V →L[ℝ] V}
    (hH : (H : V →ₗ[ℝ] V).IsSymmetric) :
    ((shiftedOp S H : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric := by
  intro x y
  change ⟪shiftedOp S H x, y⟫ = ⟪x, shiftedOp S H y⟫
  simp only [shiftedOp_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, hH.apply_clm]

private theorem symmetric_norm_le {R : V →L[ℝ] V}
    (hR : (R : V →ₗ[ℝ] V).IsSymmetric) {b : ℝ} (hb : 0 ≤ b)
    (hquad : ∀ x : V, |⟪x, R x⟫| ≤ b * ‖x‖ ^ 2) :
    ‖R‖ ≤ b := by
  rw [R.norm_eq_iSup_rayleighQuotient hR]
  refine ciSup_le fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hb
  have hx' : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div, abs_of_pos hx', div_le_iff₀ hx']
  change |⟪R x, x⟫| ≤ b * ‖x‖ ^ 2
  rw [real_inner_comm]
  exact hquad x

private theorem chart_decay (S : ℕ) (hS : (2 : ℝ) ≤ S) (k : ℕ) :
    (1 - 1 / (4 * (S : ℝ))) ^ chartIterations S k ≤ (1 / 2) ^ (k + 4) := by
  let δ : ℝ := 1 / (4 * (S : ℝ))
  have hS0 : (0 : ℝ) < S := by linarith
  have hδ : δ ≤ 1 := by
    unfold δ
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hbase : (1 - δ) ^ (4 * S) ≤ 1 / 2 := by
    calc
      (1 - δ) ^ (4 * S) ≤ Real.exp (-δ) ^ (4 * S) := by
        exact pow_le_pow_left₀ (by linarith) (by
          simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)) _
      _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        unfold δ
        field_simp
      _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le
  rw [show (1 - 1 / (4 * (S : ℝ))) = 1 - δ from rfl, chartIterations, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hbase _

private theorem power_residual {S : ℝ} (hS : 2 ≤ S) {H : V →L[ℝ] V}
    (hHsym : (H : V →ₗ[ℝ] V).IsSymmetric) (hH : ‖H‖ ≤ S / 2)
    {u q : V} (hgap : IsGappedTopEigvec H (99 / 100) u)
    (hq : ‖q‖ ≤ 1) (ha : 1 / 4 ≤ ⟪u, q⟫) :
    ∃ μ : ℝ, 1 / 4 ≤ μ ∧ μ ≤ 1 ∧
      ∀ j : ℕ, let y := ((shiftedOp S H : V → V)^[j]) q
        ‖y‖ ≤ 1 ∧ (1 / 4) * μ ^ j ≤ ‖y‖ ∧
          ‖y - (⟪u, q⟫ * μ ^ j) • u‖ ≤ (μ - 1 / (4 * S)) ^ j := by
  obtain ⟨hu, ell, hHu, hperp⟩ := hgap
  let M := shiftedOp S H
  let μ := (S + ell) / (2 * S)
  let δ := 1 / (4 * S)
  have hS0 : 0 < S := by linarith
  have h2S : 0 < 2 * S := by positivity
  have hδ : δ ≤ 1 / 4 := by
    unfold δ
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hMsp := shiftedOp_symmetric S hHsym
  have hMform (x : V) : ⟪x, M x⟫ = (S * ‖x‖ ^ 2 + ⟪x, H x⟫) / (2 * S) := by
    simp only [M, shiftedOp_apply, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  have hMband (x : V) : (1 / 4) * ‖x‖ ^ 2 ≤ ⟪x, M x⟫ ∧
      ⟪x, M x⟫ ≤ (3 / 4) * ‖x‖ ^ 2 := by
    have hquad : |⟪x, H x⟫| ≤ (S / 2) * ‖x‖ ^ 2 := by
      calc
        |⟪x, H x⟫| ≤ ‖x‖ * ‖H x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * ((S / 2) * ‖x‖) := by
          exact mul_le_mul_of_nonneg_left
            ((H.le_opNorm x).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg x)))
            (norm_nonneg x)
        _ = _ := by ring
    rw [hMform]
    constructor
    · apply (le_div_iff₀ h2S).2
      linarith [(abs_le.mp hquad).1]
    · apply (div_le_iff₀ h2S).2
      linarith [(abs_le.mp hquad).2]
  have hMnorm : ‖M‖ ≤ 1 := by
    refine symmetric_norm_le hMsp (by norm_num) fun x => ?_
    obtain ⟨hl, hh⟩ := hMband x
    rw [abs_of_nonneg ((by positivity : 0 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2).trans hl)]
    linarith [sq_nonneg ‖x‖]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hMu : M u = μ • u := by
    rw [show M = shiftedOp S H from rfl, shiftedOp_apply, hHu, ← add_smul, smul_smul]
    congr 1
    unfold μ
    ring
  have hqu : ⟪u, M u⟫ = μ := by rw [hMu, real_inner_smul_right, huu, mul_one]
  have hμ : 1 / 4 ≤ μ ∧ μ ≤ 1 := by
    have h := hMband u
    rw [hqu, hu] at h
    constructor <;> linarith [h.1, h.2]
  have hμδ : 0 ≤ μ - δ := by linarith [hμ.1]
  have hMperp (x : V) (hx : ⟪x, u⟫ = 0) :
      ⟪x, M x⟫ ≤ (μ - δ) * ‖x‖ ^ 2 := by
    rw [hMform, div_le_iff₀ h2S]
    have hδeq : δ * (2 * S) = 1 / 2 := by
      unfold δ
      field_simp
      <;> ring
    have hμeq : μ * (2 * S) = S + ell := div_mul_cancel₀ _ h2S.ne'
    calc
      S * ‖x‖ ^ 2 + ⟪x, H x⟫ ≤ (S + ell - 1 / 2) * ‖x‖ ^ 2 := by
        linarith [hperp x hx, mul_le_mul_of_nonneg_right
          (show ell - 99 / 100 ≤ ell - 1 / 2 by linarith) (sq_nonneg ‖x‖)]
      _ = (μ - δ) * ‖x‖ ^ 2 * (2 * S) := by
        have hscale : (μ - δ) * (2 * S) = S + ell - 1 / 2 := by
          rw [sub_mul, hμeq, hδeq]
        rw [← hscale]
        ring
  have hOrth (x : V) (hx : ⟪x, u⟫ = 0) : ⟪M x, u⟫ = 0 := by
    rw [hMsp.apply_clm, hMu, real_inner_smul_right, hx, mul_zero]
  let R := M - μ • InnerProductSpace.rankOne ℝ u u
  have hRs : (R : V →ₗ[ℝ] V).IsSymmetric := by
    intro x y
    change ⟪M x - μ • (InnerProductSpace.rankOne ℝ u u) x, y⟫ =
      ⟪x, M y - μ • (InnerProductSpace.rankOne ℝ u u) y⟫
    simp only [InnerProductSpace.rankOne_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [show ⟪M x, y⟫ = ⟪x, M y⟫ from hMsp x y, real_inner_comm x u]
    ring
  have hRv (x : V) (hx : ⟪x, u⟫ = 0) : R x = M x := by
    change M x - μ • (InnerProductSpace.rankOne ℝ u u) x = M x
    rw [InnerProductSpace.rankOne_apply, real_inner_comm x u, hx, zero_smul, smul_zero,
      sub_zero]
  have hRu : R u = 0 := by
    change M u - μ • (InnerProductSpace.rankOne ℝ u u) u = 0
    rw [InnerProductSpace.rankOne_apply, huu, one_smul, hMu, sub_self]
  have splitOrth (x : V) :
      ⟪x - ⟪u, x⟫ • u, u⟫ = 0 ∧ ‖x - ⟪u, x⟫ • u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let b := ⟪u, x⟫
    refine ⟨?_, ?_⟩
    · rw [inner_sub_left, real_inner_smul_left, huu, mul_one, real_inner_comm u x, sub_self]
    · change ‖x - b • u‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, real_inner_smul_right,
        real_inner_comm u x]
      change ‖x‖ ^ 2 - 2 * (b * b) + b ^ 2 ≤ ‖x‖ ^ 2
      nlinarith [sq_nonneg b]
  have hRnorm : ‖R‖ ≤ μ - δ := by
    refine symmetric_norm_le hRs hμδ fun x => ?_
    let b := ⟪u, x⟫
    let v := x - b • u
    obtain ⟨hv, hvn⟩ : ⟪v, u⟫ = 0 ∧ ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := splitOrth x
    have hx : v + b • u = x := sub_add_cancel _ _
    have hRx : R x = M v := by
      rw [← hx, map_add, map_smul, hRu, smul_zero, add_zero, hRv v hv]
    have hMv : ⟪u, M v⟫ = 0 := by rw [real_inner_comm, hOrth v hv]
    rw [hRx]
    conv_lhs => rw [← hx, inner_add_left, real_inner_smul_left, hMv, mul_zero, add_zero]
    rw [abs_of_nonneg ((by positivity : 0 ≤ (1 / 4 : ℝ) * ‖v‖ ^ 2).trans (hMband v).1)]
    exact (hMperp v hv).trans (mul_le_mul_of_nonneg_left hvn hμδ)
  let a := ⟪u, q⟫
  let v := q - a • u
  have hv : ⟪v, u⟫ = 0 := (splitOrth q).1
  have hvn : ‖v‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
    exact (splitOrth q).2.trans ((pow_le_pow_left₀ (norm_nonneg _) hq 2))
  have hi (j : ℕ) : ⟪((M : V → V)^[j]) v, u⟫ = 0 ∧
      ‖((M : V → V)^[j]) v‖ ≤ (μ - δ) ^ j := by
    induction j with
    | zero => simpa using And.intro hv hvn
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hOrth _ ih.1, ?_⟩
      rw [← hRv _ ih.1, pow_succ']
      exact (R.le_opNorm _).trans
        (mul_le_mul hRnorm ih.2 (norm_nonneg _) hμδ)
  have hy (j : ℕ) : ((M : V → V)^[j]) q =
      (a * μ ^ j) • u + ((M : V → V)^[j]) v := by
    induction j with
    | zero =>
      change q = (a * μ ^ 0) • u + v
      simp only [pow_zero, mul_one, v]
      abel
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_add, map_smul, hMu, smul_smul,
        Function.iterate_succ_apply', pow_succ, mul_assoc]
  have hyn (j : ℕ) : ‖((M : V → V)^[j]) q‖ ≤ 1 := by
    induction j with
    | zero => simpa using hq
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (M.le_opNorm _).trans
        ((mul_le_mul hMnorm ih (norm_nonneg _) zero_le_one).trans_eq (by norm_num))
  refine ⟨μ, hμ.1, hμ.2, fun j => ⟨hyn j, ?_, ?_⟩⟩
  · change (1 / 4) * μ ^ j ≤ ‖((M : V → V)^[j]) q‖
    have hinner : ⟪u, ((M : V → V)^[j]) q⟫ = a * μ ^ j := by
      rw [hy, inner_add_right, real_inner_smul_right, huu, mul_one,
        real_inner_comm (((M : V → V)^[j]) v) u, (hi j).1, add_zero]
    have hinnerb := abs_real_inner_le_norm u (((M : V → V)^[j]) q)
    have hμj : 0 ≤ μ ^ j := pow_nonneg (by linarith [hμ.1]) _
    rw [hinner, abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ a) hμj),
      hu, one_mul] at hinnerb
    exact (mul_le_mul_of_nonneg_right ha hμj).trans hinnerb
  · change ‖((M : V → V)^[j]) q - (a * μ ^ j) • u‖ ≤ (μ - δ) ^ j
    rw [hy, add_sub_cancel_left]
    exact (hi j).2

/-- The shifted iterate stays in the unit ball and its normalization using the rational
upper-square-root bisection approximates the positively aligned top eigenvector. -/
theorem shiftedPower_accuracy (S k : ℕ) (hS : (2 : ℝ) ≤ S) {H : V →L[ℝ] V}
    (hHsym : (H : V →ₗ[ℝ] V).IsSymmetric) (hH : ‖H‖ ≤ (S : ℝ) / 2)
    {u q : V} (hgap : IsGappedTopEigvec H (99 / 100) u)
    (hq : ‖q‖ ≤ 1) (ha : 1 / 4 ≤ ⟪u, q⟫) :
    let y := ((shiftedOp (S : ℝ) H : V → V)^[chartIterations S k]) q
    ‖y‖ ≤ 1 ∧ ∀ s : ℚ, (s : ℝ) = ‖y‖ ^ 2 →
      let D : ℝ := (KSLocal.sqrtBisect s (chartSqrtSteps S k)).2
      0 < D ∧ ‖D⁻¹ • y‖ ≤ 1 ∧ ‖D⁻¹ • y - u‖ ≤ (1 / 2) ^ k := by
  obtain ⟨μ, hμ4, hμ1, hp⟩ := power_residual hS hHsym hH hgap hq ha
  let j := chartIterations S k
  let y := ((shiftedOp (S : ℝ) H : V → V)^[j]) q
  obtain ⟨hyn, hypos, hres0⟩ := hp j
  refine ⟨hyn, ?_⟩
  intro s hs
  let D : ℝ := (KSLocal.sqrtBisect s (chartSqrtSteps S k)).2
  have hs0 : 0 ≤ s := by
    exact_mod_cast (show 0 ≤ (s : ℝ) by rw [hs]; positivity)
  have hs1 : s ≤ 1 := by
    exact_mod_cast (show (s : ℝ) ≤ 1 by
      rw [hs]
      exact (pow_le_pow_left₀ (norm_nonneg _) hyn 2).trans_eq (by norm_num))
  obtain ⟨hD, hDs⟩ := KSLocal.sqrtBisect_upper s hs0 hs1 (chartSqrtSteps S k)
  rw [hs, Real.sqrt_sq (norm_nonneg y)] at hD hDs
  change ‖y‖ ≤ D at hD
  change D - ‖y‖ ≤ (1 / 2) ^ chartSqrtSteps S k at hDs
  have hμ0 : 0 < μ := by linarith
  have hD0 : 0 < D := (mul_pos (by norm_num) (pow_pos hμ0 _)).trans_le (hypos.trans hD)
  let τ : ℝ := (1 / 2) ^ (k + 4)
  let b : ℝ := ⟪u, q⟫ * μ ^ j
  have hb0 : 0 ≤ b := mul_nonneg (by linarith) (by positivity)
  have hbn : ‖b • u‖ = b := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0,
    hgap.1, mul_one]
  have hS0 : 0 < (S : ℝ) := by linarith
  let δ : ℝ := 1 / (4 * (S : ℝ))
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hbase0 : 0 ≤ μ - δ := by
    have hδ : δ ≤ 1 / 4 := by
      unfold δ
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  have hbase : μ - δ ≤ μ * (1 - δ) := by
    linarith [mul_le_mul_of_nonneg_right hμ1 hδ0]
  have hres : ‖y - b • u‖ ≤ μ ^ j * τ := by
    calc
      ‖y - b • u‖ ≤ (μ - δ) ^ j := hres0
      _ ≤ (μ * (1 - δ)) ^ j := pow_le_pow_left₀ hbase0 hbase _
      _ = μ ^ j * (1 - δ) ^ j := mul_pow _ _ _
      _ ≤ μ ^ j * τ := mul_le_mul_of_nonneg_left (chart_decay S hS k) (by positivity)
  have hprec : (1 / 2 : ℝ) ^ chartSqrtSteps S k ≤ μ ^ j * τ := by
    rw [chartSqrtSteps, Nat.add_assoc, pow_add, pow_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by norm_num; exact hμ4) _
  have hDb : |D - b| ≤ 2 * (μ ^ j * τ) := by
    have e : D - b = (D - ‖y‖) + (‖y‖ - b) := by ring
    have hbnd := abs_norm_sub_norm_le y (b • u)
    rw [hbn] at hbnd
    rw [e]
    calc
      |D - ‖y‖ + (‖y‖ - b)| ≤ |D - ‖y‖| + |‖y‖ - b| := abs_add_le _ _
      _ ≤ μ ^ j * τ + μ ^ j * τ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hD)]
        exact add_le_add (hDs.trans hprec) (hbnd.trans hres)
      _ = 2 * (μ ^ j * τ) := by ring
  have hyD : ‖y - D • u‖ ≤ 3 * (μ ^ j * τ) := by
    have e : y - D • u = (y - b • u) + (b - D) • u := by
      rw [sub_smul]
      abel
    rw [e]
    calc
      ‖(y - b • u) + (b - D) • u‖ ≤ ‖y - b • u‖ + ‖(b - D) • u‖ := norm_add_le _ _
      _ ≤ μ ^ j * τ + 2 * (μ ^ j * τ) := by
        rw [norm_smul, Real.norm_eq_abs, hgap.1, mul_one, abs_sub_comm b D]
        exact add_le_add hres hDb
      _ = 3 * (μ ^ j * τ) := by ring
  refine ⟨hD0, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD0.le),
      ← div_eq_inv_mul]
    exact (div_le_one hD0).2 hD
  · have e : D⁻¹ • y - u = D⁻¹ • (y - D • u) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hD0.ne', one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD0.le),
      ← div_eq_inv_mul]
    apply (div_le_iff₀ hD0).2
    refine hyD.trans ?_
    calc
      3 * (μ ^ j * τ) = (3 / 16) * ((1 / 2 : ℝ) ^ k * μ ^ j) := by
        unfold τ
        rw [pow_add]
        norm_num
        ring
      _ ≤ (1 / 4) * ((1 / 2 : ℝ) ^ k * μ ^ j) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 / 2 : ℝ) ^ k * ((1 / 4) * μ ^ j) := by ring
      _ ≤ (1 / 2 : ℝ) ^ k * D :=
        mul_le_mul_of_nonneg_left (hypos.trans hD) (by positivity)

end Power

/-- The chart approximation on the entire certified localization ball, with explicit public
iteration and precision parameters. The input (s) to the rational square-root evaluator is
the exact squared norm of the shifted iterate. -/
theorem componentOf_shiftedPower_accuracy
    (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ} (hn : P.n0 ≤ n)
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) {G : KSMain.Graph n} {lV lW : ℚ}
    (hG : CertifiedGraph P (Q G) (Xbar G) lV lW)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) {z : E (KSParams.sketchDim P.CT n)}
    (hz : z ∈ closedBall (componentOf P Q Xbar G T).c (componentOf P Q Xbar G T).ρ)
    (k : ℕ) :
    let S := chartShift n
    let H := KSEigen.adjointFamily (KSGlue.signSketchCLM T) z
    let q := KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r)
    let y := ((shiftedOp (S : ℝ) H : E n → E n)^[chartIterations S k]) q
    ‖y‖ ≤ 1 ∧ ∀ s : ℚ, (s : ℝ) = ‖y‖ ^ 2 →
      let D : ℝ := (KSLocal.sqrtBisect s (chartSqrtSteps S k)).2
      0 < D ∧ ‖D⁻¹ • y‖ ≤ 1 ∧
        ‖D⁻¹ • y - (componentOf P Q Xbar G T).u z‖ ≤ (1 / 2) ^ k := by
  obtain ⟨hq, ha, hz'⟩ := componentOf_anchor_alignment P hn Q Xbar hG hT hz
  apply shiftedPower_accuracy (chartShift n) k
  · exact_mod_cast (show 2 ≤ chartShift n by unfold chartShift; omega)
  · exact adjointFamily_symmetric _ _
  · refine (signSketch_adjoint_norm_le T hz').trans ?_
    unfold chartShift
    push_cast
    linarith
  · exact componentOf_gapped P hn Q Xbar hG hT z hz
  · exact hq
  · rw [real_inner_comm]
    exact ha

end

end PurePrivacy1694.KST81.A27
