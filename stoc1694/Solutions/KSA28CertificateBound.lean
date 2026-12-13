import Solutions.KSTheorem81
import Solutions.KSCertificate

set_option autoImplicit false

/-! Uniform magnitude bounds for the concrete certificate used by the A.28 oracle. -/

namespace PurePrivacy1694.KST81.A28

open KSA37 KSCert
open KSMain (filteredBetheHessian retainedDegrees truncAdjMatrix walkMatrix)
open scoped BigOperators

private theorem entry_le_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ∑ k, |M i k| :=
  Finset.single_le_sum (f := fun k => |M i k|)
    (fun k _ => abs_nonneg (M i k)) (Finset.mem_univ j)

/-- A common denominator for all entries of the filtered Hessian at fixed rational `t`. -/
private theorem hessian_scaled_integer (B : ℕ) (t : ℚ) {n : ℕ}
    (G : KSMain.Graph n) (i j : Fin n) :
    ∃ a : ℤ, (t.den : ℝ) ^ 2 * filteredBetheHessian B (t : ℝ) G i j = (a : ℝ) := by
  let A : ℤ := if KSMain.truncAdj B G i j then 1 else 0
  let D : ℤ := if i = j then if KSMain.degree G i ≤ B then (KSMain.degree G i : ℤ) else 0 else 0
  let U : ℤ := if i = j then 1 else 0
  have hA : (A : ℝ) = truncAdjMatrix B G i j := by
    by_cases h : KSMain.truncAdj B G i j <;> simp [A, truncAdjMatrix, h]
  have hD : (D : ℝ) = retainedDegrees B G i j := by
    by_cases hij : i = j
    · subst j
      by_cases h : KSMain.degree G i ≤ B <;> simp [D, retainedDegrees, h]
    · simp [D, retainedDegrees, hij]
  have hU : (U : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    by_cases h : i = j <;> simp [U, Matrix.one_apply, h]
  refine ⟨(t.den : ℤ) * t.num * A - (t.den : ℤ) ^ 2 * U - t.num ^ 2 * (D - U), ?_⟩
  simp only [filteredBetheHessian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    ← hA, ← hD, ← hU]
  push_cast
  rw [Rat.cast_def]
  have hden : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  field_simp

private theorem hessian_total_scaled_integer (B : ℕ) (t : ℚ) {n : ℕ} (G : KSMain.Graph n) :
    ∃ a : ℤ, (t.den : ℝ) ^ 2 * total (filteredBetheHessian B (t : ℝ) G) = (a : ℝ) := by
  classical
  choose a ha using hessian_scaled_integer B t G
  refine ⟨∑ i, ∑ j, a i j, ?_⟩
  simp only [total, Finset.mul_sum, Int.cast_sum, ha]

private theorem certDen_zero_eq (B : ℕ) (t K₀ : ℝ) {n : ℕ} (G : KSMain.Graph n) :
    certDen B 0 t K₀ G = max 0 (total (filteredBetheHessian B t G)) := by
  simp [certDen, certForm_eq, certN]

private theorem certDen_zero_cases (B : ℕ) (t : ℚ) (K₀ : ℝ) {n : ℕ} (G : KSMain.Graph n) :
    certDen B 0 (t : ℝ) K₀ G = 0 ∨
      0 < certDen B 0 (t : ℝ) K₀ G ∧
        1 ≤ (t.den : ℝ) ^ 2 * certDen B 0 (t : ℝ) K₀ G := by
  rw [certDen_zero_eq]
  by_cases h : 0 < total (filteredBetheHessian B (t : ℝ) G)
  · rw [max_eq_right h.le]
    refine Or.inr ⟨h, ?_⟩
    obtain ⟨a, ha⟩ := hessian_total_scaled_integer B t G
    have hden : (0 : ℝ) < t.den := by exact_mod_cast t.den_pos
    have hR : (0 : ℝ) < (a : ℝ) := by rw [← ha]; positivity
    have hZ : (0 : ℤ) < a := by exact_mod_cast hR
    have ha1 : (1 : ℤ) ≤ a := by omega
    rw [ha]
    exact_mod_cast ha1
  · exact Or.inl (max_eq_left (le_of_not_gt h))

private theorem certQ_zero_bound (B ℓ : ℕ) (t s₀ : ℚ) :
    ∃ C : ℝ, ∀ n (G : KSMain.Graph n) (i j : Fin n),
      |certQ B ℓ 0 (t : ℝ) (certK₀ B (t : ℝ)) (s₀ : ℝ) G i j| ≤ C := by
  let K₀ := certK₀ B (t : ℝ)
  let CW : ℝ := (B : ℝ) ^ ℓ
  let CF : ℝ := CW * K₀
  let CP : ℝ := CF * CW
  let CQ : ℝ := CF ^ 2 * (t.den : ℝ) ^ 2
  refine ⟨CP + CQ + |(s₀ : ℝ)|, ?_⟩
  intro n G i j
  have hW := walkMatrix_localBounds (n := n) B ℓ (truncAdjMatrix_localBounds B)
  have hH := filteredBetheHessian_localBounds (n := n) B (t : ℝ)
  have hF := hW.mul hH
  have hP := hF.mul hW
  have hfi (u : Fin n) : |certVec B ℓ 0 (t : ℝ) K₀ G u| ≤ CF := by
    rw [certVec_eq]
    simpa [certF, CF, CW, K₀, certK₀] using abs_rowSums_le (hF.row G) u
  let M := walkMatrix B ℓ G * filteredBetheHessian B (t : ℝ) G * walkMatrix B ℓ G
  have hm : |M i j| ≤ CP := (entry_le_row M i j).trans (hP.row G i)
  let V := certVec B ℓ 0 (t : ℝ) K₀ G
  let μ := certDen B 0 (t : ℝ) K₀ G
  let R := rankOneQuot V μ
  have hr : |R i j| ≤ CQ := by
    rcases certDen_zero_cases B t K₀ G with h0 | ⟨hμ, hscaled⟩
    · change |V i * V j / μ| ≤ CQ
      rw [show μ = 0 from h0, div_zero, abs_zero]
      unfold CQ
      positivity
    · change |V i * V j / μ| ≤ CQ
      rw [abs_div, abs_mul, abs_of_pos (show 0 < μ from hμ), div_le_iff₀ hμ]
      have hCF : 0 ≤ CF := (abs_nonneg _).trans (hfi i)
      calc
        |V i| * |V j| ≤ CF * CF := mul_le_mul (hfi i) (hfi j) (abs_nonneg _) hCF
        _ = CF ^ 2 := (pow_two CF).symm
        _ ≤ CQ * μ := by
          simpa only [CQ, ← mul_assoc, mul_one] using
            mul_le_mul_of_nonneg_left hscaled (sq_nonneg CF)
  let S : Matrix (Fin n) (Fin n) ℝ := (s₀ : ℝ) • 1
  have hs : |S i j| ≤ |(s₀ : ℝ)| := by
    by_cases h : i = j <;> simp [S, Matrix.smul_apply, h]
  change |M i j - R i j - S i j| ≤ CP + CQ + |(s₀ : ℝ)|
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hm hr)) hs)

/-- A bound on every entry of the concrete certificate, uniform in the graph size. -/
theorem certificate_entry_bound {d γ ε : ℝ} (pub : A37Public d γ ε) :
    ∃ B : ℕ, ∀ n (G : KSMain.Graph n) (i j : Fin n), |pub.certificate n G i j| ≤ (B : ℝ) := by
  by_cases hk : pub.k = 0
  · obtain ⟨C, hC⟩ := certQ_zero_bound pub.B pub.ℓ pub.t pub.s₀
    obtain ⟨B, hB⟩ := exists_nat_gt C
    refine ⟨B, fun n G i j => ?_⟩
    unfold A37Public.certificate
    rw [hk]
    exact (hC n G i j).trans hB.le
  · obtain ⟨C, _, hC⟩ := certQ_bounds pub.B pub.ℓ pub.k (pub.t : ℝ)
      (certK₀ pub.B (pub.t : ℝ)) (pub.s₀ : ℝ)
      (certK₀_pos pub.B (pub.t : ℝ)) (Nat.one_le_iff_ne_zero.mpr hk)
    obtain ⟨B, hB⟩ := exists_nat_gt C
    refine ⟨B, fun n G i j => ?_⟩
    exact (entry_le_row (pub.certificate n G) i j).trans ((hC n).row G i |>.trans hB.le)

section Score

open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry KS1694SDPExistence
open KS1694RIP (flat)

/-- Every sign sketch has norm at most `n` on the Frobenius unit ball. -/
theorem signSketch_flat_norm_le {n m : ℕ}
    (T : Fin m → Fin n → Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : ‖flat X‖ ^ 2 ≤ 1) :
    ‖KSGlue.signSketchCLM T (flat X)‖ ≤ (n : ℝ) := by
  have hnorm : ‖KSGlue.signSketchCLM T (flat X)‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [KSGlue.norm_sq_signSketchCLM_flat]
    by_cases hm : m = 0
    · subst m
      simp
    have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [KSGlue.norm_sq_flat] at hX
    have hsign (b : Bool) : (KSMain.sign b) ^ 2 = 1 := by
      cases b <;> norm_num [KSMain.sign]
    have hsum (k : Fin m) :
        (∑ i, ∑ j, KSMain.sign (T k i j) * X i j) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
        (fun p => KSMain.sign (T k p.1 p.2)) (fun p => X p.1 p.2)
      simp only [← Finset.univ_product_univ, Finset.sum_product, hsign, Finset.sum_const,
        Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_mul] at hc
      have hc' : (∑ i, ∑ j, KSMain.sign (T k i j) * X i j) ^ 2 ≤
          (n : ℝ) ^ 2 * ∑ i, ∑ j, (X i j) ^ 2 := by
        simpa only [pow_two] using hc
      exact hc'.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hX (sq_nonneg (n : ℝ)))
    have hcoord (k : Fin m) :
        (KSMain.signSketch T X k) ^ 2 ≤ (n : ℝ) ^ 2 / m := by
      rw [KSMain.signSketch, mul_pow, inv_pow, Real.sq_sqrt hmR.le]
      rw [div_eq_mul_inv, mul_comm ((n : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left (hsum k) (inv_nonneg.mpr hmR.le)
    calc
      ∑ k, (KSMain.signSketch T X k) ^ 2 ≤ ∑ _k : Fin m, (n : ℝ) ^ 2 / m :=
        Finset.sum_le_sum fun k _ => hcoord k
      _ = (n : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_div_assoc, mul_comm (m : ℝ), mul_div_cancel_right₀ _ hmR.ne']
  exact (le_abs_self _).trans
    ((sq_le_sq.mp hnorm).trans_eq (abs_of_nonneg (Nat.cast_nonneg n)))

/-- The residual sketch bound for any feasible trace-one PSD matrix. -/
theorem signSketch_traceOnePSD_norm_le {n m : ℕ}
    (T : Fin m → Fin n → Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X ∈ traceOnePSD) :
    ‖KSGlue.signSketchCLM T (flat X)‖ ≤ (n : ℝ) :=
  signSketch_flat_norm_le T X (KS1694Direction.psd_frobenius_sq_le_one X hX.1 hX.2)

/-- The rational bound on the absolute latent score for `‖z‖ ≤ n+1`. -/
def a28ScoreBound {d γ ε : ℝ} (pub : A37Public d γ ε) (B n : ℕ) : ℚ :=
  (n : ℚ) ^ 2 * B + pub.η * n / 4 + pub.prm.w * (2 * n + 1) ^ 2 +
    pub.prm.a * (n + 1) ^ 2

/-- The score magnitude bound is valid for all sketches. -/
theorem abs_latentScore_le {d γ ε : ℝ} (pub : A37Public d γ ε) (B : ℕ) {n : ℕ}
    (hn : 0 < n) (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (hB : ∀ i j, |pub.certificate n G i j| ≤ (B : ℝ))
    (z : Cited.E (KSParams.sketchDim pub.prm.CT n)) (hz : ‖z‖ ≤ (n : ℝ) + 1) :
    |KS1694Latent.latentScore (KSGlue.signSketchCLM T)
        (pub.prm.Γ : ℝ) (pub.η : ℝ) (pub.prm.a : ℝ) (pub.prm.w : ℝ)
        (pub.certificate n G) z| ≤ (a28ScoreBound pub B n : ℝ) := by
  let A := KSGlue.signSketchCLM T
  let Q := pub.certificate n G
  have hΓ : (1 : ℝ) ≤ pub.prm.Γ := by
    have h : (1 : ℚ) ≤ pub.prm.Γ := le_trans (by norm_num) pub.prm.Γ_ge_two
    exact_mod_cast h
  have hne : (feasibleSet (pub.prm.Γ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty :=
    ⟨KS1694ActualUsefulGraph.barycenter n, KS1694ActualUsefulGraph.barycenter_feasible hn hΓ⟩
  obtain ⟨X, hX, hFX⟩ := (KS1694Latent.latentScore_isGreatest A (pub.prm.Γ : ℝ)
    (pub.η : ℝ) (pub.prm.a : ℝ) (pub.prm.w : ℝ) Q hne z).1
  have htrace : X ∈ traceOnePSD := ⟨hX.1, hX.2.1⟩
  have hp (i j : Fin n) : |Q i j * X i j| ≤ (B : ℝ) := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul (hB i j) (traceOnePSD_entry_bound X htrace i j)
      (abs_nonneg (X i j)) (Nat.cast_nonneg B)
  have hpair : |matrixPairing Q X| ≤ (n : ℝ) ^ 2 * B := by
    unfold matrixPairing
    calc
      |∑ i, ∑ j, Q i j * X i j| ≤ ∑ i, |∑ j, Q i j * X i j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |Q i j * X i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (B : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
      _ = (n : ℝ) ^ 2 * B := by simp [nsmul_eq_mul, pow_two, mul_assoc]
  have hdiag : ∑ i, (X i i) ^ 2 ≤ 1 := by
    have hFrob := KS1694Direction.psd_frobenius_sq_le_one X hX.1 hX.2.1
    rw [KSGlue.norm_sq_flat] at hFrob
    exact (Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => (X i j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hFrob
  have hη : (0 : ℝ) ≤ pub.η := by exact_mod_cast pub.prm.η_pos.le
  have hw : (0 : ℝ) ≤ pub.prm.w := by
    exact_mod_cast (show (0 : ℚ) ≤ pub.prm.w from zero_le_one.trans pub.prm.one_le_w)
  have ha : (0 : ℝ) ≤ pub.prm.a := by exact_mod_cast pub.prm.a_pos.le
  have hpen : |(pub.η : ℝ) * n / 4 * ∑ i, (X i i) ^ 2| ≤ (pub.η : ℝ) * n / 4 := by
    rw [abs_of_nonneg (by positivity)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiag (by positivity)
  have hres : ‖A (flat X) - z‖ ≤ 2 * (n : ℝ) + 1 := by
    have hA := signSketch_traceOnePSD_norm_le T X htrace
    exact (norm_sub_le _ _).trans (by dsimp [A]; linarith)
  have hresSq : ‖A (flat X) - z‖ ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
    gcongr
  have hzSq : ‖z‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
    gcongr
  have hres' : |(pub.prm.w : ℝ) * ‖A (flat X) - z‖ ^ 2| ≤
      (pub.prm.w : ℝ) * (2 * (n : ℝ) + 1) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hresSq hw
  have hz' : |(pub.prm.a : ℝ) * ‖z‖ ^ 2| ≤ (pub.prm.a : ℝ) * ((n : ℝ) + 1) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hzSq ha
  change |KS1694Latent.latentScore A _ _ _ _ Q z| ≤ _
  rw [← hFX]
  unfold KS1694Latent.latentObjective penalizedScore a28ScoreBound
  push_cast
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hpair hpen)) hres')) hz')

/-- The score component used by the contract obeys the same rational bound. -/
theorem abs_componentOf_F_le {d γ ε : ℝ} (pub : A37Public d γ ε) (B : ℕ) {n : ℕ}
    (hn : 0 < n) (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ)
    (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (hB : ∀ i j, |pub.certificate n G i j| ≤ (B : ℝ))
    (z : Cited.E (KSParams.sketchDim pub.prm.CT n)) (hz : ‖z‖ ≤ (n : ℝ) + 1) :
    |(KSField.componentOf pub.prm (pub.certificate n) Xbar G T).F z| ≤
      (a28ScoreBound pub B n : ℝ) :=
  abs_latentScore_le pub B hn G T hB z hz

end Score

end PurePrivacy1694.KST81.A28
