import Solutions.KSA28CertificateBound
import Solutions.KSLogIntegral
import Solutions.KSRunWalk

set_option autoImplicit false

/-! Rational clamping bounds for the log-integral in Lemma A.28. -/

namespace PurePrivacy1694.KST81.A28

open KSA37 KSField KSLogInt MeasureTheory Metric PolyComputable

variable {d γ ε : ℝ}

/-- The Gaussian normalization in (A.36), written in a form with an exact logarithm. -/
noncomputable def a28Cσ (pub : A37Public d γ ε) (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) / 2 * Real.log ((n : ℝ) / (2 * Real.pi * (pub.prm.σ : ℝ) ^ 2)))

theorem a28Cσ_pos (pub : A37Public d γ ε) (n : ℕ) : 0 < a28Cσ pub n := Real.exp_pos _

theorem a28Cσ_log (pub : A37Public d γ ε) (n : ℕ) :
    Real.log (a28Cσ pub n) =
      (n : ℝ) / 2 * Real.log ((n : ℝ) / (2 * Real.pi * (pub.prm.σ : ℝ) ^ 2)) :=
  Real.log_exp _

private theorem a28Cσ_log_bound (pub : A37Public d γ ε) {n : ℕ} (hn : 0 < n) :
    |Real.log (a28Cσ pub n)| ≤ (n : ℝ) * (n + 8 * (pub.prm.σ : ℝ) ^ 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ : (1 : ℝ) ≤ pub.prm.σ := by exact_mod_cast pub.prm.one_le_σ
  have hden : (1 : ℝ) ≤ 2 * Real.pi * (pub.prm.σ : ℝ) ^ 2 := by
    calc
      (1 : ℝ) ≤ 2 * Real.pi * 1 := by linarith [Real.pi_gt_three]
      _ ≤ 2 * Real.pi * (pub.prm.σ : ℝ) ^ 2 := by
        gcongr
        nlinarith
  let x := (n : ℝ) / (2 * Real.pi * (pub.prm.σ : ℝ) ^ 2)
  have hx : 0 < x := div_pos hnR (zero_lt_one.trans_le hden)
  have hxup : x ≤ n := (div_le_iff₀ (zero_lt_one.trans_le hden)).2
    (le_mul_of_one_le_right hnR.le hden)
  have hxinv : x⁻¹ ≤ 8 * (pub.prm.σ : ℝ) ^ 2 := by
    dsimp [x]
    rw [inv_div]
    apply (div_le_iff₀ hnR).2
    calc
      2 * Real.pi * (pub.prm.σ : ℝ) ^ 2 ≤ 8 * (pub.prm.σ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (sq_nonneg _)
      _ ≤ 8 * (pub.prm.σ : ℝ) ^ 2 * n := le_mul_of_one_le_right (by positivity) hn1
  have hlog : |Real.log x| ≤ (n : ℝ) + 8 * (pub.prm.σ : ℝ) ^ 2 := by
    rw [abs_le]
    have hlo := Real.one_sub_inv_le_log_of_pos hx
    have hhi := Real.log_le_sub_one_of_pos hx
    constructor <;> linarith [sq_nonneg (pub.prm.σ : ℝ)]
  rw [a28Cσ_log, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) / 2 by positivity)]
  change (n : ℝ) / 2 * |Real.log x| ≤ n * (n + 8 * (pub.prm.σ : ℝ) ^ 2)
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

section Ball

variable {m : ℕ}

private def coordCube (c : Cited.E m) (r : ℝ) : Set (Cited.E m) :=
  {x | ∀ i, |x i - c i| ≤ r}

private theorem coordCube_volume (c : Cited.E m) {r : ℝ} (hr : 0 ≤ r) :
    volume (coordCube c r) = ENNReal.ofReal ((2 * r) ^ m) := by
  have hset : coordCube c r = WithLp.ofLp ⁻¹'
      (Set.Icc (fun i => c i - r) (fun i => c i + r) : Set (Fin m → ℝ)) := by
    ext x
    change (∀ i, |x i - c i| ≤ r) ↔ (∀ i, c i - r ≤ x i) ∧ (∀ i, x i ≤ c i + r)
    simp only [abs_le, ← forall_and]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [hset, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [show ∀ i, c i + r - (c i - r) = 2 * r by intro i; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

private theorem closedBall_volume_cube_bounds (c : Cited.E m) {r : ℝ} (hr : 0 < r) :
    (2 * (r / ((m : ℝ) + 1))) ^ m ≤ volume.real (closedBall c r) ∧
      volume.real (closedBall c r) ≤ (2 * r) ^ m := by
  let t := r / ((m : ℝ) + 1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hlow : coordCube c t ⊆ closedBall c r := by
    intro x hx
    change ∀ i, |x i - c i| ≤ t at hx
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr.le,
      EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i, ((x - c) i) ^ 2 ≤ ∑ _i : Fin m, t ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        change (x i - c i) ^ 2 ≤ t ^ 2
        exact sq_le_sq.mpr (by rw [abs_of_nonneg ht]; exact hx i)
      _ = (m : ℝ) * t ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ((m : ℝ) + 1) ^ 2 * t ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (sq_nonneg _)
      _ = r ^ 2 := by
        dsimp [t]
        field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
  have hupp : closedBall c r ⊆ coordCube c r := by
    intro x hx i
    rw [mem_closedBall, dist_eq_norm] at hx
    have hi := (PiLp.norm_apply_le (x - c) i).trans hx
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using hi
  have hlo := measureReal_mono (μ := volume) hlow measure_closedBall_lt_top.ne
  have htop : volume (coordCube c r) ≠ ⊤ := by rw [coordCube_volume c hr.le]; exact ENNReal.ofReal_ne_top
  have hhi := measureReal_mono (μ := volume) hupp htop
  rw [measureReal_def, coordCube_volume c ht, ENNReal.toReal_ofReal (by positivity)] at hlo
  rw [measureReal_def, measureReal_def, coordCube_volume c hr.le,
    ENNReal.toReal_ofReal (by positivity)] at hhi
  exact ⟨hlo, hhi⟩

private theorem log_ball_bound (c : Cited.E m) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    0 < volume.real (closedBall c (r / 2)) ∧
      |Real.log (volume.real (closedBall c (r / 2)))| ≤ (m : ℝ) * (m + 1) / r := by
  let V := volume.real (closedBall c (r / 2))
  let t := r / ((m : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have h := closedBall_volume_cube_bounds c (show 0 < r / 2 by positivity)
  have hlo : t ^ m ≤ V := by
    dsimp only [t, V]
    convert h.1 using 2
    ring
  have hhi : V ≤ r ^ m := by
    simpa only [show 2 * (r / 2) = r by ring] using h.2
  have hV : 0 < V := (pow_pos ht _).trans_le hlo
  have hlogHi : Real.log V ≤ 0 := Real.log_nonpos hV.le (hhi.trans (pow_le_one₀ hr.le hr1))
  have hlogLo := Real.log_le_log (pow_pos ht m) hlo
  rw [Real.log_pow] at hlogLo
  have hlogt := Real.one_sub_inv_le_log_of_pos ht
  have hlogt' := mul_le_mul_of_nonneg_left hlogt (Nat.cast_nonneg (α := ℝ) m)
  change (m : ℝ) * (1 - (r / (m + 1))⁻¹) ≤ _ at hlogt'
  rw [inv_div, mul_sub, mul_one, ← mul_div_assoc] at hlogt'
  refine ⟨hV, ?_⟩
  change |Real.log V| ≤ _
  rw [abs_of_nonpos hlogHi]
  linarith [Nat.cast_nonneg (α := ℝ) m]

end Ball

/-- A bound on the magnitude of the exponent in the component integral. -/
def a28ExponentBound (pub : A37Public d γ ε) (B n : ℕ) : ℚ :=
  (n : ℚ) * (pub.prm.β * a28ScoreBound pub B n +
    ((pub.prm.R : ℚ) + 2) ^ 2 / (2 * pub.prm.σ ^ 2))

/-- The rational clamping interval is symmetric about zero. -/
def a28Wout (pub : A37Public d γ ε) (B n : ℕ) : ℚ :=
  let M := 4 * (pub.prm.CT : ℚ) * n
  a28ExponentBound pub B n + M * (M + 1) / pub.prm.r + (n : ℚ) * (n + 8 * pub.prm.σ ^ 2)

theorem a28ExponentBound_nonneg (pub : A37Public d γ ε) (B n : ℕ) :
    0 ≤ a28ExponentBound pub B n := by
  unfold a28ExponentBound a28ScoreBound
  have hβ := pub.prm.β_pos
  have hη := pub.prm.η_pos
  have hw := zero_le_one.trans pub.prm.one_le_w
  have ha := pub.prm.a_pos
  positivity

theorem a28Wout_nonneg (pub : A37Public d γ ε) (B n : ℕ) : 0 ≤ a28Wout pub B n := by
  unfold a28Wout
  have hE := a28ExponentBound_nonneg pub B n
  have hr := pub.prm.r_pos
  positivity

/-- The exact target to be estimated lies inside the public clamping interval. -/
theorem abs_logJOf_le_a28Wout (pub : A37Public d γ ε) (B : ℕ) {n : ℕ}
    (hn : 0 < n) (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ)
    (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (hB : ∀ i j, |pub.certificate n G i j| ≤ (B : ℝ))
    (hD : (componentOf pub.prm (pub.certificate n) Xbar G T).Valid pub.prm.β pub.prm.σ pub.prm.R)
    (hball : ∀ z ∈ closedBall (componentOf pub.prm (pub.certificate n) Xbar G T).c
      (componentOf pub.prm (pub.certificate n) Xbar G T).ρ, ‖z‖ ≤ (n : ℝ) + 1)
    (y : Cited.E n) (hy : ‖y‖ ≤ (pub.prm.R : ℝ) + 1) :
    |logJOf pub.prm.β pub.prm.σ (a28Cσ pub n)
      (componentOf pub.prm (pub.certificate n) Xbar) G T y| ≤ (a28Wout pub B n : ℝ) := by
  let D := componentOf pub.prm (pub.certificate n) Xbar G T
  let E := (a28ExponentBound pub B n : ℝ)
  let m := KSParams.sketchDim pub.prm.CT n
  let V := volume.real (closedBall D.c D.ρ)
  have hβ : (0 : ℝ) ≤ pub.prm.β := by exact_mod_cast pub.prm.β_pos.le
  have hr0 : (0 : ℝ) < pub.prm.r := by exact_mod_cast pub.prm.r_pos
  have hr1 : (pub.prm.r : ℝ) ≤ 1 := by
    exact_mod_cast pub.prm.r_le.trans (by norm_num : (1 / 4000 : ℚ) ≤ 1)
  have hR : (0 : ℝ) ≤ (pub.prm.R : ℝ) + 2 := by positivity
  obtain ⟨hVpos, hVlog⟩ := log_ball_bound D.c hr0 hr1
  change 0 < V at hVpos
  change |Real.log V| ≤ (m : ℝ) * (m + 1) / pub.prm.r at hVlog
  have hg : ∀ z ∈ closedBall D.c D.ρ,
      0 ≤ gY pub.prm.β pub.prm.σ n E D.F D.u y z ∧
        gY pub.prm.β pub.prm.σ n E D.F D.u y z ≤ 2 * E := by
    intro z hz
    have hF := abs_componentOf_F_le pub B hn Xbar G T hB z (hball z hz)
    change |D.F z| ≤ _ at hF
    have hu := hD.unit z hz
    have hd : ‖y - D.u z‖ ≤ (pub.prm.R : ℝ) + 2 := (norm_sub_le _ _).trans (by linarith)
    have hd2 : ‖y - D.u z‖ ^ 2 ≤ ((pub.prm.R : ℝ) + 2) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) hR |>.2 hd
    have hpsi : |(n : ℝ) * KSLogConcave.psi pub.prm.β pub.prm.σ D.F D.u (z, y)| ≤ E := by
      rw [KSLogConcave.psi, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      dsimp [E, a28ExponentBound]
      push_cast
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Nat.cast_nonneg n)
      rw [abs_mul, abs_of_nonneg hβ, abs_of_nonneg (show
        0 ≤ ‖y - D.u z‖ ^ 2 / (2 * (pub.prm.σ : ℝ) ^ 2) by positivity)]
      exact add_le_add (mul_le_mul_of_nonneg_left hF hβ) (div_le_div_of_nonneg_right hd2 (by positivity))
    rw [gY]
    exact ⟨sub_nonneg.mpr (abs_le.mp hpsi).2, by linarith [(abs_le.mp hpsi).1]⟩
  have hJ := J_bounds y hD.contF (hD.contDiff.continuousOn.mono hD.ball_sub) hg
  change Real.exp (E - 2 * E) * V ≤ D.J pub.prm.β pub.prm.σ y ∧
    D.J pub.prm.β pub.prm.σ y ≤ Real.exp E * V at hJ
  have hJpos : 0 < D.J pub.prm.β pub.prm.σ y :=
    (mul_pos (Real.exp_pos _) hVpos).trans_le hJ.1
  have hlogLo := Real.log_le_log (mul_pos (Real.exp_pos _) hVpos) hJ.1
  have hlogHi := Real.log_le_log hJpos hJ.2
  rw [Real.log_mul (Real.exp_pos _).ne' hVpos.ne', Real.log_exp] at hlogLo hlogHi
  have hJlog : |Real.log (D.J pub.prm.β pub.prm.σ y)| ≤
      E + (m : ℝ) * (m + 1) / pub.prm.r := by
    rw [abs_le]
    rcases abs_le.mp hVlog with ⟨hlo, hhi⟩
    constructor <;> linarith
  let M := 4 * (pub.prm.CT : ℝ) * n
  have hM : (m : ℝ) ≤ M := by dsimp [M, m]; exact_mod_cast pub.prm.sketchDim_le' n
  have hm : (m : ℝ) * (m + 1) / pub.prm.r ≤ M * (M + 1) / pub.prm.r := by
    gcongr
  change |Real.log (a28Cσ pub n * D.J pub.prm.β pub.prm.σ y)| ≤ _
  rw [Real.log_mul (a28Cσ_pos pub n).ne' hJpos.ne']
  have hCσlog := a28Cσ_log_bound pub hn
  calc
    _ ≤ |Real.log (a28Cσ pub n)| + |Real.log (D.J pub.prm.β pub.prm.σ y)| := abs_add_le _ _
    _ ≤ (n : ℝ) * (n + 8 * (pub.prm.σ : ℝ) ^ 2) + (E + M * (M + 1) / pub.prm.r) :=
      add_le_add hCσlog (hJlog.trans (add_le_add (le_refl E) hm))
    _ = (a28Wout pub B n : ℝ) := by dsimp [a28Wout, E, M]; push_cast; ring

private abbrev WoutPC (f : ℕ → ℚ) := PolyComputable unaryCodec ratCodec f

private theorem wout_n : WoutPC (fun n => (n : ℚ)) := pc_runNatRat.comp pc_unaryToNat

private theorem wout_add {f g : ℕ → ℚ} (hf : WoutPC f) (hg : WoutPC g) :
    WoutPC (fun n => f n + g n) := ratArithContract.add.comp (hf.pair hg)

private theorem wout_mul {f g : ℕ → ℚ} (hf : WoutPC f) (hg : WoutPC g) :
    WoutPC (fun n => f n * g n) := ratArithContract.mul.comp (hf.pair hg)

private theorem wout_div {f : ℕ → ℚ} (hf : WoutPC f) (q : ℚ) :
    WoutPC (fun n => f n / q) := ratArithContract.div.comp (hf.pair (const q))

private theorem wout_sq {f : ℕ → ℚ} (hf : WoutPC f) : WoutPC (fun n => f n ^ 2) :=
  (wout_mul hf hf).congr (fun n => (pow_two (f n)).symm)

theorem pc_a28ScoreBound (pub : A37Public d γ ε) (B : ℕ) :
    PolyComputable unaryCodec ratCodec (a28ScoreBound pub B) :=
  wout_add
    (wout_add (wout_add (wout_mul (wout_sq wout_n) (const (B : ℚ)))
      (wout_div (wout_mul (const pub.η) wout_n) 4))
      (wout_mul (const pub.prm.w)
        (wout_sq (wout_add (wout_mul (const 2) wout_n) (const 1)))))
    (wout_mul (const pub.prm.a) (wout_sq (wout_add wout_n (const 1))))

theorem pc_a28ExponentBound (pub : A37Public d γ ε) (B : ℕ) :
    PolyComputable unaryCodec ratCodec (a28ExponentBound pub B) :=
  wout_mul wout_n (wout_add (wout_mul (const pub.prm.β) (pc_a28ScoreBound pub B))
    (const (((pub.prm.R : ℚ) + 2) ^ 2 / (2 * pub.prm.σ ^ 2))))

theorem pc_a28Wout (pub : A37Public d γ ε) (B : ℕ) :
    PolyComputable unaryCodec ratCodec (a28Wout pub B) := by
  have hM : WoutPC (fun n => 4 * (pub.prm.CT : ℚ) * n) :=
    wout_mul (const (4 * (pub.prm.CT : ℚ))) wout_n
  exact wout_add (wout_add (pc_a28ExponentBound pub B)
    (wout_div (wout_mul hM (wout_add hM (const 1))) pub.prm.r))
    (wout_mul wout_n (wout_add wout_n (const (8 * (pub.prm.σ : ℚ) ^ 2))))

end PurePrivacy1694.KST81.A28
