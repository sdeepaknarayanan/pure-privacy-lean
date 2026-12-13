module

public import ListDecoding.Cited
public import ListDecoding.Rounding
public import SumOfSquares.Toolkit.Nonnegativity.Quadratic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace ListDecoding

private theorem secondMomentCertificate {m d : ℕ} (X : Data m d) (I : Finset (Fin m))
    (μ : Vec d) (b : ℝ)
    (h : ∀ v : Vec d, (∑ i ∈ I, ⟪v, X i - μ⟫ ^ 2) / I.card ≤ b * ‖v‖ ^ 2) :
    MomentBound X I μ 2 b := by
  let p := MvPolynomial.C b * normPower d 2 - empiricalMoment X I μ 2
  have dirDeg (x : Vec d) : (direction x).totalDegree ≤ 1 := by
    unfold direction
    exact MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      (MvPolynomial.totalDegree_C_mul_le _ _).trans (MvPolynomial.totalDegree_X i).le
  have normDeg : (normPower d 2).totalDegree ≤ 2 := by
    simp only [normPower, show 2 / 2 = 1 by decide, pow_one]
    exact MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X_pow i 2).le
  have sampleDeg : (empiricalMoment X I μ 2).totalDegree ≤ 2 := by
    unfold empiricalMoment
    exact (MvPolynomial.totalDegree_C_mul_le _ _).trans
      (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
        MvPolynomial.totalDegree_pow_le_of_le _ (dirDeg _))
  have hp : p.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_C_mul_le _ _).trans normDeg) sampleDeg)
  have hpos (v : Fin d → ℝ) : 0 ≤ MvPolynomial.eval v p := by
    let w : Vec d := WithLp.toLp 2 v
    change 0 ≤ MvPolynomial.eval (fun j ↦ w j) p
    have hw := h w
    rw [EuclideanSpace.real_norm_sq_eq] at hw
    simpa [p, normPower, empiricalMoment, direction, PiLp.inner_apply, RCLike.inner_apply,
      mul_comm, div_eq_mul_inv] using sub_nonneg.mpr hw
  exact ⟨0, SoS.coeffNorm1 p,
    SoS.Derives.of_isSumSq _ (SoS.isSumSq_of_totalDegree_le_two hp hpos) hp le_rfl⟩

private theorem covariance_direction {m d : ℕ} (Y : Data m d) (I : Finset (Fin m))
    (μ v : Vec d) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (Cited.empiricalCovariance Y I μ) v⟫ =
      (∑ i ∈ I, ⟪v, Y i - μ⟫ ^ 2) / I.card := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Cited.empiricalCovariance,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [PiLp.sub_apply, div_eq_mul_inv, sq, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    intro j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The stable subset's directional second-moment mass is bounded about the population mean. -/
theorem stable_second_mass_le {m d : ℕ} {Y : Data m d} {I : Finset (Fin m)} {μ : Vec d}
    {q ε δ : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) (hI : I.Nonempty)
    (h : Cited.CovarianceStable Y I μ q ε δ) (v : Vec d) :
    (∑ i ∈ I, ⟪v, Y i - μ⟫ ^ 2) ≤ (q + q * δ ^ 2 / ε) * ‖v‖ ^ 2 * I.card := by
  have hsize : (1 - ε) * (I.card : ℝ) ≤ I.card := by
    simpa using mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 by linarith) (Nat.cast_nonneg I.card)
  let A := Cited.empiricalCovariance Y I μ
  let Q : Matrix (Fin d) (Fin d) ℝ := q • 1
  have hdev : ‖A - Q‖ ≤ q * δ ^ 2 / ε := (h I (fun _ hi ↦ hi) hsize).2
  have hQ : ‖Q‖ ≤ q := by
    dsimp [Q]
    rw [norm_smul, Real.norm_of_nonneg hq]
    have hOne : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM (1 : Matrix (Fin d) (Fin d) ℝ), map_one]
      exact ContinuousLinearMap.norm_id_le
    exact (mul_le_mul_of_nonneg_left hOne hq).trans_eq (mul_one _)
  have hA : ‖A‖ ≤ q + q * δ ^ 2 / ε := calc
    ‖A‖ = ‖(A - Q) + Q‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - Q‖ + ‖Q‖ := norm_add_le _ _
    _ ≤ _ := by linarith
  have hv := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hv
  have hinner := real_inner_le_norm v (Matrix.toEuclideanCLM (𝕜 := ℝ) A v)
  have hb : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ ≤ (q + q * δ ^ 2 / ε) * ‖v‖ ^ 2 := calc
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := hinner
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ ≤ ‖v‖ * ((q + q * δ ^ 2 / ε) * ‖v‖) := by gcongr
    _ = _ := by ring
  rw [covariance_direction] at hb
  exact (div_le_iff₀ (by exact_mod_cast hI.card_pos)).mp hb

private noncomputable def scaleVector {d : ℕ} (H : ℕ) (x : Vec d) : Vec d := ((H : ℝ)⁻¹) • x

private theorem roundPoint_scaleVector {d : ℕ} (H : ℕ) (x : Vec d) :
    roundPoint 1 (scaleVector H x) = roundPoint (H : ℚ) x := by
  funext j
  simp [roundPoint, scaleVector, div_eq_mul_inv, mul_comm]

private theorem scaled_direction_square {d : ℕ} (H : ℕ) (x μ v : Vec d) :
    ⟪v, scaleVector H x - scaleVector H μ⟫ ^ 2 =
      ((H : ℝ)⁻¹) ^ 2 * ⟪v, x - μ⟫ ^ 2 := by
  rw [scaleVector, scaleVector, ← smul_sub, real_inner_smul_right, mul_pow]

private theorem rounded_moment_of_mass {m d H : ℕ} (hd : 0 < d) (hH : 0 < H)
    (X : Data m d) (I : Finset (Fin m)) (hI : I.Nonempty) (μ : Vec d)
    (h : ∀ v : Vec d, (∑ i ∈ I, ⟪v, X i - μ⟫ ^ 2) ≤
      (3 / 4 : ℝ) * (H : ℝ) ^ 2 * ‖v‖ ^ 2 * I.card) :
    MomentBound (fun i ↦ ofRat (roundPoint (H : ℚ) (X i))) I (scaleVector H μ) 2 2 := by
  have hscaled : MomentBound (fun i ↦ scaleVector H (X i)) I (scaleVector H μ) 2 (3 / 4) := by
    apply secondMomentCertificate
    intro v
    have hcast : (0 : ℝ) < H := by exact_mod_cast hH
    simp_rw [scaled_direction_square, ← Finset.mul_sum]
    rw [mul_div_assoc]
    have hmean := (div_le_iff₀ (by exact_mod_cast hI.card_pos : (0 : ℝ) < I.card)).mpr (h v)
    refine (mul_le_mul_of_nonneg_left hmean (sq_nonneg _)).trans_eq ?_
    field_simp
  have hrounded := certificateTransfer (fun i ↦ scaleVector H (X i)) I
    (scaleVector H μ) 1 hd (by decide) hI
  simpa [roundPoint_scaleVector] using hrounded hscaled

private theorem halfFloor_le_real (m : ℕ) : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
  have h : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
  linarith

/-- Additive trimming retains exactly `m/2` clean points. Removing square terms and
renormalizing from at most `m` to `m/2` costs a factor at most three. -/
theorem additiveMoments_of_stable {m n d H : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hH : 0 < H)
    (Y : Data m d) (X : Data n d) (f : Fin m ↪ Fin n) (hf : ∀ i, X (f i) = Y i)
    (I : Finset (Fin m)) (hI : m / 2 ≤ I.card) (μ : Vec d) {q ε δ : ℝ}
    (hq : 0 ≤ q) (hε : 0 ≤ ε) (hstable : Cited.CovarianceStable Y I μ q ε δ)
    (hscale : 4 * (q + q * δ ^ 2 / ε) ≤ (H : ℝ) ^ 2) :
    AdditiveMoments (m / 2) 2 (fun i ↦ ofRat (roundPoint (H : ℚ) (X i))) (((H : ℝ)⁻¹) • μ) := by
  classical
  obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hI
  have hJpos : J.Nonempty := Finset.card_pos.mp (by omega)
  have hIpos : I.Nonempty := hJpos.mono hJI
  refine ⟨J.map f, by simpa using hJ, ?_⟩
  intro s hs
  have hs' : s = 2 := by simpa using hs
  subst s
  norm_num
  apply rounded_moment_of_mass hd hH X (J.map f) hJpos.map μ
  intro v
  rw [Finset.sum_map]
  simp_rw [hf]
  have hnonneg : 0 ≤ q + q * δ ^ 2 / ε := by positivity
  have hcard : (I.card : ℝ) ≤ 3 * J.card := by
    exact_mod_cast (show I.card ≤ 3 * J.card by
      have hc : I.card ≤ m := by simpa using Finset.card_le_univ I
      omega)
  calc
    _ ≤ ∑ i ∈ I, ⟪v, Y i - μ⟫ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hJI fun i _ _ ↦ sq_nonneg _
    _ ≤ (q + q * δ ^ 2 / ε) * ‖v‖ ^ 2 * I.card :=
      stable_second_mass_le hq hε hIpos hstable v
    _ ≤ 3 * (q + q * δ ^ 2 / ε) * ‖v‖ ^ 2 * J.card := by
      nlinarith [mul_le_mul_of_nonneg_left hcard
        (by positivity : 0 ≤ (q + q * δ ^ 2 / ε) * ‖v‖ ^ 2)]
    _ ≤ _ := by
      rw [Finset.card_map]
      have hcoeff : 3 * (q + q * δ ^ 2 / ε) ≤ (3 / 4 : ℝ) * (H : ℝ) ^ 2 := by
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) (Nat.cast_nonneg _)

/-- Strong trimming replaces excluded clean points by the population mean in the latent
witness. This keeps a full clean witness and at least `m/2` unchanged records. -/
theorem strongMoments_of_stable {n d m H : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hH : 0 < H)
    (Y X : Data n d) (hXY : AgreesOn m X Y) (I : Finset (Fin n)) (htrim : n - I.card ≤ m / 2)
    (μ : Vec d) {q ε δ : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hstable : Cited.CovarianceStable Y I μ q ε δ)
    (hscale : 4 * (q + q * δ ^ 2 / ε) ≤ (H : ℝ) ^ 2) :
    StrongMoments (m / 2) 2 (fun i ↦ ofRat (roundPoint (H : ℚ) (X i))) (((H : ℝ)⁻¹) • μ) := by
  classical
  obtain ⟨J, hJ, hXY⟩ := hXY
  have hn : m ≤ n := hJ.trans (by simpa using Finset.card_le_univ J)
  have hIcard : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hIpos : I.Nonempty := Finset.card_pos.mp (by omega)
  let Z : Data n d := fun i ↦ if i ∈ I then Y i else μ
  refine ⟨fun i ↦ ofRat (roundPoint (H : ℚ) (Z i)), ?_, ?_⟩
  · refine ⟨I ∩ J, ?_, ?_⟩
    · have hu : (I ∪ J).card ≤ n := by simpa using Finset.card_le_univ (I ∪ J)
      have heq := Finset.card_union_add_card_inter I J
      omega
    · intro i hi
      obtain ⟨hiI, hiJ⟩ := Finset.mem_inter.mp hi
      simp [Z, hiI, hXY i hiJ]
  · intro s hs
    have hs' : s = 2 := by simpa using hs
    subst s
    norm_num
    have hu : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.card_pos.mp (by simpa using (show 0 < n by omega))
    apply rounded_moment_of_mass hd hH Z Finset.univ hu μ
    intro v
    have hsum : (∑ i : Fin n, ⟪v, Z i - μ⟫ ^ 2) = ∑ i ∈ I, ⟪v, Y i - μ⟫ ^ 2 := by
      calc
        _ = ∑ i : Fin n, if i ∈ I then ⟪v, Y i - μ⟫ ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ I <;> simp [Z, hi]
        _ = _ := by simp
    rw [hsum, Finset.card_univ, Fintype.card_fin]
    have hnonneg : 0 ≤ q + q * δ ^ 2 / ε := by positivity
    calc
      _ ≤ (q + q * δ ^ 2 / ε) * ‖v‖ ^ 2 * I.card :=
        stable_second_mass_le hq hε hIpos hstable v
      _ ≤ (q + q * δ ^ 2 / ε) * ‖v‖ ^ 2 * n :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hIcard) (by positivity)
      _ ≤ _ := by
        gcongr
        nlinarith [sq_nonneg (H : ℝ)]

/-- The exact inlier count of the public covariance call. -/
theorem covarianceCall_count (p : Parameters) {n : ℕ} (hn : 0 < n) :
    inlierCount (covarianceCall p n).α n = inlierCount p.α n / 2 := by
  change ⌊((inlierCount p.α n / 2 : ℕ) : ℚ) / n * n⌋₊ = _
  rw [div_mul_cancel₀ _ (by exact_mod_cast hn.ne'), Nat.floor_natCast]

/-- Additive and strong trimming requirements on the size of the stable set. -/
def StableTrim {n : ℕ} (p : Parameters) (I : Finset (Fin (cleanSize p n))) : Prop :=
  match p.model with
  | .additive => inlierCount p.α n / 2 ≤ I.card
  | .strong => n - I.card ≤ inlierCount p.α n / 2

/-- The stable-set size from DKP suffices for the exact half-inlier covariance call. -/
theorem stableTrim_of_card {n : ℕ} (p : Parameters) (I : Finset (Fin (cleanSize p n)))
    {ε' : ℝ} (hε : match p.model with
      | .additive => ε' ≤ 1 / 2
      | .strong => ε' * (n : ℝ) ≤ (inlierCount p.α n : ℝ) / 2)
    (hcard : (1 - ε') * (cleanSize p n : ℝ) ≤ I.card) :
    StableTrim p I := by
  cases p with
  | mk model t α ε β R =>
    cases model
    · dsimp [StableTrim, cleanSize] at hε hcard ⊢
      let m := inlierCount α n
      have hlow : (m : ℝ) / 2 ≤ (1 - ε') * (m : ℝ) := calc
        _ = (1 / 2 : ℝ) * (m : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have hhalf : ((m / 2 : ℕ) : ℝ) ≤ (I.card : ℝ) :=
        (halfFloor_le_real m).trans (hlow.trans hcard)
      exact_mod_cast hhalf
    · dsimp [StableTrim, cleanSize] at hε hcard ⊢
      change Finset (Fin n) at I
      have hin : I.card ≤ n := by simpa using Finset.card_le_univ I
      have hlow : (n : ℝ) - (I.card : ℝ) ≤ (inlierCount α n : ℝ) / 2 := calc
        _ ≤ (n : ℝ) - (1 - ε') * (n : ℝ) := sub_le_sub_left hcard _
        _ = ε' * (n : ℝ) := by ring
        _ ≤ _ := hε
      have htwo : (2 : ℝ) * ((n - I.card : ℕ) : ℝ) ≤ (inlierCount α n : ℝ) := by
        rw [Nat.cast_sub hin]
        linarith
      have hnat : 2 * (n - I.card) ≤ inlierCount α n := by exact_mod_cast htwo
      apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr
      rw [Nat.mul_comm]
      exact hnat

/-- For every corruption of a sample with a suitably large stable set, the rational
covariance call has its deterministic order-two moment certificate. -/
theorem covarianceCall_moments_of_stable {n d H : ℕ}
    (p : Parameters) (hn : 0 < n) (hd : 0 < d) (hm : 2 ≤ inlierCount p.α n) (hH : 0 < H)
    (Y : Data (cleanSize p n) d) (I : Finset (Fin (cleanSize p n))) (hI : StableTrim p I)
    (μ : Vec d) {q ε δ : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hstable : Cited.CovarianceStable Y I μ q ε δ)
    (hscale : 4 * (q + q * δ ^ 2 / ε) ≤ (H : ℝ) ^ 2)
    (X : Data n d) (hCorrupt : Corrupts p Y X) :
    InputMoments p.model (inlierCount (covarianceCall p n).α n) 2
      (fun i ↦ ofRat (roundPoint (H : ℚ) (X i))) (((H : ℝ)⁻¹) • μ) := by
  rw [covarianceCall_count p hn]
  cases p with
  | mk model t α ep β R =>
    cases model
    · dsimp [StableTrim, cleanSize, Corrupts] at hCorrupt hI
      obtain ⟨f, hf⟩ := hCorrupt
      exact additiveMoments_of_stable hd hm hH Y X f hf I hI μ hq hε hstable hscale
    · dsimp [StableTrim, cleanSize, Corrupts] at hCorrupt hI
      exact strongMoments_of_stable hd hm hH Y X hCorrupt I hI μ hq hε hstable hscale

end ListDecoding
