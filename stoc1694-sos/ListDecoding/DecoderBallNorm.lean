module

public import ListDecoding.DecoderBiasBounds
public import ListDecoding.DecoderOverlap

/-! The conditioned candidate norm from the finite block ball constraint. -/

@[expose] public section

namespace ListDecoding

open SoS SoS.Solver MvPolynomial Finset RawCertificate
open scoped BigOperators

noncomputable section

def decoderBallPolynom {σ : Type*} [Fintype σ] (A : ℝ) : MvPolynomial σ ℝ :=
  C A - ∑ i : σ, X i ^ 2

theorem blockSolverBall_toPoly (p : BlockSolverParams) :
    (blockSolverBall p).toPoly p.layout.size =
      decoderBallPolynom ((p.layout.records : ℝ) + (p.Rbar : ℝ) ^ 2 + 1) := by
  unfold blockSolverBall decoderBallPolynom
  rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant, MaxCut.toPoly_flatMap]
  push_cast
  congr 1
  have hr (f : ℕ → MvPolynomial (Fin p.layout.size) ℝ) :
      ((List.range p.layout.size).map f).sum = ∑ i : Fin p.layout.size, f i := by
    rw [Coords.sum_map_getElem]
    exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp
  rw [hr]
  exact sum_congr rfl fun i _ => by rw [RawCertificate.toPoly_pow, RawCertificate.toPoly_indeterminate i]

private theorem decoder_selected_ball_lower {σ : Type*} [Fintype σ] {D : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {w : MvPolynomial σ ℝ} {δ A : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hD : 4 ≤ D)
    (hball : LocalCertificate L D (decoderBallPolynom (σ := σ) A) δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1) :
    -(δ * (1 + A + (Fintype.card σ : ℝ))) ≤ L (w * decoderBallPolynom A) := by
  let g := decoderBallPolynom (σ := σ) A
  let e := w ^ 2 - w
  have hg : g.totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by simp) totalDegree_sum_X_sq_le)
  have he : (w ^ 2 - w).totalDegree ≤ 2 := (totalDegree_sub _ _).trans
    (max_le (by simpa using totalDegree_pow_le_of_le 2 hw) (hw.trans (by decide)))
  have hlin (r : ℝ) (p : MvPolynomial σ ℝ) : L (C r * p) = r * L p := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hL := decoder_local_square_lower (p := w) hδ hball (by change g.totalDegree + 2 * _ ≤ _; omega)
  have hn := pow_le_pow_left₀ (coeffNorm1_nonneg _) hw₁ 2
  have ht : -δ ≤ L (g * w ^ 2) := by
    have hp := mul_le_mul_of_nonneg_left hn hδ
    norm_num at hp
    linarith only [hL, hp]
  have hE := decoder_local_eq_sq_abs (p := (1 : MvPolynomial σ ℝ)) hδ hbool hbool'
    (by simp only [totalDegree_one, mul_zero, add_zero]; omega)
  simp only [one_pow, mul_one, coeffNorm1_one] at hE
  have hA' : |L (e * C A)| ≤ δ * A := by
    rw [mul_comm, hlin, abs_mul, abs_of_nonneg hA, mul_comm δ A]
    exact mul_le_mul_of_nonneg_left hE hA
  have hterm (i : σ) : |L (e * X i ^ 2)| ≤ δ := by
    have h := decoder_local_eq_sq_abs (p := (X i : MvPolynomial σ ℝ)) hδ hbool hbool'
      (by rw [totalDegree_X]; omega)
    simpa only [coeffNorm1_X, one_pow, mul_one] using h
  have hsum : |L (e * ∑ i : σ, X i ^ 2)| ≤ δ * (Fintype.card σ : ℝ) := by
    rw [Finset.mul_sum, map_sum]
    calc
      _ ≤ ∑ i : σ, |L (e * X i ^ 2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : σ, δ := sum_le_sum fun i _ => hterm i
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hEq : w * g = g * w ^ 2 - e * g := by dsimp [e]; ring
  have heval : L (e * g) ≤ δ * A + δ * (Fintype.card σ : ℝ) := by
    unfold g decoderBallPolynom
    rw [mul_sub, map_sub]
    linarith only [(abs_le.mp hA').2, (abs_le.mp hsum).1]
  change _ ≤ L (w * g)
  rw [hEq, map_sub]
  linarith only [ht, heval]

/-- The added ball and the Boolean rows control the covariance trace of a
conditioned functional on any designated set of coordinates. -/
theorem decoder_conditioned_trace_from_ball {σ : Type*} [Fintype σ] {d D : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {w : MvPolynomial σ ℝ} {δ A : ℝ}
    (sites : Fin d ↪ σ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hD : 4 ≤ D) (hv : 0 < L w)
    (hpos : LocalCertificate L D 1 δ)
    (hball : LocalCertificate L D (decoderBallPolynom (σ := σ) A) δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1) :
    (∑ j : Fin d, decoderConditionedFunctional L w (X (sites j) ^ 2)) ≤
      A + δ / L w * (A + 3 * (Fintype.card σ : ℝ) + 1) := by
  classical
  let S := (Finset.univ : Finset (Fin d)).map sites
  let N := (Fintype.card σ : ℝ)
  let F := fun i : σ => L (w * X i ^ 2)
  have hc : L (C A * w) = A * L w := by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have htotal := decoder_selected_ball_lower hδ hA hD hball hbool hbool' hw hw₁
  rw [decoderBallPolynom, mul_sub, map_sub, mul_comm w (C A), hc, Finset.mul_sum, map_sum] at htotal
  have hRest : ∀ i ∈ (Finset.univ : Finset σ) \ S, -(2 * δ) ≤ F i := by
    intro i hi
    have h := decoder_local_bool_sq_lower (p := (X i : MvPolynomial σ ℝ)) hδ hpos hbool hbool' hw hw₁
      (by simpa only [totalDegree_X] using hD)
    simpa only [coeffNorm1_X, one_pow, mul_one] using h
  have hRestSum := sum_le_sum hRest
  rw [sum_const, nsmul_eq_mul, mul_neg] at hRestSum
  have hRcard : ((((Finset.univ : Finset σ) \ S).card : ℕ) : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast Finset.card_le_univ ((Finset.univ : Finset σ) \ S)
  have hR := mul_le_mul_of_nonneg_right hRcard (by positivity : 0 ≤ 2 * δ)
  have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := F)
  have hS : (∑ i ∈ S, F i) ≤ A * L w + δ * (A + 3 * N + 1) := by
    change _ ≤ _ - ∑ i : σ, F i at htotal
    nlinarith only [hRestSum, hR, hsplit, htotal]
  have hSm : (∑ i ∈ S, F i) = ∑ i : Fin d, F (sites i) := Finset.sum_map _ _ _
  rw [hSm] at hS
  simp only [decoderConditionedFunctional_apply, ← Finset.sum_div]
  apply (div_le_iff₀ hv).mpr
  change _ ≤ (A + δ / L w * (A + 3 * N + 1)) * L w
  convert hS using 1
  field_simp

private theorem decoder_conditioned_coordinate_schur {σ : Type*} {D : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {w : MvPolynomial σ ℝ} {δ : ℝ}
    (i : σ) (hδ : 0 ≤ δ) (hD : 4 ≤ D) (hv : 0 < L w)
    (hpos : LocalCertificate L D 1 δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1) (a b : ℝ) :
    0 ≤ (1 + 4 * δ / L w) * a ^ 2 +
      2 * decoderConditionedFunctional L w (X i) * a * b +
      (decoderConditionedFunctional L w (X i ^ 2) + 4 * δ / L w) * b ^ 2 := by
  let G := decoderConditionedFunctional L w
  let p := C a + C b * X i
  have hG1 : G 1 = 1 := by
    simp only [G, decoderConditionedFunctional_apply, mul_one, div_self hv.ne']
  have hlin (r : ℝ) (q : MvPolynomial σ ℝ) : G (C r * q) = r * G q := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hConst (r : ℝ) : G (C r) = r := by simpa [hG1] using hlin r 1
  have hp : p.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_C_mul_le _ _).trans (by simp)))
  have hn : coeffNorm1 p ≤ |a| + |b| := by
    unfold p
    refine (coeffNorm1_add_le _ _).trans_eq ?_
    rw [coeffNorm1_C, coeffNorm1_C_mul, coeffNorm1_X, mul_one]
  have hnorm : coeffNorm1 p ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) :=
    (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2).trans (by
      nlinarith only [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)])
  have hL := decoder_local_bool_sq_lower (p := p) hδ hpos hbool hbool' hw hw₁ (by omega)
  have hLow : -(4 * δ * (a ^ 2 + b ^ 2)) ≤ L (w * p ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 2 * δ by positivity)
    nlinarith only [h, hL]
  have hG : -(4 * δ / L w) * (a ^ 2 + b ^ 2) ≤ G (p ^ 2) := by
    change _ ≤ L (w * p ^ 2) / L w
    rw [le_div_iff₀ hv]
    convert hLow using 1
    field_simp
  have hpoly : p ^ 2 = C (a ^ 2) + C (2 * a * b) * X i + C (b ^ 2) * X i ^ 2 := by
    dsimp only [p]
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hpoly, map_add, map_add, hConst, hlin, hlin] at hG
  change 0 ≤ (1 + 4 * δ / L w) * a ^ 2 + 2 * G (X i) * a * b +
    (G (X i ^ 2) + 4 * δ / L w) * b ^ 2
  nlinarith only [hG]

/-- The retained candidate is bounded by the public ball after repairing its
conditional moment matrix. The two numerical premises are explicit multiples
of the accepted solver slack divided by the retained weight. -/
theorem decoder_conditioned_candidate_norm_from_ball {σ : Type*} [Fintype σ] {d D n : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {w : MvPolynomial σ ℝ} {δ B R : ℝ}
    (sites : Fin d ↪ σ) (hδ : 0 ≤ δ) (hD : 4 ≤ D) (hv : 0 < L w)
    (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) (hd : (d : ℝ) ≤ B) (hR : 0 ≤ R) (hRB : R ≤ B)
    (he : 4 * δ / L w ≤ 1 / 100)
    (he' : δ / L w * ((n : ℝ) + R ^ 2 + 2 + 3 * (Fintype.card σ : ℝ)) ≤ 1 / 100)
    (hpos : LocalCertificate L D 1 δ)
    (hball : LocalCertificate L D (decoderBallPolynom (σ := σ) ((n : ℝ) + R ^ 2 + 1)) δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1) :
    ‖(WithLp.toLp 2 fun j : Fin d => decoderConditionedFunctional L w (X (sites j)) : Vec d)‖ ≤ 2 * B := by
  let c : Vec d := WithLp.toLp 2 fun j : Fin d => decoderConditionedFunctional L w (X (sites j))
  let b := fun j : Fin d => decoderConditionedFunctional L w (X (sites j) ^ 2)
  have htrace := decoder_conditioned_trace_from_ball sites hδ (by positivity) hD hv hpos
    hball hbool hbool' hw hw₁
  have htrace' : (∑ j, b j) ≤ (n : ℝ) + R ^ 2 + 1 +
      δ / L w * ((n : ℝ) + R ^ 2 + 2 + 3 * (Fintype.card σ : ℝ)) := by
    convert htrace using 1
    ring
  exact decoder_conditioned_norm_le c b hB hn hd hR hRB (by positivity) he he' htrace'
    (fun j a b => decoder_conditioned_coordinate_schur (sites j) hδ hD hv hpos hbool hbool' hw hw₁ a b)

/-- The mean coordinates occur as distinct internal solver variables. -/
def decoderBlockMeanSite (a : Layout) : Fin a.dimension ↪ Fin a.size where
  toFun j := ⟨a.mean j, a.mean_lt_size j.isLt⟩
  inj' j k h := by
    apply Fin.ext
    have hm := congrArg Fin.val h
    change a.mean j = a.mean k at hm
    simp only [Layout.mean] at hm
    omega

def decoderBlockCandidate (a : Layout) (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ)
    (i : Fin a.records) : Vec a.dimension :=
  WithLp.toLp 2 fun j => decoderConditionedFunctional L (decoderBlockWeight a i) (X (decoderBlockMeanSite a j))

theorem decoder_block_centered_error_eq (a : Layout) (μ : Vec a.dimension)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ)
    (i : Fin a.records) (hv : 0 < L (decoderBlockWeight a i)) :
    decoderConditionedError L (decoderBlockWeight a i) (decoderBlockCenteredCoordinate a μ) =
      decoderBlockCandidate a L i - μ := by
  let w := decoderBlockWeight a i
  let G := decoderConditionedFunctional L w
  have hG1 : G 1 = 1 := by simp [G, w, hv.ne']
  have hConst (r : ℝ) : G (C r) = r := by
    have h : G (C r * 1) = r * G 1 := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
    simpa only [mul_one, hG1] using h
  ext j
  change G (X (decoderBlockMeanSite a j) - C (μ j)) = G (X (decoderBlockMeanSite a j)) - μ j
  rw [map_sub, hConst]

private theorem decoder_vec_abs_apply_le_norm {d : ℕ} (v : Vec d) (i : Fin d) : |v i| ≤ ‖v‖ := by
  have h := Finset.single_le_sum (f := fun j : Fin d => (v j) ^ 2)
    (fun j _ => sq_nonneg (v j)) (mem_univ i)
  rw [← EuclideanSpace.real_norm_sq_eq] at h
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rwa [sq_abs]

/-- The number of internal coordinates in the actual block layout is bounded
by a fixed power of the same public base. -/
theorem decoder_block_layout_size_le (a : Layout) {B : ℝ} (hB : 3 ≤ B)
    (hd : (a.dimension : ℝ) ≤ B) (hm : (a.records : ℝ) ≤ B)
    (ht : 2 ≤ a.order) (heven : Even a.order) : (a.size : ℝ) ≤ B ^ (3 * a.order) := by
  let t := a.order
  let M := (a.directionBasis.length : ℝ)
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hBsq : B ≤ B ^ 2 := by nlinarith only [mul_nonneg hB₀ (show 0 ≤ B - 1 by linarith)]
  have hD : (a.dimension : ℝ) + 1 ≤ B ^ 2 := by
    nlinarith only [hd, hB, mul_nonneg hB₀ (show 0 ≤ B - 3 by linarith)]
  have hM : M ≤ B ^ t := by
    have hn : a.directionBasis.length ≤ (a.dimension + 1) ^ (a.order / 2) :=
      (List.length_filter_le _ _).trans (Mono.length_all_le a.dimension (a.order / 2))
    have hn' : M ≤ ((a.dimension : ℝ) + 1) ^ (t / 2) := by dsimp [M,t]; exact_mod_cast hn
    have h := pow_le_pow_left₀ (by positivity) hD (t / 2)
    have hEq : 2 * (t / 2) = t := by obtain ⟨s, hs⟩ := heven; dsimp [t]; omega
    exact hn'.trans (h.trans_eq (by rw [← pow_mul, hEq]))
  have hMM := pow_le_pow_left₀ (Nat.cast_nonneg a.directionBasis.length) hM 2
  rw [← pow_mul, mul_comm t 2] at hMM
  have hmd : (a.records : ℝ) * (a.dimension : ℝ) ≤ B ^ 2 := by
    simpa only [pow_two] using mul_le_mul hm hd (Nat.cast_nonneg _) hB₀
  have hdd := pow_le_pow_left₀ (Nat.cast_nonneg a.dimension) hd 2
  have hsize : (a.size : ℝ) ≤ B ^ (2 * t) + 4 * B ^ 2 := by
    simp only [Layout.size, Layout.covarianceStart, Layout.gramStart, Layout.mean, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow]
    nlinarith only [hMM, hmd, hdd, hd.trans hBsq, hm.trans hBsq]
  have ht' : 2 ≤ t := ht
  have hpad := pow_le_pow_right₀ hB₁ (show 2 ≤ 2 * t by omega)
  have h5 : (5 : ℝ) ≤ B ^ t := by
    have h9 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hB 2
    exact (show (5 : ℝ) ≤ B ^ 2 by linarith only [h9]).trans (pow_le_pow_right₀ hB₁ ht')
  calc
    _ ≤ 5 * B ^ (2 * t) := by linarith only [hsize, hpad]
    _ ≤ B ^ t * B ^ (2 * t) := mul_le_mul_of_nonneg_right h5 (pow_nonneg hB₀ _)
    _ = _ := by rw [← pow_add, show t + 2 * t = 3 * t by omega]

private theorem decoder_block_retained_norm_using_ball (p : BlockSolverParams)
    (L : MvPolynomial (Fin p.layout.size) ℝ →ₗ[ℝ] ℝ) (μ : Vec p.layout.dimension)
    (i : Fin p.layout.records) {h B : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 4) (hB : 3 ≤ B)
    (hR : 0 ≤ p.Rbar) (hRB : (p.Rbar : ℝ) ≤ B) (hμ : ‖μ‖ ≤ (p.Rbar : ℝ))
    (hd : (p.layout.dimension : ℝ) ≤ B) (hm : (p.layout.records : ℝ) ≤ B)
    (ht : 2 ≤ p.layout.order) (hEven : Even p.layout.order)
    (hE : h * B ^ (30 * p.layout.order) ≤ 1 / 100)
    (hD : 4 ≤ p.degree) (hkeep : h ≤ L (decoderBlockWeight p.layout i))
    (hpos : LocalCertificate L p.degree 1 (h ^ 2 + (h ^ 2) ^ 2))
    (hball : LocalCertificate L p.degree ((blockSolverBall p).toPoly p.layout.size) (h ^ 2 + (h ^ 2) ^ 2))
    (hbool : LocalCertificate L p.degree ((decoderBlockWeight p.layout i) ^ 2 - decoderBlockWeight p.layout i)
      (h ^ 2 + (h ^ 2) ^ 2))
    (hbool' : LocalCertificate L p.degree (-((decoderBlockWeight p.layout i) ^ 2 - decoderBlockWeight p.layout i))
      (h ^ 2 + (h ^ 2) ^ 2)) :
    ‖decoderConditionedError L (decoderBlockWeight p.layout i) (decoderBlockCenteredCoordinate p.layout μ)‖ ≤ 3 * B := by
  let a := p.layout
  let w := decoderBlockWeight a i
  let t := a.order
  let δ := h ^ 2 + (h ^ 2) ^ 2
  let R := (p.Rbar : ℝ)
  have ht' : 2 ≤ t := ht
  have hv : 0 < L w := hh.trans_le hkeep
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 2 * h ^ 2 := by
    have hsq : h ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hh.le (show 0 ≤ 1 - h by linarith)]
    dsimp only [δ]
    nlinarith only [mul_nonneg (sq_nonneg h) (show 0 ≤ 1 - h ^ 2 by linarith only [hsq])]
  have hratio : δ / L w ≤ 2 * h := by
    apply (div_le_iff₀ hv).mpr
    have hm := mul_le_mul_of_nonneg_left hkeep (show 0 ≤ 2 * h by positivity)
    nlinarith only [hδ', hm]
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hBsq : B ≤ B ^ 2 := by nlinarith only [mul_nonneg hB₀ (show 0 ≤ B - 1 by linarith)]
  have hR₀ : 0 ≤ R := by dsimp [R]; exact_mod_cast hR
  have hSize := decoder_block_layout_size_le a hB hd hm ht hEven
  have h8 : (8 : ℝ) ≤ B ^ (30 * t) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hB 2
    exact (show (8 : ℝ) ≤ B ^ 2 by linarith only [hp]).trans (pow_le_pow_right₀ hB₁ (by omega))
  have he : 4 * δ / L w ≤ 1 / 100 := by
    rw [mul_div_assoc]
    have hs := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 4)
    have hp := mul_le_mul_of_nonneg_right h8 hh.le
    change h * B ^ (30 * t) ≤ 1 / 100 at hE
    nlinarith only [hs, hp, hE]
  have hBpow := pow_le_pow_right₀ hB₁ (show 2 ≤ 3 * t by omega)
  have hB1pow : 1 ≤ B ^ (3 * t) := one_le_pow₀ hB₁
  have hBudget : (a.records : ℝ) + R ^ 2 + 2 + 3 * (a.size : ℝ) ≤ 7 * B ^ (3 * t) := by
    linarith only [hm.trans hBsq, pow_le_pow_left₀ hR₀ hRB 2, hBpow, hB1pow, hSize]
  have h14 : 14 * B ^ (3 * t) ≤ B ^ (30 * t) := by
    have h14' : (14 : ℝ) ≤ B ^ (3 * t) := by
      have hz := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hB 3
      exact (show (14 : ℝ) ≤ B ^ 3 by linarith only [hz]).trans (pow_le_pow_right₀ hB₁ (by omega))
    calc
      _ ≤ B ^ (3 * t) * B ^ (3 * t) := mul_le_mul_of_nonneg_right h14' (pow_nonneg hB₀ _)
      _ = B ^ (6 * t) := by rw [← pow_add, show 3 * t + 3 * t = 6 * t by omega]
      _ ≤ _ := pow_le_pow_right₀ hB₁ (by omega)
  have he' : δ / L w * ((a.records : ℝ) + R ^ 2 + 2 + 3 * (Fintype.card (Fin a.size) : ℝ)) ≤ 1 / 100 := by
    rw [Fintype.card_fin]
    calc
      _ ≤ (2 * h) * (7 * B ^ (3 * t)) := mul_le_mul hratio hBudget (by positivity) (by positivity)
      _ = h * (14 * B ^ (3 * t)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h14 hh.le).trans hE
  have hball' := hball
  rw [blockSolverBall_toPoly] at hball'
  have hnorm := decoder_conditioned_candidate_norm_from_ball (decoderBlockMeanSite a) hδ hD hv
    hB₁ hm hd hR₀ hRB he he' hpos hball' hbool hbool' (by simp [w, decoderBlockWeight])
    (by simp [w, decoderBlockWeight])
  rw [decoder_block_centered_error_eq a μ L i hv]
  have hc : ‖decoderBlockCandidate a L i‖ ≤ 2 * B := hnorm
  exact (norm_sub_le _ _).trans (by linarith only [hc, hμ.trans hRB])

/-- A.80's third estimate from the block solver's actual ball and equality rows.
Membership of a retained index only requires its weight exceed the source cutoff. -/
theorem decoder_block_third_estimate_from_ball (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ)
    (μ : Vec p.layout.dimension) (I J : Finset (Fin p.layout.records)) (k : ℕ)
    {L : MvPolynomial (Fin p.layout.size) ℝ →ₗ[ℝ] ℝ} {h B : ℝ}
    (hI : I.Nonempty) (horder : p.layout.order = 2 * (k + 1))
    (hcert : MomentBound (decoderBlockData p.layout observations) I μ p.layout.order p.momentUpper)
    (hL : L 1 = 1) (hh : 0 < h) (hh' : h ≤ 1 / 4)
    (hB : 3 ≤ B) (hd : (p.layout.dimension : ℝ) ≤ B) (hm : (p.layout.records : ℝ) ≤ B)
    (ht : (p.layout.order : ℝ) ≤ B ^ 2)
    (hbound : 0 ≤ p.momentUpper) (hGram : 0 ≤ p.momentGramScale)
    (hb : (p.momentUpper : ℝ) ≤ B ^ (4 * p.layout.order))
    (hg : (p.momentGramScale : ℝ) ≤ B ^ (8 * p.layout.order))
    (hR : 0 ≤ p.Rbar) (hRB : (p.Rbar : ℝ) ≤ B) (hμ : ‖μ‖ ≤ (p.Rbar : ℝ))
    (hdata : ∀ i, ‖decoderBlockData p.layout observations i‖ ≤ (p.Rbar : ℝ))
    (hE : h * B ^ (30 * p.layout.order) ≤ 1 / 100)
    (hD : 3 * (p.layout.order + 1) ≤ p.degree)
    (hpos : LocalCertificate L p.degree 1 (h ^ 2 + (h ^ 2) ^ 2))
    (hball : LocalCertificate L p.degree ((blockSolverBall p).toPoly p.layout.size) (h ^ 2 + (h ^ 2) ^ 2))
    (hbool : ∀ i : Fin p.layout.records,
      LocalCertificate L p.degree ((decoderBlockWeight p.layout i) ^ 2 - decoderBlockWeight p.layout i)
        (h ^ 2 + (h ^ 2) ^ 2))
    (hbool' : ∀ i : Fin p.layout.records,
      LocalCertificate L p.degree (-((decoderBlockWeight p.layout i) ^ 2 - decoderBlockWeight p.layout i))
        (h ^ 2 + (h ^ 2) ^ 2))
    (hrows : ∀ g ∈ blockMomentEquationsRaw p.layout I.card p.momentUpper p.momentGramScale observations,
      LocalCertificate L p.degree (g.toPoly p.layout.size) (h ^ 2 + (h ^ 2) ^ 2) ∧
      LocalCertificate L p.degree (-(g.toPoly p.layout.size)) (h ^ 2 + (h ^ 2) ^ 2))
    (hkeep : ∀ i ∈ J, h ≤ L (decoderBlockWeight p.layout i)) :
    (∑ i ∈ I ∩ J, L (decoderBlockWeight p.layout i) * ‖decoderBlockCandidate p.layout L i - μ‖ ^ p.layout.order) ≤
      (I.card : ℝ) * ((2 : ℝ) ^ p.layout.order * p.momentUpper) + h * B ^ (30 * p.layout.order) := by
  have ht₁ : 2 ≤ p.layout.order := by omega
  have heven : Even p.layout.order := ⟨k + 1, by omega⟩
  have hret (i : Fin p.layout.records) (hi : i ∈ J) : 0 < L (decoderBlockWeight p.layout i) ∧
      ‖decoderConditionedError L (decoderBlockWeight p.layout i) (decoderBlockCenteredCoordinate p.layout μ)‖ ≤ 3 * B :=
    ⟨hh.trans_le (hkeep i hi), decoder_block_retained_norm_using_ball p L μ i hh hh' hB hR hRB hμ hd hm
      ht₁ heven hE (by omega) (hkeep i hi) hpos hball (hbool i) (hbool' i)⟩
  have h := decoder_block_third_estimate_public p.layout observations μ I J k p.degree p.momentUpper p.momentGramScale
    hI horder hcert hL hh.le hh' hB hd hm ht hbound hGram hb hg
    (fun j => (decoder_vec_abs_apply_le_norm μ j).trans (hμ.trans hRB))
    (fun i j => (decoder_vec_abs_apply_le_norm (decoderBlockData p.layout observations i) j).trans ((hdata i).trans hRB))
    hD hpos hbool hbool' hrows hret
  convert h using 1
  apply sum_congr rfl
  intro i hi
  rw [decoder_block_centered_error_eq p.layout μ L i (hh.trans_le (hkeep i (mem_inter.mp hi).2))]

end

end ListDecoding
