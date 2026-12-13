module

public import ListDecoding.SubsampleCertificates
public import ListDecoding.FiniteParameterBounds
public import ListDecoding.FarPoints
public import Mathlib.Analysis.MeanInequalitiesPow

/-! Moment and covariance bounds for the same exact inlier subset. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS Finset
open scoped BigOperators

/-- Evaluation of the exact empirical certificate in an arbitrary direction. -/
theorem momentBound_eval_sum {n d k : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (h : MomentBound X I μ (2 * k) B) (v : Fin d → ℝ) :
    (I.card : ℝ)⁻¹ * ∑ i ∈ I, (∑ j, (X i j - μ j) * v j) ^ (2 * k) ≤
      B * (∑ j, v j ^ 2) ^ k := by
  obtain ⟨_, _, h⟩ := h
  have hs := (h.isSumSq_of_empty.map (eval v)).nonneg
  simp only [empiricalMoment, normPower, direction, map_sub, map_sum, map_mul, map_pow, eval_C,
    eval_X, show 2 * k / 2 = k by omega] at hs
  exact sub_nonneg.mp hs

/-- The power-mean inequality converts a certified `2k`-th moment bound
into the needed second moment bound over the identical subset. -/
theorem momentBound_eval_second_le {n d k : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {K : ℝ} (hI : I.Nonempty) (hk : 0 < k) (hK : 0 ≤ K)
    (h : MomentBound X I μ (2 * k) (K ^ k)) (v : Fin d → ℝ) :
    (I.card : ℝ)⁻¹ * ∑ i ∈ I, (∑ j, (X i j - μ j) * v j) ^ 2 ≤ K * (∑ j, v j ^ 2) := by
  let a (i : Fin n) := ∑ j, (X i j - μ j) * v j
  let w := (I.card : ℝ)⁻¹
  have hIpos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hw : 0 ≤ w := by positivity
  have hwsum : ∑ i ∈ I, w = 1 := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hIpos.ne'
  have hj := Real.pow_arith_mean_le_arith_mean_pow I (fun _ => w) (fun i => a i ^ 2)
    (fun _ _ => hw) hwsum (fun _ _ => sq_nonneg _) k
  have hpoint := momentBound_eval_sum h v
  change w * ∑ i ∈ I, a i ^ (2 * k) ≤ K ^ k * (∑ j, v j ^ 2) ^ k at hpoint
  simp only [← pow_mul, ← Finset.mul_sum] at hj
  rw [← mul_pow] at hpoint
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp (hj.trans hpoint)

/-- Select exactly the required number of agreeing records and retain the
sharper additive covariance bound or the strong power-mean bound. -/
theorem chooseFiniteInlierMoments (p : Parameters) {n d : ℕ} (hv : p.Valid n d 1)
    (hm : 1 ≤ (p.α : ℝ) * (n : ℝ)) (X : Data n d) (μ : Vec d)
    (h : InputMoments p.model (inlierCount p.α n) p.t X μ) :
    ∃ I : Finset (Fin n), I.card = inlierCount p.α n ∧
      MomentBound X I μ p.t (finiteModelMomentPower p) ∧
      ∀ v : Fin d → ℝ, (I.card : ℝ)⁻¹ * ∑ i ∈ I, (∑ j, (X i j - μ j) * v j) ^ 2 ≤
        (finiteCovarianceBound p : ℝ) * (∑ j, v j ^ 2) := by
  have ⟨hn, hd, ht, he, ha, ha1, _, _, _, _, _, hExact⟩ := hv
  have haR : (0 : ℝ) < p.α := by exact_mod_cast ha
  have ha1R : (p.α : ℝ) ≤ 1 := by exact_mod_cast ha1
  let k := p.t / 2
  have hkt : 2 * k = p.t := by
    obtain ⟨l, hl⟩ := he
    dsimp [k]
    omega
  have hk : 0 < k := by omega
  have hMassQ : (inlierCount p.α n : ℝ) = (p.α : ℝ) * (n : ℝ) := by exact_mod_cast hExact
  have hm_pos : 0 < inlierCount p.α n := by
    have hh : (0 : ℝ) < inlierCount p.α n := by rw [hMassQ]; linarith only [hm]
    exact_mod_cast hh
  cases hModel : p.model
  · obtain ⟨I, hI, hM⟩ := (show AdditiveMoments (inlierCount p.α n) p.t X μ from by
      simpa only [InputMoments, hModel] using h)
    have hIne : I.Nonempty := Finset.card_pos.mp (hI.symm ▸ hm_pos)
    have h2 := hM 2 (by simp)
    have htop := hM p.t (by simp)
    have hTop' : MomentBound X I μ p.t (finiteModelMomentPower p) := by
      simpa only [finiteModelMomentPower, hModel, ite_true, div_one, Rat.cast_pow, Rat.cast_natCast] using htop
    refine ⟨I, hI, hTop', ?_⟩
    intro v
    have h2' : MomentBound X I μ (2 * 1) ((2 : ℝ) ^ 1) := by simpa using h2
    have hCov := momentBound_eval_second_le hIne (by decide : 0 < 1) (by norm_num : (0 : ℝ) ≤ 2) h2' v
    simpa only [finiteCovarianceBound, hModel, ite_true, Rat.cast_ofNat] using hCov
  · obtain ⟨Y, ⟨J, hJ, hXY⟩, hM⟩ := (show StrongMoments (inlierCount p.α n) p.t X μ from by
      simpa only [InputMoments, hModel] using h)
    obtain ⟨I, hIJ, hI⟩ := Finset.exists_subset_card_eq hJ
    have hIne : I.Nonempty := Finset.card_pos.mp (hI.symm ▸ hm_pos)
    have htop := hM p.t (by simp)
    rw [← hkt] at htop
    have hrestrict := momentBound_restrict hIne (Finset.subset_univ I) htop
    rw [hkt] at hrestrict
    have hCoeff : ((Finset.univ : Finset (Fin n)).card : ℝ) / (I.card : ℝ) * (p.t : ℝ) ^ k =
        (finiteModelMomentPower p : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin, hI, hMassQ]
      simp only [finiteModelMomentPower, hModel, show Model.strong ≠ Model.additive by decide, ite_false,
        Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, k]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rw [show p.t / 2 = k by rfl, hCoeff] at hrestrict
    have hEq : empiricalMoment X I μ p.t = empiricalMoment Y I μ p.t :=
      empiricalMoment_eq_of_agreement (fun i hi => hXY i (hIJ hi))
    have hCert : MomentBound X I μ p.t (finiteModelMomentPower p) := by
      unfold MomentBound at hrestrict ⊢
      rwa [hEq]
    have hTrace := (finiteMomentCaps ha (by omega : 0 < p.t) he).1
    have hCert' : MomentBound X I μ (2 * k) (utilityTraceCap p ^ k) := by
      rw [hkt, ← hTrace]
      exact hCert
    have hK : 0 ≤ utilityTraceCap p := (by norm_num : (0 : ℝ) ≤ 2).trans
      (utilityTraceCap_bounds haR ha1R ht).1
    have hκ := (finiteCovarianceBound_limits haR ha1R ht).2.2.1
    change utilityTraceCap p ≤ (if p.model = .additive then (p.t : ℝ) else (finiteCovarianceBound p : ℝ)) at hκ
    rw [ite_eq_right (by rw [hModel]; decide)] at hκ
    refine ⟨I, hI, hCert, fun v => (momentBound_eval_second_le hIne hk hK hCert' v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hκ (by positivity)

end ListDecoding
