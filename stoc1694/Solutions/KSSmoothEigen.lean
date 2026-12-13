import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth oriented top eigenvector (Lemma 8.13, calculus half)

This file proves the calculus half of Lemma 8.13 ("Smooth eigenvector", printed p.74).
Let `T` be a linear family of self-adjoint operators on `ℝⁿ` indexed by `z ∈ ℝᵐ`, and let `U`
be an open set on which `T z` has a unit eigenvector `x`, not orthogonal to a fixed vector `w`,
whose eigenvalue `μ` exceeds the quadratic form of `T z` on `x^⊥` by a gap `g > 0`.
Then the unit eigenvector oriented toward `w` is a `C²` function `u` of `z` on `U` with
`‖Du(z) v‖ ≤ ‖T v‖ / g` and `‖D(Du(·) v)(z) v‖ ≤ √17 ‖T v‖² / g²`.

The proof differs from the paper in one point. Smoothness comes from the implicit function
theorem applied to `F(z, (x, μ)) = (T z x - μ x, ⟪x, x⟫)`, whose partial derivative in `(x, μ)`
at a unit eigenvector above the gap is injective, hence invertible in finite dimension.
The gap makes the oriented unit eigenvector unique, so it agrees near each point with the
implicit-function branch. The derivative bounds follow the paper. Differentiating
`T z u = μ u` and `⟪u, u⟫ = 1` once and twice along `v`, and pairing with `u'` and with the
component of `u''` orthogonal to `u`, gives `‖u'‖ ≤ ‖E‖ / g`, `μ' = ⟪u, E u⟫`,
`‖(I - u uᵀ) u''‖ ≤ 4 ‖E‖² / g²` and `⟪u, u''⟫ = -‖u'‖²`, where `E = T v`.

## Main statement

* `smooth_oriented_topEigenvector`
-/

open scoped RealInnerProductSpace Topology

namespace PurePrivacy1694.KSEigen

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Rayleigh bound from the gap hypothesis. -/
private lemma rayleigh_le (A : V →L[ℝ] V) (hA : ∀ a b, ⟪A a, b⟫ = ⟪a, A b⟫)
    {x : V} {μ g : ℝ} (hg : 0 ≤ g) (hx : ‖x‖ = 1) (hAx : A x = μ • x)
    (hgap : ∀ y, ⟪y, x⟫ = 0 → ⟪y, A y⟫ ≤ (μ - g) * ‖y‖ ^ 2) (y : V) :
    ⟪y, A y⟫ ≤ μ * ‖y‖ ^ 2 := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  set a := ⟪x, y⟫ with ha
  set p := y - a • x with hp
  have hpx : ⟪p, x⟫ = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, hxx, real_inner_comm]; ring
  have hy : y = p + a • x := by rw [hp]; abel
  have hxAp : ⟪x, A p⟫ = 0 := by
    rw [← hA, hAx, real_inner_smul_left, real_inner_comm, hpx]; ring
  have hgp := hgap p hpx
  have hpp : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
  have e1 : ⟪y, A y⟫ = ⟪p, A p⟫ + a ^ 2 * μ := by
    rw [hy, map_add, map_smul, hAx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hpx, hxAp, hxx]
    ring
  have hxp : ⟪x, p⟫ = 0 := by rw [real_inner_comm]; exact hpx
  have e2 : ‖y‖ ^ 2 = ‖p‖ ^ 2 + a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hy]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hpx, hxx, hxp]
    ring
  rw [e1, e2]
  nlinarith

/-- Uniqueness of the oriented unit eigenvector above the gap. -/
private lemma eq_of_gap (A : V →L[ℝ] V) {x x' w : V} {μ μ' g : ℝ} (hx : ‖x‖ = 1)
    (hAx : A x = μ • x) (hgap : ∀ y, ⟪y, x⟫ = 0 → ⟪y, A y⟫ ≤ (μ - g) * ‖y‖ ^ 2)
    (hx' : ⟪x', x'⟫ = 1) (hAx' : A x' = μ' • x') (hμ : μ - g < μ')
    (hw : 0 < ⟪w, x⟫) (hw' : 0 < ⟪w, x'⟫) : x' = x := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  set a := ⟪x, x'⟫ with ha
  set y := x' - a • x with hy
  have hyx : ⟪y, x⟫ = 0 := by
    rw [hy, inner_sub_left, real_inner_smul_left, hxx, real_inner_comm]; ring
  have hyx' : ⟪y, x'⟫ = 1 - a ^ 2 := by
    rw [hy, inner_sub_left, real_inner_smul_left, hx', ← ha]; ring
  have hyy : ⟪y, y⟫ = 1 - a ^ 2 := by
    have : ⟪y, y⟫ = ⟪y, x'⟫ - a * ⟪y, x⟫ := by
      conv_lhs => rw [hy]
      rw [inner_sub_right, real_inner_smul_right]
    rw [this, hyx, hyx']; ring
  have hAy : ⟪y, A y⟫ = μ' * (1 - a ^ 2) := by
    have : A y = μ' • x' - (a * μ) • x := by
      rw [hy, map_sub, map_smul, hAx', hAx, smul_smul]
    rw [this, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hyx, hyx']; ring
  have hg := hgap y hyx
  rw [hAy, ← real_inner_self_eq_norm_sq, hyy] at hg
  have hnn : 0 ≤ 1 - a ^ 2 := by rw [← hyy]; exact real_inner_self_nonneg
  have h0 : 1 - a ^ 2 = 0 := by nlinarith
  have hy0 : y = 0 := by
    have : ⟪y, y⟫ = 0 := by rw [hyy, h0]
    exact inner_self_eq_zero.mp this
  have hx'a : x' = a • x := by rw [hy] at hy0; exact sub_eq_zero.mp hy0
  have hwa : ⟪w, x'⟫ = a * ⟪w, x⟫ := by rw [hx'a, real_inner_smul_right]
  have hapos : 0 < a := by
    by_contra hc
    have hc' : a ≤ 0 := not_lt.mp hc
    have : a * ⟪w, x⟫ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' hw.le
    linarith
  have ha1 : a = 1 := by nlinarith
  rw [hx'a, ha1, one_smul]

/-- Derivative bounds from the differentiated eigen-identities. -/
private lemma bounds_algebra (A B : V →L[ℝ] V) (hA : ∀ a b, ⟪A a, b⟫ = ⟪a, A b⟫)
    {x u₁ u₂ : V} {l l₁ l₂ g : ℝ} (hg : 0 < g) (hx : ‖x‖ = 1) (hAx : A x = l • x)
    (hgap : ∀ y, ⟪y, x⟫ = 0 → ⟪y, A y⟫ ≤ (l - g) * ‖y‖ ^ 2)
    (h1 : ⟪x, u₁⟫ = 0) (hE1 : A u₁ + B x = l • u₁ + l₁ • x)
    (hI2 : ⟪u₁, u₁⟫ + ⟪x, u₂⟫ = 0)
    (hE2 : A u₂ + B u₁ + B u₁ = l • u₂ + l₁ • u₁ + (l₁ • u₁ + l₂ • x)) :
    ‖u₁‖ ≤ ‖B‖ / g ∧ ‖u₂‖ ≤ Real.sqrt 17 * ‖B‖ ^ 2 / g ^ 2 := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hBx : ‖B x‖ ≤ ‖B‖ := by
    calc ‖B x‖ ≤ ‖B‖ * ‖x‖ := B.le_opNorm x
      _ = ‖B‖ := by rw [hx, mul_one]
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
  -- first derivative
  have hu1x : ⟪u₁, x⟫ = 0 := by rw [real_inner_comm]; exact h1
  have k1 : ⟪u₁, A u₁⟫ + ⟪u₁, B x⟫ = l * ‖u₁‖ ^ 2 := by
    have := congrArg (fun y => ⟪u₁, y⟫) hE1
    simp only [inner_add_right, real_inner_smul_right, hu1x, real_inner_self_eq_norm_sq] at this
    linarith
  have gap1 := hgap u₁ hu1x
  have cs1 : ⟪u₁, B x⟫ ≤ ‖u₁‖ * ‖B‖ := by
    calc ⟪u₁, B x⟫ ≤ ‖u₁‖ * ‖B x‖ := real_inner_le_norm _ _
      _ ≤ ‖u₁‖ * ‖B‖ := by gcongr
  have hn1 : 0 ≤ ‖u₁‖ := norm_nonneg _
  have b1 : g * ‖u₁‖ ≤ ‖B‖ := by
    have hsq : g * ‖u₁‖ ^ 2 ≤ ‖u₁‖ * ‖B‖ := by linarith
    rcases hn1.eq_or_lt with h | h
    · rw [← h]; simp [hB0]
    · have e : ‖u₁‖ * (g * ‖u₁‖) = g * ‖u₁‖ ^ 2 := by ring
      exact le_of_mul_le_mul_left (by linarith) h
  -- the eigenvalue derivative
  have hl1 : l₁ = ⟪x, B x⟫ := by
    have := congrArg (fun y => ⟪x, y⟫) hE1
    simp only [inner_add_right, real_inner_smul_right, h1, hxx] at this
    have hxAu : ⟪x, A u₁⟫ = 0 := by rw [← hA, hAx, real_inner_smul_left, h1]; ring
    rw [hxAu] at this
    linarith
  have habs : |l₁| ≤ ‖B‖ := by
    rw [hl1]
    calc |⟪x, B x⟫| ≤ ‖x‖ * ‖B x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖B‖ := by rw [hx, one_mul]; exact hBx
  -- second derivative, orthogonal part
  set c := ⟪x, u₂⟫ with hc
  set p := u₂ - c • x with hp
  have hpx : ⟪p, x⟫ = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, hxx, real_inner_comm]; ring
  have hpu2 : ⟪p, u₂⟫ = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hp]
    rw [inner_sub_right, real_inner_smul_right, hpx]; ring
  have hAp : ⟪p, A p⟫ = ⟪p, A u₂⟫ := by
    rw [hp, map_sub, map_smul, hAx, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, ← hp, hpx]; ring
  have hAu2 : A u₂ = l • u₂ + (2 * l₁) • u₁ + l₂ • x - (2 : ℝ) • B u₁ := by
    have e : A u₂ = l • u₂ + l₁ • u₁ + (l₁ • u₁ + l₂ • x) - (B u₁ + B u₁) := by
      rw [← hE2]; abel
    rw [e, mul_smul, two_smul, two_smul]; abel
  have k2 : ⟪p, A p⟫ = l * ‖p‖ ^ 2 + 2 * l₁ * ⟪p, u₁⟫ - 2 * ⟪p, B u₁⟫ := by
    rw [hAp, hAu2]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hpu2, hpx]
    ring
  have gap2 := hgap p hpx
  have hnp : 0 ≤ ‖p‖ := norm_nonneg _
  have cs2 : ⟪p, B u₁⟫ ≤ ‖p‖ * (‖B‖ * ‖u₁‖) := by
    calc ⟪p, B u₁⟫ ≤ ‖p‖ * ‖B u₁‖ := real_inner_le_norm _ _
      _ ≤ ‖p‖ * (‖B‖ * ‖u₁‖) := by gcongr; exact B.le_opNorm u₁
  have cs3 : -(l₁ * ⟪p, u₁⟫) ≤ ‖B‖ * (‖p‖ * ‖u₁‖) := by
    have h3 : |⟪p, u₁⟫| ≤ ‖p‖ * ‖u₁‖ := abs_real_inner_le_norm _ _
    have : |l₁ * ⟪p, u₁⟫| ≤ ‖B‖ * (‖p‖ * ‖u₁‖) := by
      rw [abs_mul]
      exact mul_le_mul habs h3 (abs_nonneg _) hB0
    linarith [neg_abs_le (l₁ * ⟪p, u₁⟫), neg_le_abs (l₁ * ⟪p, u₁⟫)]
  have b2 : g * ‖p‖ ≤ 4 * ‖B‖ * ‖u₁‖ := by
    have hsq : g * ‖p‖ ^ 2 ≤ ‖p‖ * (4 * ‖B‖ * ‖u₁‖) := by linarith
    rcases hnp.eq_or_lt with h | h
    · rw [← h]; simp; positivity
    · have e : ‖p‖ * (g * ‖p‖) = g * ‖p‖ ^ 2 := by ring
      exact le_of_mul_le_mul_left (by linarith) h
  -- assemble
  have hcval : c = -‖u₁‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq]; linarith
  have hnorm2 : ‖u₂‖ ^ 2 = ‖p‖ ^ 2 + c ^ 2 := by
    have hu2 : u₂ = p + c • x := by rw [hp]; abel
    have hxp : ⟪x, p⟫ = 0 := by rw [real_inner_comm]; exact hpx
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hu2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hpx, hxx, hxp]
    ring
  have hg2 : 0 < g ^ 2 := by positivity
  have b1' : g ^ 2 * ‖u₁‖ ^ 2 ≤ ‖B‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) b1 2
    rwa [mul_pow] at this
  have bp : g ^ 2 * ‖p‖ ≤ 4 * ‖B‖ ^ 2 := by
    calc g ^ 2 * ‖p‖ = g * (g * ‖p‖) := by ring
      _ ≤ g * (4 * ‖B‖ * ‖u₁‖) := by gcongr
      _ = 4 * ‖B‖ * (g * ‖u₁‖) := by ring
      _ ≤ 4 * ‖B‖ * ‖B‖ := by gcongr
      _ = 4 * ‖B‖ ^ 2 := by ring
  have bsq : (g ^ 2 * ‖u₂‖) ^ 2 ≤ (Real.sqrt 17 * ‖B‖ ^ 2) ^ 2 := by
    have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have e : (g ^ 2 * ‖u₂‖) ^ 2 = (g ^ 2 * ‖p‖) ^ 2 + (g ^ 2 * ‖u₁‖ ^ 2) ^ 2 := by
      rw [mul_pow, hnorm2, hcval]; ring
    rw [e, mul_pow (Real.sqrt 17), h17]
    have hp0 : 0 ≤ g ^ 2 * ‖p‖ := by positivity
    have hq0 : 0 ≤ g ^ 2 * ‖u₁‖ ^ 2 := by positivity
    have i1 := pow_le_pow_left₀ hp0 bp 2
    have i2 := pow_le_pow_left₀ hq0 b1' 2
    have e4 : (4 * ‖B‖ ^ 2) ^ 2 = 16 * (‖B‖ ^ 2) ^ 2 := by ring
    linarith
  have hle : g ^ 2 * ‖u₂‖ ≤ Real.sqrt 17 * ‖B‖ ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp bsq
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hg]; linarith
  · rw [le_div_iff₀ hg2]; linarith

end Algebra

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A local smooth eigenpair branch, from the implicit function theorem. -/
private lemma local_branch [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (T : E →L[ℝ] V →L[ℝ] V) {z₀ : E} {x₀ : V} {μ₀ g : ℝ}
    (hsym : ∀ a b, ⟪T z₀ a, b⟫ = ⟪a, T z₀ b⟫)
    (hg : 0 < g) (hx₀ : ‖x₀‖ = 1) (hA : T z₀ x₀ = μ₀ • x₀)
    (hgap : ∀ y, ⟪y, x₀⟫ = 0 → ⟪y, T z₀ y⟫ ≤ (μ₀ - g) * ‖y‖ ^ 2) :
    ∃ ψ : E → V × ℝ, ContDiffAt ℝ 2 ψ z₀ ∧ ψ z₀ = (x₀, μ₀) ∧
      ∀ᶠ z in 𝓝 z₀, T z (ψ z).1 = (ψ z).2 • (ψ z).1 ∧ ⟪(ψ z).1, (ψ z).1⟫ = 1 := by
  let f : E × (V × ℝ) → V × ℝ := fun p => (T p.1 p.2.1 - p.2.2 • p.2.1, ⟪p.2.1, p.2.1⟫)
  let p₀ : E × (V × ℝ) := (z₀, (x₀, μ₀))
  have hxx : ⟪x₀, x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀]; norm_num
  have hcd : ContDiffAt ℝ 2 f p₀ := by
    have h1 : ContDiff ℝ 2 (fun p : E × (V × ℝ) => T p.1 p.2.1) :=
      (T.contDiff.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ 2 (fun p : E × (V × ℝ) => p.2.2 • p.2.1) :=
      (contDiff_snd.comp contDiff_snd).smul (contDiff_fst.comp contDiff_snd)
    have h3 : ContDiff ℝ 2 (fun p : E × (V × ℝ) => ⟪p.2.1, p.2.1⟫) :=
      (contDiff_fst.comp contDiff_snd).inner ℝ (contDiff_fst.comp contDiff_snd)
    exact ((h1.sub h2).prodMk h3).contDiffAt
  have hT1 : HasFDerivAt (fun p : E × (V × ℝ) => T p.1)
      (T.comp (ContinuousLinearMap.fst ℝ E (V × ℝ))) p₀ :=
    T.hasFDerivAt.comp p₀ hasFDerivAt_fst
  have hX : HasFDerivAt (fun p : E × (V × ℝ) => p.2.1)
      ((ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ E (V × ℝ))) p₀ :=
    hasFDerivAt_fst.comp p₀ hasFDerivAt_snd
  have hM : HasFDerivAt (fun p : E × (V × ℝ) => p.2.2)
      ((ContinuousLinearMap.snd ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ E (V × ℝ))) p₀ :=
    hasFDerivAt_snd.comp p₀ hasFDerivAt_snd
  have hF : HasFDerivAt f _ p₀ :=
    ((hT1.clm_apply hX).sub (hM.smul hX)).prodMk (hX.inner ℝ hX)
  have key : ∀ (h : V) (ν : ℝ),
      (fderiv ℝ f p₀ ∘L ContinuousLinearMap.inr ℝ E (V × ℝ)) (h, ν) =
        (T z₀ h - (μ₀ • h + ν • x₀), ⟪x₀, h⟫ + ⟪h, x₀⟫) := by
    intro h ν
    rw [hF.fderiv]
    simp [p₀]
  set L := fderiv ℝ f p₀ ∘L ContinuousLinearMap.inr ℝ E (V × ℝ) with hL
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨h, ν⟩ h0
    rw [key] at h0
    have e1 : T z₀ h - (μ₀ • h + ν • x₀) = 0 := congrArg Prod.fst h0
    have e2 : ⟪x₀, h⟫ + ⟪h, x₀⟫ = 0 := congrArg Prod.snd h0
    have hxh : ⟪x₀, h⟫ = 0 := by rw [real_inner_comm x₀ h] at e2; linarith
    have hxh' : ⟪h, x₀⟫ = 0 := by rw [real_inner_comm]; exact hxh
    have hTh : ⟪x₀, T z₀ h⟫ = 0 := by
      rw [← hsym, hA, real_inner_smul_left, hxh]; ring
    have e3 := congrArg (fun y => ⟪x₀, y⟫) e1
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_zero_right,
      hxh, hxx, hTh] at e3
    have hν : ν = 0 := by linarith
    have hTh2 : T z₀ h = μ₀ • h := by
      rw [hν, zero_smul, add_zero, sub_eq_zero] at e1; exact e1
    have hg2 := hgap h hxh'
    rw [hTh2, real_inner_smul_right, real_inner_self_eq_norm_sq] at hg2
    have hh2 : ‖h‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖h‖]
    have hh : h = 0 := by
      rw [sq_eq_zero_iff, norm_eq_zero] at hh2; exact hh2
    rw [hh, hν]; rfl
  have hinv : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (L : (V × ℝ) →ₗ[ℝ] V × ℝ) hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hpn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨hcd.implicitFunction hpn hinv, hcd.contDiffAt_implicitFunction hpn hinv,
    hcd.implicitFunction_apply_self hpn hinv, ?_⟩
  have hfp₀ : f p₀ = (0, 1) := by
    show (T z₀ x₀ - μ₀ • x₀, ⟪x₀, x₀⟫) = ((0 : V), (1 : ℝ))
    rw [hA, sub_self, hxx]
  filter_upwards [hcd.eventually_apply_implicitFunction hpn hinv] with z hz
  rw [hfp₀] at hz
  have hz1 := congrArg Prod.fst hz
  have hz2 := congrArg Prod.snd hz
  exact ⟨sub_eq_zero.mp hz1, hz2⟩

/-- Two maps agreeing on an open set have the same derivative there. -/
private lemma fderiv_eq_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {f' g' : E →L[ℝ] F} {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hfg : ∀ y ∈ U, f y = g y) :
    f' = g' :=
  hf.unique (hg.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hz) hfg))

/-- A `C²` map on an open set is differentiable there. -/
private lemma hasFDerivAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {U : Set E} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) {z : E} (hz : z ∈ U) :
    HasFDerivAt h (fderiv ℝ h z) z :=
  ((hh.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt

/-- The directional derivative of a `C²` map is differentiable. -/
private lemma hasFDerivAt_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {U : Set E} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) {z : E} (hz : z ∈ U)
    (v : E) :
    HasFDerivAt (fun y => fderiv ℝ h y v) (fderiv ℝ (fun y => fderiv ℝ h y v) z) z := by
  have h2 : ContDiffAt ℝ 2 h z := hh.contDiffAt (hU.mem_nhds hz)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) z := h2.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ h) z := h1.differentiableAt (by norm_num)
  exact (hd.clm_apply (differentiableAt_const v)).hasFDerivAt

/-- First-order identities from differentiating the eigen-equation and the unit norm. -/
private lemma first_order (T : E →L[ℝ] V →L[ℝ] V) {U : Set E} (hU : IsOpen U) {u : E → V}
    {μ : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hμ : ContDiffOn ℝ 2 μ U)
    (heig : ∀ z ∈ U, T z (u z) = μ z • u z) (hnorm : ∀ z ∈ U, ⟪u z, u z⟫ = 1) (v : E)
    {z : E} (hz : z ∈ U) :
    ⟪u z, fderiv ℝ u z v⟫ = 0 ∧
      T z (fderiv ℝ u z v) + T v (u z) = μ z • fderiv ℝ u z v + fderiv ℝ μ z v • u z := by
  have hud := hasFDerivAt_of_contDiffOn hU hu hz
  have hμd := hasFDerivAt_of_contDiffOn hU hμ hz
  constructor
  · have hc := fderiv_eq_of_eqOn hU hz (hud.inner ℝ hud) (hasFDerivAt_const (1 : ℝ) z) hnorm
    have := congrArg (fun L => L v) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at this
    rw [real_inner_comm (u z) (fderiv ℝ u z v)] at this
    linarith
  · have hL : HasFDerivAt (fun y => T y (u y)) _ z := T.hasFDerivAt.clm_apply hud
    have hR : HasFDerivAt (fun y => μ y • u y) _ z := hμd.smul hud
    have hc := fderiv_eq_of_eqOn hU hz hL hR heig
    have := congrArg (fun L => L v) hc
    simpa using this

/-- Second-order identities at a point. -/
private lemma second_order (T : E →L[ℝ] V →L[ℝ] V) {U : Set E} (hU : IsOpen U) {u : E → V}
    {μ : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hμ : ContDiffOn ℝ 2 μ U)
    (heig : ∀ z ∈ U, T z (u z) = μ z • u z) (hnorm : ∀ z ∈ U, ⟪u z, u z⟫ = 1) (v : E)
    {z : E} (hz : z ∈ U) :
    ⟪fderiv ℝ u z v, fderiv ℝ u z v⟫ + ⟪u z, fderiv ℝ (fun y => fderiv ℝ u y v) z v⟫ = 0 ∧
      T z (fderiv ℝ (fun y => fderiv ℝ u y v) z v) + T v (fderiv ℝ u z v) +
          T v (fderiv ℝ u z v) =
        μ z • fderiv ℝ (fun y => fderiv ℝ u y v) z v + fderiv ℝ μ z v • fderiv ℝ u z v +
          (fderiv ℝ μ z v • fderiv ℝ u z v +
            fderiv ℝ (fun y => fderiv ℝ μ y v) z v • u z) := by
  have hfo := fun y (hy : y ∈ U) => first_order T hU hu hμ heig hnorm v hy
  have hud := hasFDerivAt_of_contDiffOn hU hu hz
  have hμd := hasFDerivAt_of_contDiffOn hU hμ hz
  have hu1 := hasFDerivAt_fderiv_apply hU hu hz v
  have hμ1 := hasFDerivAt_fderiv_apply hU hμ hz v
  constructor
  · have hc := fderiv_eq_of_eqOn hU hz (hud.inner ℝ hu1) (hasFDerivAt_const (0 : ℝ) z)
      (fun y hy => (hfo y hy).1)
    have := congrArg (fun L => L v) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at this
    linarith
  · have hL : HasFDerivAt (fun y => T y (fderiv ℝ u y v) + T v (u y)) _ z :=
      (T.hasFDerivAt.clm_apply hu1).add ((T v).hasFDerivAt.comp z hud)
    have hR : HasFDerivAt
        (fun y => μ y • fderiv ℝ u y v + fderiv ℝ μ y v • u y) _ z :=
      (hμd.smul hu1).add (hμ1.smul hud)
    have hc := fderiv_eq_of_eqOn hU hz hL hR (fun y hy => (hfo y hy).2)
    have := congrArg (fun L => L v) hc
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply] at this
    exact this

/-- Generic form of the main theorem. -/
private theorem smooth_generic [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (T : E →L[ℝ] V →L[ℝ] V) (hT : ∀ z, IsSelfAdjoint (T z)) (w : V)
    (U : Set E) (hU : IsOpen U) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ z ∈ U, ∃ (x : V) (μ : ℝ), ‖x‖ = 1 ∧ ⟪w, x⟫ ≠ 0 ∧
      T z x = μ • x ∧ ∀ y, ⟪y, x⟫ = 0 → ⟪y, T z y⟫ ≤ (μ - g) * ‖y‖ ^ 2) :
    ∃ u : E → V,
      ContDiffOn ℝ 2 u U ∧
      ∀ z ∈ U, ‖u z‖ = 1 ∧ 0 < ⟪w, u z⟫ ∧
        (∃ μ : ℝ, T z (u z) = μ • u z ∧ ∀ y, ⟪y, u z⟫ = 0 → ⟪y, T z y⟫ ≤ (μ - g) * ‖y‖ ^ 2) ∧
        ∀ v, ‖fderiv ℝ u z v‖ ≤ ‖T v‖ / g ∧
          ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ Real.sqrt 17 * ‖T v‖ ^ 2 / g ^ 2 := by
  have hsym : ∀ z a b, ⟪T z a, b⟫ = ⟪a, T z b⟫ := fun z a b => (hT z).isSymmetric a b
  let P : E → V → Prop := fun z x => ‖x‖ = 1 ∧ 0 < ⟪w, x⟫ ∧
    ∃ μ : ℝ, T z x = μ • x ∧ ∀ y, ⟪y, x⟫ = 0 → ⟪y, T z y⟫ ≤ (μ - g) * ‖y‖ ^ 2
  have hex : ∀ z ∈ U, ∃ x, P z x := by
    intro z hz
    obtain ⟨x, μ, hx, hw, hA, hgp⟩ := hgap z hz
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · refine ⟨-x, by rw [norm_neg, hx], by rw [inner_neg_right]; linarith, μ,
        by rw [map_neg, hA, smul_neg], fun y hy => hgp y ?_⟩
      rw [inner_neg_right] at hy; linarith
    · exact ⟨x, hx, hpos, μ, hA, hgp⟩
  let u : E → V := fun z => Classical.epsilon (P z)
  have hu : ∀ z ∈ U, P z (u z) := fun z hz => Classical.epsilon_spec (hex z hz)
  -- local smoothness via the implicit function theorem and uniqueness
  have hloc : ∀ z₀ ∈ U, ContDiffAt ℝ 2 u z₀ := by
    intro z₀ hz₀
    obtain ⟨hn₀, hw₀, μ₀, hA₀, hgap₀⟩ := hu z₀ hz₀
    obtain ⟨ψ, hψcd, hψ₀, hψev⟩ := local_branch T (hsym z₀) hg hn₀ hA₀ hgap₀
    have hψc : ContinuousAt ψ z₀ := hψcd.continuousAt
    have ev1 : ∀ᶠ z in 𝓝 z₀, 0 < ⟪w, (ψ z).1⟫ := by
      have hc : ContinuousAt (fun z => ⟪w, (ψ z).1⟫) z₀ :=
        continuousAt_const.inner hψc.fst
      have h0 : (0 : ℝ) < ⟪w, (ψ z₀).1⟫ := by rw [hψ₀]; exact hw₀
      exact Filter.Tendsto.eventually hc (lt_mem_nhds h0)
    have ev2 : ∀ᶠ z in 𝓝 z₀, μ₀ - g / 2 < (ψ z).2 := by
      have hc : ContinuousAt (fun z => (ψ z).2) z₀ := hψc.snd
      have h0 : μ₀ - g / 2 < (ψ z₀).2 := by rw [hψ₀]; linarith
      exact Filter.Tendsto.eventually hc (lt_mem_nhds h0)
    have ev3 : ∀ᶠ z in 𝓝 z₀, ‖T z - T z₀‖ < g / 2 := by
      have hc : ContinuousAt (fun z => ‖T z - T z₀‖) z₀ :=
        (T.continuous.continuousAt.sub continuousAt_const).norm
      have h0 : ‖T z₀ - T z₀‖ < g / 2 := by rw [sub_self, norm_zero]; linarith
      exact Filter.Tendsto.eventually hc (gt_mem_nhds h0)
    have ev4 : ∀ᶠ z in 𝓝 z₀, z ∈ U := hU.mem_nhds hz₀
    have heq : (fun z => (ψ z).1) =ᶠ[𝓝 z₀] u := by
      filter_upwards [hψev, ev1, ev2, ev3, ev4] with z hz h1 h2 h3 h4
      obtain ⟨hnu, hwu, μ, hAu, hgapu⟩ := hu z h4
      have hμ : μ < μ₀ + g / 2 := by
        have r := rayleigh_le (T z₀) (hsym z₀) hg.le hn₀ hA₀ hgap₀ (u z)
        have e1 : ⟪u z, T z (u z)⟫ = μ := by
          rw [hAu, real_inner_smul_right, real_inner_self_eq_norm_sq, hnu]; ring
        have e2 : ⟪u z, T z (u z)⟫ - ⟪u z, T z₀ (u z)⟫ ≤ ‖T z - T z₀‖ := by
          rw [← inner_sub_right, ← sub_apply]
          calc ⟪u z, (T z - T z₀) (u z)⟫ ≤ ‖u z‖ * ‖(T z - T z₀) (u z)‖ :=
                real_inner_le_norm _ _
            _ ≤ ‖u z‖ * (‖T z - T z₀‖ * ‖u z‖) := by
                gcongr; exact (T z - T z₀).le_opNorm _
            _ = ‖T z - T z₀‖ := by rw [hnu]; ring
        rw [hnu] at r
        linarith
      exact eq_of_gap (T z) hnu hAu hgapu hz.2 hz.1 (by linarith) hwu h1
    exact hψcd.fst.congr_of_eventuallyEq heq.symm
  have hcd : ContDiffOn ℝ 2 u U := fun z hz => (hloc z hz).contDiffWithinAt
  let μf : E → ℝ := fun z => ⟪u z, T z (u z)⟫
  have hμcd : ContDiffOn ℝ 2 μf U := hcd.inner ℝ (T.contDiff.contDiffOn.clm_apply hcd)
  have heigval : ∀ z ∈ U, ∀ μ : ℝ, T z (u z) = μ • u z → μf z = μ := by
    intro z hz μ hA
    show ⟪u z, T z (u z)⟫ = μ
    rw [hA, real_inner_smul_right, real_inner_self_eq_norm_sq, (hu z hz).1]; ring
  have heig : ∀ z ∈ U, T z (u z) = μf z • u z := by
    intro z hz
    obtain ⟨_, _, μ, hA, _⟩ := hu z hz
    rw [heigval z hz μ hA]; exact hA
  have hnorm : ∀ z ∈ U, ⟪u z, u z⟫ = 1 := by
    intro z hz; rw [real_inner_self_eq_norm_sq, (hu z hz).1]; norm_num
  refine ⟨u, hcd, fun z hz => ⟨(hu z hz).1, (hu z hz).2.1, (hu z hz).2.2, fun v => ?_⟩⟩
  obtain ⟨hn, _, μ, hA, hgp⟩ := hu z hz
  have hμz := heigval z hz μ hA
  obtain ⟨i1, e1⟩ := first_order T hU hcd hμcd heig hnorm v hz
  obtain ⟨i2, e2⟩ := second_order T hU hcd hμcd heig hnorm v hz
  rw [← hμz] at hA hgp
  exact bounds_algebra (T z) (T v) (hsym z) hg hn hA hgp i1 e1 i2 e2

end Calculus

/-- On an open set where `T z` has a unit eigenvector not orthogonal to `w` whose
eigenvalue exceeds the quadratic form on its orthogonal complement by a gap `g`,
the eigenvector oriented toward `w` is a `C²` function of `z`, with derivative
bounds `‖T v‖ / g` and `√17 ‖T v‖² / g²`. -/
theorem smooth_oriented_topEigenvector {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hT : ∀ z, IsSelfAdjoint (T z)) (w : EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ z ∈ U, ∃ (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ), ‖x‖ = 1 ∧ ⟪w, x⟫ ≠ 0 ∧
      T z x = μ • x ∧ ∀ y, ⟪y, x⟫ = 0 → ⟪y, T z y⟫ ≤ (μ - g) * ‖y‖ ^ 2) :
    ∃ u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 2 u U ∧
      ∀ z ∈ U, ‖u z‖ = 1 ∧ 0 < ⟪w, u z⟫ ∧
        (∃ μ : ℝ, T z (u z) = μ • u z ∧ ∀ y, ⟪y, u z⟫ = 0 → ⟪y, T z y⟫ ≤ (μ - g) * ‖y‖ ^ 2) ∧
        ∀ v, ‖fderiv ℝ u z v‖ ≤ ‖T v‖ / g ∧
          ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ Real.sqrt 17 * ‖T v‖ ^ 2 / g ^ 2 :=
  smooth_generic T hT w U hU hg hgap

end PurePrivacy1694.KSEigen
