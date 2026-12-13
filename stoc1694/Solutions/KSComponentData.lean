import Solutions.KSEnvelopeClose
import Solutions.KSA37UtilityRat

set_option autoImplicit false

/-!
# The component data of the cached comparison walk (Lemma A.26, Lemma 8.13, (8.23)–(8.31), A.4.7)

Source: STOC 2027 submission 1694, Lemma A.26 "Rational localization" (printed p.231, (A.30)–(A.33),
with the orientation paragraph of its proof on printed p.233), Lemma 8.13 "Smooth eigenvector"
(printed p.74, (8.27)–(8.28)), the latent score and the scale conditions (8.23)–(8.31), the
component densities (A.36) of Appendix A.4.5, and the privacy assembly of Appendix A.4.7.

`KSField.a37Law_private_closed_dyadic` (KSEnvelopeClose) proves pure privacy of Algorithm A.37 for
an abstract family `D G T : KSField.ComponentData m n` of localized components, under four
hypotheses on that family: `hD` (`ComponentData.Valid`), `hL` (`ComponentData.Localized`), `heig`
(gapped top eigenvectors) and `hsens` ((8.25)). This file builds the family from the actual data
and discharges the four hypotheses.

## The data

For a graph `G`, its certificate matrix `Q_G`, the rational near optimizer `X̄_G` of Lemma A.24 and
a sign map `T` (the operator `A_T = KSGlue.signSketchCLM T` of (A.17)), `componentOf P Q X̄ G T` has

* centre `c = A_T(q_G q_Gᵀ)` and radius `ρ = r/2`, where `q_G = KSLocal.rationalAnchor X̄_G r` is
  the rational power-method anchor of Lemma A.26 (A.30);
* the open set `U = B(c, 51r/100) ⊇ B̂_{G,T}` on which the chart is `C²`;
* the chart `u = orientedChart A_T q_G`: the tie-broken top unit eigenvector
  `KSCompare.topEigvec (A_T* z)` of A.4.5, oriented by `q_Gᵀ u ≥ 0` (Lemma A.26); it is measurable
  on every sketch (`measurable_orientedChart`);
* the second-derivative constant `K = 6(1 + r)` of (8.27) (`δ_T = r`, (A.16));
* the latent score `F = F_G = KS1694Latent.latentScore A_T Γ η a w Q_G` of (8.24) with the rational
  parameters (A.16), (A.18), and its concavity modulus `a`.

## Main statements

* `componentOf_valid`: `ComponentData.Valid β σ R` for every graph whose Lemma A.24 outputs certify
  `G ∈ C̃` (`CertifiedGraph`) and every RIP sketch: Lemma 8.13 (smooth chart, unit norm,
  `‖D²u[v,v]‖ ≤ 6(1+r)‖v‖²`), the orientation step of Lemma A.26, concavity of `F + a‖·‖²`
  (`KSLogConcave.F_plus_concave_of_latentScore`) and the scale condition (8.31) in the form (A.20).
* `componentOf_localized`: `ComponentData.Localized` from the fifth and sixth conclusions of
  `KSLocal.lemmaA26_params`, through `ComponentData.localized_of_lemmaA26`.
* `componentOf_gapped`: the chart is a gapped top eigenvector of `A_T* z` with gap `99/100` on
  `B̂_{G,T}` (Lemma 8.13 with `KSCompare.gapped_of_lemma8_13`).
* `componentOf_sens`: `|F_G(z) − F_{G'}(z)| ≤ Δ/n` for edge-adjacent graphs (the sensitivity
  sentence after (8.24), called (8.25) in `KSEnvelopeClose`; `KSGlue.latentScore_edge_sensitivity`,
  `Δ = ΓL`).
* `certifiedGraph_of_A24Spec`: on `I.certified G`, the specifications of Lemma A.24 give
  `CertifiedGraph` (the input of the three theorems above).
* `FieldParams.of_publicParams`: the facts `KSField.FieldParams` from the public parameters, with
  `ζ = ξ/32` and `ϑ = ϑ_n = 2^{-20n}/(4 N_grid)` (`cacheFailure`).
* `a37Law_private_componentOf`: `a37Law_private_closed_dyadic` with `D := componentOf P Q X̄` and
  `hD`, `hL`, `heig`, `hsens`, `hE`, `hP`, `hεa`, `hb1`, `hq0`, `hweight`, `hε` discharged.
* `a37Law_private_rat`: for the rational certificate of `KSA37.a37Law_utility_rat`, the SAME
  witnesses `B, ℓ, k, t, s₀, K, L, η` give the utility clause and the privacy clause
  `A37PrivacyClause` for every choice of public parameters.
* `SignRIPConst`, `signRIPConst_exists`, `rip_of_signRIPConst`: a concrete sketch-constant
  predicate for `KSParams.KSPublicParams`, under which the RIP probability `hrip` of (A.50) follows
  from the public parameters, and the parameters exist under the cited `KSMain.RandomSignRIP`.

## Remaining hypotheses of `a37Law_private_componentOf`

* cited: `WalkConstant C` (from `LV07Isoperimetry`, `LV07Mixing` by `KSCached.exists_walkConstant`),
  `PrekopaMarginal`; the RIP probability `hrip` (from `RandomSignRIP`, see `rip_of_signRIPConst`);
* Lemma A.24 at every graph: `hA24` (certified lower optima) and `hXbar` (the feasible rational near
  optimizer `X̄_G` with `s_G(X̄_G) ≥ ℓ_V`; the third conclusion of (A.24), absent from
  `A37Inputs.A24Spec`);
* Lemma A.28: `hA28` for the exact log-integral `log(C_σ J⁺_{G,T})` of the component data built
  here;
* the edge sensitivity `‖Q_G − Q_{G'}‖_{1,1} ≤ L` of the certificate (Lemma A.25 / Proposition 8.5;
  a conclusion of `KSA37.a37Law_utility_rat`);
* public-parameter facts on the inputs: `KSA37.ParamsMatch` and `InputsMatch` (α, M, R, v, K_ref,
  the mesh (A.39), the key cube, the walk parameters (A.41)).

## Deviations from the paper

* The chart is the tie-broken eigenvector `topEigvec (A_T* z)` with the sign fixed by
  `q_Gᵀ u ≥ 0`, not the paper's formula `Π(z) q_G/‖Π(z) q_G‖`. On `U ⊇ B̂_{G,T}` of an RIP sketch
  it is the chart of Lemma 8.13 oriented toward `±w_G`, a gapped (hence simple) top eigenvector
  with `q_Gᵀ u(z) > 0` (private lemma `chart_spec`), i.e. the paper's oriented chart; the identity
  with the projector formula itself is not formalized (it is not used). The unoriented
  `topEigvec ∘ A_T*` is NOT a valid chart: its sign may jump inside `B̂_{G,T}` (the tie rule picks
  the first basis vector with nonzero top projection), so it need not be continuous there.
* The orientation step of Lemma A.26 is proved here from the conclusions of `KSLocal.lemmaA26`
  only (`‖q_G‖ ≤ 1` and `‖z̄ − z_G‖ < r/50`): rank-two RIP gives `⟨q_G, w_G⟩² ≥ 1/3`, so
  `q_Gᵀ u(z) ≥ |⟨q_G, w_G⟩| − 3r > 0` for the chart of Lemma 8.13 oriented toward `±w_G`.
  The paper's sharper `q_Gᵀ u_G(z) > 9/10` is not needed.
* The chart is `C²` on `U = B(z̄, 51r/100)`, which lies in `B(z_G, r)` because
  `‖z̄ − z_G‖ < r/50`; Lemma 8.13 gives the chart on `B(z_G, 2r)` and its bounds on `B(z_G, r)`.
* Lemma 8.13 is used with `δ_T = r` (A.16), so the second-derivative constant is `6(1 + r)`, and the
  scale condition is the second test `6(R+2)(1+r)/σ² ≤ 2βa` of (A.20).
* `KSA37.A37Inputs` and `A37Inputs.A24Spec` carry no near optimizer `X̄_G`, although (A.24) returns
  one and Lemma A.26 needs it. Here `X̄` is a parameter of `componentOf` and its property is the
  separate hypothesis `hXbar` (the third conclusion of (A.24)), required on certified graphs only.
* The closed theorem is stated for `n ≥ n₀` (the public-parameter facts (A.22) and (A.60) hold
  there); sizes `n < n₀` are the small-size branch of Algorithm A.37 and are not treated here.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal BigOperators RealInnerProductSpace

namespace PurePrivacy1694.KSField

open PurePrivacy1694.Cited PurePrivacy1694.KSCompare KS1694RIP KS1694Latent
  PurePrivacy1694KSScoreSensitivity KS1694ActualUsefulGraph PurePrivacy1694KSCertifiedDepth

noncomputable section

/-! ## 1. The oriented chart -/

section Chart

variable {n m : ℕ}

/-- The tie-broken top unit eigenvector `KSCompare.topEigvec (A* z)` with the sign chosen so that
`⟪q, u(z)⟫ ≥ 0` (for `n ≥ 1`). -/
def orientedTop [Nontrivial (E n)] (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m) (q : E n)
    (z : E m) : E n :=
  if 0 ≤ ⟪q, topEigvec (KSEigen.adjointFamily A z)⟫ then topEigvec (KSEigen.adjointFamily A z)
  else -topEigvec (KSEigen.adjointFamily A z)

/-- The chart of Lemma A.26: `orientedTop A q`, the top unit eigenvector of `A* z` oriented by the
rational anchor `q` (the zero map when `n = 0`). -/
def orientedChart (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m) (q : E n) (z : E m) : E n := by
  classical
  exact if h : Nontrivial (E n) then @orientedTop n m h A q z else 0

/-- For `n ≥ 1`, the chart is the oriented tie-broken eigenvector. -/
theorem orientedChart_eq [h : Nontrivial (E n)] (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m)
    (q : E n) : orientedChart A q = orientedTop A q := by
  funext z
  unfold orientedChart
  rw [dif_pos h]

/-- The oriented chart is measurable on every sketch, including maps failing RIP. -/
theorem measurable_orientedChart (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m) (q : E n) :
    Measurable (orientedChart A q) := by
  by_cases h : Nontrivial (E n)
  · rw [orientedChart_eq]
    have hm := (measurable_topEigvec_sketch A).1
    exact Measurable.ite (measurableSet_le measurable_const hm.const_inner) hm hm.neg
  · have : orientedChart A q = fun _ => 0 := by
      funext z
      unfold orientedChart
      rw [dif_neg h]
    rw [this]
    exact measurable_const

/-- `projector (s • w) = projector w` for a sign `s`. -/
private lemma projector_smul_of_sq (s : ℝ) (hs : s * s = 1) (w : E n) :
    projector (s • w) = projector w := by
  ext i j
  simp only [projector_apply, PiLp.smul_apply, smul_eq_mul]
  calc s * w i * (s * w j) = (s * s) * (w i * w j) := by ring
    _ = w i * w j := by rw [hs, one_mul]

/-- Rank-two RIP and `‖A(qqᵀ) − A(wwᵀ)‖ < r/50` force `⟪q, w⟫² ≥ 1/3` for a unit `w`. -/
private lemma inner_sq_lower (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2000) (hRIP : RankTwoRIP A.toLinearMap r) (q w : E n)
    (hw : ‖w‖ = 1)
    (hc : ‖A (flat (projector q)) - A (flat (projector w))‖ < r / 50) :
    1 / 3 ≤ ⟪q, w⟫ ^ 2 := by
  have hX := hRIP (projector q - projector w)
    ((projector_hermitian q).sub (projector_hermitian w))
    (by simpa [sub_eq_add_neg] using projector_add_smul_rank q w (-1))
  simp only [ContinuousLinearMap.coe_coe] at hX
  have hA : A (flat (projector q - projector w)) =
      A (flat (projector q)) - A (flat (projector w)) := by
    rw [flat_sub, map_sub]
  have hqq : ‖flat (projector q)‖ ^ 2 = ‖q‖ ^ 4 := by
    rw [← real_inner_self_eq_norm_sq, flat_projector_inner, real_inner_self_eq_norm_sq]
    ring
  have hww : ‖flat (projector w)‖ ^ 2 = 1 := by rw [flat_projector_norm w hw]; norm_num
  have hnorm : ‖flat (projector q - projector w)‖ ^ 2 = ‖q‖ ^ 4 + 1 - 2 * ⟪q, w⟫ ^ 2 := by
    rw [flat_sub, norm_sub_sq_real, flat_projector_inner, hqq, hww]
    ring
  rw [hA, hnorm] at hX
  have h1 := (abs_le.mp hX).1
  have h2 : ‖A (flat (projector q)) - A (flat (projector w))‖ ^ 2 < (r / 50) ^ 2 :=
    pow_lt_pow_left₀ hc (norm_nonneg _) two_ne_zero
  have hq4 : 0 ≤ ‖q‖ ^ 4 := by positivity
  by_contra hlt
  push Not at hlt
  set s := ‖q‖ ^ 4 + 1 - 2 * ⟪q, w⟫ ^ 2 with hs
  have hs1 : 1 / 3 < s := by rw [hs]; linarith
  have hprod : 1999 / 2000 * (1 / 3) ≤ (1 - r) * s :=
    mul_le_mul (by linarith) hs1.le (by norm_num) (by linarith)
  have hr2 : (r / 50) ^ 2 ≤ (1 / 100000) ^ 2 := by
    have : r / 50 ≤ 1 / 100000 := by linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  nlinarith

/-- **The orientation step of Lemma A.26 and the chart of Lemma 8.13 on `B(z̄, 51r/100)`.** For a
map with rank-two RIP `r ≤ 1/2000`, an anchor `‖q‖ ≤ 1` and a unit `w` with
`‖A(qqᵀ) − A(wwᵀ)‖ < r/50`, there is a `C²` chart `u` (Lemma 8.13 oriented toward `±w`) that equals
`orientedChart A q` on `B(A(qqᵀ), 51r/100)`, is a gapped top eigenvector there and satisfies the
second-derivative bound (8.27). -/
private lemma chart_spec (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2000) (hRIP : RankTwoRIP A.toLinearMap r) (q w : E n)
    (hq : ‖q‖ ≤ 1) (hw : ‖w‖ = 1)
    (hc : ‖A (flat (projector q)) - A (flat (projector w))‖ < r / 50) :
    ∃ u : E m → E n, ContDiffOn ℝ 2 u (ball (A (flat (projector q))) (51 / 100 * r)) ∧
      ∀ z ∈ ball (A (flat (projector q))) (51 / 100 * r),
        orientedChart A q z = u z ∧
        IsGappedTopEigvec (KSEigen.adjointFamily A z) (99 / 100) (u z) ∧
        ∀ v, ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ 6 * (1 + r) * ‖v‖ ^ 2 := by
  set c := A (flat (projector q)) with hcdef
  set zG := A (flat (projector w)) with hzG
  set s : ℝ := if 0 ≤ ⟪q, w⟫ then 1 else -1 with hsdef
  have hs2 : s * s = 1 := by rw [hsdef]; split_ifs <;> norm_num
  have hsabs : |s| = 1 := by rw [hsdef]; split_ifs <;> norm_num
  have hsq : s * ⟪q, w⟫ = |⟪q, w⟫| := by
    rw [hsdef]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]
      ring
  set w' := s • w with hw'def
  have hw' : ‖w'‖ = 1 := by rw [hw'def, norm_smul, Real.norm_eq_abs, hsabs, hw, one_mul]
  have hproj : projector w' = projector w := projector_smul_of_sq s hs2 w
  obtain ⟨u, hcd, hu⟩ := KSEigen.lemma8_13 A hr0.le le_rfl hr0 hr hRIP w' hw'
  rw [hproj] at hcd hu
  have hsub : ∀ z ∈ ball c (51 / 100 * r), z ∈ closedBall zG r := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖z - c‖ < 51 / 100 * r := by rwa [mem_ball, dist_eq_norm] at hz
    have h2 : ‖c - zG‖ < r / 50 := hc
    calc ‖z - zG‖ = ‖(z - c) + (c - zG)‖ := by congr 1; abel
      _ ≤ ‖z - c‖ + ‖c - zG‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have hsub2 : ball c (51 / 100 * r) ⊆ ball zG (2 * r) := fun z hz =>
    closedBall_subset_ball (by linarith) (hsub z hz)
  have hip := inner_sq_lower A hr0 hr hRIP q w hw hc
  have habs : 1 / 2 ≤ |⟪q, w⟫| := by
    by_contra h
    push Not at h
    nlinarith [abs_nonneg ⟪q, w⟫, sq_abs ⟪q, w⟫]
  have hkey : ∀ z ∈ ball c (51 / 100 * r),
      orientedChart A q z = u z ∧
      IsGappedTopEigvec (KSEigen.adjointFamily A z) (99 / 100) (u z) ∧
      ∀ v, ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ 6 * (1 + r) * ‖v‖ ^ 2 := by
    intro z hz
    obtain ⟨hn1, -, hdist, heig, hder⟩ := hu z (hsub z hz)
    have hgap := gapped_of_lemma8_13 A z (u z) hn1 heig
    have hqu : 0 < ⟪q, u z⟫ := by
      have e : ⟪q, u z⟫ = s * ⟪q, w⟫ + ⟪q, u z - w'⟫ := by
        rw [inner_sub_right, hw'def, real_inner_smul_right]
        ring
      have hb : |⟪q, u z - w'⟫| ≤ ‖q‖ * ‖u z - w'‖ := abs_real_inner_le_norm _ _
      have hb2 : ‖q‖ * ‖u z - w'‖ ≤ 3 * r := by
        calc ‖q‖ * ‖u z - w'‖ ≤ 1 * ‖u z - w'‖ :=
              mul_le_mul_of_nonneg_right hq (norm_nonneg _)
          _ ≤ 3 * r := by rw [one_mul]; exact hdist.le
      rw [e, hsq]
      linarith [(abs_le.mp (hb.trans hb2)).1]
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
      · rw [h, if_pos hqu.le]
      · rw [h, inner_neg_right, if_neg (not_le.mpr (by linarith)), neg_neg]
    exact ⟨hchart, hgap, fun v => (hder v).2⟩
  exact ⟨u, hcd.mono hsub2, hkey⟩

end Chart

/-! ## 2. The component data of one graph and one sketch -/

section Component

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- **The component data of (A.36)** for the graph `G` (certificate matrix `Q G`, rational near
optimizer `X̄_G = Xbar G` of Lemma A.24) and the sign map `T` (operator `A_T`): the rational ball
`B̂_{G,T} = B(A_T(q_G q_Gᵀ), r/2)` of Lemma A.26 with `q_G = rationalAnchor X̄_G r`, the chart
`orientedChart A_T q_G` on `U = B(z̄, 51r/100)`, the constant `K = 6(1 + r)` of (8.27), and the
latent score `F_G` of (8.24) with the parameters (A.16), (A.18) and its modulus `a`. -/
def componentOf (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) (G : KSMain.Graph n)
    (T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool) :
    ComponentData (KSParams.sketchDim P.CT n) n where
  c := KSGlue.signSketchCLM T
    (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r))))
  ρ := (P.r : ℝ) / 2
  U := ball (KSGlue.signSketchCLM T
    (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r)))))
    (51 / 100 * (P.r : ℝ))
  u := orientedChart (KSGlue.signSketchCLM T)
    (KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r))
  K := 6 * (1 + (P.r : ℝ))
  F := latentScore (KSGlue.signSketchCLM T) (P.Γ : ℝ) (η : ℝ) (P.a : ℝ) (P.w : ℝ) (Q G)
  a := (P.a : ℝ)

/-- **The outputs of Lemma A.24 at a graph of `C̃`**: certified lower optima `ℓ_V, ℓ_W` of (A.23)
with tolerance `τ^cert_n = min{Δ/n, h/4}` (A.26), positive numerical depth (A.27), and the feasible
rational near optimizer `X̄_G ∈ 𝒦` with `s_G(X̄_G) ≥ ℓ_V` (the third conclusion of (A.24)). -/
structure CertifiedGraph (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (Xbar : Matrix (Fin n) (Fin n) ℚ) (lV lW : ℚ) : Prop where
  lowerV : CertifiedLower (value (P.Γ : ℝ) (η : ℝ) Q) lV (certificateTolerance n P.Δ P.h)
  lowerW : CertifiedLower (cappedValue (P.Γ : ℝ) (P.ν : ℝ) (η : ℝ) Q) lW
    (certificateTolerance n P.Δ P.h)
  depth : 0 < numericalDepth n P.Δ P.h lV lW
  feasible : (Xbar.map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (P.Γ : ℝ)
  near : (lV : ℝ) ≤ penalizedScore (η : ℝ) Q (Xbar.map (↑) : Matrix (Fin n) (Fin n) ℝ)

/-- `Γ ≥ 1` in `ℝ`. -/
private lemma one_le_Γ (P : KSParams.KSPublicParams d γ ε K L η RIPConst) : (1 : ℝ) ≤ P.Γ := by
  have h := P.Γ_ge_two
  have h' : (1 : ℚ) ≤ P.Γ := by linarith
  exact_mod_cast h'

/-- `n ≥ n₀` gives `n > 0`. -/
private lemma pos_of_n0 (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) : 0 < n :=
  lt_of_lt_of_le (by have := P.four_le_n0; omega) hn

/-- `0 < r ≤ 1/2000` in `ℝ`. -/
private lemma r_bounds (P : KSParams.KSPublicParams d γ ε K L η RIPConst) :
    (0 : ℝ) < P.r ∧ (P.r : ℝ) ≤ 1 / 2000 := by
  refine ⟨by exact_mod_cast P.r_pos, ?_⟩
  have h := (Rat.cast_le (K := ℝ)).mpr P.r_le
  push_cast at h
  linarith

/-- **The conclusions of Lemma A.26 used here** (`KSLocal.lemmaA26_params` at an exact optimizer
`Y` and a top eigenvector `w_G` of `Y`): `‖q_G‖ ≤ 1`, `‖z̄ − z_G‖ < r/50` with
`z_G = A_T(w_G w_Gᵀ)`, `B̂ ⊆ 𝒵`, and the latent tail (A.32). -/
private lemma a26_conclusions (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) {Q : Matrix (Fin n) (Fin n) ℝ} {Xbar : Matrix (Fin n) (Fin n) ℚ} {lV lW : ℚ}
    (hG : CertifiedGraph P Q Xbar lV lW)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) :
    ‖KSLocal.ratVec (KSLocal.rationalAnchor Xbar P.r)‖ ≤ 1 ∧
      (∃ w : E n, ‖w‖ = 1 ∧
        ‖KSGlue.signSketchCLM T
            (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor Xbar P.r)))) -
          KSGlue.signSketchCLM T (flat (projector w))‖ < (P.r : ℝ) / 50) ∧
      closedBall (KSGlue.signSketchCLM T
          (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor Xbar P.r))))) ((P.r : ℝ) / 2) ⊆
        publicCube (KSParams.sketchDim P.CT n) ∧
      (KSLocal.latentLaw (KSGlue.signSketchCLM T) (P.Γ : ℝ) (η : ℝ) (P.a : ℝ) (P.w : ℝ) Q
          (P.β : ℝ) : Measure (E (KSParams.sketchDim P.CT n)))
        (publicCube (KSParams.sketchDim P.CT n) \
          closedBall (KSGlue.signSketchCLM T
            (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor Xbar P.r))))) ((P.r : ℝ) / 2))
        ≤ ENNReal.ofReal (Real.exp (-9 * n)) := by
  have hn0 := pos_of_n0 P hn
  have hΓ1 := one_le_Γ P
  obtain ⟨⟨Y, hY, hYv⟩, hub⟩ := value_isGreatest hn0 (P.Γ : ℝ) (η : ℝ) hΓ1 Q
  have hopt : ∀ X ∈ feasibleSet (P.Γ : ℝ),
      penalizedScore (η : ℝ) Q X ≤ penalizedScore (η : ℝ) Q Y := by
    intro X hX
    rw [hYv]
    exact hub ⟨X, hX, rfl⟩
  have hsize : 1 / (n : ℝ) ≤ 1 - (P.ν : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (P.spectral_cap_margin n hn)
    push_cast at h
    linarith
  have hW := cappedValue_isGreatest hn0 (P.Γ : ℝ) (P.ν : ℝ) (η : ℝ) hΓ1 hsize Q
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max hY.1.isHermitian.eigenvalues
  have hV : CertifiedLower (penalizedScore (η : ℝ) Q Y) lV (certificateTolerance n P.Δ P.h) := by
    rw [hYv]
    exact hG.lowerV
  obtain ⟨hq1, hcen, -, -, hcube, htail⟩ := KSLocal.lemmaA26_params P n (KSGlue.signSketchCLM T)
    (KSGlue.rankTwoRIP_bridge hT) Q Y hY hopt _ hW j hj lV lW hV hG.lowerW hG.depth Xbar
    hG.feasible hG.near
  exact ⟨hq1, ⟨_, hY.1.isHermitian.eigenvectorBasis.orthonormal.1 j, hcen⟩, hcube, htail⟩

/-- The chart of `componentOf` on its open set `U`: Lemma 8.13 with the orientation step of
Lemma A.26, from the conclusions of Lemma A.26. -/
private lemma componentOf_chart (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) {Q : Matrix (Fin n) (Fin n) ℝ} {Xbar : Matrix (Fin n) (Fin n) ℚ} {lV lW : ℚ}
    (hG : CertifiedGraph P Q Xbar lV lW)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) :
    ∃ u : E (KSParams.sketchDim P.CT n) → E n,
      ContDiffOn ℝ 2 u (ball (KSGlue.signSketchCLM T
        (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor Xbar P.r)))))
        (51 / 100 * (P.r : ℝ))) ∧
      ∀ z ∈ ball (KSGlue.signSketchCLM T
          (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor Xbar P.r)))))
          (51 / 100 * (P.r : ℝ)),
        orientedChart (KSGlue.signSketchCLM T)
            (KSLocal.ratVec (KSLocal.rationalAnchor Xbar P.r)) z = u z ∧
          IsGappedTopEigvec (KSEigen.adjointFamily (KSGlue.signSketchCLM T) z) (99 / 100) (u z) ∧
          ∀ v, ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ 6 * (1 + (P.r : ℝ)) * ‖v‖ ^ 2 := by
  obtain ⟨hq1, ⟨w, hw, hcen⟩, -, -⟩ := a26_conclusions P hn hG hT
  obtain ⟨hr0, hr⟩ := r_bounds P
  exact chart_spec (KSGlue.signSketchCLM T) hr0 hr (KSGlue.rankTwoRIP_bridge hT) _ w hq1 hw hcen

/-- **`ComponentData.Valid` for the actual component data** (the hypothesis `hD`): for `n ≥ n₀`, a
graph whose Lemma A.24 outputs certify `G ∈ C̃`, and a sign map with rank-two RIP of distortion
`r`, the data `componentOf` satisfy the hypotheses of Lemma 8.14 with `β, σ, R` of (A.18), (A.20):
Lemma 8.13 with the orientation of Lemma A.26, concavity of `F_G + a‖·‖²`, and (A.20). -/
theorem componentOf_valid (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) {G : KSMain.Graph n} {lV lW : ℚ}
    (hG : CertifiedGraph P (Q G) (Xbar G) lV lW)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) :
    (componentOf P Q Xbar G T).Valid (P.β : ℝ) (P.σ : ℝ) (P.R : ℝ) := by
  obtain ⟨u, hcd, hu⟩ := componentOf_chart P hn hG hT
  obtain ⟨hr0, -⟩ := r_bounds P
  set A := KSGlue.signSketchCLM T with hA
  set q := KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r) with hq
  have hball : closedBall (A (flat (projector q))) ((P.r : ℝ) / 2) ⊆
      ball (A (flat (projector q))) (51 / 100 * (P.r : ℝ)) :=
    closedBall_subset_ball (by linarith)
  have hfd : ∀ z ∈ ball (A (flat (projector q))) (51 / 100 * (P.r : ℝ)),
      fderiv ℝ (orientedChart A q) z = fderiv ℝ u z := fun z hz =>
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun y hy => (hu y hy).1)
  have hcont : ContDiffOn ℝ 2 (orientedChart A q)
      (ball (A (flat (projector q))) (51 / 100 * (P.r : ℝ))) :=
    hcd.congr fun z hz => (hu z hz).1
  have hunit : ∀ z ∈ closedBall (A (flat (projector q))) ((P.r : ℝ) / 2),
      ‖orientedChart A q z‖ = 1 := by
    intro z hz
    rw [(hu z (hball hz)).1]
    exact (hu z (hball hz)).2.1.1
  have hsec : ∀ z ∈ closedBall (A (flat (projector q))) ((P.r : ℝ) / 2), ∀ v,
      ‖fderiv ℝ (fun z' => fderiv ℝ (orientedChart A q) z' v) z v‖ ≤
        6 * (1 + (P.r : ℝ)) * ‖v‖ ^ 2 := by
    intro z hz v
    have hz' := hball hz
    have hev : (fun z' => fderiv ℝ (orientedChart A q) z' v) =ᶠ[nhds z]
        (fun z' => fderiv ℝ u z' v) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz') fun y hy => by
        show fderiv ℝ (orientedChart A q) y v = fderiv ℝ u y v
        rw [hfd y hy]
    rw [hev.fderiv_eq]
    exact (hu z hz').2.2 v
  have hη0 : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast P.η_pos.le
  have hw0 : (0 : ℝ) ≤ (P.w : ℝ) := by
    have := P.one_le_w
    have h : (0 : ℚ) ≤ P.w := by linarith
    exact_mod_cast h
  have hne : (feasibleSet (P.Γ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty :=
    ⟨barycenter n, barycenter_feasible (pos_of_n0 P hn) (one_le_Γ P)⟩
  have hscale : 6 * (1 + (P.r : ℝ)) * ((P.R : ℝ) + 2) / (P.σ : ℝ) ^ 2 ≤
      2 * (P.β : ℝ) * (P.a : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr P.scale_two
    push_cast at h
    calc 6 * (1 + (P.r : ℝ)) * ((P.R : ℝ) + 2) / (P.σ : ℝ) ^ 2 =
        6 * ((P.R : ℝ) + 2) * (1 + (P.r : ℝ)) / (P.σ : ℝ) ^ 2 := by ring
      _ ≤ 2 * (P.β : ℝ) * (P.a : ℝ) := h
  exact
    { ρ_pos := (by positivity : (0 : ℝ) < (P.r : ℝ) / 2)
      isOpen := isOpen_ball
      ball_sub := hball
      contDiff := hcont
      unit := hunit
      second := hsec
      contF := (KSLocal.latentScore_continuous A (P.Γ : ℝ) (η : ℝ) (P.a : ℝ) (P.w : ℝ)
        (Q G)).continuousOn
      concave := KSLogConcave.F_plus_concave_of_latentScore A (P.Γ : ℝ) (η : ℝ) (P.a : ℝ)
        (P.w : ℝ) hη0 hw0 (Q G) hne (convex_closedBall _ _)
      scale := hscale }

/-- **`ComponentData.Localized` for the actual component data** (the hypothesis `hL`): the rational
ball lies in the public cube `𝒵 = [-3,3]^m` and the latent Gibbs law gives `𝒵 \ B̂` mass at most
`e^{-9n}` ((A.32)), by `ComponentData.localized_of_lemmaA26` from `KSLocal.lemmaA26_params`. -/
theorem componentOf_localized (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) {G : KSMain.Graph n} {lV lW : ℚ}
    (hG : CertifiedGraph P (Q G) (Xbar G) lV lW)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) :
    (componentOf P Q Xbar G T).Localized (publicCube (KSParams.sketchDim P.CT n)) (P.β : ℝ) := by
  obtain ⟨-, -, hcube, htail⟩ := a26_conclusions P hn hG hT
  exact ComponentData.localized_of_lemmaA26 (KSGlue.signSketchCLM T) (P.Γ : ℝ) (η : ℝ) (P.a : ℝ)
    (P.w : ℝ) (P.β : ℝ) (Q G) rfl hcube htail

/-- **The gapped chart** (the hypothesis `heig`): on `B̂_{G,T}` the chart of `componentOf` is a
gapped top eigenvector of `A_T* z` with gap `99/100` (Lemma 8.13, `gapped_of_lemma8_13`). -/
theorem componentOf_gapped (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) {G : KSMain.Graph n} {lV lW : ℚ}
    (hG : CertifiedGraph P (Q G) (Xbar G) lV lW)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) :
    ∀ z ∈ closedBall (componentOf P Q Xbar G T).c (componentOf P Q Xbar G T).ρ,
      IsGappedTopEigvec (KSEigen.adjointFamily (KSGlue.signSketchCLM T) z) (99 / 100)
        ((componentOf P Q Xbar G T).u z) := by
  obtain ⟨u, -, hu⟩ := componentOf_chart P hn hG hT
  obtain ⟨hr0, -⟩ := r_bounds P
  intro z hz
  have hz0 : z ∈ closedBall (KSGlue.signSketchCLM T
      (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r)))))
      ((P.r : ℝ) / 2) := hz
  have hz' := closedBall_subset_ball (by linarith : (P.r : ℝ) / 2 < 51 / 100 * (P.r : ℝ)) hz0
  show IsGappedTopEigvec _ _ (orientedChart (KSGlue.signSketchCLM T)
    (KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r)) z)
  rw [(hu z hz').1]
  exact (hu z hz').2.1

/-- **Score sensitivity** (the sentence after (8.24); the hypothesis `hsens`): if the certificate
matrices of edge-adjacent graphs differ by at most `L` in entrywise `ℓ¹`, the latent scores of
`componentOf` differ by at most `Δ/n = ΓL/n` at every point and on every sketch. -/
theorem componentOf_sens (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ} (hn0 : 0 < n)
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ G G', KSMain.EdgeAdjacent G G' → entrywiseL1 (Q G - Q G') ≤ (L : ℝ))
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) {G G' : KSMain.Graph n}
    (hadj : KSMain.EdgeAdjacent G G') (T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool)
    (z : E (KSParams.sketchDim P.CT n)) :
    |(componentOf P Q Xbar G T).F z - (componentOf P Q Xbar G' T).F z| ≤ (P.Δ : ℝ) / n := by
  have hΓ0 : (0 : ℝ) ≤ P.Γ := le_trans zero_le_one (one_le_Γ P)
  have h := KSGlue.latentScore_edge_sensitivity hn0 (KSGlue.signSketchCLM T) (P.Γ : ℝ) (η : ℝ)
    (P.a : ℝ) (P.w : ℝ) (L : ℝ) hΓ0 Q hQ hadj z
  have hΔ : (P.Δ : ℝ) = (P.Γ : ℝ) * (L : ℝ) := by
    rw [P.Δ_eq]
    push_cast
    ring
  rw [hΔ]
  exact h

/-- The chart of `componentOf` is measurable on every sketch (the measurable tie rule of
`KSCompare.measurable_topEigvec_sketch`, oriented by the anchor). -/
theorem measurable_componentOf_u (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) (G : KSMain.Graph n)
    (T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool) :
    Measurable (componentOf P Q Xbar G T).u :=
  measurable_orientedChart _ _

end Component

/-! ## 3. Public parameters and the closed privacy theorem -/

section Closure

open PurePrivacy1694.KSA37

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- `ϑ_n = 2^{-20n}/(4 N_grid)` of A.4.5, the failure probability of each Lemma A.28 estimate, with
`N_grid` the number of keys of the key cube. -/
def cacheFailure {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp) : ℝ :=
  ((2 : ℝ) ^ (20 * n))⁻¹ / (4 * I.keyBox.card)

/-- **`FieldParams` from the public parameters**: for `n ≥ n₀`, inputs whose `α, ξ` are those of
`KSParams.KSPublicParams`, a mesh `0 < h_y ≤ min{1/n, ξ/(64(1+L_y)n)}` (A.39) and a key cube with
`K_grid ≥ (R+1)/h_y`, the facts of `KSField.FieldParams` hold with `ζ = ξ/32`, `ϑ = ϑ_n`. -/
theorem FieldParams.of_publicParams (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) {Sk Tp : Type} (I : A37Inputs n Sk Tp) (hα : I.α = (P.α : ℝ))
    (hξ : I.ξ = (P.ξ : ℝ)) (hhy0 : 0 < I.hy)
    (hhy : I.hy ≤ min (1 / (n : ℝ)) (I.ξ / (64 * (1 + Ly I (P.σ : ℝ)) * n)))
    (hK : (I.R + 1) / I.hy ≤ I.Kgrid) :
    FieldParams I (P.β : ℝ) (P.σ : ℝ) (I.ξ / 32) (cacheFailure I) where
  one_le_n := pos_of_n0 P hn
  β_nonneg := by exact_mod_cast P.β_pos.le
  σ_pos := by exact_mod_cast P.one_le_σ
  α_nonneg := by rw [hα]; exact_mod_cast P.α_pos.le
  α_le_half := by
    rw [hα]
    have h := (Rat.cast_le (K := ℝ)).mpr P.α_le_half
    push_cast at h
    exact h
  ξ_le_one := by
    rw [hξ]
    have h := (Rat.cast_le (K := ℝ)).mpr P.ξ_le
    push_cast at h
    linarith
  hy_pos := hhy0
  hy_le_inv := hhy.trans (min_le_left _ _)
  hy_le_ξ := hhy.trans (min_le_right _ _)
  key_cube := hK
  ζ_eq := rfl
  ϑ_nonneg := by unfold cacheFailure; positivity
  ϑ_card := by
    unfold cacheFailure
    have hc : (I.keyBox.card : ℝ) ≠ 0 := by
      rw [card_keyBox]
      positivity
    apply le_of_eq
    field_simp

/-- **Public-parameter facts on the inputs of Algorithm A.37** used by the privacy proof besides
`KSA37.ParamsMatch`: `α, M, R` of (A.19)–(A.21); `v = σ²/(αn)` and `K_ref = 12n` of (A.53); the
mesh (A.39) and the key cube `K_grid ≥ (R+1)/h_y` of A.4.5; the walk parameters (A.41) with the
mixing constant `C`. -/
structure InputsMatch (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ} {Sk Tp : Type}
    (I : A37Inputs n Sk Tp) (C : ℝ) : Prop where
  α_eq : I.α = (P.α : ℝ)
  Mr_eq : I.Mr = (P.M : ℝ)
  R_eq : I.R = (P.R : ℝ)
  v_eq : I.v = (P.σ : ℝ) ^ 2 / ((P.α : ℝ) * n)
  Kref_eq : I.Kref = 12 * n
  hy_pos : 0 < I.hy
  hy_le : I.hy ≤ min (1 / (n : ℝ)) (I.ξ / (64 * (1 + Ly I (P.σ : ℝ)) * n))
  key_cube : (I.R + 1) / I.hy ≤ I.Kgrid
  walk : WalkParams I C (P.σ : ℝ)

/-- **`CertifiedGraph` from the Lemma A.24 specifications**: on a graph of `C̃` (`I.certified G`),
the certified optima of `A37Inputs.A24Spec` and the near optimizer `X̄_G` give the data of
Lemma A.26. -/
theorem certifiedGraph_of_A24Spec (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    {Sk Tp : Type} (I : A37Inputs n Sk Tp) (hm : ParamsMatch P I)
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ)
    (hA24 : I.A24Spec (fun G => value (KSGlue.ksGamma K η : ℝ) η (Q G))
      (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) P.ν η (Q G)))
    (hXbar : ∀ G, I.certified G →
      ((Xbar G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (KSGlue.ksGamma K η : ℝ) ∧
        (I.lowerV G : ℝ) ≤ penalizedScore (η : ℝ) (Q G) ((Xbar G).map (↑)))
    {G : KSMain.Graph n} (hG : I.certified G) :
    CertifiedGraph P (Q G) (Xbar G) (I.lowerV G) (I.lowerW G) := by
  have hΓ : ((KSGlue.ksGamma K η : ℚ) : ℝ) = (P.Γ : ℝ) := by
    rw [P.Γ_eq]
    rfl
  have h1 : CertifiedLower (value (KSGlue.ksGamma K η : ℝ) η (Q G)) (I.lowerV G)
      (certificateTolerance n I.Δ I.h) := (hA24 G).1
  have h2 : CertifiedLower (cappedValue (KSGlue.ksGamma K η : ℝ) P.ν η (Q G)) (I.lowerW G)
      (certificateTolerance n I.Δ I.h) := (hA24 G).2
  have h3 : 0 < numericalDepth n I.Δ I.h (I.lowerV G) (I.lowerW G) := hG
  obtain ⟨h4, h5⟩ := hXbar G hG
  rw [hm.Δ_eq, hm.h_eq] at h1 h2 h3
  rw [hΓ] at h1 h2 h4
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Privacy of Algorithm A.37 with the actual component data** (`a37Law_private_closed_dyadic`
with `D := componentOf P Q X̄`): for `n ≥ n₀`, the sign sketches of (A.17), a certificate family `Q`
of edge sensitivity `L` (Lemma A.25), the outputs of Lemma A.24 (`hA24`, `hXbar`), the Lemma A.28
estimates of `log(C_σ J⁺_{G,T})` (`hA28`), the RIP probability of (A.50) and the cited constants,
the output law of the dyadic Algorithm A.37 is `ε`-edge private. The hypotheses `hD`, `hL`, `heig`,
`hsens` of the component data and the public-parameter facts `hP`, `hE`, `hεa`, `hb1`, `hq0`,
`hweight`, `hε` are discharged. -/
theorem a37Law_private_componentOf {C : ℝ} (hC0 : 0 < C) (hC : KSCached.WalkConstant C)
    (hPre : PrekopaMarginal) (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) {Tp : Type} [Fintype Tp] [Nonempty Tp]
    (I : A37Inputs n (Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool) Tp)
    (hm : ParamsMatch P I) (hI : InputsMatch P I C)
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ G G', KSMain.EdgeAdjacent G G' → entrywiseL1 (Q G - Q G') ≤ (L : ℝ))
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ)
    (hA24 : I.A24Spec (fun G => value (KSGlue.ksGamma K η : ℝ) η (Q G))
      (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) P.ν η (Q G)))
    (hXbar : ∀ G, I.certified G →
      ((Xbar G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (KSGlue.ksGamma K η : ℝ) ∧
        (I.lowerV G : ℝ) ≤ penalizedScore (η : ℝ) (Q G) ((Xbar G).map (↑)))
    {Cσ Wout : ℝ} (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf (P.β : ℝ) (P.σ : ℝ) Cσ (componentOf P Q Xbar))
      (fun T => KSMain.RankTwoRIP (P.r : ℝ) T) (I.ξ / 32) (cacheFailure I) Wout)
    (hrip : 1 - Real.exp (-12 * n) ≤
      KSMain.eventProb (sketchLaw (Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool))
        {T | KSMain.RankTwoRIP (P.r : ℝ) T})
    (cutoff : ℕ) :
    KSMain.PureDP KSMain.EdgeAdjacent ε ((dyadicFinite I).a37Law cutoff P.q0) := by
  have hn0 := pos_of_n0 P hn
  have hP := FieldParams.of_publicParams P hn I hI.α_eq hm.ξ_eq hI.hy_pos hI.hy_le hI.key_cube
  have hE := EnvParams.of_publicParams P hn I hI.α_eq hI.Mr_eq hm.bσ_eq hI.R_eq hI.v_eq
    hI.Kref_eq hm.Δ_eq hm.ξ_eq hm.εa_eq
  have hΓq : KSGlue.ksGamma K η = P.Γ := by
    rw [P.Γ_eq]
    rfl
  have hΔ : I.Δ = KSGlue.ksGamma K η * L := by rw [hm.Δ_eq, P.Δ_eq, hΓq]
  have hΓ0 : (0 : ℚ) ≤ KSGlue.ksGamma K η := by
    rw [hΓq]
    have := P.Γ_ge_two
    linarith
  have hD : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (P.r : ℝ) T →
      (componentOf P Q Xbar G T).Valid (P.β : ℝ) (P.σ : ℝ) I.R := by
    intro G hG T hT
    rw [hI.R_eq]
    exact componentOf_valid P hn Q Xbar (certifiedGraph_of_A24Spec P I hm Q Xbar hA24 hXbar hG) hT
  have hL : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (P.r : ℝ) T →
      (componentOf P Q Xbar G T).Localized (publicCube (KSParams.sketchDim P.CT n)) (P.β : ℝ) :=
    fun G hG T hT =>
      componentOf_localized P hn Q Xbar (certifiedGraph_of_A24Spec P I hm Q Xbar hA24 hXbar hG) hT
  have heig : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (P.r : ℝ) T →
      ∀ z ∈ closedBall (componentOf P Q Xbar G T).c (componentOf P Q Xbar G T).ρ,
        IsGappedTopEigvec (KSEigen.adjointFamily (KSGlue.signSketchCLM T) z) (99 / 100)
          ((componentOf P Q Xbar G T).u z) :=
    fun G hG T hT =>
      componentOf_gapped P hn Q Xbar (certifiedGraph_of_A24Spec P I hm Q Xbar hA24 hXbar hG) hT
  have hsens : ∀ G G', I.certified G → I.certified G' → KSMain.EdgeAdjacent G G' →
      ∀ T, KSMain.RankTwoRIP (P.r : ℝ) T → ∀ z,
        |(componentOf P Q Xbar G T).F z - (componentOf P Q Xbar G' T).F z| ≤ (I.Δ : ℝ) / n := by
    intro G G' _ _ hadj T _ z
    rw [hm.Δ_eq]
    exact componentOf_sens P hn0 Q hQ Xbar hadj T z
  have hsum : I.εp + I.s = (P.εbar : ℝ) := by
    rw [hm.εp_eq, hm.s_eq]
    exact_mod_cast P.εp_add_s
  have hεbar : (0 : ℝ) < P.εbar := by exact_mod_cast P.εbar_pos
  have hεa : I.εa ≤ I.εp := by
    rw [hm.εa_eq, hm.εp_eq]
    exact_mod_cast P.εa_le_εp
  have hb1 : I.εp + I.s ≤ 1 := by
    rw [hsum]
    exact_mod_cast P.εbar_le_one
  have hq0 : 2 / (I.εp + I.s) ≤ (P.q0 : ℝ) := by
    rw [hsum, div_le_iff₀ hεbar]
    exact_mod_cast P.q0_ge
  have hweight : cutoff ≤ n → KS.repairWeight n P.q0 ≤ 1 / 2 := fun _ => by
    unfold KS.repairWeight
    exact P.cutoff_repair n hn
  have hε : 2 * (I.εp + I.s) ≤ ε := by
    rw [hsum]
    exact P.two_εbar_le
  exact a37Law_private_closed_dyadic hC0 hC hPre (componentOf P Q Xbar)
    (fun T => KSMain.RankTwoRIP (P.r : ℝ) T) hP hI.walk hE hCσ hA28
    (publicCube_compact _) (KSLocal.publicCube_volume_pos _).ne'
    (fun T => KSEigen.adjointFamily (KSGlue.signSketchCLM T))
    (fun T z => adjointFamily_symmetric _ z) (by norm_num : (0 : ℝ) < 99 / 100) hD hL heig hsens
    hrip Q (KSGlue.ksGamma K η) L hΔ hΓ0 (η : ℝ) (P.ν : ℝ) hQ hA24 cutoff P.q0 ε hεa hb1 hq0
    hweight hε

/-- **The privacy clause of Algorithm A.37** for a certificate family `Q` and public parameters
`P`: for every mixing constant `C` (`WalkConstant`), under `PrekopaMarginal`, at every size
`n ≥ n₀` and for all inputs matching `P`, the specifications of Lemmas A.24 (`hA24`, `X̄_G`) and
A.28 for the component data `componentOf P (Q n) X̄`, and the RIP probability of (A.50), the
dyadic Algorithm A.37 is `ε`-edge private. -/
def A37PrivacyClause (P : KSParams.KSPublicParams d γ ε K L η RIPConst)
    (Q : ∀ n : ℕ, KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ {C : ℝ}, 0 < C → KSCached.WalkConstant C → PrekopaMarginal →
    ∀ n : ℕ, P.n0 ≤ n → ∀ {Tp : Type} [Fintype Tp] [Nonempty Tp]
      (I : A37Inputs n (Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool) Tp),
      ParamsMatch P I → InputsMatch P I C →
      ∀ Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ,
      I.A24Spec (fun G => value (KSGlue.ksGamma K η : ℝ) η (Q n G))
        (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) P.ν η (Q n G)) →
      (∀ G, I.certified G →
        ((Xbar G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (KSGlue.ksGamma K η : ℝ) ∧
          (I.lowerV G : ℝ) ≤ penalizedScore (η : ℝ) (Q n G) ((Xbar G).map (↑))) →
      ∀ {Cσ Wout : ℝ}, 0 < Cσ →
      I.A28Spec (logJOf (P.β : ℝ) (P.σ : ℝ) Cσ (componentOf P (Q n) Xbar))
        (fun T => KSMain.RankTwoRIP (P.r : ℝ) T) (I.ξ / 32) (cacheFailure I) Wout →
      1 - Real.exp (-12 * n) ≤
        KSMain.eventProb (sketchLaw (Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool))
          {T | KSMain.RankTwoRIP (P.r : ℝ) T} →
      ∀ cutoff : ℕ, KSMain.PureDP KSMain.EdgeAdjacent ε ((dyadicFinite I).a37Law cutoff P.q0)

/-- **The privacy clause holds** for every certificate family of edge sensitivity `L`
(`a37Law_private_componentOf` at each size). -/
theorem a37Law_privacyClause (P : KSParams.KSPublicParams d γ ε K L η RIPConst)
    (Q : ∀ n : ℕ, KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
      entrywiseL1 (Q n G - Q n G') ≤ (L : ℝ)) :
    A37PrivacyClause P Q := by
  intro C hC0 hC hPre n hn Tp _ _ I hm hI Xbar hA24 hXbar Cσ Wout hCσ hA28 hrip cutoff
  exact a37Law_private_componentOf hC0 hC hPre P hn I hm hI (Q n) (hQ n) Xbar hA24 hXbar hCσ
    hA28 hrip cutoff

/-- **Privacy and utility with the same rational certificate**: from the published inputs of
Lemma 8.6 (`1 < d`), the witnesses `B, ℓ, k, t, s₀, K, L, η` of `KSA37.a37Law_utility_rat` (rational
`t`, `s₀`) give, for every choice of public parameters, both the utility clause and the privacy
clause for the certificate `certQ B ℓ k t (certK₀ B t) s₀`. -/
theorem a37Law_private_rat (hd : 1 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G -
          KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G') ≤ (L : ℝ)) ∧
      ∀ {RIPConst : ℚ → ℕ → Prop} (prm : KSParams.KSPublicParams d γ ε K L η RIPConst),
        A37UtilityClause prm B ℓ k (t : ℝ) (s₀ : ℝ) ∧
          A37PrivacyClause prm
            (fun n G =>
              KSCert.certQ (n := n) B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G) := by
  obtain ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hU⟩ :=
    a37Law_utility_rat (ε := ε) hd hγ0 hγ1 hW hI
  exact ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge,
    fun prm => ⟨hU prm, a37Law_privacyClause prm _ hedge⟩⟩

/-! ### The RIP probability from the public parameters -/

/-- **A concrete sketch-constant predicate for `KSParams.KSPublicParams`**: `C` is sufficient for
distortion `δ` if the sign maps (A.17) with `m = sketchDim C n` have rank-two RIP of distortion `δ`
except with probability `e^{-12n}`, for every `n ≥ 1` (the requirement of [CP11, Theorem 2.3] on
`C_T` in Appendix A.4.3). -/
def SignRIPConst (δ : ℚ) (C : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 - Real.exp (-12 * n) ≤
    KSMain.eventProb (sketchLaw (Fin (KSParams.sketchDim C n) → Fin n → Fin n → Bool))
      {T | KSMain.RankTwoRIP (δ : ℝ) T}

/-- **Sufficient sketch constants exist** under the cited [CP11] bound `KSMain.RandomSignRIP`: the
hypothesis `hrip` of `KSParams.exists_publicParams` for `RIPConst = SignRIPConst`. -/
theorem signRIPConst_exists (hRIP : KSMain.RandomSignRIP) :
    ∀ δ : ℚ, 0 < δ → δ < 1 → ∃ C : ℕ, 1 ≤ C ∧ SignRIPConst δ C := by
  intro δ hδ0 hδ1
  obtain ⟨C, -, hC⟩ := rip_prob_of_RandomSignRIP hRIP (δ := (δ : ℝ)) (by exact_mod_cast hδ0)
    (by exact_mod_cast hδ1)
  refine ⟨⌈C⌉₊ + 1, by omega, fun n hn => hC n _ hn ?_⟩
  have h1 : (⌈C⌉₊ + 1) * n ≤ KSParams.sketchDim (⌈C⌉₊ + 1) n := KSParams.le_sketchDim _ n
  have h2 : C ≤ ((⌈C⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil C]
  calc C * n ≤ ((⌈C⌉₊ + 1 : ℕ) : ℝ) * n := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
    _ = (((⌈C⌉₊ + 1) * n : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (KSParams.sketchDim (⌈C⌉₊ + 1) n : ℝ) := by exact_mod_cast h1

/-- **The RIP probability of (A.50) from the public parameters**: with `RIPConst = SignRIPConst`,
the sketch constant `C_T` of `P` gives `P(rank-two RIP of distortion r) ≥ 1 − e^{-12n}`. -/
theorem rip_of_signRIPConst (P : KSParams.KSPublicParams d γ ε K L η SignRIPConst) {n : ℕ}
    (hn : 1 ≤ n) :
    1 - Real.exp (-12 * n) ≤
      KSMain.eventProb (sketchLaw (Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool))
        {T | KSMain.RankTwoRIP (P.r : ℝ) T} :=
  P.CT_rip n hn

end Closure

end

end PurePrivacy1694.KSField
