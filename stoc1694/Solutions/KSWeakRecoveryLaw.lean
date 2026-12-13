import Solutions.KSComponentData
import Solutions.KSA37Term2
import Solutions.KSA37Run

set_option autoImplicit false

/-!
# Theorem 8.1 at law level: privacy and utility of the law of Algorithm A.37

Source: STOC 2027 submission 1694, Theorem 8.1 (printed p.60) and its finite-bit form
Proposition A.23 (printed p.222), proved in "Proof of Proposition A.23 and Theorem 8.1"
(printed pp.250–251) with Algorithm A.37 (printed p.250); the planted-signal bound (8.28) of
Lemma 8.13 (printed p.74), the useful-graph event of Lemma 8.11 (printed p.72) and Lemma A.25.

## Main statements

1. **The first step of (8.28)** (`planted_overlap_of_signal`). If an optimizer `X_G` of the
   penalized score over `𝒦` scores strictly above the capped optimum
   `max{s_G(X) : X ∈ 𝒦, X ⪯ (1 − ν)I}`, then its top eigenvalue exceeds `1 − ν` (otherwise `X_G`
   would be feasible for the capped problem); trace one and positive semidefiniteness leave
   less than `ν` of trace off the top direction `w_G`, so `(v*)ᵀ X_G v* ≤ ⟪w_G, v*⟫² + ν`, and
   `(v*)ᵀ X_G v* > b` gives `|⟪w_G, v*⟫| ≥ √(b − ν)`. This is the sentence "The trace outside
   the top eigenspace of `X_G` is less than `ν`, so `|w_Gᵀ v*| > √(b − ν)`" of the proof of
   Lemma 8.13. (`KSUtility.lemma8_18_latent` takes exactly this conclusion as its hypothesis
   `hsignal`.)
2. **The planted signal on the rational ball** (`componentOf_signal`, `planted_signal_useful`).
   For a graph whose Lemma A.24 outputs certify it (`KSField.CertifiedGraph`), a sign map with
   rank-two RIP of distortion `r`, and an exact optimum gap with planted signal above `b` at
   every optimizer, the chart of `KSField.componentOf` satisfies
   `|⟪u(z), v*⟫| ≥ √b/4` on `B̂_{G,T}`: Lemma A.26 puts `B̂_{G,T}` inside `B(z_G, r)`, Lemma 8.13
   with (8.28) (`KSEigen.lemma8_13_signal`) gives `⟪u_G(z), s* v*⟫ ≥ √(b − ν) − 3r ≥ √b/4` there
   (`signal_margin` of the public parameters), and the chart of `componentOf` is `±u_G(z)`
   (both are gapped top eigenvectors of `A_T* z`). On the useful event (A.29) of Lemma A.25
   these are the hypotheses `hsig` of `KSField.hterm2_useful` and `KSField.A37UtilityClosed`.
3. **Theorem 8.1 for the law of Algorithm A.37** (`weakRecovery_lawLevel`). Under the
   hypotheses of Theorem 8.1 on `d, γ, ε` and the cited results, there are public data
   `pub : A37Public d γ ε` (the rational certificate of Lemma A.25, the public parameters
   (A.16)–(A.22) and the mixing constant `C_mix` of (A.41)), `c₀ = a_* > 0`, `c₁ > 0` and
   `n₀ ≥ d(1 + γ)` such that, for every size `n` and every input `I` of Algorithm A.37 whose
   oracle outputs meet their specifications (`A37OracleSpec pub I`), the law
   `(dyadicFinite I).a37Law n₀(pub) q₀(pub)` is pure `ε`-edge private, and for every even
   `n ≥ n₀` and balanced `x` its absolute overlap with `x` is at least `c₀` except with
   probability at most `e^{-c₁ n}` over `G ∼ SBM(d, γ, x)` and the algorithm.
4. **The same for the tape function** (`weakRecovery_lawLevel_run`): the law of `a37Run` on a
   uniform tape of `bitsA37` fair bits, i.e. the law a `RandAlg` implementing `a37Run` produces
   (`KSA37.a37Run_law_dyadicFinite`).

## Remaining hypotheses of `weakRecovery_lawLevel`

* The paper's hypotheses `0 < ε`, `0 < γ < 1` and `γ²d > 1` (they imply `d > 1`, hence the
  paper's `d > 0` and the `1 < d` needed by `KSA37.a37Law_utility_rat`).
* Cited results: `KSMain.WalkWitness`, `KSMain.BetheHessianInertia` ([MRW24], [BLM18]),
  `KSMain.RandomSignRIP` ([CP11]), `Cited.PrekopaMarginal`, `Cited.LV07Isoperimetry`,
  `Cited.LV07Mixing` ([LV07]).
* Oracle specifications and public-parameter facts on the inputs, bundled in
  `A37OracleSpec pub I`: `KSA37.ParamsMatch` and `KSField.InputsMatch` (the constants carried by
  `I` are those of `pub`, the mesh (A.39), the key cube, the walk parameters (A.41) with
  `C_mix`); Lemma A.24 (`A24Spec` for the exact optima and the near-optimal feasible rational
  `X̄_G`); Lemma A.28 (`A28Spec` for the exact log-integral `log(C_σ J⁺_{G,T})` of
  `componentOf`). These are what the [C] layer must establish for its oracles.

## Deviations from the paper

* The paper's hypothesis `d > 0` is omitted: `γ²d > 1` with `0 < γ < 1` gives `d > 1`.
* The size cutoff of step 1 of Algorithm A.37 is `n₀(pub)` (the public cutoff of
  `KSParams.KSPublicParams`); below it the output law is the uniform canonical law, which is
  graph-independent and hence private. The utility size `n₀` may be larger than the cutoff.
* The chart of `componentOf` is the tie-broken top eigenvector oriented by the rational anchor
  (see `KSComponentData`); its planted signal is stated in absolute value, which is what
  `KSField.hterm2_useful` uses, and it does not depend on the orientation.
* The finite simulation is the dyadic instance `KSA37.dyadicFinite I` of `KSA35`; its tape
  encodings `eS`, `eT` in the corollary are arbitrary.
-/

open MeasureTheory Metric
open scoped BigOperators RealInnerProductSpace

namespace PurePrivacy1694.KSA37

open PurePrivacy1694KSScoreSensitivity KS1694ActualUsefulGraph PurePrivacy1694KSCertifiedDepth
  KS1694RIP

noncomputable section

/-! ## 1. The first step of (8.28) -/

section Signal

/-- **The first step of (8.28)** (proof of Lemma 8.13, printed p.74): if an optimizer `Y = X_G`
of the penalized score over `𝒦` scores strictly above the capped optimum `W` over
`{X ∈ 𝒦 : X ⪯ (1 − ν)I}`, and `(v*)ᵀ Y v* > b` for a unit `v*`, then the top unit eigenvector
`w_G` of `Y` satisfies `|⟪w_G, v*⟫| ≥ √(b − ν)`. -/
theorem planted_overlap_of_signal {n : ℕ} {Γ ν η b W : ℝ} (hν : 0 ≤ ν)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ ν) W)
    (hgap : W < penalizedScore η Q Y) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (hsig : b < ⟪v, Y.toEuclideanLin v⟫) :
    Real.sqrt (b - ν) ≤ |⟪hY.1.isHermitian.eigenvectorBasis j, v⟫| := by
  -- the top eigenvalue exceeds `1 - ν`: otherwise `Y` is feasible for the capped problem
  have hYnot := KS1694Direction.not_cap_of_score_gt Γ ν η W Q Y hY hW hgap
  obtain ⟨i, hi⟩ :=
    KS1694Direction.exists_eigenvalue_gt_of_not_cap Y hY.1.isHermitian (1 - ν) hYnot
  have hj : 1 - ν < hY.1.isHermitian.eigenvalues j := hi.trans_le (hmax i)
  -- less than `ν` of trace off the top direction
  have hup := KS1694Direction.near_rankOne_quadratic_upper Y hY.1 hY.2.1 j ν hν hj v hv
  have hsq : b - ν ≤ ⟪hY.1.isHermitian.eigenvectorBasis j, v⟫ ^ 2 := by linarith
  calc Real.sqrt (b - ν) ≤ Real.sqrt (⟪hY.1.isHermitian.eigenvectorBasis j, v⟫ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = |⟪hY.1.isHermitian.eigenvectorBasis j, v⟫| := Real.sqrt_sq_eq_abs _

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- `n ≥ n₀` gives `n > 0`. -/
private lemma pos_of_n0' (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) : 0 < n :=
  lt_of_lt_of_le (by have := P.four_le_n0; omega) hn

/-- Planted signs are `±1`. -/
private lemma sign_cases' {n : ℕ} (x : KSMain.Label n) (i : Fin n) :
    KSMain.sign (x i) = 1 ∨ KSMain.sign (x i) = -1 := by
  unfold KSMain.sign
  cases x i <;> simp

/-- **The planted signal (8.28) for the chart of `componentOf`**: for `n ≥ n₀`, a graph whose
Lemma A.24 outputs certify it, a sign map with rank-two RIP of distortion `r`, a positive gap
`W_G < V_G` of the exact optima and planted signal `(v*)ᵀ X v* > b` at every optimizer `X` of
`V_G`, the chart of `KSField.componentOf` satisfies `|⟪u(z), v*⟫| ≥ √b/4` on the rational ball
`B̂_{G,T}` of Lemma A.26. -/
theorem componentOf_signal (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) {G : KSMain.Graph n} {lV lW : ℚ}
    (hG : KSField.CertifiedGraph P (Q G) (Xbar G) lV lW)
    (hgap : cappedValue (P.Γ : ℝ) (P.ν : ℝ) (η : ℝ) (Q G) < value (P.Γ : ℝ) (η : ℝ) (Q G))
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (hsig : ∀ X ∈ feasibleSet (P.Γ : ℝ),
      penalizedScore (η : ℝ) (Q G) X = value (P.Γ : ℝ) (η : ℝ) (Q G) →
        (P.b : ℝ) < ⟪v, X.toEuclideanLin v⟫)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) :
    ∀ z ∈ closedBall (KSField.componentOf P Q Xbar G T).c (KSField.componentOf P Q Xbar G T).ρ,
      Real.sqrt (P.b : ℝ) / 4 ≤ |⟪(KSField.componentOf P Q Xbar G T).u z, v⟫| := by
  have hn0 := pos_of_n0' P hn
  have hΓ1 : (1 : ℝ) ≤ P.Γ := by
    have h := P.Γ_ge_two
    have h' : (1 : ℚ) ≤ P.Γ := by linarith
    exact_mod_cast h'
  -- the latent optimum `X_G` and its top eigenvector `w_G`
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
  -- Lemma A.26: `B̂_{G,T} ⊆ B(z_G, r)`
  have hV : CertifiedLower (penalizedScore (η : ℝ) (Q G) Y) lV
      (certificateTolerance n P.Δ P.h) := by
    rw [hYv]
    exact hG.lowerV
  obtain ⟨-, -, -, hsub, -, -⟩ := KSLocal.lemmaA26_params P n (KSGlue.signSketchCLM T)
    (KSGlue.rankTwoRIP_bridge hT) (Q G) Y hY hopt _ hW j hj lV lW hV hG.lowerW hG.depth (Xbar G)
    hG.feasible hG.near
  -- the first step of (8.28)
  have hν0 : (0 : ℝ) ≤ P.ν := by exact_mod_cast P.ν_pos.le
  have hgapY : cappedValue (P.Γ : ℝ) (P.ν : ℝ) (η : ℝ) (Q G) <
      penalizedScore (η : ℝ) (Q G) Y := by
    rw [hYv]
    exact hgap
  have hov := planted_overlap_of_signal hν0 (Q G) Y hY hW hgapY j hj v hv (hsig Y hY hYv)
  -- Lemma 8.13 with (8.28) on `B(z_G, r)`
  have hw : ‖hY.1.isHermitian.eigenvectorBasis j‖ = 1 :=
    hY.1.isHermitian.eigenvectorBasis.orthonormal.1 j
  have hr0 : (0 : ℝ) < P.r := by exact_mod_cast P.r_pos
  have hr : (P.r : ℝ) ≤ 1 / 2000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr P.r_le
    push_cast at h
    linarith
  obtain ⟨u, -, hu, hsignal⟩ := KSEigen.lemma8_13_signal (KSGlue.signSketchCLM T) hr0.le le_rfl
    hr0 hr (KSGlue.rankTwoRIP_bridge hT) _ hw
  obtain ⟨s, hs, -, hsz⟩ := hsignal v hv _ hov
  have hm : Real.sqrt (P.b : ℝ) / 4 ≤ Real.sqrt ((P.b : ℝ) - (P.ν : ℝ)) - 3 * (P.r : ℝ) := by
    exact_mod_cast P.signal_margin
  intro z hz
  have hz0 : z ∈ closedBall (KSGlue.signSketchCLM T
      (flat (projector (KSLocal.ratVec (KSLocal.rationalAnchor (Xbar G) P.r)))))
      ((P.r : ℝ) / 2) := hz
  have hzG := ball_subset_closedBall (hsub hz0)
  obtain ⟨hn1, -, -, heig, -⟩ := hu z hzG
  -- the chart of `componentOf` is `±u_G(z)`
  have hgu := KSCompare.gapped_of_lemma8_13 (KSGlue.signSketchCLM T) z (u z) hn1 heig
  have hgc := KSField.componentOf_gapped P hn Q Xbar hG hT z hz
  have habs : |⟪(KSField.componentOf P Q Xbar G T).u z, v⟫| = |⟪u z, v⟫| := by
    rcases KSCompare.eq_or_eq_neg_of_gapped_gapped (KSCompare.adjointFamily_symmetric _ z)
      (by norm_num : (0 : ℝ) < 99 / 100) hgu hgc with h | h
    · rw [h]
    · rw [h, inner_neg_left, abs_neg]
  have hsv : ⟪u z, s • v⟫ ≤ |⟪u z, v⟫| := by
    rw [real_inner_smul_right]
    rcases hs with rfl | rfl
    · rw [one_mul]
      exact le_abs_self _
    · rw [neg_one_mul]
      exact neg_le_abs _
  have h1 := hsz z hzG
  rw [habs]
  linarith

/-- **The planted-signal input of term 2 on the useful event** (the hypothesis `hsig` of
`KSField.hterm2_useful` and `KSField.A37UtilityClosed`): for `n ≥ n₀`, inputs of Algorithm A.37
built from `P` whose lower optima meet Lemma A.24 and whose near optimizer `X̄_G` meets the third
conclusion of (A.24), every graph of the useful event (A.29) and every sign map with rank-two RIP
of distortion `r`, the chart of `componentOf` has planted signal `√b/4` on `B̂_{G,T}`. -/
theorem planted_signal_useful (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) {Tp : Type}
    (I : A37Inputs n (Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool) Tp)
    (hm : ParamsMatch P I) (B ℓ k : ℕ) (t s₀ : ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ)
    (hA24 : I.A24Spec
      (fun G => value (KSGlue.ksGamma K η : ℝ) η
        (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
      (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) P.ν η
        (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)))
    (hXbar : ∀ G, I.certified G →
      ((Xbar G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (KSGlue.ksGamma K η : ℝ) ∧
        (I.lowerV G : ℝ) ≤ penalizedScore (η : ℝ)
          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) ((Xbar G).map (↑)))
    (x : KSMain.Label n) :
    ∀ G ∈ usefulEvent B ℓ k t s₀ K η P.ν x, ∀ T, KSMain.RankTwoRIP (P.r : ℝ) T →
      ∀ z ∈ closedBall
          (KSField.componentOf P (fun G => KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)
            Xbar G T).c
          (KSField.componentOf P (fun G => KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)
            Xbar G T).ρ,
        Real.sqrt (P.b : ℝ) / 4 ≤
          |⟪(KSField.componentOf P (fun G => KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)
              Xbar G T).u z,
            KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i))⟫| := by
  intro G hG T hT
  have hn0 := pos_of_n0' P hn
  have hc := KSField.certified_of_useful P B ℓ k t s₀ hn hm hA24 x hG
  have hCG := KSField.certifiedGraph_of_A24Spec P I hm
    (fun G => KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) Xbar hA24 hXbar hc
  have hΓ : ((KSGlue.ksGamma K η : ℚ) : ℝ) = (P.Γ : ℝ) := by
    rw [P.Γ_eq]
    rfl
  have hb : ((KSGlue.ksSignal K η : ℚ) : ℝ) = (P.b : ℝ) := by
    rw [P.b_eq]
    rfl
  have hh : ((KSGlue.ksMargin η P.ν : ℚ) : ℝ) = (P.h : ℝ) := by
    rw [P.h_eq]
    rfl
  obtain ⟨hgap, hmax⟩ := hG
  rw [hΓ, hh] at hgap
  rw [hΓ, hb] at hmax
  have hh0 : (0 : ℝ) < P.h := by exact_mod_cast P.h_pos
  have hv := KS1694Recovery.normalizedPlanted_norm hn0 (fun i => KSMain.sign (x i)) (sign_cases' x)
  exact componentOf_signal P hn _ Xbar hCG (by linarith) _ hv hmax hT

end Signal

/-! ## 2. The public data and the oracle specifications of Algorithm A.37 -/

section Spec

/-- The sketch type of (A.17): sign maps `Fin m → Fin n → Fin n → Bool` with `m = sketchDim C_T n`. -/
abbrev SignSketch (CT n : ℕ) : Type := Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool

/-- **The public data of Algorithm A.37** for fixed `d, γ, ε`: the rational certificate
`Q_G = certQ B ℓ k t (certK₀ B t) s₀ G` of Lemma A.25 with its constants `K, L, η`, the public
parameters (A.16)–(A.22) (with sketch constants sufficient for [CP11], `KSField.SignRIPConst`), and
the mixing constant `C_mix` of (A.41). -/
structure A37Public (d γ ε : ℝ) where
  /-- Lemma 8.6: the degree cutoff `B`. -/
  B : ℕ
  /-- Lemma 8.6: the walk length `ℓ`. -/
  ℓ : ℕ
  /-- Proposition 8.5: the power `k`. -/
  k : ℕ
  /-- Lemma 8.6: the rational Bethe-Hessian parameter `t`. -/
  t : ℚ
  /-- (8.18): the rational shift `s₀`. -/
  s₀ : ℚ
  /-- (8.12): the row bound `K`. -/
  K : ℚ
  /-- (8.12): the edge sensitivity `L`. -/
  L : ℚ
  /-- (8.12): the planted signal `η`. -/
  η : ℚ
  /-- The public parameters (A.16)–(A.22). -/
  prm : KSParams.KSPublicParams d γ ε K L η KSField.SignRIPConst
  /-- (A.41): the mixing constant `C_mix` of the ball walk. -/
  Cmix : ℝ

variable {d γ ε : ℝ}

/-- The certificate matrix `Q_G` of the public data (Proposition 8.5 with rational `t`, `s₀`). -/
abbrev A37Public.certificate (pub : A37Public d γ ε) (n : ℕ) (G : KSMain.Graph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  KSCert.certQ pub.B pub.ℓ pub.k (pub.t : ℝ) (KSCert.certK₀ pub.B (pub.t : ℝ)) (pub.s₀ : ℝ) G

/-- **The oracle specifications of Algorithm A.37 at one size `n`**, for inputs `I` built from the
public data `pub`: the public-parameter facts (`ParamsMatch`, `InputsMatch`), Lemma A.24 (the
certified lower optima and the feasible near optimizer `X̄_G` with `s_G(X̄_G) ≥ ℓ_V`), and
Lemma A.28 (the cache field estimates `log(C_σ J⁺_{G,T})` of the component data built from `X̄`,
with `ζ = ξ/32`, `ϑ = ϑ_n` and output bound `W_out`). -/
structure A37OracleSpec (pub : A37Public d γ ε) {n : ℕ} {Tp : Type} [Fintype Tp] [Nonempty Tp]
    (I : A37Inputs n (SignSketch pub.prm.CT n) Tp) where
  /-- (A.16), (A.19), (A.20): the constants `Δ, h, ε_a, ε_p, s, ξ, b_σ` of `I` are those of `pub`. -/
  params : ParamsMatch pub.prm I
  /-- (A.19)–(A.21), (A.39), (A.41), (A.53): `α, M, R, v, K_ref`, the mesh, the key cube and the
  walk parameters of `I`, with the mixing constant `C_mix`. -/
  inputs : KSField.InputsMatch pub.prm I pub.Cmix
  /-- Lemma A.24: the rational near optimizer `X̄_G`. -/
  Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ
  /-- Lemma A.24: the certified lower optima `ℓ_V, ℓ_W` for the exact optima of (A.23). -/
  lowerSpec : I.A24Spec
    (fun G => value (KSGlue.ksGamma pub.K pub.η : ℝ) pub.η (pub.certificate n G))
    (fun G => cappedValue (KSGlue.ksGamma pub.K pub.η : ℝ) pub.prm.ν pub.η (pub.certificate n G))
  /-- Lemma A.24, third conclusion of (A.24): `X̄_G ∈ 𝒦` and `s_G(X̄_G) ≥ ℓ_V` on `C̃`. -/
  nearOpt : ∀ G, I.certified G →
    ((Xbar G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (KSGlue.ksGamma pub.K pub.η : ℝ) ∧
      (I.lowerV G : ℝ) ≤ penalizedScore (pub.η : ℝ) (pub.certificate n G) ((Xbar G).map (↑))
  /-- (A.36): the normalizing constant `C_σ` of the log-integral. -/
  Cσ : ℝ
  /-- Lemma A.28: the output bound `W_out` of every estimate. -/
  Wout : ℝ
  /-- `C_σ > 0`. -/
  Cσ_pos : 0 < Cσ
  /-- Lemma A.28: the cache field estimates `log(C_σ J⁺_{G,T})` of `componentOf`. -/
  logIntegralSpec : I.A28Spec
    (KSField.logJOf (pub.prm.β : ℝ) (pub.prm.σ : ℝ) Cσ
      (KSField.componentOf pub.prm (pub.certificate n) Xbar))
    (fun T => KSMain.RankTwoRIP (pub.prm.r : ℝ) T) (I.ξ / 32) (KSField.cacheFailure I) Wout

end Spec

/-! ## 3. Theorem 8.1 for the law of Algorithm A.37 -/

section Main

variable {d γ ε : ℝ}

/-- Below the size cutoff, the output law of Algorithm A.37 is graph-independent, hence private. -/
private lemma a37Law_small_private {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk]
    [Fintype Tp] [Nonempty Tp] {I : A37Inputs n Sk Tp} (F : A37Finite I) {cutoff q0 : ℕ}
    (hn : n < cutoff) {ε : ℝ} (hε : 0 ≤ ε) :
    KSMain.PureDP KSMain.EdgeAdjacent ε (F.a37Law cutoff q0) := by
  have hgated : SBM.Gated.PureDP KSMain.EdgeAdjacent
      (fun G => KS.finalLaw n cutoff q0 (F.Pfin G)) ε :=
    KS.finalLaw_small_private _ n cutoff q0 _ ε (Or.inr hn) hε
  exact KSGlue.pureDP_map _ _ _ _ ((KSGlue.pureDP_iff_gated _ _ _).mpr hgated)

/-- **Theorem 8.1 at law level for Algorithm A.37** (Proposition A.23 for the law of the dyadic
finite algorithm): under the hypotheses of Theorem 8.1 on `d, γ, ε` (printed p.60) and the cited
results, there are public data `pub`, constants `c₀, c₁ > 0` and `n₀ ≥ d(1 + γ)` such that for
every size `n` and every input `I` of Algorithm A.37 meeting `A37OracleSpec pub I`, the output law
`(dyadicFinite I).a37Law n₀(pub) q₀(pub)` is pure `ε`-edge private, and for every even `n ≥ n₀` and
balanced `x` it has absolute overlap at least `c₀` with `x` except with probability at most
`e^{-c₁ n}` over `G ∼ SBM(d, γ, x)` and the algorithm. -/
theorem weakRecovery_lawLevel (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hRIP : KSMain.RandomSignRIP) (hPre : Cited.PrekopaMarginal)
    (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing) :
    ∃ (pub : A37Public d γ ε) (c₀ c₁ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ 0 < c₁ ∧ d * (1 + γ) ≤ n₀ ∧
      (∀ (n : ℕ) {Tp : Type} [Fintype Tp] [Nonempty Tp]
        (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
        KSMain.PureDP KSMain.EdgeAdjacent ε ((dyadicFinite I).a37Law pub.prm.n0 pub.prm.q0)) ∧
      (∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
        ∀ {Tp : Type} [Fintype Tp] [Nonempty Tp]
          (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
          1 - Real.exp (-c₁ * n) ≤
            KSMain.eventProb
              ((KSMain.sbmLaw d γ x).bind ((dyadicFinite I).a37Law pub.prm.n0 pub.prm.q0))
              {y | c₀ ≤ KSMain.absOverlap y x}) := by
  have hd1 : 1 < d := by
    by_contra h
    push Not at h
    have hγ2 : γ ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg γ]
  -- the rational certificate (Lemma A.25 from Lemma 8.6), with utility for every `prm`
  obtain ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, -, hedge, hU⟩ :=
    a37Law_utility_rat (ε := ε) hd1 hγ0 hγ1.le hW hI
  -- the mixing constant ([LV07]) and the public parameters ([CP11] for the sketch constant)
  obtain ⟨C, hC0, hC⟩ := KSCached.exists_walkConstant hIso hMix
  obtain ⟨prm⟩ := KSParams.exists_publicParams d γ hε (lt_of_lt_of_le hη hηK) hL hη hηK
    (KSField.signRIPConst_exists hRIP)
  obtain ⟨c₁, hc₁, n₀, hn₀, hcl⟩ := KSField.A37UtilityClause_closed (hU prm) hC0 hC hPre
  refine ⟨⟨B, ℓ, k, t, s₀, K, L, η, prm, C⟩, (prm.aStar : ℝ), c₁, n₀,
    by exact_mod_cast prm.aStar_pos, hc₁, ?_, ?_, ?_⟩
  · have h1 := prm.edge_le_n0
    have h2 : (prm.n0 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    linarith
  · -- privacy, for every size
    intro n Tp _ _ I S
    by_cases hn : prm.n0 ≤ n
    · have hn1 : 1 ≤ n := pos_of_n0' prm hn
      exact KSField.a37Law_private_componentOf hC0 hC hPre prm hn I S.params S.inputs
        (fun G => KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G) (hedge n)
        S.Xbar S.lowerSpec S.nearOpt S.Cσ_pos S.logIntegralSpec
        (KSField.rip_of_signRIPConst prm hn1) prm.n0
    · exact a37Law_small_private _ (not_le.mp hn) hε.le
  · -- utility, for every even `n ≥ n₀`
    intro n hn hev x hx Tp _ _ I S
    have hn0 : prm.n0 ≤ n := hn₀.trans hn
    have hn1 : 1 ≤ n := pos_of_n0' prm hn0
    set Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ :=
      fun G => KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G with hQ
    have hm : ParamsMatch prm I := S.params
    have hIn : KSField.InputsMatch prm I C := S.inputs
    have hA24 : I.A24Spec (fun G => value (KSGlue.ksGamma K η : ℝ) η (Q G))
        (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) prm.ν η (Q G)) := S.lowerSpec
    have hXbar : ∀ G, I.certified G →
        ((S.Xbar G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (KSGlue.ksGamma K η : ℝ) ∧
          (I.lowerV G : ℝ) ≤ penalizedScore (η : ℝ) (Q G) ((S.Xbar G).map (↑)) := S.nearOpt
    have hP := KSField.FieldParams.of_publicParams prm hn0 I hIn.α_eq hm.ξ_eq hIn.hy_pos
      hIn.hy_le hIn.key_cube
    have hT2 : KSField.Term2Params prm I (prm.σ : ℝ) := ⟨hIn.α_eq, hIn.R_eq, rfl, hIn.Mr_eq⟩
    have hD : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (prm.r : ℝ) T →
        (KSField.componentOf prm Q S.Xbar G T).Valid (prm.β : ℝ) (prm.σ : ℝ) I.R := by
      intro G hG T hT
      rw [hIn.R_eq]
      exact KSField.componentOf_valid prm hn0 Q S.Xbar
        (KSField.certifiedGraph_of_A24Spec prm I hm Q S.Xbar hA24 hXbar hG) hT
    have hL : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (prm.r : ℝ) T →
        (KSField.componentOf prm Q S.Xbar G T).Localized
          (KS1694Latent.publicCube (KSParams.sketchDim prm.CT n)) (prm.β : ℝ) :=
      fun G hG T hT => KSField.componentOf_localized prm hn0 Q S.Xbar
        (KSField.certifiedGraph_of_A24Spec prm I hm Q S.Xbar hA24 hXbar hG) hT
    have hsig := planted_signal_useful prm hn0 I hm B ℓ k (t : ℝ) (s₀ : ℝ) S.Xbar hA24 hXbar x
    have hMr : 0 < I.Mr := by
      rw [hIn.Mr_eq]
      exact_mod_cast prm.M_pos
    have hv : 0 < I.v := by
      rw [hIn.v_eq]
      have hσ : (0 : ℝ) < prm.σ := by exact_mod_cast prm.one_le_σ
      have hα : (0 : ℝ) < prm.α := by exact_mod_cast prm.α_pos
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
      positivity
    have hA35 := dyadicFinite_A35 I hn1 hIn.hy_pos hMr hv
    exact hcl n hn hev x hx I (dyadicFinite I) prm.n0 (KSField.componentOf prm Q S.Xbar)
      (fun T => KSMain.RankTwoRIP (prm.r : ℝ) T) hP hIn.walk hT2 S.Cσ_pos S.logIntegralSpec
      (KS1694Latent.publicCube_compact _) (KSLocal.publicCube_volume_pos _).ne' hD hL hsig
      (KSField.rip_of_signRIPConst prm hn1) hm hA24 hA35 hn0

/-- **Theorem 8.1 at law level for the tape function `a37Run`**: as `weakRecovery_lawLevel`, for
the law of `a37Run` on a uniform tape of `bitsA37 mS mT` fair bits, with any encodings `eS`, `eT`
of the sketch and the cache tapes by bit strings. This is the law that a `RandAlg` computing
`a37Run` produces. -/
theorem weakRecovery_lawLevel_run (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hRIP : KSMain.RandomSignRIP) (hPre : Cited.PrekopaMarginal)
    (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing) :
    ∃ (pub : A37Public d γ ε) (c₀ c₁ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ 0 < c₁ ∧ d * (1 + γ) ≤ n₀ ∧
      (∀ (n : ℕ) {Tp : Type} [Fintype Tp] [Nonempty Tp]
        (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
        ∀ {mS mT : ℕ} (eS : SignSketch pub.prm.CT n ≃ (Fin mS → Bool))
          (eT : Tp ≃ (Fin mT → Bool)),
          KSMain.PureDP KSMain.EdgeAdjacent ε (fun G =>
            (PMF.uniformOfFintype (Fin ((dyadicFinite I).bitsA37 mS mT) → Bool)).map
              ((dyadicFinite I).a37Run eS eT pub.prm.n0 pub.prm.q0 G))) ∧
      (∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
        ∀ {Tp : Type} [Fintype Tp] [Nonempty Tp]
          (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
          ∀ {mS mT : ℕ} (eS : SignSketch pub.prm.CT n ≃ (Fin mS → Bool))
            (eT : Tp ≃ (Fin mT → Bool)),
            1 - Real.exp (-c₁ * n) ≤
              KSMain.eventProb ((KSMain.sbmLaw d γ x).bind fun G =>
                  (PMF.uniformOfFintype (Fin ((dyadicFinite I).bitsA37 mS mT) → Bool)).map
                    ((dyadicFinite I).a37Run eS eT pub.prm.n0 pub.prm.q0 G))
                {y | c₀ ≤ KSMain.absOverlap y x}) := by
  obtain ⟨pub, c₀, c₁, n₀, h0, h1, h2, hpriv, hutil⟩ :=
    weakRecovery_lawLevel hε hγ0 hγ1 hKS hW hI hRIP hPre hIso hMix
  refine ⟨pub, c₀, c₁, n₀, h0, h1, h2, ?_, ?_⟩
  · intro n Tp _ _ I S mS mT eS eT
    have e : (fun G =>
        (PMF.uniformOfFintype (Fin ((dyadicFinite I).bitsA37 mS mT) → Bool)).map
          ((dyadicFinite I).a37Run eS eT pub.prm.n0 pub.prm.q0 G)) =
        (dyadicFinite I).a37Law pub.prm.n0 pub.prm.q0 :=
      funext fun G => a37Run_law_dyadicFinite I eS eT _ _ G
    rw [e]
    exact hpriv n I S
  · intro n hn hev x hx Tp _ _ I S mS mT eS eT
    have e : (fun G =>
        (PMF.uniformOfFintype (Fin ((dyadicFinite I).bitsA37 mS mT) → Bool)).map
          ((dyadicFinite I).a37Run eS eT pub.prm.n0 pub.prm.q0 G)) =
        (dyadicFinite I).a37Law pub.prm.n0 pub.prm.q0 :=
      funext fun G => a37Run_law_dyadicFinite I eS eT _ _ G
    rw [e]
    exact hutil n hn hev x hx I S

end Main

end

end PurePrivacy1694.KSA37
