import Solutions.KSA37Utility
import Solutions.KSCertificateAt
import Solutions.KSLemma8_6Rational

set_option autoImplicit false

/-!
# Utility of Algorithm A.37 with a rational certificate

Source: STOC 2027 submission 1694, the utility part of the proof of Proposition A.23 and
Theorem 8.1, equation (A.62) (printed pp.250–251); Lemma A.25 (printed p.230); Lemma 8.6
(printed p.67); the finite algorithm of Appendix A.4.1 (printed p.223).

`KSA37.a37Law_utility` (`Solutions/KSA37Utility.lean`) obtains the certificate parameters
`B ℓ k t s₀ K L η` from `KSGlue.lemmaA25`, in which `t` and `s₀` are REAL. The finite algorithm
of Appendix A.4.1 computes the certificate matrix `certQ B ℓ k t (certK₀ B t) s₀` in exact
rational arithmetic, so it needs RATIONAL `t` and `s₀`. For rational `t` the row bound
`certK₀ B t = |t| B + 1 + t² (B + 1)` is rational as well (`KSCert.certK₀_ratCast`).

1. **Fixed Lemma 8.6 parameters** (`a37Law_utility_at`). From
   `WalkWitnessAndInertiaAt d γ B ℓ t α_w`, the conclusions of `KSGlue.lemmaA25_at` (rational
   shift `s₀`, rational `K, L, η`, the given `B, ℓ, t`) feed `a37Law_utility_of_lemmaA25`, exactly
   as `KSGlue.lemmaA25` feeds it in `a37Law_utility`. The shapes match without bridging lemmas.
2. **Rational form** (`a37Law_utility_rat`). From the two published inputs `WalkWitness` and
   `BetheHessianInertia`, `exists_rat_walkWitnessAndInertiaAt` gives a RATIONAL `t` at which both
   clauses of Lemma 8.6 hold, and item 1 applies at that `t`.
3. **The original hypothesis** (`a37Law_utility_ratShift`). From `WalkWitnessAndInertia` alone
   only the shift `s₀` becomes rational; `t` stays the real parameter of the hypothesis.

## Why the original hypothesis does not give a rational `t`

`WalkWitnessAndInertia d γ` (`Solutions/KSMainStatement.lean`) is, by
`walkWitnessAndInertia_iff`, the existence of ONE real `t` at which the walk witness and the
truncated inertia clause `TruncatedInertiaAt d γ B t` hold. The walk witness moves to a nearby
`t'` (`walkWitnessAt_of_lip_le`), but the inertia clause does not: the number of positive
eigenvalues of `filteredBetheHessian B t G` is not stable under perturbation of `t` (a zero
eigenvalue may become positive), and no bound uniform in `n` and `G` is available.
`KSCertificateAt` therefore keeps `t` real in `lemmaA25_of_at`, and so does item 3. The
rational `t` of item 2 uses the inertia clause at EVERY `t` of `(1/(dγ), 1/√d)`, which is what
`BetheHessianInertia` provides ([BLM18, Theorem 4] with [MRW24, Lemma 5.4]).

## Deviations

* The hypotheses of `a37Law_utility_rat` are `1 < d` (needed by
  `exists_rat_walkWitnessAndInertiaAt`, which places `t < 1/√d < 1`), `0 < γ ≤ 1`, and the two
  published inputs, in place of `0 < d`, `0 < γ ≤ 1` and `WalkWitnessAndInertia`.
-/

open scoped BigOperators

namespace PurePrivacy1694.KSA37

open PurePrivacy1694KSCertifiedDepth KS1694ActualUsefulGraph PurePrivacy1694KSScoreSensitivity

variable {d γ ε : ℝ}

/-- **Utility of Algorithm A.37 at fixed Lemma 8.6 parameters**: for the certificate
`certQ B ℓ k t (certK₀ B t) s₀` at the given `B, ℓ, t`, with a rational shift `s₀` and rational
bounds `K, L, η` from `KSGlue.lemmaA25_at`, the utility clause holds for all public parameters
with these `K, L, η`. -/
theorem a37Law_utility_at (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (B ℓ : ℕ) (t αw : ℝ) (hℓ : 1 ≤ ℓ) (ht1 : 1 / (d * γ) < t)
    (ht2 : t < 1 / Real.sqrt d) (hαw : 0 < αw)
    (h86 : KSMain.WalkWitnessAndInertiaAt d γ B ℓ t αw) :
    ∃ (k : ℕ) (s₀ K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) G -
          KSCert.certQ B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) G') ≤ (L : ℝ)) ∧
      ∀ {RIPConst : ℚ → ℕ → Prop} (prm : KSParams.KSPublicParams d γ ε K L η RIPConst),
        A37UtilityClause prm B ℓ k t (s₀ : ℝ) := by
  obtain ⟨k, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hν⟩ :=
    KSGlue.lemmaA25_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h86
  refine ⟨k, s₀, K, L, η, hη, hηK, hL, hrow, hedge, ?_⟩
  intro RIPConst prm
  have hν1 : prm.ν < 1 := prm.ν_lt_quarter.trans (by norm_num)
  obtain ⟨_, _, hdeep, huseful⟩ := hν prm.ν prm.ν_pos hν1
  exact a37Law_utility_of_lemmaA25 prm B ℓ k t (s₀ : ℝ) hdeep huseful

/-- **Utility of Algorithm A.37 with a rational certificate** (the probability bound of
Theorem 8.1 at law level, from the published inputs of Lemma 8.6): there is a certificate
`certQ B ℓ k t (certK₀ B t) s₀` with RATIONAL `t, s₀` and rational bounds `K, L, η` (row bound
and edge sensitivity as in `a37Law_utility`) such that the utility clause holds for all public
parameters with these `K, L, η`. -/
theorem a37Law_utility_rat (hd : 1 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G -
          KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G') ≤ (L : ℝ)) ∧
      ∀ {RIPConst : ℚ → ℕ → Prop} (prm : KSParams.KSPublicParams d γ ε K L η RIPConst),
        A37UtilityClause prm B ℓ k (t : ℝ) (s₀ : ℝ) := by
  obtain ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, h86⟩ :=
    KSMain.exists_rat_walkWitnessAndInertiaAt hd hγ0 hW hI
  obtain ⟨k, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hU⟩ :=
    a37Law_utility_at (ε := ε) (by linarith) hγ0 hγ1 B ℓ (t : ℝ) αw hℓ ht1 ht2 hαw h86
  exact ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hU⟩

/-- **Utility of Algorithm A.37 from the original hypothesis, with a rational shift**: from
`WalkWitnessAndInertia` the certificate `certQ B ℓ k t (certK₀ B t) s₀` has a rational shift
`s₀` and rational bounds `K, L, η`, while `t` stays the real parameter of the hypothesis. -/
theorem a37Law_utility_ratShift (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h86 : KSMain.WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t : ℝ) (s₀ K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) G -
          KSCert.certQ B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) G') ≤ (L : ℝ)) ∧
      ∀ {RIPConst : ℚ → ℕ → Prop} (prm : KSParams.KSPublicParams d γ ε K L η RIPConst),
        A37UtilityClause prm B ℓ k t (s₀ : ℝ) := by
  obtain ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, h⟩ := (KSMain.walkWitnessAndInertia_iff d γ).mp h86
  obtain ⟨k, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hU⟩ :=
    a37Law_utility_at (ε := ε) hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h
  exact ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hU⟩

end PurePrivacy1694.KSA37
