import SparseMean.Robust.Sound
import SparseMean.RoundingCert
import SparseMean.SoS.Extension

/-!
# Lemma 10.21 after the minimax step (`GaussianCore`)

The proof of Lemma 10.21 (`lem:sparse-regular`, `deferred_proofs.tex` lines 55–124) has a
probabilistic part and a deterministic part. The probabilistic part ends at line 104: with high
probability, the samples satisfy conditions 1–3 of Definition 10.20, and there is a symmetric
matrix `Z` with `‖Z‖_max ≤ s/k` and `K ⪯ (1 + s) I_d + Z`. Here
`K = (1/n) ∑ᵢ (X⋆ᵢ - μ⋆)(X⋆ᵢ - μ⋆)ᵀ` and `s = η log(1/η)/2`. The deterministic part (lines
105–123) turns `Z` into the degree-`4` certificate (10.4).

This file states the probabilistic part as the hypothesis `GaussianCore` and proves the
deterministic part:

* `bilinear_identity`: the second identity of the proof (lines 113–116), in the ordered-pair form
  of `cert_bilinear`;
* `coreSqCert`: an explicit certificate in square form (`SqCert`) of (10.4) for the samples, from
  `Z`, with `normSq ≤ d ‖mean - μ⋆‖² + 10 (d + 1)³` (`coreSqCert_normSq`). The bound uses only the
  mean and `Z`, not the data;
* `certBounded_of_sqCert`: a certificate in square form is a sum-of-squares proof (10.4);
* `resilient_of_core`, `gaussianResilient_of_core`: `GaussianCore` implies `GaussianResilient`
  (the M3 hypothesis), so `theorem10_1_of_core : GaussianCore → SparseRIP → Theorem10_1_Law`.
-/

open MvPolynomial SoS MeasureTheory
open scoped BigOperators

noncomputable section

namespace SparseMean

/-! ### The probabilistic content of Lemma 10.21 -/

/-- The second-moment matrix `K = (1/n) ∑ᵢ (X⋆ᵢ - μ⋆)(X⋆ᵢ - μ⋆)ᵀ` around `μ⋆`. -/
def secMom {n d : ℕ} (μs : Vec d) (Xs : Fin n → Vec d) (a b : Fin d) : ℝ :=
  (1 / n : ℝ) * ∑ i, (Xs i a - μs a) * (Xs i b - μs b)

/-- `s = η log(1/η) / 2`. -/
def sHalf (η : ℝ) : ℝ := η * Real.log (1 / η) / 2

/-- The conclusion of the minimax step (`deferred_proofs.tex` lines 103–104): a symmetric `Z` with
`‖Z‖_max ≤ s/k` and `K ⪯ (1 + s) I_d + Z`, the Loewner order written as an inequality of quadratic
forms. -/
def MinimaxCert {n d : ℕ} (k : ℕ) (η : ℝ) (μs : Vec d) (Xs : Fin n → Vec d) : Prop :=
  ∃ Z : Fin d → Fin d → ℝ, (∀ a b, Z a b = Z b a) ∧ (∀ a b, |Z a b| ≤ sHalf η / k) ∧
    ∀ x : Fin d → ℝ, ∑ a, ∑ b, secMom μs Xs a b * (x a * x b) ≤
      (1 + sHalf η) * ∑ a, x a ^ 2 + ∑ a, ∑ b, Z a b * (x a * x b)

/-- Conditions 1–3 of Definition 10.20 (`def:sparse-regular`), as in `Resilient`, and the
conclusion of the minimax step. -/
def CoreEvent {n d : ℕ} (k : ℕ) (η Cres : ℝ) (μs : Vec d) (Xs : Fin n → Vec d) : Prop :=
  sparseNorm k ((1 / n : ℝ) • ∑ i, Xs i - μs) ≤ psi η ∧
  (∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
    1 - η * Real.log (1 / η) ≤ (1 / n : ℝ) * ∑ i, inner ℝ (Xs i - μs) u ^ 2) ∧
  (∀ ρ : ℝ, η ≤ ρ → ρ ≤ 1 / 8 → ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
    ∀ B : Finset (Fin n), (B.card : ℝ) ≤ ρ * n →
      (1 / n : ℝ) * ∑ i ∈ B, inner ℝ (Xs i - μs) u ^ 2 ≤ Cres * (ρ * Real.log (1 / ρ))) ∧
  MinimaxCert k η μs Xs

/-- **Lemma 10.21, probabilistic part** (`lem:sparse-regular`, `deferred_proofs.tex` lines
55–104). There are absolute constants `C, C_res > 0` such that for `η ∈ (0, 1/8]`, `β ∈ (0, 1)`
and `n ≥ C (k² log d + log(1/β))/ψ(η)²`, independent samples from `N(μ⋆, I_d)` satisfy, with
probability at least `1 - β`:

* conditions 1 and 2 of Definition 10.20 (lines 59–66: Gaussian norm and smallest-eigenvalue
  bounds on each `k × k` block [vershynin2018high], union bound over the supports);
* condition 3 with the constant `C_res` (lines 68–83: χ² tails, a `1/4`-net, union bound over the
  sets `B`);
* the conclusion of the minimax step (lines 85–104): (`eqn:sparse-entrywise`) holds by Gaussian
  concentration of a Lipschitz function, and the minimax theorem on
  `(M, Z) ↦ ⟨K - (1 + s) I_d - Z, M⟩` gives a symmetric `Z` with `‖Z‖_max ≤ s/k` and
  `K ⪯ (1 + s) I_d + Z` (lines 103–104).

The rest of the proof of Lemma 10.21 (lines 105–123: condition 4 from `Z`) is proved below
(`resilient_of_core`). A lemma of the paper; an explicit hypothesis here. -/
def GaussianCore : Prop :=
  ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧
    ∀ (n d k : ℕ) (η β : ℝ) (μs : Vec d), 1 ≤ k → k ≤ d → 2 ≤ d → 0 < η → η ≤ 1 / 8 →
      0 < β → β < 1 → C * (k ^ 2 * Real.log d + Real.log (1 / β)) / psi η ^ 2 ≤ n →
      sampleLaw μs n {Xs | ¬ CoreEvent k η Cres μs Xs} ≤ ENNReal.ofReal β

/-! ### The identity for `s - vᵀ Z v` -/

variable {d : ℕ}

/-- The sum of squares in the identity for `s - vᵀ F v`. -/
def bilPos (c : ℝ) (F : Fin d → Fin d → ℝ) : MvPolynomial (FVar d) ℝ :=
  ∑ i, ∑ j, (C (c - F i j) * (zX i * vX j + zX j * vX i) ^ 2 +
    C (c + F i j) * (zX i * vX j - zX j * vX i) ^ 2)

/-- The multipliers of the equality axioms in the identity for `s - vᵀ F v` (times `4`). -/
def bilP (c : ℝ) (F : Fin d → Fin d → ℝ) : AxIdx d → MvPolynomial (FVar d) ℝ
  | Sum.inl _ => C (4 * c) * ∑ j, vX j ^ 2
  | Sum.inr (Sum.inl i) => -(∑ j, C (4 * F i j) * (zX j * vX j) + ∑ j, C (4 * F j i) * vX j)
  | Sum.inr (Sum.inr _) => C (4 * c) * ∑ j, zX j

/-- **The second identity in the proof of Lemma 10.21** (`deferred_proofs.tex` lines 113–116),
over ordered pairs: `4 (ck - vᵀ F v) = ∑_{i,j} (c - F_ij)(zᵢvⱼ + zⱼvᵢ)² + (c + F_ij)(zᵢvⱼ - zⱼvᵢ)²
+ 4c (k - ∑ zᵢ) - ∑ₗ aₗ pₗ` with the axioms `aₗ` of `𝒜_k`. -/
theorem bilinear_identity (k : ℕ) (c : ℝ) (F : Fin d → Fin d → ℝ) :
    4 * (C (c * k) - ∑ a, ∑ b, C (F a b) * (vX a * vX b)) =
      bilPos c F + C (4 * c) * gPoly d k - ∑ l, axPoly l * bilP c F l := by
  classical
  set v := (vX : Fin d → MvPolynomial (FVar d) ℝ)
  set z := (zX : Fin d → MvPolynomial (FVar d) ℝ)
  set ax1 : Fin d → MvPolynomial (FVar d) ℝ := fun i => axPoly (Sum.inl i)
  set ax2 : Fin d → MvPolynomial (FVar d) ℝ := fun i => axPoly (Sum.inr (Sum.inl i))
  set ax3 : MvPolynomial (FVar d) ℝ := axPoly (Sum.inr (Sum.inr ()))
  set R : MvPolynomial (FVar d) ℝ := ∑ i, ∑ j,
    (C (2 * c) * v j ^ 2 * ax1 i + C (2 * c) * v i ^ 2 * ax1 j -
      C (4 * F i j) * (z j * v j) * ax2 i - C (4 * F i j) * v i * ax2 j) +
    C (4 * c) * (∑ i, z i) * ax3
  -- `R` is the combination `∑ₗ aₗ pₗ`
  have hR : ∑ l, axPoly l * bilP c F l = R := by
    simp only [Fintype.sum_sum_type, Fintype.univ_unit, Finset.sum_singleton]
    simp only [bilP, R]
    have t1 : ∑ i, ∑ j, C (2 * c) * v j ^ 2 * ax1 i = ∑ i, ax1 i * (C (2 * c) * ∑ j, v j ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have t2 : ∑ i, ∑ j, C (2 * c) * v i ^ 2 * ax1 j = ∑ i, ax1 i * (C (2 * c) * ∑ j, v j ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have t3 : ∑ i, ∑ j, C (4 * F i j) * (z j * v j) * ax2 i =
        ∑ i, ax2 i * ∑ j, C (4 * F i j) * (z j * v j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have t4 : ∑ i, ∑ j, C (4 * F i j) * v i * ax2 j = ∑ i, ax2 i * ∑ j, C (4 * F j i) * v j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have split : ∑ i, ∑ j, (C (2 * c) * v j ^ 2 * ax1 i + C (2 * c) * v i ^ 2 * ax1 j -
        C (4 * F i j) * (z j * v j) * ax2 i - C (4 * F i j) * v i * ax2 j) =
        ∑ i, ∑ j, C (2 * c) * v j ^ 2 * ax1 i + ∑ i, ∑ j, C (2 * c) * v i ^ 2 * ax1 j -
          ∑ i, ∑ j, C (4 * F i j) * (z j * v j) * ax2 i - ∑ i, ∑ j, C (4 * F i j) * v i * ax2 j := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [split, t1, t2, t3, t4]
    have e1 : ∀ i, ax1 i * (C (4 * c) * ∑ j, v j ^ 2) =
        ax1 i * (C (2 * c) * ∑ j, v j ^ 2) + ax1 i * (C (2 * c) * ∑ j, v j ^ 2) := fun i => by
      rw [show (4 : ℝ) * c = 2 * c + 2 * c by ring, C_add]; ring
    have e2 : ∀ i, ax2 i * -(∑ j, C (4 * F i j) * (z j * v j) + ∑ j, C (4 * F j i) * v j) =
        -(ax2 i * ∑ j, C (4 * F i j) * (z j * v j)) - ax2 i * ∑ j, C (4 * F j i) * v j :=
      fun i => by ring
    simp only [ax1, ax2, ax3, v, z] at e1 e2 ⊢
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [hR]
  have hsym : ∑ i, ∑ j, z j * v i ^ 2 = ∑ i, ∑ j, z i * v j ^ 2 := Finset.sum_comm
  have hprod : ∑ i, ∑ j, z i * v j ^ 2 = (∑ i, z i) * ∑ j, v j ^ 2 := by
    rw [Finset.sum_mul_sum]
  have hterm : ∀ i j, C (c - F i j) * (z i * v j + z j * v i) ^ 2 +
      C (c + F i j) * (z i * v j - z j * v i) ^ 2 -
      (C (2 * c) * v j ^ 2 * ax1 i + C (2 * c) * v i ^ 2 * ax1 j -
        C (4 * F i j) * (z j * v j) * ax2 i - C (4 * F i j) * v i * ax2 j) =
      C (2 * c) * (z i * v j ^ 2 + z j * v i ^ 2) - C (4 * F i j) * (v i * v j) := by
    intro i j
    simp only [ax1, ax2, axPoly, C_sub, C_add, C_mul, map_ofNat]
    ring
  have e1 : bilPos c F - (R - C (4 * c) * (∑ i, z i) * ax3) =
      ∑ i, ∑ j, (C (2 * c) * (z i * v j ^ 2 + z j * v i ^ 2) - C (4 * F i j) * (v i * v j)) := by
    simp only [bilPos, R, add_sub_cancel_right, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
  have e2 : ∑ i, ∑ j, (C (2 * c) * (z i * v j ^ 2 + z j * v i ^ 2) -
      C (4 * F i j) * (v i * v j)) =
      C (4 * c) * ((∑ i, z i) * ∑ j, v j ^ 2) - 4 * ∑ a, ∑ b, C (F a b) * (v a * v b) := by
    have L1 : ∑ i, ∑ j, (C (2 * c) * (z i * v j ^ 2 + z j * v i ^ 2) -
        C (4 * F i j) * (v i * v j)) =
        C (2 * c) * ∑ i, ∑ j, z i * v j ^ 2 + C (2 * c) * ∑ i, ∑ j, z j * v i ^ 2 -
          4 * ∑ a, ∑ b, C (F a b) * (v a * v b) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [C_mul, map_ofNat]; ring
    rw [L1, hsym, hprod]
    simp only [C_mul, map_ofNat]; ring
  have e3 : ax3 = ∑ j, v j ^ 2 - 1 := rfl
  have e4 : gPoly d k = C (k : ℝ) - ∑ i, z i := rfl
  rw [C_mul, e4]
  simp only [C_mul, map_ofNat] at e1 e2 ⊢
  rw [e3] at e1
  linear_combination -e1 - e2

/-! ### Certificates in square form from fintype-indexed families -/

section MkSqCert

variable {k : ℕ} {η : ℝ} {S : Fin d → Fin d → ℝ}

/-- A certificate in square form with squares indexed by finite types. -/
def mkSqCert {ι ι' : Type} [Fintype ι] [Fintype ι'] (p : AxIdx d → MvPolynomial (FVar d) ℝ)
    (q : ι → MvPolynomial (FVar d) ℝ) (q' : ι' → MvPolynomial (FVar d) ℝ)
    (hp : ∀ l, (p l).totalDegree + (axPoly l).totalDegree ≤ 4)
    (hq : ∀ j, 2 * (q j).totalDegree ≤ 4)
    (hq' : ∀ j, 2 * (q' j).totalDegree + (gPoly d k).totalDegree ≤ 4)
    (heq : certPoly η S = ∑ l, axPoly l * p l + ∑ j, q j ^ 2 + gPoly d k * ∑ j, q' j ^ 2) :
    SqCert d k η S where
  p := p
  nq := Fintype.card ι
  q := fun j => q ((Fintype.equivFin ι).symm j)
  nq' := Fintype.card ι'
  q' := fun j => q' ((Fintype.equivFin ι').symm j)
  deg_p := hp
  deg_q := fun _ => hq _
  deg_q' := fun _ => hq' _
  eq := by
    rw [heq, Equiv.sum_comp (Fintype.equivFin ι).symm (fun j => q j ^ 2),
      Equiv.sum_comp (Fintype.equivFin ι').symm (fun j => q' j ^ 2)]

theorem mkSqCert_normSq {ι ι' : Type} [Fintype ι] [Fintype ι']
    (p : AxIdx d → MvPolynomial (FVar d) ℝ)
    (q : ι → MvPolynomial (FVar d) ℝ) (q' : ι' → MvPolynomial (FVar d) ℝ) (hp hq hq' heq) :
    (mkSqCert (k := k) (η := η) (S := S) p q q' hp hq hq' heq).normSq =
      ∑ l, coeffNorm (p l) ^ 2 + ∑ j, coeffNorm (q j) ^ 2 + ∑ j, coeffNorm (q' j) ^ 2 := by
  simp only [SqCert.normSq, mkSqCert]
  congr 1
  · congr 1
    exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun j => coeffNorm (q j) ^ 2)
  · exact Equiv.sum_comp (Fintype.equivFin ι').symm (fun j => coeffNorm (q' j) ^ 2)

/-- A certificate in square form is a sum-of-squares proof of (10.4). -/
theorem derives_of_sqCert (c : SqCert d k η S) :
    ∃ (q : ℕ) (Z : ℝ), Derives (akSystem d k) 4 q Z (certPoly η S) := by
  classical
  have hmem : ∀ l : AxIdx d, axPoly l ∈ (akSystem d k).eq := fun l => ⟨l, rfl⟩
  -- the ideal part
  have DI : DerivesEq (akSystem d k) 4 (∑ l, coeffNorm1 (c.p l) * coeffNorm1 (axPoly l))
      (∑ l, axPoly l * c.p l) := by
    refine DerivesEq.sum _ fun l _ => ?_
    have := DerivesEq.ideal (A := akSystem d k) (k := 4) (hmem l) (c.p l)
      (c.deg_p l)
    simpa [mul_comm] using this
  -- the squares
  have hsq : IsSumSq (∑ j, c.q j ^ 2) := IsSumSq.sum fun j _ => IsSumSq.sq _
  have hsqdeg : (∑ j, c.q j ^ 2).totalDegree ≤ 4 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (totalDegree_pow _ _).trans (by have := c.deg_q j; omega)
  have DS := Derives.of_isSumSq (akSystem d k) (q := 1) hsq hsqdeg le_rfl
  -- the inequality times squares
  have hsq' : IsSumSq (∑ j, c.q' j ^ 2) := IsSumSq.sum fun j _ => IsSumSq.sq _
  have hsq'deg : (∑ j, c.q' j ^ 2).totalDegree ≤ 4 - (gPoly d k).totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    have := c.deg_q' j
    omega
  have DS' := Derives.of_isSumSq (akSystem d k) (q := 0) hsq' hsq'deg le_rfl
  have Dg := Derives.of_mem (A := akSystem d k) (k := (gPoly d k).totalDegree) (q := 1)
    (show gPoly d k ∈ (akSystem d k).ineq from rfl) le_rfl (le_refl 1)
  have DG := (Dg.mul DS').mono_degree (show (gPoly d k).totalDegree +
    (4 - (gPoly d k).totalDegree) ≤ 4 by have := totalDegree_gPoly_le (d := d) k; omega)
  refine ⟨1, _, (((DI.derives (q := 1)).add DS).add DG).congr c.eq.symm⟩

/-- `‖p‖² ≤ b²` from `‖p‖₁ ≤ b`. -/
theorem coeffNorm_sq_le_of_coeffNorm1 {σ : Type*} {p : MvPolynomial σ ℝ} {b : ℝ}
    (h : coeffNorm1 p ≤ b) : coeffNorm p ^ 2 ≤ b ^ 2 :=
  pow_le_pow_left₀ (coeffNorm_nonneg p) ((coeffNorm_le_coeffNorm1 p).trans h) 2

end MkSqCert

/-! ### The certificate from `Z` -/

section Core

variable {n : ℕ}

/-- `m = (1/n) ∑ᵢ X⋆ᵢ - μ⋆`. -/
def meanDev (μs : Vec d) (Xs : Fin n → Vec d) (a : Fin d) : ℝ := meanR Xs a - μs a

theorem sum_sub_mu (hn : (n : ℝ) ≠ 0) (μs : Vec d) (Xs : Fin n → Vec d) (a : Fin d) :
    ∑ i, (Xs i a - μs a) = n * meanDev μs Xs a := by
  simp only [meanDev, meanR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The empirical covariance is `K - m mᵀ` (`deferred_proofs.tex` line 106). -/
theorem covR_eq_secMom (hn : (n : ℝ) ≠ 0) (μs : Vec d) (Xs : Fin n → Vec d) (a b : Fin d) :
    covR Xs a b = secMom μs Xs a b - meanDev μs Xs a * meanDev μs Xs b := by
  have e : ∀ i, (Xs i a - meanR Xs a) * (Xs i b - meanR Xs b) =
      (Xs i a - μs a) * (Xs i b - μs b) - meanDev μs Xs b * (Xs i a - μs a) -
        meanDev μs Xs a * (Xs i b - μs b) + meanDev μs Xs a * meanDev μs Xs b := fun i => by
    simp only [meanDev]; ring
  simp only [covR, secMom]
  rw [Finset.sum_congr rfl fun i _ => e i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sub_mu hn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `P = (1 + s) I + Z - K`. -/
def coreP (s : ℝ) (Z K : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ :=
  (if a = b then 1 + s else 0) + Z a b - K a b

theorem quad_coreP (s : ℝ) (Z K : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    ∑ a, ∑ b, coreP s Z K a b * (x a * x b) =
      (1 + s) * ∑ a, x a ^ 2 + ∑ a, ∑ b, Z a b * (x a * x b) - ∑ a, ∑ b, K a b * (x a * x b) := by
  classical
  have hdiag : ∑ a, ∑ b, (if a = b then 1 + s else 0) * (x a * x b) = (1 + s) * ∑ a, x a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [sq]
  simp only [coreP, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hdiag]

/-- The linear form `∑ₐ bₐ vₐ`. -/
def linV (b : Fin d → ℝ) : MvPolynomial (FVar d) ℝ := ∑ a, C (b a) * vX a

theorem linV_sq (b : Fin d → ℝ) :
    linV b ^ 2 = ∑ a, ∑ c, C (b a * b c) * (vX a * vX c) := by
  simp only [linV, sq, Finset.sum_mul_sum, C_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

theorem coeffNorm1_linV_le (b : Fin d → ℝ) : coeffNorm1 (linV b) ≤ ∑ a, |b a| := by
  refine (coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  simp [vX]

theorem coeffNorm_linV_sq_le (b : Fin d → ℝ) : coeffNorm (linV b) ^ 2 ≤ d * ∑ a, b a ^ 2 := by
  refine (coeffNorm_sq_le_of_coeffNorm1 (coeffNorm1_linV_le b)).trans ?_
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun a => |b a|)
  simpa [sq_abs] using this

/-- The squares of the identity at `deferred_proofs.tex` lines 113–116, over ordered pairs. -/
def pairQ (c : ℝ) (Z : Fin d → Fin d → ℝ) : Fin d × Fin d × Bool → MvPolynomial (FVar d) ℝ
  | (i, j, true) => C (Real.sqrt ((c - Z i j) / 4)) * (zX i * vX j + zX j * vX i)
  | (i, j, false) => C (Real.sqrt ((c + Z i j) / 4)) * (zX i * vX j - zX j * vX i)

theorem sum_pairQ_sq {c : ℝ} {Z : Fin d → Fin d → ℝ} (hZ : ∀ a b, |Z a b| ≤ c) :
    4 * ∑ t, pairQ c Z t ^ 2 = bilPos c Z := by
  have h1 : ∀ i j, C (Real.sqrt ((c - Z i j) / 4)) ^ 2 * 4 = (C (c - Z i j) :
      MvPolynomial (FVar d) ℝ) := fun i j => by
    rw [← map_pow, Real.sq_sqrt (by linarith [(abs_le.1 (hZ i j)).2]),
      show (4 : MvPolynomial (FVar d) ℝ) = C 4 from (map_ofNat C 4).symm, ← C_mul]
    congr 1; ring
  have h2 : ∀ i j, C (Real.sqrt ((c + Z i j) / 4)) ^ 2 * 4 = (C (c + Z i j) :
      MvPolynomial (FVar d) ℝ) := fun i j => by
    rw [← map_pow, Real.sq_sqrt (by linarith [(abs_le.1 (hZ i j)).1]),
      show (4 : MvPolynomial (FVar d) ℝ) = C 4 from (map_ofNat C 4).symm, ← C_mul]
    congr 1; ring
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairQ, bilPos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← h1 i j, ← h2 i j]
  ring

/-- The multipliers of the equality axioms: `-(1/4)` times those of `bilinear_identity`, and
`-(1 + s)` for `∑ vᵢ² - 1`. -/
def coreMult (c s : ℝ) (Z : Fin d → Fin d → ℝ) (l : AxIdx d) : MvPolynomial (FVar d) ℝ :=
  C (-(1 / 4)) * bilP c Z l - if l = Sum.inr (Sum.inr ()) then C (1 + s) else 0

theorem sum_coreMult (c s : ℝ) (Z : Fin d → Fin d → ℝ) :
    ∑ l, axPoly l * coreMult c s Z l =
      C (-(1 / 4)) * ∑ l, axPoly l * bilP c Z l - axPoly (Sum.inr (Sum.inr ())) * C (1 + s) := by
  classical
  have h1 : ∀ l, axPoly l * coreMult c s Z l = C (-(1 / 4)) * (axPoly l * bilP c Z l) -
      (if l = Sum.inr (Sum.inr ()) then axPoly l * C (1 + s) else 0) := fun l => by
    unfold coreMult
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-- The quadratic form of `P`, with coefficients mapped into a commutative ring. -/
theorem quad_coreP_map {R : Type*} [CommRing R] (φ : ℝ →+* R) (s : ℝ) (Z K : Fin d → Fin d → ℝ)
    (x : Fin d → R) :
    ∑ a, ∑ b, φ (coreP s Z K a b) * (x a * x b) =
      φ (1 + s) * ∑ a, x a ^ 2 + ∑ a, ∑ b, φ (Z a b) * (x a * x b) -
        ∑ a, ∑ b, φ (K a b) * (x a * x b) := by
  classical
  have hdiag : ∑ a, ∑ b, φ (if a = b then 1 + s else 0) * (x a * x b) =
      φ (1 + s) * ∑ a, x a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [sq]
  simp only [coreP, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hdiag]

theorem totalDegree_linV_le (b : Fin d → ℝ) : (linV b).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]; exact totalDegree_vX a

theorem totalDegree_zv_le (i j : Fin d) : (zX i * vX j).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (add_le_add (totalDegree_zX i) (totalDegree_vX j))

theorem totalDegree_pairQ_le (c : ℝ) (Z : Fin d → Fin d → ℝ) (t : Fin d × Fin d × Bool) :
    (pairQ c Z t).totalDegree ≤ 2 := by
  obtain ⟨i, j, b⟩ := t
  cases b
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le (totalDegree_zv_le i j) (totalDegree_zv_le j i))
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_add _ _).trans (max_le (totalDegree_zv_le i j) (totalDegree_zv_le j i))

theorem totalDegree_C_mul_le {σ : Type*} (a : ℝ) (p : MvPolynomial σ ℝ) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  have := totalDegree_mul (C a) p
  rwa [totalDegree_C, zero_add] at this

theorem totalDegree_coreMult_le (c s : ℝ) (Z : Fin d → Fin d → ℝ) (l : AxIdx d) :
    (coreMult c s Z l).totalDegree ≤ 2 := by
  have hb : (bilP c Z l).totalDegree ≤ 2 := by
    rcases l with i | i | u
    · refine (totalDegree_C_mul_le _ _).trans ?_
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      exact (totalDegree_pow _ _).trans (by have := totalDegree_vX j; omega)
    · simp only [bilP, totalDegree_neg]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
        exact (totalDegree_C_mul_le _ _).trans (totalDegree_zv_le j j)
      · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
        exact (totalDegree_C_mul_le _ _).trans ((totalDegree_vX j).trans (by norm_num))
    · refine (totalDegree_C_mul_le _ _).trans ?_
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      exact (totalDegree_zX j).trans (by norm_num)
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans hb) ?_)
  split_ifs
  · rw [totalDegree_C]; norm_num
  · simp

/-- The certificate from `Z`: the squares of the Gram factor `B` of `P = (1 + s) I + Z - K`, the
square of `⟨m, v⟩`, the squares `pairQ`, and `√c` for `k - ∑ zᵢ`, with `c = s/k`. -/
def coreQ (c : ℝ) (Z B : Fin d → Fin d → ℝ) (m : Fin d → ℝ) :
    Fin d ⊕ Unit ⊕ (Fin d × Fin d × Bool) → MvPolynomial (FVar d) ℝ :=
  Sum.elim (fun j => linV (B j)) (Sum.elim (fun _ => linV m) (pairQ c Z))

theorem four_mul_C_neg_quarter :
    (4 : MvPolynomial (FVar d) ℝ) * C (-(1 / 4)) = -1 := by
  rw [show (4 : MvPolynomial (FVar d) ℝ) = C 4 from (map_ofNat C 4).symm, ← C_mul]
  norm_num

/-- **The certificate identity** (`deferred_proofs.tex` lines 106–116). -/
theorem core_identity {k : ℕ} {η : ℝ} (hn : (n : ℝ) ≠ 0) (hk : 1 ≤ k) (hs0 : 0 ≤ sHalf η)
    (μs : Vec d) (Xs : Fin n → Vec d) (Z B : Fin d → Fin d → ℝ)
    (hZ : ∀ a b, |Z a b| ≤ sHalf η / k)
    (hB : ∀ a b, coreP (sHalf η) Z (secMom μs Xs) a b = ∑ j, B j a * B j b) :
    certPoly η (covR Xs) =
      ∑ l, axPoly l * coreMult (sHalf η / k) (sHalf η) Z l +
        ∑ t, coreQ (sHalf η / k) Z B (meanDev μs Xs) t ^ 2 +
        gPoly d k * ∑ _u : Unit, C (Real.sqrt (sHalf η / k)) ^ 2 := by
  set s := sHalf η with hs
  set c := s / k with hc
  set m := meanDev μs Xs
  set K := secMom μs Xs
  have hk' : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hck : c * k = s := by rw [hc]; field_simp
  have hc0 : 0 ≤ c := div_nonneg hs0 (Nat.cast_nonneg k)
  have hb := bilinear_identity k c Z
  rw [hck, C_mul, map_ofNat] at hb
  have hgram : ∑ j, linV (B j) ^ 2 = C (1 + s) * ∑ a, vX a ^ 2 +
      ∑ a, ∑ b, C (Z a b) * (vX a * vX b) - ∑ a, ∑ b, C (K a b) * (vX a * vX b) := by
    have h1 := sum_sq_lin (C : ℝ →+* MvPolynomial (FVar d) ℝ) B
      (fun a => (vX a : MvPolynomial (FVar d) ℝ))
    simp only [linV]
    rw [h1]
    have h2 : ∀ a b, (C (∑ j, B j a * B j b) : MvPolynomial (FVar d) ℝ) = C (coreP s Z K a b) :=
      fun a b => by rw [hB a b]
    simp only [h2]
    exact quad_coreP_map C s Z K (fun a => vX a)
  have hmean : linV m ^ 2 = ∑ a, ∑ b, C (m a * m b) * (vX a * vX b) := linV_sq m
  have hcov : certPoly η (covR Xs) = C (1 + 2 * s) - (∑ a, ∑ b, C (K a b) * (vX a * vX b) -
      ∑ a, ∑ b, C (m a * m b) * (vX a * vX b)) := by
    have hcovR : ∀ a b, covR Xs a b = K a b - m a * m b := fun a b => covR_eq_secMom hn μs Xs a b
    simp only [certPoly, hcovR, map_sub, sub_mul, Finset.sum_sub_distrib]
    congr 2
    rw [hs, sHalf]; ring
  have hpairs := sum_pairQ_sq (c := c) (Z := Z) hZ
  have hmult := sum_coreMult c s Z
  have hq' : C (Real.sqrt c) ^ 2 = (C c : MvPolynomial (FVar d) ℝ) := by
    rw [← map_pow, Real.sq_sqrt hc0]
  have hQ : ∑ t, coreQ c Z B m t ^ 2 = ∑ j, linV (B j) ^ 2 + linV m ^ 2 + ∑ t, pairQ c Z t ^ 2 := by
    simp only [coreQ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_unit,
      Finset.sum_singleton]
    ring
  have h4 := four_mul_C_neg_quarter (d := d)
  have hax3 : axPoly (Sum.inr (Sum.inr ()) : AxIdx d) = ∑ j, vX j ^ 2 - 1 := rfl
  have h4ne : (4 : MvPolynomial (FVar d) ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun p : MvPolynomial (FVar d) ℝ => p.coeff 0) h
    simp at this
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  rw [hQ, hq', hmult, hgram, hmean, hcov, hax3]
  apply mul_left_cancel₀ h4ne
  simp only [map_add, map_mul, map_one, map_ofNat]
  linear_combination hb - (∑ l, axPoly l * bilP c Z l) * h4 - hpairs

/-! #### Norm bounds -/

theorem coeffNorm1_bilP_le {c : ℝ} (hc0 : 0 ≤ c) {Z : Fin d → Fin d → ℝ} (hZ : ∀ a b, |Z a b| ≤ c)
    (l : AxIdx d) : coeffNorm1 (bilP c Z l) ≤ 8 * d * c := by
  have hsum : ∀ f : Fin d → MvPolynomial (FVar d) ℝ, (∀ j, coeffNorm1 (f j) ≤ 4 * c) →
      coeffNorm1 (∑ j, f j) ≤ 4 * d * c := fun f hf => by
    refine (coeffNorm1_sum_le _ _).trans ?_
    calc ∑ j, coeffNorm1 (f j) ≤ ∑ _j : Fin d, 4 * c := Finset.sum_le_sum fun j _ => hf j
      _ = 4 * d * c := by simp; ring
  have h4c : |4 * c| = 4 * c := abs_of_nonneg (by positivity)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases l with i | i | u
  · simp only [bilP, coeffNorm1_C_mul, h4c]
    have : coeffNorm1 (∑ j, vX j ^ 2 : MvPolynomial (FVar d) ℝ) ≤ d := by
      refine (coeffNorm1_sum_le _ _).trans ?_
      simp [vX]
    nlinarith
  · simp only [bilP, coeffNorm1_neg]
    refine (coeffNorm1_add_le _ _).trans ?_
    have h1 := hsum (fun j => C (4 * Z i j) * (zX j * vX j)) fun j => by
      simp only [coeffNorm1_C_mul, zX, vX, coeffNorm1_X_mul, coeffNorm1_X, mul_one, abs_mul]
      have := hZ i j; rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
    have h2 := hsum (fun j => C (4 * Z j i) * vX j) fun j => by
      simp only [coeffNorm1_C_mul, vX, coeffNorm1_X, mul_one, abs_mul]
      have := hZ j i; rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
    linarith
  · simp only [bilP, coeffNorm1_C_mul, h4c]
    have : coeffNorm1 (∑ j, zX j : MvPolynomial (FVar d) ℝ) ≤ d := by
      refine (coeffNorm1_sum_le _ _).trans ?_
      simp [zX]
    nlinarith

theorem coeffNorm_coreMult_sq_le {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {Z : Fin d → Fin d → ℝ} (hZ : ∀ a b, |Z a b| ≤ c) (l : AxIdx d) :
    coeffNorm (coreMult c s Z l) ^ 2 ≤ (2 * d + 2) ^ 2 := by
  refine coeffNorm_sq_le_of_coeffNorm1 ?_
  have hb := coeffNorm1_bilP_le hc0 hZ l
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine (coeffNorm1_sub_le _ _).trans ?_
  have h1 : coeffNorm1 (C (-(1 / 4)) * bilP c Z l) ≤ 2 * d := by
    rw [coeffNorm1_C_mul]; norm_num; nlinarith
  have h2 : coeffNorm1 (if l = Sum.inr (Sum.inr ()) then (C (1 + s) : MvPolynomial (FVar d) ℝ)
      else 0) ≤ 2 := by
    split_ifs
    · rw [coeffNorm1_C, abs_of_nonneg (by linarith)]; linarith
    · simp
  linarith

theorem coeffNorm_pairQ_sq_le {c : ℝ} (hc1 : c ≤ 1) {Z : Fin d → Fin d → ℝ}
    (hZ : ∀ a b, |Z a b| ≤ c) (t : Fin d × Fin d × Bool) : coeffNorm (pairQ c Z t) ^ 2 ≤ 2 := by
  obtain ⟨i, j, b⟩ := t
  have hzv : ∀ i j : Fin d, coeffNorm1 (zX i * vX j : MvPolynomial (FVar d) ℝ) = 1 := fun i j => by
    simp [zX, vX]
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → ∀ p : MvPolynomial (FVar d) ℝ, coeffNorm1 p ≤ 2 →
      coeffNorm (C (Real.sqrt x) * p) ^ 2 ≤ 2 := fun x hx0 hx1 p hp => by
    refine (coeffNorm_sq_le_of_coeffNorm1 (b := Real.sqrt x * 2) ?_).trans ?_
    · rw [coeffNorm1_C_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
      exact mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg x)
    · rw [mul_pow, Real.sq_sqrt hx0]; linarith
  have hZ' := abs_le.1 (hZ i j)
  cases b
  · exact key _ (by linarith) (by linarith) _
      ((coeffNorm1_sub_le _ _).trans (by rw [hzv, hzv]; norm_num))
  · exact key _ (by linarith) (by linarith) _
      ((coeffNorm1_add_le _ _).trans (by rw [hzv, hzv]; norm_num))

theorem secMom_diag_nonneg (μs : Vec d) (Xs : Fin n → Vec d) (a : Fin d) :
    0 ≤ secMom μs Xs a a := by
  unfold secMom
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

theorem sum_gram_le {c s : ℝ} (hc1 : c ≤ 1) (hs1 : s ≤ 1) {Z B : Fin d → Fin d → ℝ}
    (hZ : ∀ a b, |Z a b| ≤ c) (μs : Vec d) (Xs : Fin n → Vec d)
    (hB : ∀ a b, coreP s Z (secMom μs Xs) a b = ∑ j, B j a * B j b) :
    ∑ j, coeffNorm (linV (B j)) ^ 2 ≤ 3 * d ^ 2 := by
  calc ∑ j, coeffNorm (linV (B j)) ^ 2 ≤ ∑ j, d * ∑ a, B j a ^ 2 :=
        Finset.sum_le_sum fun j _ => coeffNorm_linV_sq_le (B j)
    _ = d * ∑ a, coreP s Z (secMom μs Xs) a a := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by rw [hB a a]; simp [sq]
    _ ≤ d * ∑ _a : Fin d, (3 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg d)
        simp only [coreP, ite_true]
        have := secMom_diag_nonneg μs Xs a
        have := (abs_le.1 (hZ a a)).2
        linarith
    _ = 3 * d ^ 2 := by simp; ring

/-- **The certificate of (10.4) from `Z`, with its size** (`deferred_proofs.tex` lines 105–123):
on `MinimaxCert`, the samples have a certificate in square form with
`normSq ≤ d ‖m‖² + 16 (d + 1)³`, `m = (1/n) ∑ᵢ X⋆ᵢ - μ⋆`. -/
theorem exists_coreSqCert {k : ℕ} {η : ℝ} (hn : (n : ℝ) ≠ 0) (hk : 1 ≤ k) (hs0 : 0 ≤ sHalf η)
    (hs1 : sHalf η ≤ 1) {μs : Vec d} {Xs : Fin n → Vec d} (h : MinimaxCert k η μs Xs) :
    ∃ c : SqCert d k η (covR Xs),
      c.normSq ≤ d * ∑ a, meanDev μs Xs a ^ 2 + 16 * (d + 1) ^ 3 := by
  obtain ⟨Z, hZs, hZ, hq⟩ := h
  set s := sHalf η
  set K := secMom μs Xs
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : 0 ≤ s / k := div_nonneg hs0 (Nat.cast_nonneg k)
  have hc1 : s / k ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hKs : ∀ a b, K a b = K b a := fun a b => by
    simp only [K, secMom]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hPs : ∀ a b, coreP s Z K a b = coreP s Z K b a := fun a b => by
    simp only [coreP, hZs a b, hKs a b, eq_comm]
  have hpos : ∀ x : Fin d → ℝ, 0 ≤ ∑ a, ∑ b, coreP s Z K a b * (x a * x b) := fun x => by
    have := quad_coreP_map (RingHom.id ℝ) s Z K x
    simp only [RingHom.id_apply] at this
    rw [this]
    linarith [hq x]
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg hPs hpos
  have hdeg_q : ∀ t, 2 * (coreQ (s / k) Z B (meanDev μs Xs) t).totalDegree ≤ 4 := by
    rintro (j | u | t)
    · have := totalDegree_linV_le (B j); simp only [coreQ, Sum.elim_inl]; omega
    · have := totalDegree_linV_le (meanDev μs Xs); simp only [coreQ, Sum.elim_inr, Sum.elim_inl]
      omega
    · have := totalDegree_pairQ_le (s / k) Z t; simp only [coreQ, Sum.elim_inr]; omega
  have hdeg_q' : ∀ _u : Unit, 2 * (C (Real.sqrt (s / k)) : MvPolynomial (FVar d) ℝ).totalDegree +
      (gPoly d k).totalDegree ≤ 4 := fun _ => by
    rw [totalDegree_C]; have := totalDegree_gPoly_le (d := d) k; omega
  have hdeg_p : ∀ l, (coreMult (s / k) s Z l).totalDegree + (axPoly l).totalDegree ≤ 4 := fun l => by
    have := totalDegree_coreMult_le (s / k) s Z l; have := totalDegree_axPoly_le l; omega
  refine ⟨mkSqCert (coreMult (s / k) s Z) (coreQ (s / k) Z B (meanDev μs Xs))
    (fun _ : Unit => C (Real.sqrt (s / k))) hdeg_p hdeg_q hdeg_q'
    (core_identity hn hk hs0 μs Xs Z B hZ hB), ?_⟩
  rw [mkSqCert_normSq]
  have hP : ∑ l, coeffNorm (coreMult (s / k) s Z l) ^ 2 ≤ (2 * d + 1) * (2 * d + 2) ^ 2 := by
    calc ∑ l, coeffNorm (coreMult (s / k) s Z l) ^ 2 ≤ ∑ _l : AxIdx d, ((2 : ℝ) * d + 2) ^ 2 :=
          Finset.sum_le_sum fun l _ => coeffNorm_coreMult_sq_le hc0 hc1 hs0 hs1 hZ l
      _ = (2 * d + 1) * (2 * d + 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul]
          push_cast; ring
  have hQ : ∑ t, coeffNorm (coreQ (s / k) Z B (meanDev μs Xs) t) ^ 2 ≤
      3 * d ^ 2 + d * ∑ a, meanDev μs Xs a ^ 2 + 4 * d ^ 2 := by
    simp only [coreQ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.univ_unit,
      Finset.sum_singleton]
    have h1 := sum_gram_le hc1 hs1 hZ μs Xs hB
    have h2 := coeffNorm_linV_sq_le (meanDev μs Xs)
    have h3 : ∑ t, coeffNorm (pairQ (s / k) Z t) ^ 2 ≤ 4 * d ^ 2 := by
      calc ∑ t, coeffNorm (pairQ (s / k) Z t) ^ 2 ≤ ∑ _t : Fin d × Fin d × Bool, (2 : ℝ) :=
            Finset.sum_le_sum fun t _ => coeffNorm_pairQ_sq_le hc1 hZ t
        _ = 4 * d ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ]
            simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
            push_cast; ring
    linarith
  have hq' : ∑ _u : Unit, coeffNorm (C (Real.sqrt (s / k)) : MvPolynomial (FVar d) ℝ) ^ 2 ≤ 1 := by
    simp only [Fintype.univ_unit, Finset.sum_singleton]
    refine (coeffNorm_sq_le_of_coeffNorm1 (b := Real.sqrt (s / k))
      (by rw [coeffNorm1_C, abs_of_nonneg (Real.sqrt_nonneg _)])).trans ?_
    rw [Real.sq_sqrt hc0]; exact hc1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

end Core

/-! ### From `GaussianCore` to Lemma 10.21 -/

theorem sHalf_nonneg {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) : 0 ≤ sHalf η := by
  unfold sHalf
  have := log_inv_nonneg h0 h1
  positivity

theorem sHalf_le_one {η : ℝ} (h0 : 0 < η) : sHalf η ≤ 1 := by
  unfold sHalf
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / η by positivity)
  have : η * Real.log (1 / η) ≤ η * (1 / η - 1) := mul_le_mul_of_nonneg_left h h0.le
  rw [mul_sub, mul_one_div_cancel h0.ne', mul_one] at this
  linarith

/-- On `CoreEvent`, the samples are resilient: conditions 1–3 are part of the event, and
condition 4 (`CertBounded`) follows from `Z` (`deferred_proofs.tex` lines 105–123). -/
theorem resilient_of_core {n : ℕ} {k : ℕ} {η Cres : ℝ} {μs : Vec d} {Xs : Fin n → Vec d}
    (hn : 0 < n) (hk : 1 ≤ k) (hη : 0 < η) (hη1 : η ≤ 1) (h : CoreEvent k η Cres μs Xs) :
    Resilient k η Cres μs Xs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨c, -⟩ := exists_coreSqCert (by exact_mod_cast hn.ne') hk (sHalf_nonneg hη hη1)
    (sHalf_le_one hη) h4
  exact ⟨h1, h2, h3, derives_of_sqCert c⟩

/-- **`GaussianCore` implies Lemma 10.21** (`GaussianResilient`, the M3 hypothesis). -/
theorem gaussianResilient_of_core (hG : GaussianCore) : GaussianResilient := by
  obtain ⟨C, Cres, hC, hCres, hG⟩ := hG
  refine ⟨C, Cres, hC, hCres, fun n d k η β μs hk hkd hd hη hη8 hβ hβ1 hn => ?_⟩
  have hnpos : 0 < n := by
    have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hlogb : 0 < Real.log (1 / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpsi := psi_pos hη hη8
    have : 0 < C * (k ^ 2 * Real.log d + Real.log (1 / β)) / psi η ^ 2 := by positivity
    exact_mod_cast this.trans_le hn
  refine le_trans (measure_mono fun Xs hXs => ?_) (hG n d k η β μs hk hkd hd hη hη8 hβ hβ1 hn)
  exact fun hcore => hXs (resilient_of_core hnpos hk hη (by linarith) hcore)

/-- **Theorem 10.1** (law level) from the probabilistic part of Lemma 10.21 and the RIP fact. -/
theorem theorem10_1_of_core (hG : GaussianCore) (hR : SparseRIP) :
    Theorem10_1_Law paperFamily :=
  theorem10_1 (gaussianResilient_of_core hG) hR

end SparseMean
