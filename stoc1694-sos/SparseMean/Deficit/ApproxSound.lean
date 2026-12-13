import SparseMean.Deficit.ApproxTools
import SparseMean.Deficit.DKSize
import SparseMean.Robust.Sound

/-!
# Lemma 10.6 for approximate satisfaction (`DEFICIT.md` §5.3)

The exact proof (`SparseMean.Robust.Bound`, `SparseMean.Robust.Sound`) proves the bound of Lemma 10.6 in a fixed
`k`-sparse direction for a degree-`8` pseudoexpectation that satisfies `𝒫_{X,T}` exactly. Here
`Ẽ` satisfies `progSystemA eqs X T` up to `a ≥ 0`, and every step of the exact proof that uses a constraint is
replaced by its counterpart `pEA_*` of `SparseMean.Deficit.ApproxTools`.

* `pEA_P2`: (P2) inside the program for the encoding `dkEncoding n d k η̂`, up to `a Zdk`.
* `pEA_main_ineq`: (10.16) with a certificate constant `s̄` and an explicit error `a mainK`.
* `pEA_direction_bound`: `⟨Ẽ[μ] - μ⋆, u⟩² ≤ (20 + 10 C_res) ψ(ρ)² + (8/5)(3ρ e₀ + a mainK)` for
  `s̄ - 1 ≤ 2 η log(1/η)`, and `pEA_direction_bound_dk` for the DK encoding.
* `pEA_sparseNorm_bound`, `pEA_sound`: the bound in `‖·‖_{2,k}`, given a uniform bound on the error.

The certificate constant `s̄` is separate from the resilience and corruption level `η`. the exact proof's term
`6ρ η log(1/η)` becomes `3ρ(s̄ - 1) + 3ρ η log(1/η)`: the certificate contributes `s̄ - 1`, the
resilience lower bound on the second moment contributes `η log(1/η)`.

The errors are explicit expressions in coefficient norms (`mainK`); no moment bounds are needed.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d : ℕ}

/-! ### (P2) inside the program, with the uniform size `Zdk` -/

/-- **(P2) for approximate satisfaction**: for the encoding `dkEncoding n d k η̂`,
`Ẽ[s̄ - uᵀ Σ_Y u] ≥ -a Zdk` with `s̄ = 1 + η̂ log(1/η̂)`, for every `k`-sparse unit vector `u`. -/
theorem pEA_P2 {k : ℕ} {ηc a T : ℝ} {X : Fin n → Vec d}
    {E : PseudoExpectation (PVar n d (DKAux d k)) 8}
    (hE : E.ApproxSatisfies (progSystemA (dkEncoding n d k ηc).eqs X T) a) (ha : 0 ≤ a)
    (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u) :
    -(a * Zdk n d k ηc) ≤
      E (C (1 + ηc * Real.log (1 / ηc)) - ∑ i, ∑ j, C (u i * u j) * covP i j) := by
  have h := (dk_derive_sized (n := n) ηc u hu hs).rename_vars
    (Sum.inr : (Fin n × Fin d) ⊕ DKAux d k → PVar n d (DKAux d k))
  have h' := h.of_width_zero (B := progSystemA (dkEncoding n d k ηc).eqs X T) (by
    rintro _ ⟨e, he, rfl⟩
    simp only [progSystemA, progSystem]
    exact Or.inr ⟨e, he, by rw [rename_eq_aeval]; rfl⟩)
  have := h'.neg_le_apply ha hE (by norm_num)
  rwa [rename_targetPoly] at this

/-! ### The polynomials of the split (10.17) and the error constants -/

section Defs

variable {ι : Type}

/-- `c̄ = (1/n) ∑ᵢ ⟨X⋆ᵢ - μ⋆, u⟩`. -/
def cbarA (Xs : Fin n → Vec d) (u μs : Vec d) : ℝ := (1 / n : ℝ) * ∑ i, inner ℝ (Xs i - μs) u

/-- `P₁ = (1/n) ∑ᵢ bᵢ ⟨Yᵢ - μ⋆, u⟩`. -/
def P1A (X Xs : Fin n → Vec d) (u μs : Vec d) : MvPolynomial (PVar n d ι) ℝ :=
  C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * xL u μs i

/-- `P₂ = (1/n) ∑ᵢ bᵢ ⟨X⋆ᵢ - μ⋆, u⟩`. -/
def P2A (X Xs : Fin n → Vec d) (u μs : Vec d) : MvPolynomial (PVar n d ι) ℝ :=
  C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * C (inner ℝ (Xs i - μs) u)

/-- `N = (1/n) ∑ᵢ w⋆ᵢ wᵢ (⟨Yᵢ - μ⋆, u⟩ - ⟨X⋆ᵢ - μ⋆, u⟩)`, zero under exact satisfaction. -/
def NA (X Xs : Fin n → Vec d) (u μs : Vec d) : MvPolynomial (PVar n d ι) ℝ :=
  C (1 / n : ℝ) * ∑ i, C (wStar X Xs i) * (wP i * (xL u μs i - C (inner ℝ (Xs i - μs) u)))

/-- The multiplier `2 (c̄ + P₁ - P₂) + N` of `N` in `m² = (c̄ + P₁ - P₂)² + N (2(c̄ + P₁ - P₂) + N)`. -/
def rBA (X Xs : Fin n → Vec d) (u μs : Vec d) : MvPolynomial (PVar n d ι) ℝ :=
  2 * (C (cbarA Xs u μs) + P1A X Xs u μs - P2A X Xs u μs) + NA X Xs u μs

/-- `∑ᵢ ∑_b |u_b| (1 + |X_{i,b}|)`, the error factor of `pEA_null_sum`. -/
def nullK (X : Fin n → Vec d) (u : Vec d) : ℝ := ∑ i, ∑ b, |u b| * (1 + |X i b|)

/-- The error constant of `pEA_cs_rho` (Cauchy–Schwarz and Lemma 10.22, part 4, with `ρ`):
`n⁻² (2 ∑ᵢ∑ⱼ ‖(fᵢ - fⱼ)²‖ + 2 (κ_T + 2n) ∑ᵢ ‖fᵢ²‖) + (2/n) ∑ᵢ ‖fᵢ²‖`. -/
def csK (T : ℝ) (f : Fin n → MvPolynomial (PVar n d ι) ℝ) : ℝ :=
  (1 / n : ℝ) ^ 2 * (2 * ∑ i, ∑ j, coeffNorm ((f i - f j) ^ 2) +
    2 * (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 2 * n) *
      ∑ i, coeffNorm (f i ^ 2)) + 2 / n * ∑ i, coeffNorm (f i ^ 2)

variable (ι) in
/-- The error constant of `pEA_tail` (Lemma 10.23): `n⁻¹ (∑ᵢ cᵢ²)(κ_T + 4n + 1)`. -/
def selK (T : ℝ) (Xs : Fin n → Vec d) (u μs : Vec d) : ℝ :=
  (1 / n : ℝ) * (∑ i, inner ℝ (Xs i - μs) u ^ 2) *
    (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 4 * n + 1)

variable (ι) in
/-- The error constant of `pEA_replaced`: `n⁻¹ ∑ᵢ ‖xᵢ + cᵢ‖ ∑_b |u_b| (1 + |X_{i,b}|)`. -/
def replK (X Xs : Fin n → Vec d) (u μs : Vec d) : ℝ :=
  (1 / n : ℝ) * ∑ i, coeffNorm (xL (ι := ι) u μs i + C (inner ℝ (Xs i - μs) u)) *
    ∑ b, |u b| * (1 + |X i b|)

variable (ι) in
/-- **The error constant of `pEA_main_ineq`**:
`n⁻¹ ‖r_B‖ nullK + 3 csK(x) + 3 csK(c) + 3ρ (replK + selK) + 3ρ selK`. -/
def mainK (X Xs : Fin n → Vec d) (T : ℝ) (u μs : Vec d) (ρ : ℝ) : ℝ :=
  1 / n * coeffNorm (rBA (ι := ι) X Xs u μs) * nullK X u +
    3 * csK T (xL (n := n) (ι := ι) u μs) +
    3 * csK T (fun i => (C (inner ℝ (Xs i - μs) u) : MvPolynomial (PVar n d ι) ℝ)) +
    3 * ρ * (replK ι X Xs u μs + selK ι T Xs u μs) + 3 * ρ * selK ι T Xs u μs

end Defs

/-! ### The steps of the proof of (10.16) -/

section Steps

variable {ι : Type} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d}
  {T a : ℝ} {E : PseudoExpectation (PVar n d ι) 8}

/-- The split (10.17): `m = c̄ + P₁ - P₂ + N`. -/
theorem mP_split (hn : (n : ℝ) ≠ 0) (X Xs : Fin n → Vec d) (u μs : Vec d) :
    mP (n := n) (ι := ι) u μs =
      C (cbarA Xs u μs) + P1A X Xs u μs - P2A X Xs u μs + NA X Xs u μs := by
  rw [mP_eq_avg hn u μs]
  have e : ∀ i, xL (ι := ι) u μs i = C (inner ℝ (Xs i - μs) u) +
      bP (wStar X Xs) i * xL u μs i - bP (wStar X Xs) i * C (inner ℝ (Xs i - μs) u) +
        C (wStar X Xs i) * (wP i * (xL u μs i - C (inner ℝ (Xs i - μs) u))) := fun i => by
    simp only [bP]; ring
  rw [Finset.sum_congr rfl fun i _ => e i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cbarA, P1A, P2A, NA, C_mul, map_sum]
  ring

theorem degLE_P1A (u μs : Vec d) : DegLE 2 (P1A (ι := ι) X Xs u μs) :=
  DegLE.C_mul _ (DegLE.sum _ fun i _ => (degLE_bP _ i).mul (degLE_xL u μs i))

theorem degLE_P2A (u μs : Vec d) : DegLE 2 (P2A (ι := ι) X Xs u μs) :=
  DegLE.C_mul _ (DegLE.sum _ fun i _ => ((degLE_bP _ i).mul (DegLE.C (k := 1) _)))

theorem degLE_NA (u μs : Vec d) : DegLE 2 (NA (ι := ι) X Xs u μs) :=
  DegLE.C_mul _ (DegLE.sum _ fun i _ => DegLE.C_mul _ ((DegLE.wP i).mul
    ((degLE_xL u μs i).sub (DegLE.C _))))

theorem degLE_rBA (u μs : Vec d) : DegLE 2 (rBA (ι := ι) X Xs u μs) := by
  refine ((?_ : DegLE 2 (2 * (C (cbarA Xs u μs) + P1A (ι := ι) X Xs u μs - P2A X Xs u μs))).add
    (degLE_NA u μs))
  have h2 : (2 : MvPolynomial (PVar n d ι) ℝ) = C 2 := (map_ofNat C 2).symm
  rw [h2]
  exact DegLE.C_mul _ (((DegLE.C _).add (degLE_P1A u μs)).sub (degLE_P2A u μs))

/-- **Three squares (10.18)**, approximately:
`Ẽ[m²] ≤ 3c̄² + 3Ẽ[P₁²] + 3Ẽ[P₂²] + a n⁻¹ ‖r_B‖ nullK`. -/
theorem pEA_three_squares (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    (hn : (n : ℝ) ≠ 0) (u μs : Vec d) :
    E (mP u μs ^ 2) ≤ 3 * cbarA Xs u μs ^ 2 + 3 * E (P1A X Xs u μs ^ 2) +
      3 * E (P2A X Xs u μs ^ 2) +
        a * (1 / n * coeffNorm (rBA (ι := ι) X Xs u μs) * nullK X u) := by
  have hsplit := mP_split (ι := ι) hn X Xs u μs
  have hNr : |E (NA X Xs u μs * rBA X Xs u μs)| ≤
      a * (1 / n * coeffNorm (rBA (ι := ι) X Xs u μs) * nullK X u) := by
    have e : NA (ι := ι) X Xs u μs * rBA X Xs u μs = (rBA X Xs u μs * C (1 / n : ℝ)) *
        ∑ i, C (wStar X Xs i) * (wP i * (xL u μs i - C (inner ℝ (Xs i - μs) u))) := by
      rw [NA]; ring
    rw [e]
    refine (pEA_null_sum (Xs := Xs) hE ha (((degLE_rBA u μs).mul (DegLE.C (k := 0) _)).mono
      (by norm_num)) u μs).trans (le_of_eq ?_)
    rw [coeffNorm_mul_C, abs_of_nonneg (by positivity)]
    unfold nullK; ring
  have e1 : mP (n := n) (ι := ι) u μs ^ 2 =
      (C (cbarA Xs u μs) + P1A X Xs u μs - P2A X Xs u μs) ^ 2 +
        NA X Xs u μs * rBA X Xs u μs := by
    rw [hsplit, rBA]; ring
  have e2 : 3 * C (cbarA Xs u μs) ^ 2 + 3 * P1A (ι := ι) X Xs u μs ^ 2 +
      3 * P2A X Xs u μs ^ 2 - (C (cbarA Xs u μs) + P1A X Xs u μs - P2A X Xs u μs) ^ 2 =
        (C (cbarA Xs u μs) - P1A X Xs u μs) ^ 2 + (C (cbarA Xs u μs) + P2A X Xs u μs) ^ 2 +
          (P1A X Xs u μs + P2A X Xs u μs) ^ 2 := by ring
  have hsq : 0 ≤ E ((C (cbarA Xs u μs) - P1A (ι := ι) X Xs u μs) ^ 2 +
      (C (cbarA Xs u μs) + P2A X Xs u μs) ^ 2 + (P1A X Xs u μs + P2A X Xs u μs) ^ 2) := by
    rw [map_add, map_add]
    exact add_nonneg (add_nonneg
      (pE_sq_nonneg (E := E) (((DegLE.C _).sub (degLE_P1A u μs)).mono (by norm_num)))
      (pE_sq_nonneg (E := E) (((DegLE.C _).add (degLE_P2A u μs)).mono (by norm_num))))
      (pE_sq_nonneg (E := E) (((degLE_P1A u μs).add (degLE_P2A u μs)).mono (by norm_num)))
  rw [← e2] at hsq
  have hc : E (C (cbarA Xs u μs) ^ 2 : MvPolynomial (PVar n d ι) ℝ) = cbarA Xs u μs ^ 2 := by
    rw [← C_pow, PseudoExpectation.map_C]
  have e3 : E (3 * C (cbarA Xs u μs) ^ 2 + 3 * P1A (ι := ι) X Xs u μs ^ 2 +
      3 * P2A X Xs u μs ^ 2 - (C (cbarA Xs u μs) + P1A X Xs u μs - P2A X Xs u μs) ^ 2) =
      3 * cbarA Xs u μs ^ 2 + 3 * E (P1A X Xs u μs ^ 2) + 3 * E (P2A X Xs u μs ^ 2) -
        E ((C (cbarA Xs u μs) + P1A X Xs u μs - P2A X Xs u μs) ^ 2) := by
    simp only [map_sub, map_add, show (3 : MvPolynomial (PVar n d ι) ℝ) = C 3 from
      (map_ofNat C 3).symm, PseudoExpectation.map_C_mul, hc]
  rw [e1, map_add]
  have := (abs_le.1 hNr).2
  linarith

/-- **Cauchy–Schwarz and Lemma 10.22, part 4 (10.19)**, approximately: with
`q = T + ∑ᵢ (1 - w⋆ᵢ) ∈ [0, ρn]`, `ρ ≤ 1` and `deg fᵢ ≤ 1`,
`Ẽ[(n⁻¹ ∑ bᵢ fᵢ)²] ≤ ρ Ẽ[n⁻¹ ∑ bᵢ fᵢ²] + a csK(f)`. -/
theorem pEA_cs_rho (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    (f : Fin n → MvPolynomial (PVar n d ι) ℝ) (hf : ∀ i, DegLE 1 (f i)) {ρ : ℝ}
    (hn0 : (0 : ℝ) < n) (hρ1 : ρ ≤ 1) (hq0 : 0 ≤ T + ∑ i, (1 - wStar X Xs i))
    (hqρ : T + ∑ i, (1 - wStar X Xs i) ≤ ρ * n) :
    E ((C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * f i) ^ 2) ≤
      ρ * E (C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * f i ^ 2) + a * csK T f := by
  obtain ⟨h1, h2⟩ := pEA_weighted (Xs := Xs) hE ha f hf
  have e1 : E ((C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * f i) ^ 2) =
      (1 / n) ^ 2 * E ((∑ i, bP (wStar X Xs) i * f i) ^ 2) := by
    rw [mul_pow, ← C_pow, PseudoExpectation.map_C_mul]
  have e2 : E (C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * f i ^ 2) =
      1 / n * E (∑ i, bP (wStar X Xs) i * f i ^ 2) := PseudoExpectation.map_C_mul _ _ _
  rw [e1, e2]
  unfold csK
  have hFn : 0 ≤ ∑ i, coeffNorm (f i ^ 2) := Finset.sum_nonneg fun _ _ => coeffNorm_nonneg _
  generalize E ((∑ i, bP (wStar X Xs) i * f i) ^ 2) = P at h1 ⊢
  generalize E (∑ i, bP (wStar X Xs) i * f i ^ 2) = W at h1 h2 ⊢
  generalize T + ∑ i, (1 - wStar X Xs i) = Q at h1 hq0 hqρ
  generalize ∑ i, coeffNorm (f i ^ 2) = F at h1 h2 hFn ⊢
  generalize ∑ i, ∑ j, coeffNorm ((f i - f j) ^ 2) = G at h1 ⊢
  generalize coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) = κ at h1 ⊢
  have h3 : Q * W ≤ ρ * n * W + n * (2 * a * F) := by
    have h4 : (ρ * n - Q) * (-(2 * a * F)) ≤ (ρ * n - Q) * W :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : ρ * n - Q ≤ n := by nlinarith
    have h6 : (ρ * n - Q) * (2 * a * F) ≤ n * (2 * a * F) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h3 le_rfl))
    (by positivity : (0 : ℝ) ≤ (1 / n) ^ 2)
  have e3 : (1 / n : ℝ) ^ 2 * (ρ * n * W + n * (2 * a * F) +
      (2 * a * G + 2 * a * (κ + 2 * n) * F)) =
      ρ * (1 / n * W) + a * ((1 / n) ^ 2 * (2 * G + 2 * (κ + 2 * n) * F) + 2 / n * F) := by
    field_simp; ring
  linarith

/-- **The tails via Lemma 10.23 (10.13)**, approximately: for an integer
`q ≥ T + ∑ᵢ (1 - w⋆ᵢ)` with `q < n` and `n⁻¹ ∑_{i ∈ B} cᵢ² ≤ κ` for `|B| ≤ q`,
`Ẽ[n⁻¹ ∑ᵢ bᵢ cᵢ²] ≤ κ + a selK`. -/
theorem pEA_tail (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    (hn0 : (0 : ℝ) < n) (u μs : Vec d) {κ : ℝ} (q : ℕ)
    (hq : T + ∑ i, (1 - wStar X Xs i) ≤ q) (hqn : q < n)
    (hκ : ∀ B : Finset (Fin n), B.card ≤ q →
      (1 / n : ℝ) * ∑ i ∈ B, inner ℝ (Xs i - μs) u ^ 2 ≤ κ) :
    E (C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * C (inner ℝ (Xs i - μs) u) ^ 2) ≤
      κ + a * selK ι T Xs u μs := by
  have hsel := pEA_selector hE ha (fun i => inner ℝ (Xs i - μs) u ^ 2) (fun i => sq_nonneg _)
    (κ * n) q hq hqn (fun B hB => by
      have := hκ B hB
      rw [one_div, inv_mul_le_iff₀ hn0] at this
      linarith)
  have e : E (C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * C (inner ℝ (Xs i - μs) u) ^ 2) =
      1 / n * E (∑ i, C (inner ℝ (Xs i - μs) u ^ 2) * bP (wStar X Xs) i) := by
    rw [PseudoExpectation.map_C_mul]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [C_pow]; ring
  rw [e]
  have h := mul_le_mul_of_nonneg_left hsel (by positivity : (0 : ℝ) ≤ 1 / n)
  have e2 : 1 / n * (κ * n + a * (∑ i, inner ℝ (Xs i - μs) u ^ 2) *
      (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 4 * n + 1)) =
      κ + a * selK ι T Xs u μs := by
    unfold selK; field_simp
  linarith

/-- **The replaced points (10.14)–(10.15)**, approximately: given `Ẽ[s̄ - uᵀ Σ_Y u] ≥ -e₀`,
`Ẽ[n⁻¹ ∑ bᵢ xᵢ²] ≤ Ẽ[m²] + s̄ + e₀ - n⁻¹ ∑ᵢ cᵢ² + Ẽ[n⁻¹ ∑ bᵢ cᵢ²] + a replK`. -/
theorem pEA_replaced (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    (hn : (n : ℝ) ≠ 0) (u μs : Vec d) {s e₀ : ℝ}
    (hP2 : -e₀ ≤ E (C s - ∑ i, ∑ j, C (u i * u j) * covP (n := n) (ι := ι) i j)) :
    E (C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * xL u μs i ^ 2) ≤
      E (mP u μs ^ 2) + s + e₀ - (1 / n : ℝ) * ∑ i, inner ℝ (Xs i - μs) u ^ 2 +
        E (C (1 / n : ℝ) * ∑ i, bP (wStar X Xs) i * C (inner ℝ (Xs i - μs) u) ^ 2) +
          a * replK ι X Xs u μs := by
  set ws := wStar X Xs
  set x := xL (n := n) (ι := ι) u μs
  set c : Fin n → ℝ := fun i => inner ℝ (Xs i - μs) u
  have hid : ∑ i, bP ws i * x i ^ 2 = ∑ i, x i ^ 2 - ∑ i, C (c i ^ 2) +
      ∑ i, bP ws i * C (c i) ^ 2 -
        ∑ i, (x i + C (c i)) * (C (ws i) * (wP i * (x i - C (c i)))) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bP, C_pow]; ring
  have hnull : |E (∑ i, (x i + C (c i)) * (C (ws i) * (wP i * (x i - C (c i)))))| ≤
      a * ∑ i, coeffNorm (x i + C (c i)) * ∑ b, |u b| * (1 + |X i b|) := by
    rw [map_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (pEA_null (Xs := Xs) hE ha (((degLE_xL u μs i).add (DegLE.C _)).mono (by norm_num))
      u μs i).trans (le_of_eq ?_)
    ring
  have havg := avg_xL_sq (ι := ι) hn u μs
  have hcov : E (∑ i, ∑ j, C (u i * u j) * covP (n := n) (ι := ι) i j) ≤ s + e₀ := by
    rw [map_sub, PseudoExpectation.map_C] at hP2; linarith
  have eS : E (C (1 / n : ℝ) * ∑ i, bP ws i * x i ^ 2) =
      E (C (1 / n : ℝ) * ∑ i, x i ^ 2) - 1 / n * ∑ i, c i ^ 2 +
        E (C (1 / n : ℝ) * ∑ i, bP ws i * C (c i) ^ 2) -
          1 / n * E (∑ i, (x i + C (c i)) * (C (ws i) * (wP i * (x i - C (c i))))) := by
    rw [PseudoExpectation.map_C_mul, hid, map_sub, map_add, map_sub, ← map_sum C,
      PseudoExpectation.map_C, PseudoExpectation.map_C_mul, PseudoExpectation.map_C_mul]
    ring
  have hrep : -(1 / n * E (∑ i, (x i + C (c i)) * (C (ws i) * (wP i * (x i - C (c i)))))) ≤
      a * replK ι X Xs u μs := by
    have h := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hnull) (by positivity : (0 : ℝ) ≤ 1 / n)
    have e : 1 / n * (a * ∑ i, coeffNorm (x i + C (c i)) * ∑ b, |u b| * (1 + |X i b|)) =
        a * replK ι X Xs u μs := by unfold replK; ring
    linarith
  rw [eS, havg, map_add]
  linarith

end Steps

/-! ### (10.16) for approximate satisfaction -/

section Main

variable {ι : Type} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d}
  {T : ℕ} {a : ℝ} {E : PseudoExpectation (PVar n d ι) 8}

/-- **(10.16) for approximate satisfaction**, with a certificate constant `s̄` separate from `η`:
if `Ẽ[s̄ - uᵀ Σ_Y u] ≥ -e₀`, then
`(1 - 3ρ) Ẽ[⟨μ - μ⋆, u⟩²] ≤ 3ψ(η)² + 3ρ(s̄ - 1) + 3ρ η log(1/η) + 6 C_res ρ² log(1/ρ) + 3ρ e₀
+ a mainK`, with `ρ = η + T/n ≤ 1/8`. For `s̄ = 1 + η log(1/η)`, `e₀ = a = 0` this is the exact proof's
`pE_main_ineq`. -/
theorem pEA_main_ineq (hE : E.ApproxSatisfies (progSystemA eqs X (T : ℝ)) a) (ha : 0 ≤ a)
    {k : ℕ} {η Cres s e₀ : ℝ} {μs : Vec d} (hn0 : (0 : ℝ) < n) (hη : 0 < η)
    (hρ8 : η + T / n ≤ 1 / 8) (hres : Resilient k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u)
    (hP2 : -e₀ ≤ E (C s - ∑ i, ∑ j, C (u i * u j) * covP i j)) :
    (1 - 3 * (η + T / n)) * E (mP u μs ^ 2) ≤
      3 * psi η ^ 2 + 3 * (η + T / n) * (s - 1) + 3 * (η + T / n) * (η * Real.log (1 / η)) +
        6 * Cres * ((η + T / n) ^ 2 * Real.log (1 / (η + T / n))) + 3 * (η + T / n) * e₀ +
          a * mainK ι X Xs (T : ℝ) u μs (η + T / n) := by
  classical
  have hn : (n : ℝ) ≠ 0 := hn0.ne'
  set ρ := η + T / n with hρ
  have hTn0 : (0 : ℝ) ≤ T / n := by positivity
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hres1, hres2, hres3, -⟩ := hres
  -- the number of corrupted points
  set q : ℕ := T + (Finset.univ.filter fun i => X i ≠ Xs i).card
  have hqR : (q : ℝ) = T + ∑ i, (1 - wStar X Xs i) := by
    simp only [q, sum_one_sub_wStar, Nat.cast_add]
  have hqρ : (q : ℝ) ≤ ρ * n := by
    rw [hqR, sum_one_sub_wStar]
    have := hX
    unfold IsCorruption at this
    have : (T : ℝ) = T / n * n := by field_simp
    nlinarith
  have hqn : q < n := by
    have : (q : ℝ) < n := by nlinarith
    exact_mod_cast this
  have hq0 : (0 : ℝ) ≤ T + ∑ i, (1 - wStar X Xs i) := by rw [← hqR]; positivity
  have hqρ' : (T : ℝ) + ∑ i, (1 - wStar X Xs i) ≤ ρ * n := by rw [← hqR]; exact hqρ
  -- the steps
  have hB := pEA_three_squares (Xs := Xs) hE ha hn u μs
  unfold P1A P2A at hB
  have hC1 := pEA_cs_rho (Xs := Xs) hE ha (xL u μs) (fun i => degLE_xL u μs i) hn0
    (by linarith : ρ ≤ 1) hq0 hqρ'
  have hC2 := pEA_cs_rho (Xs := Xs) hE ha
    (fun i => (C (inner ℝ (Xs i - μs) u) : MvPolynomial (PVar n d ι) ℝ))
    (fun i => DegLE.C _) hn0 (by linarith : ρ ≤ 1) hq0 hqρ'
  beta_reduce at hC2
  have hD := pEA_tail (Xs := Xs) hE ha hn0 u μs (κ := Cres * (ρ * Real.log (1 / ρ))) q
    hqR.symm.le hqn (fun B hBq => by
      have hBc : (B.card : ℝ) ≤ ρ * n := le_trans (by exact_mod_cast hBq) hqρ
      exact hres3 ρ (by linarith) hρ8 u hu hs B hBc)
  have hR := pEA_replaced (Xs := Xs) hE ha hn u μs hP2
  have hc2 := hres2 u hu hs
  have hcbar : cbarA Xs u μs ^ 2 ≤ psi η ^ 2 := by
    have h1 := abs_inner_le_sparseNorm ((1 / n : ℝ) • ∑ i, Xs i - μs) u hu hs
    rw [inner_mean_sub hn] at h1
    have h2 : |cbarA Xs u μs| ≤ psi η := h1.trans hres1
    have := sq_abs (cbarA Xs u μs)
    nlinarith [abs_nonneg (cbarA Xs u μs)]
  -- combine
  have m1 := mul_le_mul_of_nonneg_left hR hρ0.le
  have m2 := mul_le_mul_of_nonneg_left hD hρ0.le
  have m3 := mul_le_mul_of_nonneg_left hc2 hρ0.le
  have hκ : ρ * (Cres * (ρ * Real.log (1 / ρ))) = Cres * (ρ ^ 2 * Real.log (1 / ρ)) := by ring
  unfold mainK
  linarith

/-- **The bound in a fixed direction for approximate satisfaction**: for `s̄ - 1 ≤ 2η log(1/η)`,
`⟨Ẽ[μ] - μ⋆, u⟩² ≤ (20 + 10 C_res) ψ(ρ)² + (8/5)(3ρ e₀ + a mainK)`. -/
theorem pEA_direction_bound (hE : E.ApproxSatisfies (progSystemA eqs X (T : ℝ)) a) (ha : 0 ≤ a)
    {k : ℕ} {η Cres s e₀ : ℝ} {μs : Vec d} (hn0 : (0 : ℝ) < n) (hη : 0 < η)
    (hρ8 : η + T / n ≤ 1 / 8) (hres : Resilient k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hs1 : s - 1 ≤ 2 * (η * Real.log (1 / η)))
    (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u)
    (hP2 : -e₀ ≤ E (C s - ∑ i, ∑ j, C (u i * u j) * covP i j)) :
    inner ℝ (pEMean E - μs) u ^ 2 ≤ (20 + 10 * Cres) * psi (η + T / n) ^ 2 +
      8 / 5 * (3 * (η + T / n) * e₀ + a * mainK ι X Xs (T : ℝ) u μs (η + T / n)) := by
  set ρ := η + T / n with hρ
  have hTn0 : (0 : ℝ) ≤ T / n := by positivity
  have hηρ : η ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  -- `C_res ≥ 0`, from the resilience bound for `B = ∅`
  have hC : 0 ≤ Cres := by
    have h := hres.2.2.1 η le_rfl (by linarith) u hu hs ∅ (by simp; positivity)
    simp only [Finset.sum_empty, mul_zero] at h
    have hL := one_le_log_inv hη (by linarith)
    have : 0 < η * Real.log (1 / η) := by positivity
    exact nonneg_of_mul_nonneg_left h this
  have hmain := pEA_main_ineq hE ha hn0 hη hρ8 hres hX u hu hs hP2
  set M := E (mP u μs ^ 2)
  -- pseudoexpectation Cauchy–Schwarz (exact positivity)
  have hCS : E (mP u μs) ^ 2 ≤ M := by
    have h := pE_sq_nonneg (E := E) (p := mP u μs - C (E (mP u μs)))
      ((DegLE.sum _ fun a _ => DegLE.C_mul _ ((DegLE.C_mul _ (DegLE.sum _ fun i _ =>
        DegLE.yP i a)).sub (DegLE.C _))).sub (DegLE.C _) |>.mono (by norm_num))
    have e : (mP (n := n) (ι := ι) u μs - C (E (mP u μs))) ^ 2 =
        mP u μs ^ 2 - C (2 * E (mP u μs)) * mP u μs + C (E (mP u μs) ^ 2) := by
      rw [C_mul, C_pow, map_ofNat]; ring
    rw [e, map_add, map_sub, PseudoExpectation.map_C_mul, PseudoExpectation.map_C] at h
    nlinarith
  rw [← pE_mP]
  -- the real bounds
  have h1 : psi η ^ 2 ≤ psi ρ ^ 2 :=
    pow_le_pow_left₀ (psi_nonneg hη.le) (psi_mono hη hηρ hρ8) 2
  have h2 : η * Real.log (1 / η) ≤ ρ * Real.log (1 / ρ) := xlog_mono hη hηρ hρ8
  have h3 : psi ρ ^ 2 = ρ ^ 2 * Real.log (1 / ρ) := psi_sq hρ0 (by linarith)
  have h4 : 3 * ρ * (s - 1) ≤ 3 * ρ * (2 * (η * Real.log (1 / η))) :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  have h5 : ρ * (η * Real.log (1 / η)) ≤ ρ * (ρ * Real.log (1 / ρ)) :=
    mul_le_mul_of_nonneg_left h2 hρ0.le
  set err := 3 * ρ * e₀ + a * mainK ι X Xs (T : ℝ) u μs ρ
  have hRHS : 3 * psi η ^ 2 + 3 * ρ * (s - 1) + 3 * ρ * (η * Real.log (1 / η)) +
      6 * Cres * (ρ ^ 2 * Real.log (1 / ρ)) + 3 * ρ * e₀ +
        a * mainK ι X Xs (T : ℝ) u μs ρ ≤ (12 + 6 * Cres) * psi ρ ^ 2 + err := by
    rw [h3] at h1 ⊢; nlinarith
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) hCS
  have hpsi0 : 0 ≤ psi ρ ^ 2 := sq_nonneg _
  have h58 : 5 / 8 * M ≤ (1 - 3 * ρ) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
  have hCp : 0 ≤ Cres * psi ρ ^ 2 := mul_nonneg hC hpsi0
  linarith

end Main

/-! ### The DK encoding, and the bound in `‖·‖_{2,k}` -/

section DK

variable {k : ℕ} {X Xs : Fin n → Vec d} {T : ℕ} {a : ℝ}
  {E : PseudoExpectation (PVar n d (DKAux d k)) 8}

/-- **The bound in a fixed direction for the DK encoding** `dkEncoding n d k η̂`, with
`η̂ log(1/η̂) ≤ 2η log(1/η)`:
`⟨Ẽ[μ] - μ⋆, u⟩² ≤ (20 + 10 C_res) ψ(ρ)² + (8/5) a (3ρ Zdk + mainK)`. -/
theorem pEA_direction_bound_dk {ηc η Cres : ℝ} {μs : Vec d}
    (hE : E.ApproxSatisfies (progSystemA (dkEncoding n d k ηc).eqs X (T : ℝ)) a) (ha : 0 ≤ a)
    (hn0 : (0 : ℝ) < n) (hη : 0 < η) (hρ8 : η + T / n ≤ 1 / 8)
    (hres : Resilient k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hηc : ηc * Real.log (1 / ηc) ≤ 2 * (η * Real.log (1 / η)))
    (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u) :
    inner ℝ (pEMean E - μs) u ^ 2 ≤ (20 + 10 * Cres) * psi (η + T / n) ^ 2 +
      8 / 5 * a * (3 * (η + T / n) * Zdk n d k ηc +
        mainK (DKAux d k) X Xs (T : ℝ) u μs (η + T / n)) := by
  have h := pEA_direction_bound hE ha hn0 hη hρ8 hres hX
    (s := 1 + ηc * Real.log (1 / ηc)) (by linarith) u hu hs (pEA_P2 hE ha u hu hs)
  have e : 8 / 5 * (3 * (η + T / n) * (a * Zdk n d k ηc) +
      a * mainK (DKAux d k) X Xs (T : ℝ) u μs (η + T / n)) =
      8 / 5 * a * (3 * (η + T / n) * Zdk n d k ηc +
        mainK (DKAux d k) X Xs (T : ℝ) u μs (η + T / n)) := by ring
  linarith

end DK

section Norm

variable {ι : Type} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d}
  {T : ℕ} {a : ℝ} {E : PseudoExpectation (PVar n d ι) 8}

/-- **The bound in `‖·‖_{2,k}`**: if the direction errors are at most `Eb` uniformly over
`k`-sparse unit vectors, then `‖Ẽ[μ] - μ⋆‖_{2,k} ≤ √(20 + 10 C_res) ψ(ρ) + √Eb`. -/
theorem pEA_sparseNorm_bound (hE : E.ApproxSatisfies (progSystemA eqs X (T : ℝ)) a)
    (ha : 0 ≤ a) {k : ℕ} {η Cres s e₀ Eb : ℝ} {μs : Vec d} (hn0 : (0 : ℝ) < n) (hη : 0 < η)
    (hρ8 : η + T / n ≤ 1 / 8) (hC : 0 ≤ Cres) (hres : Resilient k η Cres μs Xs)
    (hX : IsCorruption η Xs X) (hs1 : s - 1 ≤ 2 * (η * Real.log (1 / η))) (hEb : 0 ≤ Eb)
    (hP2 : ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
      -e₀ ≤ E (C s - ∑ i, ∑ j, C (u i * u j) * covP i j))
    (hK : ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
      8 / 5 * (3 * (η + T / n) * e₀ + a * mainK ι X Xs (T : ℝ) u μs (η + T / n)) ≤ Eb) :
    sparseNorm k (pEMean E - μs) ≤
      Real.sqrt (20 + 10 * Cres) * psi (η + T / n) + Real.sqrt Eb := by
  have hTn0 : (0 : ℝ) ≤ T / n := by positivity
  have hψ := psi_nonneg (show 0 ≤ η + T / n by linarith)
  have hsC := Real.sqrt_nonneg (20 + 10 * Cres)
  have hsE := Real.sqrt_nonneg Eb
  refine sparseNorm_le_of_inner _ (by positivity) fun u hu hs => ?_
  have h := pEA_direction_bound hE ha hn0 hη hρ8 hres hX hs1 u hu hs (hP2 u hu hs)
  have h1 := hK u hu hs
  have e1 : Real.sqrt (20 + 10 * Cres) ^ 2 = 20 + 10 * Cres := Real.sq_sqrt (by positivity)
  have e2 : Real.sqrt Eb ^ 2 = Eb := Real.sq_sqrt hEb
  have : (Real.sqrt (20 + 10 * Cres) * psi (η + T / n) + Real.sqrt Eb) ^ 2 =
      (20 + 10 * Cres) * psi (η + T / n) ^ 2 + Eb +
        2 * (Real.sqrt (20 + 10 * Cres) * psi (η + T / n)) * Real.sqrt Eb := by
    rw [add_sq, mul_pow, e1, e2]; ring
  rw [this]
  have : 0 ≤ 2 * (Real.sqrt (20 + 10 * Cres) * psi (η + T / n)) * Real.sqrt Eb := by positivity
  linarith

/-- **Lemma 10.6, part 2, for approximate satisfaction**: every `x` with
`‖x - Ẽ[μ]‖_{2,k} ≤ ψ(η)` has `‖x - μ⋆‖_{2,k} ≤ (1 + √(20 + 10 C_res)) ψ(ρ) + √Eb`. -/
theorem pEA_sound (hE : E.ApproxSatisfies (progSystemA eqs X (T : ℝ)) a)
    (ha : 0 ≤ a) {k : ℕ} {η Cres s e₀ Eb : ℝ} {μs : Vec d} (hn0 : (0 : ℝ) < n) (hη : 0 < η)
    (hρ8 : η + T / n ≤ 1 / 8) (hC : 0 ≤ Cres) (hres : Resilient k η Cres μs Xs)
    (hX : IsCorruption η Xs X) (hs1 : s - 1 ≤ 2 * (η * Real.log (1 / η))) (hEb : 0 ≤ Eb)
    (hP2 : ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
      -e₀ ≤ E (C s - ∑ i, ∑ j, C (u i * u j) * covP i j))
    (hK : ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
      8 / 5 * (3 * (η + T / n) * e₀ + a * mainK ι X Xs (T : ℝ) u μs (η + T / n)) ≤ Eb)
    (x : Vec d) (hx : sparseNorm k (x - pEMean E) ≤ psi η) :
    sparseNorm k (x - μs) ≤
      (1 + Real.sqrt (20 + 10 * Cres)) * psi (η + T / n) + Real.sqrt Eb := by
  have hTn0 : (0 : ℝ) ≤ T / n := by positivity
  have hdir := pEA_sparseNorm_bound hE ha hn0 hη hρ8 hC hres hX hs1 hEb hP2 hK
  have hψ : psi η ≤ psi (η + T / n) := psi_mono hη (by linarith) hρ8
  have e : x - μs = (x - pEMean E) + (pEMean E - μs) := by abel
  rw [e]
  refine (sparseNorm_add_le k _ _).trans ?_
  nlinarith

end Norm

end SparseMean.Deficit
