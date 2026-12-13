import Solutions.KSCertificate
import Solutions.KSPosIndex

set_option autoImplicit false

/-!
# Algebra of the certificate matrix on a good graph

Source: STOC 2027 submission 1694, proof of Proposition 8.5 (printed p.70).

Two deterministic identities about `Q_G` of (A.15):

* `certQ_eq_of_floor_inactive`: when the denominator floor is inactive,
  `Q_G = W_G (H_G − (H_G h_G)(H_G h_G)ᵀ / (h_Gᵀ H_G h_G)) W_G − s₀ I`.
  This is the form to which the eigenvalue-count argument applies.
* `signQuadForm_certQ_ge`: the planted quadratic form of `Q_G` is at least the
  walk witness minus `k δ² / K₀` minus `s₀`, where `δ` bounds the normalized
  cross term `(1/n) x*ᵀ W_G H_G h_G`.

No probability is involved.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-! ## Quadratic forms of the three pieces -/

theorem quadForm_sub (M N : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm (M - N) x = quadForm M x - quadForm N x := by
  unfold quadForm
  simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem quadForm_smul_one (s : ℝ) (x : Fin n → ℝ) :
    quadForm (s • (1 : Matrix (Fin n) (Fin n) ℝ)) x = s * ∑ i, x i ^ 2 := by
  unfold quadForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j : Fin n, x i * (s • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * x j =
      if i = j then s * x i ^ 2 else 0 := by
    intro j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => h j]
  simp

theorem quadForm_rankOneQuot (g : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) :
    quadForm (rankOneQuot g q) x = (∑ i, x i * g i) ^ 2 / q := by
  unfold quadForm rankOneQuot
  rw [pow_two, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_sign_sq (x : Label n) : ∑ i, sign (x i) ^ 2 = n := by
  have h : ∀ i, sign (x i) ^ 2 = 1 := by
    intro i
    unfold sign
    split_ifs <;> norm_num
  simp [h]

/-! ## Conjugating a rank-one quotient -/

/-- `W (u uᵀ / q) W = (W u)(W u)ᵀ / q` for symmetric `W`. -/
theorem mul_rankOneQuot_mul {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (u : Fin n → ℝ)
    (q : ℝ) : W * rankOneQuot u q * W = rankOneQuot (W.mulVec u) q := by
  ext i j
  have hsym : ∀ b, W b j = W j b := fun b => hW.apply j b
  have hL : (W * rankOneQuot u q * W) i j =
      ∑ b, (∑ a, W i a * (u a * u b / q)) * W b j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_apply]; rfl
  have hR : rankOneQuot (W.mulVec u) q i j =
      (∑ a, W i a * u a) * (∑ b, W j b * u b) / q := rfl
  rw [hL, hR]
  calc ∑ b, (∑ a, W i a * (u a * u b / q)) * W b j
      = ∑ b, ∑ a, W i a * u a * (W j b * u b) / q := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsym b]
        ring
    _ = ∑ a, ∑ b, W i a * u a * (W j b * u b) / q := Finset.sum_comm
    _ = (∑ a, W i a * u a) * (∑ b, W j b * u b) / q := by
        rw [Finset.sum_mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => (Finset.sum_div _ _ _).symm

/-! ## The certificate matrix on a good graph -/

theorem certForm_eq_quadForm (B k : ℕ) (t K₀ : ℝ) (G : Graph n) :
    certForm B k t K₀ G = quadForm (filteredBetheHessian B t G) (certPivot B k t K₀ G) := by
  rw [quadForm_eq_dotProduct]
  rfl

theorem certVec_eq_mulVec (B ℓ k : ℕ) (t K₀ : ℝ) (G : Graph n) :
    certVec B ℓ k t K₀ G =
      (walkMatrix B ℓ G).mulVec ((filteredBetheHessian B t G).mulVec (certPivot B k t K₀ G)) := by
  unfold certVec
  rw [Matrix.mulVec_mulVec]

/-- When the denominator floor is inactive, `Q_G` is a conjugate of the
rank-one corrected Bethe-Hessian, shifted by `s₀`. -/
theorem certQ_eq_of_floor_inactive (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (G : Graph n)
    (hfloor : (n : ℝ) * K₀ / (2 * k) ≤ certForm B k t K₀ G) :
    certQ B ℓ k t K₀ s₀ G =
      walkMatrix B ℓ G *
        (filteredBetheHessian B t G -
          rankOneQuot ((filteredBetheHessian B t G).mulVec (certPivot B k t K₀ G))
            (quadForm (filteredBetheHessian B t G) (certPivot B k t K₀ G))) *
        walkMatrix B ℓ G - s₀ • 1 := by
  have hden : certDen B k t K₀ G =
      quadForm (filteredBetheHessian B t G) (certPivot B k t K₀ G) := by
    unfold certDen
    rw [max_eq_right hfloor, certForm_eq_quadForm]
  unfold certQ
  rw [hden, certVec_eq_mulVec, Matrix.mul_sub, Matrix.sub_mul,
    mul_rankOneQuot_mul (walkMatrix_isSymm B ℓ G)]

/-- The planted quadratic form of `Q_G`: the walk witness, minus the squared
cross term over the denominator, minus the shift. -/
theorem signQuadForm_certQ (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (G : Graph n) (x : Label n) :
    signQuadForm (certQ B ℓ k t K₀ s₀ G) x =
      signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) x -
        (∑ i, sign (x i) * certVec B ℓ k t K₀ G i) ^ 2 / certDen B k t K₀ G - s₀ * n := by
  rw [signQuadForm_eq, signQuadForm_eq]
  unfold certQ
  rw [quadForm_sub, quadForm_sub, quadForm_rankOneQuot, quadForm_smul_one, sum_sign_sq]

/-- **Signal bound.** If the pivot bound `n K₀ / k ≤ h_Gᵀ H_G h_G` holds, the
normalized walk witness is at least `η_w`, and the normalized cross term is at
most `δ` in absolute value, then the normalized planted quadratic form of `Q_G`
is at least `η_w − k δ² / K₀ − s₀`. -/
theorem signQuadForm_certQ_ge (B ℓ k : ℕ) (t K₀ s₀ ηw δ : ℝ) (hK₀ : 0 < K₀) (hk : 1 ≤ k)
    (hn : 0 < n) (G : Graph n) (x : Label n)
    (hpivot : (n : ℝ) * K₀ / k ≤ certForm B k t K₀ G)
    (hwit : ηw ≤ (1 / (n : ℝ)) *
      signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) x)
    (hcross : |(1 / (n : ℝ)) * ∑ i, sign (x i) * certVec B ℓ k t K₀ G i| ≤ δ) :
    ηw - k * δ ^ 2 / K₀ - s₀ ≤ (1 / (n : ℝ)) * signQuadForm (certQ B ℓ k t K₀ s₀ G) x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < (n : ℝ) * K₀ / k := by positivity
  have hden : (n : ℝ) * K₀ / k ≤ certDen B k t K₀ G := hpivot.trans (le_max_right _ _)
  have hden0 : 0 < certDen B k t K₀ G := hc.trans_le hden
  set S : ℝ := ∑ i, sign (x i) * certVec B ℓ k t K₀ G i with hS
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hcross
  -- the squared cross term is at most `(n δ)²`
  have hS2 : S ^ 2 ≤ (n * δ) ^ 2 := by
    have habs : |S| ≤ n * δ := by
      have h1 : |(1 / (n : ℝ)) * S| = |S| / n := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
        ring
      rw [h1] at hcross
      rw [div_le_iff₀ hn0] at hcross
      linarith
    calc S ^ 2 = |S| ^ 2 := (sq_abs S).symm
      _ ≤ (n * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg S) habs 2
  -- the quotient is at most `n k δ² / K₀`
  have hquot : S ^ 2 / certDen B k t K₀ G ≤ n * (k * δ ^ 2 / K₀) := by
    calc S ^ 2 / certDen B k t K₀ G ≤ (n * δ) ^ 2 / certDen B k t K₀ G :=
          div_le_div_of_nonneg_right hS2 hden0.le
      _ ≤ (n * δ) ^ 2 / ((n : ℝ) * K₀ / k) :=
          div_le_div_of_nonneg_left (by positivity) hc hden
      _ = n * (k * δ ^ 2 / K₀) := by
          field_simp
  rw [signQuadForm_certQ]
  have hmain : (1 / (n : ℝ)) *
      (signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) x -
        S ^ 2 / certDen B k t K₀ G - s₀ * n) =
      (1 / (n : ℝ)) *
        signQuadForm (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) x -
        (1 / (n : ℝ)) * (S ^ 2 / certDen B k t K₀ G) - s₀ := by
    field_simp
  rw [hmain]
  have hq : (1 / (n : ℝ)) * (S ^ 2 / certDen B k t K₀ G) ≤ k * δ ^ 2 / K₀ := by
    calc (1 / (n : ℝ)) * (S ^ 2 / certDen B k t K₀ G)
        ≤ (1 / (n : ℝ)) * (n * (k * δ ^ 2 / K₀)) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = k * δ ^ 2 / K₀ := by field_simp
  linarith

end PurePrivacy1694.KSCert
