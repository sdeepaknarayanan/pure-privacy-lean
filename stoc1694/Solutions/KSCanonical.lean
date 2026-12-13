import Solutions.SBMFiniteWalk

/-! Canonical sign labels in submitted equations (A.58)--(A.61).
The first sign is implicitly positive, so only `n-1` Boolean signs are stored.
For `n=0` this is the unique empty vector. -/

set_option autoImplicit false

namespace PurePrivacy1694.KS

open scoped BigOperators
open SBM1694FiniteWalk

abbrev CanonicalLabel (n : ℕ) := Fin (n - 1) → Bool

@[simp] theorem card_canonicalLabel (n : ℕ) :
    Fintype.card (CanonicalLabel n) = 2 ^ (n - 1) := by simp [CanonicalLabel]

def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

/-- Restore the implicit first positive sign. -/
def expandCanonical : (n : ℕ) → CanonicalLabel n → (Fin n → Bool)
  | 0, _ => fun i => i.elim0
  | _n + 1, x => Fin.cases false x

/-- The sign flip `c(x)=x₁ x`, storing only the non-first coordinates. -/
def canonicalize : (n : ℕ) → (Fin n → Bool) → CanonicalLabel n
  | 0, _ => fun i => i.elim0
  | _n + 1, x => fun i => Bool.xor (x 0) (x i.succ)

@[simp] theorem expandCanonical_first (n : ℕ) (x : CanonicalLabel (n + 1)) :
    expandCanonical (n + 1) x 0 = false := rfl

theorem canonicalize_sign (n : ℕ) (x : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    sign (expandCanonical (n + 1) (canonicalize (n + 1) x) i) =
      sign (x 0) * sign (x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · cases x 0 <;> simp [expandCanonical, sign]
  · exact sign_xor (x 0) (x j.succ)

/-- Normalized absolute label overlap, as used in the weak-recovery conclusion. -/
noncomputable def absoluteOverlap {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  |∑ i, sign (x i) * sign (y i)| / n

theorem canonicalization_preserves_absoluteOverlap (n : ℕ) (x y : Fin n → Bool) :
    absoluteOverlap (expandCanonical n (canonicalize n x)) y = absoluteOverlap x y := by
  cases n with
  | zero => simp [absoluteOverlap]
  | succ n =>
    unfold absoluteOverlap
    simp_rw [canonicalize_sign, mul_assoc]
    rw [← Finset.mul_sum, abs_mul, abs_sign, one_mul]

/-- Exactly `n-1` fair bits give the uniform canonical law, with no global-sign coin. -/
noncomputable def uniformCanonical (n : ℕ) : PMF (CanonicalLabel n) :=
  blockLaw (n - 1)

theorem uniformCanonical_mass (n : ℕ) (x : CanonicalLabel n) :
    mass (uniformCanonical n) x = ((2 : ℝ) ^ (n - 1))⁻¹ := by
  rw [mass, uniformCanonical, blockLaw_apply]
  simp

theorem uniformCanonical_mass_floor (n : ℕ) (x : CanonicalLabel n) :
    ((2 : ℝ) ^ n)⁻¹ ≤ mass (uniformCanonical n) x := by
  rw [uniformCanonical_mass]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)

end PurePrivacy1694.KS
