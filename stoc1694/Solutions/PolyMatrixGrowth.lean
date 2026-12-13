import Solutions.PolyEliminationBounds

set_option autoImplicit false

/-!
# Bit growth under exact rational matrix products and powers

For products, the additive height bound controls a dot product. For powers,
clear the denominators of the base matrix once. Every power then has a single
common denominator and an integer numerator matrix. This gives linear growth
in the numerical exponent.
-/

namespace PurePrivacy1694.PolyMatrix

open Elim (ratHeight ratHeight_add ratHeight_mul)
open scoped BigOperators

private theorem ratHeight_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (b : ℕ) (h : ∀ i ∈ s, ratHeight (f i) ≤ b) :
    ratHeight (∑ i ∈ s, f i) ≤ 1 + s.card * (b + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratHeight]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h₁ := h a (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h₃ := ratHeight_add (f a) (∑ i ∈ s, f i)
    rw [Nat.add_mul, one_mul]
    omega

/-- The reduced entry height of a matrix product has a linear bound in the
inner dimension and the combined input entry height. -/
theorem ratHeight_matrix_mul_le {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin p) ℚ) (a b : ℕ)
    (hA : ∀ i j, ratHeight (A i j) ≤ a) (hB : ∀ i j, ratHeight (B i j) ≤ b)
    (i : Fin m) (j : Fin p) :
    ratHeight ((A * B) i j) ≤ 1 + n * (a + b + 1) := by
  rw [Matrix.mul_apply]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    ratHeight_finset_sum_le Finset.univ (fun t => A i t * B t j) (a + b)
      (fun t _ => (ratHeight_mul (A i t) (B t j)).trans (Nat.add_le_add (hA i t) (hB t j)))

private def denProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  ∏ i, ∏ j, (M i j).den

private theorem den_dvd_denProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (M i j).den ∣ denProd M :=
  (Finset.dvd_prod_of_mem (fun j => (M i j).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (M i j).den) (Finset.mem_univ i))

private theorem denProd_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : 0 < denProd M :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).den_pos

private theorem denProd_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (b : ℕ)
    (hM : ∀ i j, ratHeight (M i j) ≤ b) : denProd M ≤ 2 ^ (b * n * n) := by
  have hden (i j : Fin n) : (M i j).den ≤ 2 ^ b := by
    exact (Nat.size_le.mp ((le_max_right _ _).trans (hM i j))).le
  calc
    denProd M ≤ ∏ _i : Fin n, ∏ _j : Fin n, 2 ^ b :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => hden i j
    _ = 2 ^ (b * n * n) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private def scaledInt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (M i j).num * ((denProd M / (M i j).den : ℕ) : ℤ)

private theorem scaledInt_cast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (scaledInt M i j : ℚ) = (denProd M : ℚ) * M i j := by
  have hd := den_dvd_denProd M i j
  have hD : (denProd M : ℚ) = ((M i j).den : ℚ) * ((denProd M / (M i j).den : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  simp only [scaledInt, Matrix.of_apply, Int.cast_mul, Int.cast_natCast]
  rw [hD, ← Rat.mul_den_eq_num]
  ring

private theorem scaledInt_natAbs_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (b : ℕ)
    (hM : ∀ i j, ratHeight (M i j) ≤ b) (i j : Fin n) :
    (scaledInt M i j).natAbs ≤ 2 ^ (b + b * n * n) := by
  have hn : (M i j).num.natAbs ≤ 2 ^ b :=
    (Nat.size_le.mp ((le_max_left _ _).trans (hM i j))).le
  have hd : denProd M / (M i j).den ≤ 2 ^ (b * n * n) :=
    (Nat.div_le_self _ _).trans (denProd_le M b hM)
  simp only [scaledInt, Matrix.of_apply, Int.natAbs_mul, Int.natAbs_natCast, pow_add]
  exact Nat.mul_le_mul hn hd

private theorem intPow_natAbs_le {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) (B k : ℕ)
    (hZ : ∀ i j, (Z i j).natAbs ≤ 2 ^ B) (i j : Fin n) :
    ((Z ^ k) i j).natAbs ≤ 2 ^ ((B + n) * k) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.mul_zero, pow_zero]
    split <;> decide
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      (∑ t : Fin n, (Z ^ k) i t * Z t j).natAbs
          ≤ ∑ t : Fin n, ((Z ^ k) i t * Z t j).natAbs :=
        Int.natAbs_sum_le _ _
      _ ≤ ∑ _t : Fin n, 2 ^ ((B + n) * k) * 2 ^ B :=
        Finset.sum_le_sum fun t _ => by
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (ih i t) (hZ t j)
      _ = n * (2 ^ ((B + n) * k) * 2 ^ B) := by simp
      _ ≤ 2 ^ n * (2 ^ ((B + n) * k) * 2 ^ B) :=
        Nat.mul_le_mul_right _ (show n < 2 ^ n from Nat.lt_two_pow_self).le
      _ = 2 ^ ((B + n) * (k + 1)) := by
        rw [← pow_add, ← pow_add, Nat.mul_succ]
        congr 1
        omega

private theorem height_integer_fraction_le (a d : ℤ) (h : d ≠ 0) :
    ratHeight ((a : ℚ) / (d : ℚ)) ≤ max a.natAbs.size d.natAbs.size := by
  rw [← Rat.divInt_eq_div]
  refine max_le ?_ ?_
  · apply le_trans _ (le_max_left _ _)
    apply Nat.size_le_size
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.2 ha)
        (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a h))
  · apply le_trans _ (le_max_right _ _)
    apply Nat.size_le_size
    exact Nat.le_of_dvd (Int.natAbs_pos.2 h) (Int.natCast_dvd.1 (Rat.den_dvd a d))

private theorem size_le_pow {a e : ℕ} (h : a ≤ 2 ^ e) : a.size ≤ e + 1 :=
  Nat.size_le.mpr (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))

/-- Clearing all denominators of the base matrix once gives linear bit growth
in the exponent, including for any intermediate power. -/
theorem ratHeight_matrix_pow_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (b k : ℕ)
    (hM : ∀ i j, ratHeight (M i j) ≤ b) (i j : Fin n) :
    ratHeight ((M ^ k) i j) ≤ (b + b * n * n + n) * k + 1 := by
  let D := denProd M
  let Z := scaledInt M
  let E := (b + b * n * n + n) * k
  have hMap : Z.map (Int.castRingHom ℚ) = (D : ℚ) • M := by
    ext r s
    exact scaledInt_cast M r s
  have hP : (Z ^ k).map (Int.castRingHom ℚ) = (D : ℚ) ^ k • M ^ k := by
    rw [Matrix.map_pow, hMap, smul_pow]
  have hEntry := congrArg (fun (A : Matrix (Fin n) (Fin n) ℚ) => A i j) hP
  change ((Z ^ k) i j : ℚ) = (D : ℚ) ^ k * (M ^ k) i j at hEntry
  have hDk : 0 < D ^ k := pow_pos (denProd_pos M) _
  have hNum : ((Z ^ k) i j).natAbs ≤ 2 ^ E :=
    intPow_natAbs_le Z (b + b * n * n) k (scaledInt_natAbs_le M b hM) i j
  have hDen : D ^ k ≤ 2 ^ E := by
    calc
      D ^ k ≤ (2 ^ (b * n * n)) ^ k := Nat.pow_le_pow_left (denProd_le M b hM) _
      _ = 2 ^ ((b * n * n) * k) := (pow_mul (2 : ℕ) (b * n * n) k).symm
      _ ≤ 2 ^ E := by
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.mul_le_mul_right k (by omega)
  have hDenZ : ((D ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hDk.ne'
  have hDenQ : ((((D ^ k : ℕ) : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast hDenZ
  have hRepr : (M ^ k) i j = ((Z ^ k) i j : ℚ) / ((((D ^ k : ℕ) : ℤ) : ℚ)) := by
    apply (eq_div_iff hDenQ).2
    rw [Int.cast_natCast, Nat.cast_pow, mul_comm, ← hEntry]
  rw [hRepr]
  refine (height_integer_fraction_le ((Z ^ k) i j) ((D ^ k : ℕ) : ℤ) hDenZ).trans ?_
  rw [Int.natAbs_natCast]
  exact max_le (size_le_pow hNum) (size_le_pow hDen)

end PurePrivacy1694.PolyMatrix
