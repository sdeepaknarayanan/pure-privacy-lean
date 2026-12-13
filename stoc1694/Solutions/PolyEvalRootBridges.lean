import Solutions.PolyEvalRoot
import Solutions.PolyRationalEncoding

set_option autoImplicit false

namespace PurePrivacy1694.PolyEvalRoot

open PolyRational (citedCodec)

/-- The full input encoding supplies a unary upper-bound exponent for square root. -/
def sqrtExponent (x : ℚ) : ℕ := (citedCodec.encode x).length

theorem sqrt_le_two_pow_exponent (x : ℚ) : √(x : ℝ) ≤ (2 : ℝ) ^ sqrtExponent x := by
  have hsize : x.num.natAbs.size ≤ sqrtExponent x := by
    rw [sqrtExponent, PolyRational.citedCodec_length]
    omega
  have hnum : (x.num : ℝ) ≤ (2 : ℝ) ^ sqrtExponent x := by
    have hn : x.num ≤ (x.num.natAbs : ℤ) := Int.le_natAbs
    have hb := (Nat.lt_size_self x.num.natAbs).le.trans (Nat.pow_le_pow_right (by decide) hsize)
    exact_mod_cast hn.trans (by exact_mod_cast hb : (x.num.natAbs : ℤ) ≤ (2 : ℤ) ^ sqrtExponent x)
  have hden : (1 : ℝ) ≤ x.den := by exact_mod_cast x.den_pos
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ sqrtExponent x := one_le_pow₀ (by norm_num)
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ sqrtExponent x := by positivity
  have hx : (x : ℝ) ≤ (2 : ℝ) ^ sqrtExponent x := by
    rw [Rat.cast_def]
    apply (div_le_iff₀ (by positivity)).2
    calc
      (x.num : ℝ) ≤ (2 : ℝ) ^ sqrtExponent x := hnum
      _ ≤ (2 : ℝ) ^ sqrtExponent x * x.den := le_mul_of_one_le_right hpow0 hden
  rw [Real.sqrt_le_iff]
  exact ⟨hpow0, hx.trans (by rw [pow_two]; exact le_mul_of_one_le_right hpow0 hpow1)⟩

/-- A rational square-root interval with automatic magnitude bound. -/
def sqrtRat (k : ℕ) (x : ℚ) : ℚ × ℚ := sqrtInterval k (sqrtExponent x) x

theorem sqrtRat_spec (k : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    let lu := sqrtRat k x
    0 ≤ (lu.1 : ℝ) ∧ (lu.1 : ℝ) ≤ √(x : ℝ) ∧ √(x : ℝ) ≤ (lu.2 : ℝ) ∧
      (lu.2 : ℝ) - (lu.1 : ℝ) = 1 / (2 : ℝ) ^ k :=
  sqrtInterval_spec k (sqrtExponent x) hx (sqrt_le_two_pow_exponent x)

private theorem sum_squares_nonneg (xs : List ℚ) : 0 ≤ (xs.map fun x => x ^ 2).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons] using add_nonneg (sq_nonneg x) ih

/-- Upper endpoint for the Euclidean norm of a vector of encoded rationals. -/
def DnRat (q : ℕ) (xs : List ℚ) : ℚ := (sqrtRat (3 * q) (xs.map fun x => x ^ 2).sum).2

private theorem norm_cast_vector {d : ℕ} (a : Fin d → ℚ) :
    ‖WithLp.toLp 2 (fun i => (a i : ℝ))‖ =
      √(((List.ofFn a).map fun x => x ^ 2).sum : ℚ) := by
  rw [EuclideanSpace.norm_eq, List.map_ofFn, List.sum_ofFn]
  simp only [Rat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs]
  simp

theorem DnRat_spec {d : ℕ} (q : ℕ) (a : Fin d → ℚ) :
    ‖WithLp.toLp 2 (fun i => (a i : ℝ))‖ ≤ (DnRat q (List.ofFn a) : ℝ) ∧
      (DnRat q (List.ofFn a) : ℝ) ≤
        ‖WithLp.toLp 2 (fun i => (a i : ℝ))‖ + 1 / (2 : ℝ) ^ (3 * q) := by
  rw [norm_cast_vector a]
  have h := sqrtRat_spec (3 * q) (sum_squares_nonneg (List.ofFn a))
  unfold DnRat
  refine ⟨h.2.2.1, ?_⟩
  linarith [h.2.1, h.2.2.2]

/-- Extend the rational computation to the real function required by Lemma A.31.
An input without rational coordinates takes the exact norm. -/
noncomputable def Dn {d : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if h : ∃ a : Fin d → ℚ, ∀ i, (a i : ℝ) = x i then
    (DnRat q (List.ofFn (Classical.choose h)) : ℝ)
  else ‖x‖

theorem Dn_encode {d : ℕ} (q : ℕ) (a : Fin d → ℚ) :
    Dn q (WithLp.toLp 2 (fun i => (a i : ℝ))) = (DnRat q (List.ofFn a) : ℝ) := by
  classical
  unfold Dn
  rw [dif_pos ⟨a, fun _ => rfl⟩]
  congr 3
  funext i
  have hi := Classical.choose_spec
    (show ∃ b : Fin d → ℚ, ∀ i, (b i : ℝ) = (WithLp.toLp 2 (fun j => (a j : ℝ))) i
      from ⟨a, fun _ => rfl⟩) i
  exact Rat.cast_injective hi

theorem Dn_spec {d : ℕ} (q : ℕ) :
    ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ Dn q x ∧
      Dn q x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * q) := by
  classical
  intro x
  by_cases h : ∃ a : Fin d → ℚ, ∀ i, (a i : ℝ) = x i
  · obtain ⟨a, ha⟩ := h
    have hax : WithLp.toLp 2 (fun i => (a i : ℝ)) = x := by
      ext i
      exact ha i
    rw [← hax, Dn_encode q a]
    exact DnRat_spec q a
  · rw [Dn, dif_neg h]
    exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩

/-- Lower endpoint for the rational approximation of the A.34 scale. -/
def shatRat (bits : ℕ) (v : ℚ) : ℚ := (sqrtRat bits v).1

private theorem shat_scaled_error (kRef e : ℕ) {v : ℚ} (hv : 0 ≤ v) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ (2 : ℝ) ^ e) :
    |(shatRat (kRef + e) v : ℝ) - √(v : ℝ)| * B ≤ 1 / (2 : ℝ) ^ kRef := by
  have h := sqrtRat_spec (kRef + e) hv
  have herr : |(shatRat (kRef + e) v : ℝ) - √(v : ℝ)| ≤ 1 / (2 : ℝ) ^ (kRef + e) := by
    rw [shatRat, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.2.1)]
    exact (sub_le_sub_right h.2.2.1 _).trans_eq h.2.2.2
  calc
    _ ≤ (1 / (2 : ℝ) ^ (kRef + e)) * B := mul_le_mul_of_nonneg_right herr hB0
    _ ≤ (1 / (2 : ℝ) ^ (kRef + e)) * (2 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by
      rw [pow_add]
      have hp : (2 : ℝ) ^ e ≠ 0 := by positivity
      have hk : (2 : ℝ) ^ kRef ≠ 0 := by positivity
      field_simp [hp, hk]

theorem shatRat_spec (n qG kRef : ℕ) (v : ℚ) (hv : 0 ≤ v) :
    let bits := kRef + Nat.clog 2 ⌈2 * (4 * √((n : ℝ) * ((qG : ℝ) + 1)))⌉₊
    |(shatRat bits v : ℝ) - √(v : ℝ)| * (2 * (4 * √((n : ℝ) * ((qG : ℝ) + 1)))) ≤
      1 / (2 : ℝ) ^ kRef := by
  let B := (2 : ℝ) * (4 * √((n : ℝ) * ((qG : ℝ) + 1)))
  have hB : B ≤ (2 : ℝ) ^ Nat.clog 2 ⌈B⌉₊ :=
    (Nat.le_ceil B).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two ⌈B⌉₊)
  exact shat_scaled_error kRef _ hv (by positivity) hB

/-- The scale evaluator with precision determined by natural public parameters alone. -/
def shatRefRat (n qG kRef : ℕ) (v : ℚ) : ℚ := shatRat (kRef + (n + qG + 3)) v

theorem shatRefRat_spec (n qG kRef : ℕ) (v : ℚ) (hv : 0 ≤ v) :
    |(shatRefRat n qG kRef v : ℝ) - √(v : ℝ)| * (2 * (4 * √((n : ℝ) * ((qG : ℝ) + 1)))) ≤
      1 / (2 : ℝ) ^ kRef := by
  have hn' : n ≤ (2 : ℕ) ^ n := (Nat.lt_two_pow_self (n := n)).le
  have hq' : qG + 1 ≤ (2 : ℕ) ^ qG := Nat.lt_two_pow_self (n := qG)
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hn'
  have hq : (qG : ℝ) + 1 ≤ (2 : ℝ) ^ qG := by exact_mod_cast hq'
  have hb : (n : ℝ) * ((qG : ℝ) + 1) ≤ (2 : ℝ) ^ (n + qG) := by
    rw [pow_add]
    gcongr
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (n + qG) := one_le_pow₀ (by norm_num)
  have hs : √((n : ℝ) * ((qG : ℝ) + 1)) ≤ (2 : ℝ) ^ (n + qG) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hb.trans (by rw [pow_two]; exact le_mul_of_one_le_right (by positivity) hp)⟩
  apply shat_scaled_error kRef (n + qG + 3) hv (by positivity)
  calc
    _ ≤ 2 * (4 * (2 : ℝ) ^ (n + qG)) := by gcongr
    _ = (2 : ℝ) ^ (n + qG + 3) := by rw [pow_add]; ring

end PurePrivacy1694.PolyEvalRoot
