import Solutions.KSRunAssembly
import Solutions.KSLogIntegral

set_option autoImplicit false

/-! Exact repetition counts and fixed-length cache tapes for Lemma A.28. -/

namespace PurePrivacy1694.KST81.A28

open KSA37 KSField KSLogInt PolyComputable Polynomial

variable {d γ ε : ℝ}

/-- The integer reciprocal of the cache failure tolerance. -/
def a28RepDenominator (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  2 ^ (20 * n) * 4 * (2 * gridBound pub n + 1) ^ n

theorem a28RepDenominator_pos (pub : A37Public d γ ε) (n : ℕ) :
    0 < a28RepDenominator pub n := by unfold a28RepDenominator; positivity

theorem cacheFailure_inv_eq_a28RepDenominator (pub : A37Public d γ ε) (a24 : A24Outputs)
    (a28 : A28Outputs pub) (n : ℕ) :
    (cacheFailure (rawInputs pub a24 a28 n))⁻¹ = (a28RepDenominator pub n : ℝ) := by
  unfold cacheFailure
  rw [card_keyBox]
  change (((2 : ℝ) ^ (20 * n))⁻¹ / (4 * ((2 * gridBound pub n + 1) ^ n : ℕ)))⁻¹ =
    (a28RepDenominator pub n : ℝ)
  rw [inv_div, div_inv_eq_mul]
  unfold a28RepDenominator
  push_cast
  ring

private theorem ceil_logb_two_nat (N : ℕ) (hN : 0 < N) :
    ⌈Real.logb 2 (N : ℝ)⌉₊ = (N - 1).size := by
  have hlog (k : ℕ) : ⌈Real.logb 2 (N : ℝ)⌉₊ ≤ k ↔ N ≤ 2 ^ k := by
    rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hN), Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  have hsize (k : ℕ) : (N - 1).size ≤ k ↔ N ≤ 2 ^ k := by
    rw [Nat.size_le]
    omega
  exact le_antisymm ((hlog _).2 ((hsize _).1 le_rfl)) ((hsize _).2 ((hlog _).1 le_rfl))

/-- The paper's median parameter, computed by taking the binary length of an integer. -/
def a28Reps (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  (a28RepDenominator pub n - 1).size

theorem a28Reps_eq_logReps (pub : A37Public d γ ε) (a24 : A24Outputs)
    (a28 : A28Outputs pub) (n : ℕ) :
    a28Reps pub n = logReps (cacheFailure (rawInputs pub a24 a28 n)) := by
  unfold logReps
  rw [cacheFailure_inv_eq_a28RepDenominator]
  exact (ceil_logb_two_nat _ (a28RepDenominator_pos pub n)).symm

private abbrev a28PowCodec := Codec.nat.prod Codec.nat

private def a28PowStep (s : ℕ × ℕ) : ℕ × ℕ := (s.1, s.1 * s.2)

private theorem a28PowStep_iterate (j a b : ℕ) :
    a28PowStep^[j] (a, b) = (a, a ^ j * b) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    change a28PowStep^[j] (a, a * b) = _
    rw [ih, pow_succ, Nat.mul_assoc]

private theorem a28Size_mul (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    a * b ≤ 2 ^ a.size * b := Nat.mul_le_mul_right b (Nat.lt_size_self a).le
    _ < 2 ^ a.size * 2 ^ b.size :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (by positivity)

private theorem a28Size_pow_mul (a b j : ℕ) : (a ^ j * b).size ≤ j * a.size + b.size := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_comm (a ^ j) a, Nat.mul_assoc]
    calc
      (a * (a ^ j * b)).size ≤ a.size + (a ^ j * b).size := a28Size_mul _ _
      _ ≤ (j + 1) * a.size + b.size := by rw [Nat.add_mul, Nat.one_mul]; omega

/-- Exponentiation with a binary base and a unary exponent. -/
private theorem pc_a28NatPow :
    PolyComputable (unaryCodec.prod Codec.nat) Codec.nat (fun x => x.2 ^ x.1) := by
  have hstep : PolyComputable a28PowCodec a28PowCodec a28PowStep := fst.pair nat_mul
  have hiter := pc_unaryIter hstep (X + X * X) (fun ⟨a, b⟩ j => by
    rw [a28PowStep_iterate]
    simp only [a28PowCodec, Codec.prod_encode_length, Codec.nat_encode_length,
      eval_add, eval_X, eval_mul]
    let M := 2 * a.size + 1 + b.size + j
    change 2 * a.size + 1 + (a ^ j * b).size ≤ M + M * M
    have hm : j * a.size ≤ M * M :=
      Nat.mul_le_mul (by dsimp [M]; omega) (by dsimp [M]; omega)
    have hs := a28Size_pow_mul a b j
    dsimp [M] at hm ⊢
    omega)
  have hinput : PolyComputable (unaryCodec.prod Codec.nat) (unaryCodec.prod a28PowCodec)
      (fun x => (x.1, x.2, 1)) := fst.pair (snd.pair (const 1))
  exact (snd.comp (hiter.comp hinput)).congr (fun x => by rw [a28PowStep_iterate, mul_one])

private theorem pc_a28RepDenominator (pub : A37Public d γ ε) :
    PolyComputable unaryCodec Codec.nat (a28RepDenominator pub) := by
  have he : PolyComputable unaryCodec unaryCodec (fun n => 20 * n) :=
    pc_unaryMul.comp ((const 20).pair id)
  have hpow : PolyComputable unaryCodec Codec.nat (fun n => 2 ^ (20 * n)) :=
    pc_a28NatPow.comp (he.pair (const 2))
  have hbase : PolyComputable unaryCodec Codec.nat (fun n => 2 * gridBound pub n + 1) :=
    nat_succ.comp (nat_mul.comp ((const 2).pair (pc_runGridBound pub)))
  have hgrid : PolyComputable unaryCodec Codec.nat (fun n => (2 * gridBound pub n + 1) ^ n) :=
    pc_a28NatPow.comp (id.pair hbase)
  exact nat_mul.comp ((nat_mul.comp (hpow.pair (const 4))).pair hgrid)

theorem pc_a28Reps (pub : A37Public d γ ε) :
    PolyComputable unaryCodec unaryCodec (a28Reps pub) := by
  have hs : PolyComputable Codec.nat unaryCodec Nat.size :=
    (pc_runBitsToUnary.comp nat_toBits).congr Nat.size_eq_bits_len
  exact hs.comp (nat_sub.comp ((pc_a28RepDenominator pub).pair (const 1)))

/-- The odd number of independent volume estimates used by the median. -/
def a28RunCount (pub : A37Public d γ ε) (n : ℕ) : ℕ := 2 * a28Reps pub n + 1

theorem pc_a28RunCount (pub : A37Public d γ ε) :
    PolyComputable unaryCodec unaryCodec (a28RunCount pub) :=
  pc_unarySucc.comp (pc_unaryMul.comp ((const 2).pair (pc_a28Reps pub)))

/-- A tape of fixed-length blocks, where `U.eval n` bounds the volume query length. -/
def a28TapeSize (pub : A37Public d γ ε) (V : RandAlg) (U : Polynomial ℕ) (n : ℕ) : ℕ :=
  a28RunCount pub n * V.bits.eval (U.eval n)

theorem a28TapeSize_eq_logReps (pub : A37Public d γ ε) (a24 : A24Outputs)
    (a28 : A28Outputs pub) (V : RandAlg) (U : Polynomial ℕ) (n : ℕ) :
    a28TapeSize pub V U n =
      (2 * logReps (cacheFailure (rawInputs pub a24 a28 n)) + 1) * V.bits.eval (U.eval n) := by
  rw [a28TapeSize, a28RunCount, a28Reps_eq_logReps pub a24 a28 n]

theorem pc_a28TapeSize (pub : A37Public d γ ε) (V : RandAlg) (U : Polynomial ℕ) :
    PolyComputable unaryCodec unaryCodec (a28TapeSize pub V U) := by
  have hblock : PolyComputable unaryCodec unaryCodec (fun n => V.bits.eval (U.eval n)) :=
    ⟨_, PolyBit.unaryPoly (V.bits.comp U), fun n => by simp [unaryCodec_length, eval_comp]⟩
  exact pc_unaryMul.comp ((pc_a28RunCount pub).pair hblock)

end PurePrivacy1694.KST81.A28
