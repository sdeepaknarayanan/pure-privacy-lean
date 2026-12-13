module

public import ListDecoding.BlockCandidateBits

/-! The finite bisection compares rational dyadics with linearly bounded word lengths. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem scoreInterval_dyadic (test : ℚ → Bool) (cap : ℚ) (k : ℕ) :
    ∃ a b : ℕ, a ≤ 2 ^ k ∧ b ≤ 2 ^ k ∧
      scoreInterval test cap k = ((a : ℚ) / 2 ^ k * cap, (b : ℚ) / 2 ^ k * cap) := by
  induction k with
  | zero => exact ⟨0, 1, by simp, by simp, by simp [scoreInterval]⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, he⟩ := ih
    have hMid : (((a : ℚ) / 2 ^ k * cap) + ((b : ℚ) / 2 ^ k * cap)) / 2 =
        ((a + b : ℕ) : ℚ) / 2 ^ (k + 1) * cap := by
      push_cast
      rw [pow_succ]
      field_simp
    have hSide (j : ℕ) : ((2 * j : ℕ) : ℚ) / 2 ^ (k + 1) * cap = (j : ℚ) / 2 ^ k * cap := by
      push_cast
      rw [pow_succ]
      field_simp
    have hA : 2 * a ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hB : 2 * b ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hC : a + b ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    rw [scoreInterval, he, scoreStep]
    dsimp only
    rw [hMid]
    split
    · exact ⟨2 * a, a + b, hA, hC, by rw [hSide]⟩
    · exact ⟨a + b, 2 * b, hC, hB, by rw [hSide]⟩

theorem encRat_natCast_size_bound (s : ℕ) : (encRat (s : ℚ)).length ≤ 2 * s.size + 4 := by
  rw [length_encRat]
  simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_one]
  omega

theorem scoreInterval_endpointBits (test : ℚ → Bool) (cap : ℚ) (k : ℕ) :
    let B := (encRat cap).length + 6 * (k + 1) + 12
    (encRat (scoreInterval test cap k).1).length ≤ B ∧
      (encRat (scoreInterval test cap k).2).length ≤ B := by
  intro B
  obtain ⟨a, b, ha, hb, he⟩ := scoreInterval_dyadic test cap k
  have hWord (m : ℕ) (hm : m ≤ 2 ^ k) : (encRat ((m : ℚ) / 2 ^ k * cap)).length ≤ B := by
    have hm' : m.size ≤ k + 1 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      have hpos : 0 < 2 ^ k := by positivity
      omega
    have hnum := encRat_natCast_size_bound m
    have hden := encRat_natCast_size_bound (2 ^ k)
    rw [Nat.size_pow] at hden
    push_cast at hden
    have hfrac := length_encRat_div_le (m : ℚ) ((2 : ℚ)^k)
    have h := length_encRat_mul_le ((m : ℚ) / 2 ^ k) cap
    dsimp only [B]
    omega
  rw [he]
  exact ⟨hWord a ha, hWord b hb⟩

theorem blockSearchThreshold_bit_bound (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (delta : ℚ) :
    (encRat (blockSearchThreshold solve p X delta)).length ≤
      7 * (encRat (blockSearchCap p)).length + 12 * (encRat (blockSearchResolution delta)).length + 24 := by
  unfold blockSearchThreshold
  have h := (scoreInterval_endpointBits (fun T => (blockSearchAt solve p X delta T).isSome)
    (blockSearchCap p) (scoreBisectionSteps (blockSearchCap p) (blockSearchResolution delta))).2
  have hs := scoreClogQ_le_ratBits (blockSearchCap p / blockSearchResolution delta)
  have hDiv := length_encRat_div_le (blockSearchCap p) (blockSearchResolution delta)
  dsimp only [scoreBisectionSteps] at h ⊢
  change _ ≤ (encRat (blockSearchCap p)).length + 6 * (_ + 1) + 12 at h
  change MaxCut.clogQ (blockSearchCap p / blockSearchResolution delta) ≤
    (encRat (blockSearchCap p / blockSearchResolution delta)).length at hs
  omega

end ListDecoding
