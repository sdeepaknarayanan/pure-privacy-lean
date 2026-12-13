module

public import ListDecoding.ScoreResourceBounds
public import ListDecoding.ScoreOptimizers
public import MaxCut.TM.ParamsCert

/-! A bounded space proof for the exact rational score bisections. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

/-- Both endpoints retain dyadic coordinates relative to the original cap. -/
private theorem scoreInterval_runtimeDyadic (test : ℚ → Bool) (cap : ℚ) (k : ℕ) :
    ∃ a b : ℕ, a ≤ 2 ^ k ∧ b ≤ 2 ^ k ∧
      (scoreInterval test cap k).1 = cap * (a : ℚ) / 2 ^ k ∧
      (scoreInterval test cap k).2 = cap * (b : ℚ) / 2 ^ k := by
  induction k with
  | zero =>
    refine ⟨0, 1, by norm_num, by norm_num, ?_, ?_⟩ <;> simp [scoreInterval]
  | succ k ih =>
    obtain ⟨a, b, ha, hb, hlo, hhi⟩ := ih
    let interval := scoreInterval test cap k
    let mid := (interval.1 + interval.2) / 2
    have hm : mid = cap * ((a + b : ℕ) : ℚ) / 2 ^ (k + 1) := by
      change (interval.1 + interval.2) / 2 = _
      change interval.1 = _ at hlo
      change interval.2 = _ at hhi
      rw [hlo, hhi, pow_succ]
      push_cast
      ring
    have hLow : interval.1 = cap * ((2 * a : ℕ) : ℚ) / 2 ^ (k + 1) := by
      rw [hlo, pow_succ]
      push_cast
      ring
    have hHigh : interval.2 = cap * ((2 * b : ℕ) : ℚ) / 2 ^ (k + 1) := by
      rw [hhi, pow_succ]
      push_cast
      ring
    have hab : a + b ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    have haa : 2 * a ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hbb : 2 * b ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hstep : scoreInterval test cap (k + 1) =
        if test mid then (interval.1, mid) else (mid, interval.2) := rfl
    by_cases h : test mid = true
    · rw [hstep, ite_eq_left h]
      exact ⟨2 * a, a + b, haa, hab, hLow, hm⟩
    · rw [hstep, ite_eq_right h]
      exact ⟨a + b, 2 * b, hab, hbb, hm, hHigh⟩

private theorem scoreInterval_bitLength (test : ℚ → Bool) (cap : ℚ) (k : ℕ) :
    (encPair encRat encRat (scoreInterval test cap k)).length ≤ 100 * (scoreRatBits cap + k + 1) := by
  obtain ⟨a, b, ha, hb, hlo, hhi⟩ := scoreInterval_runtimeDyadic test cap k
  have hbits (c : ℕ) (hc : c ≤ 2 ^ k) : scoreRatBits (c : ℚ) ≤ 2 * (k + 1) + 4 := by
    have hsize : c.size ≤ k + 1 := Nat.size_le.2 (hc.trans_lt (by
      rw [pow_succ]
      have hd : 0 < 2 ^ k := Nat.two_pow_pos k
      omega))
    change (encRat (c : ℚ)).length ≤ _
    rw [length_encRat]
    simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_one]
    omega
  have hden := scoreRatBits_pow_le 2 k
  have htwo : scoreRatBits 2 = 8 := by decide
  rw [htwo] at hden
  have hbound (c : ℕ) (hc : c ≤ 2 ^ k) :
      scoreRatBits (cap * (c : ℚ) / 2 ^ k) ≤ scoreRatBits cap + 18 * k + 18 := by
    have h₁ := length_encRat_mul_le cap (c : ℚ)
    have h₂ := length_encRat_div_le (cap * (c : ℚ)) ((2 : ℚ) ^ k)
    have h₃ := hbits c hc
    change scoreRatBits (cap * (c : ℚ)) ≤ scoreRatBits cap + scoreRatBits (c : ℚ) at h₁
    change scoreRatBits (cap * (c : ℚ) / 2 ^ k) ≤
      scoreRatBits (cap * (c : ℚ)) + 2 * scoreRatBits ((2 : ℚ) ^ k) at h₂
    omega
  rw [length_encPair, hlo, hhi]
  have ha' := hbound a ha
  have hb' := hbound b hb
  change 2 * scoreRatBits (cap * (a : ℚ) / 2 ^ k) + 1 +
    scoreRatBits (cap * (b : ℚ) / 2 ^ k) ≤ _
  omega

private theorem scoreInterval_eq_fold (test : ℚ → Bool) (cap : ℚ) (k : ℕ) :
    (List.replicate k true).foldl (fun bracket _ => scoreStep test bracket) (0, cap) =
      scoreInterval test cap k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : List.replicate (k + 1) true = List.replicate k true ++ [true] := by
      calc
        _ = List.replicate k true ++ List.replicate 1 true := List.replicate_append_replicate.symm
        _ = _ := rfl
    rw [he, List.foldl_append, ih]
    rfl

theorem scoreBisectionSteps_polyTime {A : Type} {encA : A ↪ List Bool} {cap accuracy : A → ℚ}
    (hc : ComputableInPolyTime cap encA encRat) (ha : ComputableInPolyTime accuracy encA encRat) :
    ComputableInPolyTime (fun a => scoreBisectionSteps (cap a) (accuracy a)) encA encUnary :=
  ComputableInPolyTime.unary_add'
    (MaxCut.TM.clogQ_polyTime' (ComputableInPolyTime.rat_div' hc ha)) (ComputableInPolyTime.const 1)

/-- The exact rational bisection is a polynomial-time loop over its unary search depth,
with polynomial encodings of all intermediate brackets. -/
theorem scoreInterval_polyTime {A : Type} {encA : A ↪ List Bool} {test : A → ℚ → Bool}
    {cap : A → ℚ} {steps : A → ℕ}
    (ht : ComputableInPolyTime (fun v : A × ℚ => test v.1 v.2) (encPair encA encRat) encBool)
    (hc : ComputableInPolyTime cap encA encRat)
    (hn : ComputableInPolyTime steps encA encUnary) :
    ComputableInPolyTime (fun a => scoreInterval (test a) (cap a) (steps a)) encA (encPair encRat encRat) := by
  let bracket := encPair encRat encRat
  let initial := (ComputableInPolyTime.const (encOut := encRat) 0).prod hc
  have hstep : ComputableInPolyTime (fun v : (A × (ℚ × ℚ)) × Bool => scoreStep (test v.1.1) v.1.2)
      (encPair (encPair encA bracket) encBool) bracket := by
    let fst := ComputableInPolyTime.fst (encPair encA bracket) encBool
    let hp := (ComputableInPolyTime.snd encA bracket).comp fst
    have hlo := (ComputableInPolyTime.fst encRat encRat).comp hp
    have hhi := (ComputableInPolyTime.snd encRat encRat).comp hp
    have hm := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' hlo hhi)
      (ComputableInPolyTime.const 2)
    have htest := ht.comp (((ComputableInPolyTime.fst encA bracket).comp fst).prod hm)
    exact ComputableInPolyTime.ite htest (hlo.prod hm) (hm.prod hhi)
  let B (a : A) := 100 * (scoreRatBits (cap a) + steps a + 1)
  have hB : PolyBounded (fun a => (encA a).length) B := by
    have hCapSize : PolyBounded (fun a => (encA a).length) (fun a => scoreRatBits (cap a)) :=
      hc.polyBounded_length
    have hSteps : PolyBounded (fun a => (encA a).length) steps := by
      exact hn.polyBounded_length.mono fun a => by simp [encUnary_apply]
    exact (PolyBounded.const 100).mul ((hCapSize.add hSteps).add (PolyBounded.const 1))
  have h := ComputableInPolyTime.foldlWith (encA := encBool) (encL := encList encBool) (encB := bracket)
    (step := fun a bs _ => scoreStep (test a) bs)
    ComputableInPolyTime.id' (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const true))
    initial hstep (B := B) hB (fun a i _ => by
      rw [List.take_replicate, scoreInterval_eq_fold]
      exact (scoreInterval_bitLength (test a) (cap a) _).trans
        (Nat.mul_le_mul_left 100 (by
          have h := min_le_right i (steps a)
          omega)))
  exact h.of_enc_eq fun a => congrArg bracket (scoreInterval_eq_fold (test a) (cap a) (steps a)).symm

theorem searchDeficit_polyTime {A : Type} {encA : A ↪ List Bool} {test : A → ℚ → Bool}
    {cap : A → ℚ} {steps : A → ℕ}
    (ht : ComputableInPolyTime (fun v : A × ℚ => test v.1 v.2) (encPair encA encRat) encBool)
    (hc : ComputableInPolyTime cap encA encRat)
    (hn : ComputableInPolyTime steps encA encUnary) :
    ComputableInPolyTime (fun a => searchDeficit (test a) (cap a) (steps a)) encA encRat := by
  have h := scoreInterval_polyTime ht hc hn
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' h.fst' h.snd')
    (ComputableInPolyTime.const 2)

end ListDecoding
