module

public import ListDecoding.RadialProjection
public import ListDecoding.ScoreBisectionRuntime
public import MaxCut.TM.Prim

/-! Bit complexity of the exact rational radial projection in A.80. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

/-- Reuse the same verified interval loop with the opposite Boolean convention. -/
theorem radialBisect_eq_scoreInterval (test : ℚ → Bool) (k : ℕ) :
    (scoreInterval (fun x => !test x) 1 k).1 = (radialBisectNum test k : ℚ) / 2 ^ k := by
  induction k with
  | zero => simp [scoreInterval, radialBisectNum]
  | succ k ih =>
    let I := scoreInterval (fun x => !test x) 1 k
    let mid : ℚ := ((2 * radialBisectNum test k + 1 : ℕ) : ℚ) / 2 ^ (k + 1)
    have hlo : I.1 = (radialBisectNum test k : ℚ) / 2 ^ k := ih
    have hw : I.2 - I.1 = (1 : ℚ) / 2 ^ k := scoreInterval_width _ _ _
    have hm : (I.1 + I.2) / 2 = mid := by
      rw [show I.2 = I.1 + (1 : ℚ) / 2 ^ k by linarith only [hw], hlo]
      dsimp only [mid]
      push_cast
      rw [pow_succ, ← div_div]
      ring
    rw [scoreInterval, scoreStep, radialBisectNum]
    change ((if !test ((I.1 + I.2) / 2) then (I.1, (I.1 + I.2) / 2)
      else ((I.1 + I.2) / 2, I.2))).1 =
      ((if test mid then 2 * radialBisectNum test k + 1 else 2 * radialBisectNum test k : ℕ) : ℚ) /
        2 ^ (k + 1)
    rw [hm]
    cases test mid
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, hlo, Nat.cast_mul, Nat.cast_ofNat]
      rw [pow_succ, ← div_div]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, mid]

/-- The list encoding is the one used by the candidate table. -/
abbrev encRadialInput : (ℚ × (ℚ × List ℚ)) ↪ List Bool :=
  encPair encRat (encPair encRat (encList encRat))

/-- The exact candidate projection is executable on rational rows without a
dimension conversion or real-valued operations. -/
def rationalRadialProjectionList (R τ : ℚ) (x : List ℚ) : List ℚ :=
  let m := (x.map fun z => z ^ 2).sum
  if m ≤ R ^ 2 then x
  else
    let k := MaxCut.clogQ ((1 + (x.map abs).sum) / τ)
    let lo := (scoreInterval (fun s => decide (R ^ 2 < s ^ 2 * m)) 1 k).1
    x.map (lo * ·)

theorem rationalRadialProjectionList_eq {d : ℕ} (R τ : ℚ) (c : QPoint d) :
    rationalRadialProjectionList R τ (List.ofFn c) = List.ofFn (rationalRadialProjection R τ c) := by
  have hTest : (fun s : ℚ => decide (R ^ 2 < s ^ 2 * rationalNormSq c)) =
      (fun s : ℚ => !decide (s ^ 2 * rationalNormSq c ≤ R ^ 2)) := by
    funext s
    by_cases h : s ^ 2 * rationalNormSq c ≤ R ^ 2
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  unfold rationalRadialProjectionList
  simp only [List.map_ofFn]
  change (if rationalNormSq c ≤ R ^ 2 then List.ofFn c
    else List.ofFn (fun j => (scoreInterval (fun s => decide (R ^ 2 < s ^ 2 * rationalNormSq c)) 1
      (MaxCut.clogQ (radialMagnitude c / τ))).1 * c j)) =
      List.ofFn (rationalRadialProjection R τ c)
  rw [hTest, radialBisect_eq_scoreInterval]
  unfold rationalRadialProjection radialScale
  by_cases h : rationalNormSq c ≤ R ^ 2
  · simp [h]
  · simp only [h, ite_false, radialSteps_eq_clog, MaxCut.clogQ]

private theorem ratAbs_polyTime : ComputableInPolyTime (fun x : ℚ => |x|) encRat encRat := by
  have h := ComputableInPolyTime.ite
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) ComputableInPolyTime.id')
    (ComputableInPolyTime.id' (encIn := encRat)) ComputableInPolyTime.rat_neg
  refine h.of_enc_eq fun x => congrArg encRat ?_
  by_cases hx : 0 ≤ x
  · simp [hx, abs_of_nonneg hx]
  · simp [hx, abs_of_neg (lt_of_not_ge hx)]

theorem rationalRadialProjectionList_polyTime :
    ComputableInPolyTime (fun p : ℚ × (ℚ × List ℚ) => rationalRadialProjectionList p.1 p.2.1 p.2.2)
      encRadialInput (encList encRat) := by
  let A := ℚ × (ℚ × List ℚ)
  have hR : ComputableInPolyTime (fun p : A => p.1) encRadialInput encRat :=
    ComputableInPolyTime.fst encRat (encPair encRat (encList encRat))
  have hτ : ComputableInPolyTime (fun p : A => p.2.1) encRadialInput encRat :=
    (ComputableInPolyTime.fst encRat (encList encRat)).comp (ComputableInPolyTime.snd _ _)
  have hx : ComputableInPolyTime (fun p : A => p.2.2) encRadialInput (encList encRat) :=
    (ComputableInPolyTime.snd encRat (encList encRat)).comp (ComputableInPolyTime.snd _ _)
  let m (p : A) := (p.2.2.map fun z => z ^ 2).sum
  have hm : ComputableInPolyTime m encRadialInput encRat := by
    unfold m
    polytime
  have hR₂ := ComputableInPolyTime.rat_pow' hR (ComputableInPolyTime.const 2)
  let a (p : A) := 1 + (p.2.2.map fun z => |z|).sum
  have ha : ComputableInPolyTime a encRadialInput encRat := by
    have hmapped := (ComputableInPolyTime.map ratAbs_polyTime).comp hx
    unfold a
    polytime
  let k (p : A) := MaxCut.clogQ (a p / p.2.1)
  have hk : ComputableInPolyTime k encRadialInput encUnary :=
    MaxCut.TM.clogQ_polyTime' (ComputableInPolyTime.rat_div' ha hτ)
  have ht : ComputableInPolyTime (fun ps : A × ℚ => decide (ps.1.1 ^ 2 < ps.2 ^ 2 * m ps.1))
      (encPair encRadialInput encRat) encBool := by
    have hR₂' := hR₂.comp (ComputableInPolyTime.fst encRadialInput encRat)
    have hm' := hm.comp (ComputableInPolyTime.fst encRadialInput encRat)
    have hs := ComputableInPolyTime.snd encRadialInput encRat
    polytime
  have hlo := (scoreInterval_polyTime
    (test := fun (p : A) s => decide (p.1 ^ 2 < s ^ 2 * m p)) ht
    (ComputableInPolyTime.const 1) hk).fst'
  have hprojected : ComputableInPolyTime
      (fun p : A => p.2.2.map (((scoreInterval (fun s => decide (p.1 ^ 2 < s ^ 2 * m p)) 1 (k p)).1) * ·))
      encRadialInput (encList encRat) :=
    ComputableInPolyTime.mapWithInput hx
      (ComputableInPolyTime.rat_mul' (hlo.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  refine (ComputableInPolyTime.ite (ComputableInPolyTime.rat_le' hm hR₂) hx hprojected).of_enc_eq (fun p => ?_)
  simp only [rationalRadialProjectionList, decide_eq_true_eq]
  rfl

end ListDecoding
