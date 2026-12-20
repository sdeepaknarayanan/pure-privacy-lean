module

public import ListDecoding.SpectralStateSize
public import ListDecoding.AffineSolverRuntime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! A native certificate for the exact rational Jacobi bisection. -/

@[expose] public section

namespace ListDecoding.SpectralDecode

open Turing.MultiTapeTM

abbrev PivotValues := ℚ × (ℚ × ℚ)
abbrev encPivotValues : PivotValues ↪ List Bool := encPair encRat (encPair encRat encRat)

private def pivotBisectStep (u : PivotValues) (s : ℚ × ℚ) : ℚ × ℚ :=
  bisectStep (pivotPolynomial u.1 u.2.1 u.2.2) s

private theorem pivotBisectStep_polyTime :
    ComputableInPolyTime (fun x : PivotValues × (ℚ × ℚ) => pivotBisectStep x.1 x.2)
      (encPair encPivotValues (encPair encRat encRat)) (encPair encRat encRat) := by
  unfold pivotBisectStep bisectStep pivotPolynomial encPivotValues
  polytime

private theorem pivotBisectStep_iterate (u : PivotValues) (n : ℕ) :
    (pivotBisectStep u)^[n] (0, 1) = bisect (pivotPolynomial u.1 u.2.1 u.2.2) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem rationalBits_le_of_dyadicUnit {q : ℚ} (p : ℕ) (h : |q| ≤ 1) {z : ℤ}
    (hz : q = (z : ℚ) / (2 : ℚ) ^ p) : (encRat q).length ≤ 3 * p + 6 := by
  have hq : q = Rat.divInt z ((2 : ℕ) ^ p : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_pow]
    exact hz
  have hden : q.den ≤ 2 ^ p := by
    apply Nat.le_of_dvd (by positivity)
    rw [hq, ← Int.natCast_dvd_natCast]
    exact Rat.den_dvd _ _
  have hnum : q.num.natAbs ≤ q.den := by
    have hh := rat_natAbs_num_le_mul_den q 1 h
    rw [one_mul] at hh
    exact_mod_cast hh
  have hbits := length_encRat_le q (hnum.trans hden) hden
  rw [Nat.size_pow] at hbits
  exact hbits.trans (by omega)

private theorem pivotBisectState_length (u : PivotValues) (n : ℕ) :
    (encPair encRat encRat ((pivotBisectStep u)^[n] (0, 1))).length ≤ 9 * n + 19 := by
  rw [pivotBisectStep_iterate, length_encPair]
  let f := pivotPolynomial u.1 u.2.1 u.2.2
  have hsign : f 0 * f 1 ≤ 0 := by
    dsimp only [f]
    rw [(pivotPolynomial_endpoints _ _ _).1, (pivotPolynomial_endpoints _ _ _).2]
    nlinarith only [sq_nonneg u.2.1]
  obtain ⟨hlo, hmid, hhi, _, _⟩ := bisect_bracket f hsign n
  obtain ⟨z, w, hz, hw⟩ := bisect_dyadic f n
  have hleft := rationalBits_le_of_dyadicUnit n ((abs_of_nonneg hlo).symm ▸ hmid.trans hhi) hz
  have hright := rationalBits_le_of_dyadicUnit n ((abs_of_nonneg (hlo.trans hmid)).symm ▸ hhi) hw
  change 2 * (encRat (bisect f n).1).length + 1 + (encRat (bisect f n).2).length ≤ _
  omega

theorem bisectedParameter_polyTime :
    ComputableInPolyTime (fun x : PivotValues × ℕ => bisectedParameter x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encPair encPivotValues encUnary) encRat := by
  have hloop := ComputableInPolyTime.iterateWith
    (par := fun x : PivotValues × ℕ => x.1) (count := fun x => x.2)
    (init := fun _ => ((0 : ℚ), (1 : ℚ))) (step := pivotBisectStep)
    (encIn := encPair encPivotValues encUnary) (encPar := encPivotValues) (encState := encPair encRat encRat)
    (by fun_prop) (by fun_prop) (ComputableInPolyTime.const _) pivotBisectStep_polyTime
    (bound := fun x => 9 * x.2 + 19) ?_ ?_
  · apply ((ComputableInPolyTime.fst encRat encRat).comp hloop).of_enc_eq
    intro x
    rw [Function.comp_apply, pivotBisectStep_iterate]
    rfl
  · have hsize : PolyBounded (fun x : PivotValues × ℕ => (encPair encPivotValues encUnary x).length)
        (fun x => x.2) := PolyBounded.self.mono fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    exact ((PolyBounded.const 9).mul hsize).add (PolyBounded.const 19)
  · intro x i hi
    exact (pivotBisectState_length x.1 i).trans (by omega)

@[fun_prop] theorem bisectedParameter_polyTime' {A : Type} {encA : A ↪ List Bool}
    {a b d : A → ℚ} {p : A → ℕ}
    (ha : ComputableInPolyTime a encA encRat) (hb : ComputableInPolyTime b encA encRat)
    (hd : ComputableInPolyTime d encA encRat) (hp : ComputableInPolyTime p encA encUnary) :
    ComputableInPolyTime (fun x => bisectedParameter (a x) (b x) (d x) (p x)) encA encRat :=
  bisectedParameter_polyTime.comp ((ha.prod (hb.prod hd)).prod hp)

end ListDecoding.SpectralDecode
