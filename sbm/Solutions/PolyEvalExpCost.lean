import Solutions.PolyEvalExp
import Solutions.PolyEvalSeries
import Solutions.PolyEvalUnary

set_option autoImplicit false

namespace PurePrivacy1694.PolyEval

open Polynomial PolyComputable PolyRational

abbrev expInput := List Bool × List Bool × ℚ
abbrev expInputCodec := Codec.bits.prod (Codec.bits.prod citedCodec)
private abbrev expIndexCodec := expInputCodec.prod Codec.nat

private theorem poly_expRounds : PolyComputable expInputCodec Codec.nat
    (fun (p : expInput) => expRounds p.1.length p.2.1.length) := by
  have B : PolyComputable expInputCodec Codec.nat (fun p => p.1.length) :=
    poly_unaryLength.comp fst
  have k : PolyComputable expInputCodec Codec.nat (fun p => p.2.1.length) :=
    poly_unaryLength.comp (fst.comp snd)
  have b := nat_mul.comp (B.pair B)
  have b₂ := nat_mul.comp ((const 2).pair b)
  have m := nat_add.comp ((nat_add.comp (b₂.pair k)).pair (const 2))
  exact (nat_mul.comp ((const 2).pair m)).congr fun p => by simp [expRounds, pow_two]

private theorem poly_expTermRatio :
    PolyComputable expIndexCodec citedCodec (fun p => p.1.2.2 / (p.2 + 1 : ℕ)) := by
  have x : PolyComputable expIndexCodec citedCodec (fun p => p.1.2.2) :=
    snd.comp (snd.comp fst)
  have i : PolyComputable expIndexCodec citedCodec (fun p => ((p.2 + 1 : ℕ) : ℚ)) :=
    poly_natRat.comp (nat_succ.comp snd)
  exact poly_rat_div.comp (x.pair i)

/-- Evaluate the bounded-argument exponential Taylor polynomial in exact
rational arithmetic. Magnitude and precision are unary inputs. -/
theorem poly_expSeries : PolyComputable expInputCodec citedCodec
    (fun (p : expInput) => expSeries p.2.2 (expRounds p.1.length p.2.1.length)) := by
  have h := poly_ratioSeries expInputCodec poly_expRounds (const 1) poly_expTermRatio
    (const 1) (2 * (2 * X ^ 2 + X + 2)) (fun p => by
      have hB : p.1.length ≤ (expInputCodec.encode p).length := by
        simp only [expInputCodec, Codec.prod_encode_length, Codec.bits_encode]
        omega
      have hk : p.2.1.length ≤ (expInputCodec.encode p).length := by
        simp only [expInputCodec, Codec.prod_encode_length, Codec.bits_encode]
        omega
      simp only [expRounds, eval_add, eval_mul, eval_X, eval_pow, eval_ofNat]
      gcongr)
  refine h.congr (fun p => ?_)
  let x := p.2.2
  have hrec (i : ℕ) :
      x ^ (i + 1) / ((i + 1).factorial : ℚ) =
      x ^ i / (i.factorial : ℚ) * (x / ((i + 1 : ℕ) : ℚ)) := by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hf : (i.factorial : ℚ) ≠ 0 := by positivity
    have hi : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  rw [ratioSeries_eq _ _ p 1 _ (fun i => x ^ i / (i.factorial : ℚ)) (by simp)
    (fun i => hrec i)]
  simp [expSeries, x]

/-- Enclosing the exponential with the requested dyadic width uses polynomial bit time. -/
theorem poly_expBounds : PolyComputable expInputCodec (citedCodec.prod citedCodec)
    (fun (p : expInput) => expBounds p.1.length p.2.1.length p.2.2) := by
  have w : PolyComputable expInputCodec Codec.bits (fun p => true :: p.2.1) :=
    (bits_consConst true).comp (fst.comp snd)
  have d := poly_twoPowUnary.comp w
  have r := poly_rat_div.comp ((const 1).pair d)
  exact ((poly_rat_sub.comp (poly_expSeries.pair r)).pair
    (poly_rat_add.comp (poly_expSeries.pair r))).congr fun p => by
      simp [expBounds]

/-- The exponential clipped at one has polynomial bit cost for arbitrary
rational inputs, with no magnitude parameter. -/
theorem poly_clippedExp : PolyComputable (Codec.bits.prod citedCodec) citedCodec
    (fun p : List Bool × ℚ => clippedExp p.1.length p.2) := by
  let c := Codec.bits.prod citedCodec
  have w : PolyComputable c Codec.bits (fun p => p.1) := fst
  have x : PolyComputable c citedCodec (fun p => p.2) := snd
  have k := poly_natRat.comp (poly_unaryLength.comp w)
  have negK := poly_rat_sub.comp ((const 0).pair k)
  have pos := poly_rat_le.comp ((const 0).pair x)
  have tail := poly_rat_le.comp (negK.pair x)
  have center := poly_expSeries.comp (w.pair (w.pair x))
  exact (cond pos (const 1) (cond tail center (const 0))).congr fun p => by
    by_cases h₀ : 0 ≤ p.2
    · simp [clippedExp, h₀]
    · by_cases h₁ : p.2 < -(p.1.length : ℚ)
      · simp [clippedExp, h₀, h₁, not_le.mpr h₁]
      · simp [clippedExp, h₀, h₁, le_of_not_gt h₁]

end PurePrivacy1694.PolyEval
