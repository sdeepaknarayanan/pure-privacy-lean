import Solutions.PolyEvalTrigBounds
import Solutions.PolyEvalSeries
import Solutions.PolyEvalUnary

set_option autoImplicit false

/-!
# Polynomial bit-time trigonometric and π evaluators

The evaluator for sine and cosine uses a shared factorial-term recurrence.
The π evaluator sums the two arctangent series at one half and one third.
The argument bound and precision are supplied as unary words.
-/

namespace PurePrivacy1694.PolyEvalTrig

open PolyComputable PolyRational Polynomial

private abbrev trigContext := Bool × ℚ
private abbrev TrigInput := trigContext × List Bool × List Bool
private abbrev trigContextCodec := Codec.bool.prod citedCodec
private abbrev trigArgumentCodec := trigContextCodec.prod (Codec.bits.prod Codec.bits)

private def negativeSquare (x : ℚ) : ℚ := (-1 : ℚ) * x * x

private theorem poly_negativeSquare : PolyComputable citedCodec citedCodec negativeSquare := by
  have neg : PolyComputable citedCodec citedCodec (fun x : ℚ => (-1 : ℚ) * x) :=
    poly_rat_mul.comp ((const (-1)).pair id)
  exact poly_rat_mul.comp (neg.pair id)

private def trigFactor (s : trigContext × ℕ) : ℚ :=
  let a := 2 * s.2 + s.1.1.toNat
  negativeSquare s.1.2 / (((a + 1) * (a + 2) : ℕ) : ℚ)

private theorem poly_trigFactor :
    PolyComputable (trigContextCodec.prod Codec.nat) citedCodec trigFactor := by
  let src := trigContextCodec.prod Codec.nat
  have parity : PolyComputable src Codec.nat (fun s => s.1.1.toNat) :=
    (bool_fun Bool.toNat).comp (fst.comp fst)
  have twice : PolyComputable src Codec.nat (fun s => 2 * s.2) :=
    nat_mul.comp ((const 2).pair snd)
  have degree : PolyComputable src Codec.nat (fun s => 2 * s.2 + s.1.1.toNat) :=
    nat_add.comp (twice.pair parity)
  have lo : PolyComputable src Codec.nat (fun s => 2 * s.2 + s.1.1.toNat + 1) :=
    nat_succ.comp degree
  have hi : PolyComputable src Codec.nat (fun s => 2 * s.2 + s.1.1.toNat + 2) :=
    nat_succ.comp lo
  have den := PolyEval.poly_natRat.comp (nat_mul.comp (lo.pair hi))
  have num : PolyComputable src citedCodec (fun s => negativeSquare s.1.2) :=
    poly_negativeSquare.comp (snd.comp fst)
  exact poly_rat_div.comp (num.pair den)

private theorem trigCoeff_succ (ctx : trigContext) (j : ℕ) :
    trigCoeff ctx.1.toNat ctx.2 (j + 1) =
      trigCoeff ctx.1.toNat ctx.2 j * trigFactor (ctx, j) := by
  let a := 2 * j + ctx.1.toNat
  have hdeg : 2 * (j + 1) + ctx.1.toNat = a + 2 := by dsimp [a]; omega
  have h₁ : (((a + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have h₂ : (((a + 2 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hf : ((a.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  change (-1 : ℚ) ^ (j + 1) * ctx.2 ^ (2 * (j + 1) + ctx.1.toNat) /
    ((2 * (j + 1) + ctx.1.toNat).factorial : ℚ) =
      ((-1 : ℚ) ^ j * ctx.2 ^ a / (a.factorial : ℚ)) *
        (negativeSquare ctx.2 / (((a + 1) * (a + 2) : ℕ) : ℚ))
  rw [hdeg, pow_succ (-1 : ℚ) j, pow_add, Nat.factorial_succ (a + 1), Nat.factorial_succ a]
  push_cast at h₁ h₂ ⊢
  unfold negativeSquare
  field_simp [h₁, h₂, hf]
  ring

private def trigInitial (c : trigContext) : ℚ := bif c.1 then c.2 else 1

private theorem trigInitial_eq (c : trigContext) : trigInitial c = trigCoeff c.1.toNat c.2 0 := by
  rcases c with ⟨_ | _, x⟩ <;> simp [trigInitial, trigCoeff]

private theorem poly_trigInitial : PolyComputable trigContextCodec citedCodec trigInitial :=
  cond fst snd (const 1)

private theorem poly_trigTerms :
    PolyComputable (Codec.bits.prod Codec.bits) Codec.nat
      (fun p => trigTerms p.1.length p.2.length) := by
  let src := Codec.bits.prod Codec.bits
  have b : PolyComputable src Codec.nat (fun p => p.1.length + 1) :=
    nat_succ.comp (PolyEval.poly_unaryLength.comp fst)
  have k : PolyComputable src Codec.nat (fun p => p.2.length) :=
    PolyEval.poly_unaryLength.comp snd
  have square := nat_mul.comp (b.pair b)
  have fourSquare := nat_mul.comp ((const 4).pair square)
  have cutoff := nat_add.comp (fourSquare.pair k)
  exact (nat_add.comp (cutoff.pair (const 2))).congr fun p => by
    simp [trigTerms, pow_two]

/-- Evaluate sine or cosine in polynomial bit time with unary argument and precision bounds. -/
theorem poly_trigApprox :
    PolyComputable ((Codec.bool.prod citedCodec).prod (Codec.bits.prod Codec.bits)) citedCodec
    (fun s => trigApprox s.1.1 s.1.2 s.2.1.length s.2.2.length) := by
  have ctx : PolyComputable trigArgumentCodec trigContextCodec (fun s => s.1) := fst
  have rounds : PolyComputable trigArgumentCodec Codec.nat
      (fun s => trigTerms s.2.1.length s.2.2.length) := poly_trigTerms.comp snd
  have bounds (s : (Bool × ℚ) × List Bool × List Bool) :
      trigTerms s.2.1.length s.2.2.length ≤
        (4 * (X + 1) ^ 2 + X + 2 : Polynomial ℕ).eval (trigArgumentCodec.encode s).length := by
    let L := (trigArgumentCodec.encode s).length
    have h : s.2.1.length ≤ L ∧ s.2.2.length ≤ L := by
      simp only [L, Codec.prod_encode_length, Codec.bits_encode]
      omega
    obtain ⟨hb, hk⟩ := h
    have hpow : (s.2.1.length + 1) ^ 2 ≤ (L + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) _
    change _ ≤ (4 * (X + 1) ^ 2 + X + 2 : Polynomial ℕ).eval L
    simp only [trigTerms, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
    omega
  have idx : PolyComputable (trigArgumentCodec.prod Codec.nat)
      (trigContextCodec.prod Codec.nat) (fun s => (s.1.1, s.2)) := (ctx.comp fst).pair snd
  have eval := PolyEval.poly_ratioSeries trigArgumentCodec rounds (poly_trigInitial.comp ctx)
    (poly_trigFactor.comp idx) (const 1) _ bounds
  exact eval.congr fun s => by
    have he := PolyEval.ratioSeries_eq
      (fun p : TrigInput × ℕ => trigFactor (p.1.1, p.2)) (fun _ => 1)
      s (trigInitial s.1) (trigTerms s.2.1.length s.2.2.length)
      (trigCoeff s.1.1.toNat s.1.2) (trigInitial_eq s.1).symm (trigCoeff_succ s.1)
    simpa [trigApprox] using he

private def atanNumer (x : ℚ) (j : ℕ) : ℚ := (-1 : ℚ) ^ j * x ^ (2 * j + 1)

private def atanFactor (s : ℚ × ℕ) : ℚ := negativeSquare s.1

private def atanWeight (s : ℚ × ℕ) : ℚ := 1 / ((2 * s.2 + 1 : ℕ) : ℚ)

private theorem atanNumer_succ (x : ℚ) (j : ℕ) :
    atanNumer x (j + 1) = atanNumer x j * atanFactor (x, j) := by
  simp only [atanNumer, atanFactor, negativeSquare]
  rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, pow_succ (-1 : ℚ) j, pow_add]
  ring

private theorem poly_atanFactor :
    PolyComputable (citedCodec.prod Codec.nat) citedCodec atanFactor :=
  poly_negativeSquare.comp fst

private theorem poly_atanWeight :
    PolyComputable (citedCodec.prod Codec.nat) citedCodec atanWeight := by
  let src := citedCodec.prod Codec.nat
  have twice : PolyComputable src Codec.nat (fun s => 2 * s.2) :=
    nat_mul.comp ((const 2).pair snd)
  have den := PolyEval.poly_natRat.comp (nat_succ.comp twice)
  exact poly_rat_div.comp ((const 1).pair den)

private theorem poly_atanApprox : PolyComputable (citedCodec.prod Codec.bits) citedCodec
    (fun p => atanApprox p.1 p.2.length) := by
  let src := citedCodec.prod Codec.bits
  have x : PolyComputable src citedCodec (fun p => p.1) := fst
  have fuel : PolyComputable src Codec.nat (fun p => p.2.length) :=
    PolyEval.poly_unaryLength.comp snd
  have idx : PolyComputable (src.prod Codec.nat) (citedCodec.prod Codec.nat)
      (fun p => (p.1.1, p.2)) := (x.comp fst).pair snd
  have bounds (p : ℚ × List Bool) : p.2.length ≤ X.eval (src.encode p).length := by
    simp only [eval_X, src, Codec.prod_encode_length, Codec.bits_encode]
    omega
  have eval := PolyEval.poly_ratioSeries src fuel x (poly_atanFactor.comp idx)
    (poly_atanWeight.comp idx) X bounds
  exact eval.congr fun p => by
    have he := PolyEval.ratioSeries_eq
      (fun s : (ℚ × List Bool) × ℕ => atanFactor (s.1.1, s.2))
      (fun s : (ℚ × List Bool) × ℕ => atanWeight (s.1.1, s.2))
      p p.1 p.2.length (atanNumer p.1) (by simp [atanNumer]) (atanNumer_succ p.1)
    simpa [atanApprox, atanCoeff, atanNumer, atanWeight, div_eq_mul_inv] using he

/-- Compute the rational π center in polynomial bit time from unary precision. -/
theorem poly_piApprox : PolyComputable Codec.bits citedCodec (fun w => piApprox w.length) := by
  have fuel : PolyComputable Codec.bits Codec.bits
      (fun w => List.replicate (w.length + 5) true) := by
    have work : PolyBit (fun w => List.replicate (w.length + 5) true) := by
      apply (PolyBit.unaryAppend PolyBit.id (PolyBit.const (List.replicate 5 true))).congr
      intro w
      rw [List.replicate_add]
    exact ⟨_, work, fun _ => rfl⟩
  have left := poly_atanApprox.comp ((const (1 / 2 : ℚ)).pair fuel)
  have right := poly_atanApprox.comp ((const (1 / 3 : ℚ)).pair fuel)
  have sum := poly_rat_add.comp (left.pair right)
  exact (poly_rat_mul.comp ((const 4).pair sum)).congr fun w => by
    simp [piApprox]

private theorem poly_halfWidth : PolyComputable Codec.bits citedCodec (fun w => halfWidth w.length) := by
  have den := PolyEval.poly_natRat.comp (PolyEval.poly_pow2Unary.comp (bits_consConst true))
  exact (poly_rat_div.comp ((const 1).pair den)).congr fun w => by
    simp [halfWidth, PolyEval.pow2Unary, Nat.cast_pow]

private theorem poly_enclosure {α : Type*} {c : Codec α} {f : α → ℚ} {p : α → List Bool}
    (hf : PolyComputable c citedCodec f) (hp : PolyComputable c Codec.bits p) :
    PolyComputable c (citedCodec.prod citedCodec) (fun x => enclosure (f x) (p x).length) := by
  have data := hf.pair (poly_halfWidth.comp hp)
  exact (poly_rat_sub.comp data).pair (poly_rat_add.comp data)

/-- Compute rational sine or cosine enclosure endpoints in polynomial bit time. -/
theorem poly_trigInterval :
    PolyComputable ((Codec.bool.prod citedCodec).prod (Codec.bits.prod Codec.bits))
      (citedCodec.prod citedCodec)
    (fun s => enclosure (trigApprox s.1.1 s.1.2 s.2.1.length s.2.2.length) s.2.2.length) :=
  poly_enclosure poly_trigApprox (snd.comp snd)

/-- Compute rational π enclosure endpoints in polynomial bit time. -/
theorem poly_piInterval : PolyComputable Codec.bits (citedCodec.prod citedCodec)
    (fun w => enclosure (piApprox w.length) w.length) :=
  poly_enclosure poly_piApprox id

end PurePrivacy1694.PolyEvalTrig
