import Solutions.PolyEvalRootBridges
import Solutions.PolyEvalRootPower
import Solutions.PolyEvalArithmetic
import Solutions.PolyEliminationBackSub

set_option autoImplicit false

namespace PurePrivacy1694.PolyEvalRoot

open PolyComputable PolyRational Polynomial

private abbrev indexCodec := Codec.nat.prod Codec.nat
private abbrev endpointInputCodec := citedCodec.prod indexCodec
abbrev intervalCodec := citedCodec.prod citedCodec

private theorem poly_endpoints :
    PolyComputable endpointInputCodec intervalCodec
      (fun u : ℚ × ℕ × ℕ => endpoints u.1 u.2.1 u.2.2) := by
  have U : PolyComputable endpointInputCodec citedCodec (fun u => u.1) := fst
  have a : PolyComputable endpointInputCodec Codec.nat (fun u => u.2.1) := fst.comp snd
  have s : PolyComputable endpointInputCodec citedCodec (fun u => (u.2.2 : ℚ)) :=
    PolyEval.poly_natRat.comp (snd.comp snd)
  have endpoint (j : ℕ) : PolyComputable endpointInputCodec citedCodec
      (fun u => ((u.2.1 + j : ℕ) : ℚ) * u.1 / (u.2.2 : ℚ)) :=
    poly_rat_div.comp
      ((poly_rat_mul.comp ((PolyEval.poly_natRat.comp (nat_add.comp (a.pair (const j)))).pair U)).pair s)
  exact ((endpoint 0).pair (endpoint 1)).congr fun u => by simp [endpoints]

private abbrev RootState := List Bool × ℚ × ℚ × ℕ × ℕ
private abbrev rootStateCodec := Codec.bits.prod (citedCodec.prod endpointInputCodec)

private def rootStep (s : RootState) : RootState :=
  (s.1, s.2.1, s.2.2.1, step s.1.length s.2.1 s.2.2.1 s.2.2.2)

private theorem poly_rootStep : PolyComputable rootStateCodec rootStateCodec rootStep := by
  have d : PolyComputable rootStateCodec Codec.bits (fun s => s.1) := fst
  have x : PolyComputable rootStateCodec citedCodec (fun s => s.2.1) := fst.comp snd
  have U : PolyComputable rootStateCodec citedCodec (fun s => s.2.2.1) :=
    fst.comp (snd.comp snd)
  have a : PolyComputable rootStateCodec Codec.nat (fun s => 2 * s.2.2.2.1) :=
    nat_mul.comp ((const 2).pair (fst.comp (snd.comp (snd.comp snd))))
  have b : PolyComputable rootStateCodec Codec.nat (fun s => 2 * s.2.2.2.2) :=
    nat_mul.comp ((const 2).pair (snd.comp (snd.comp (snd.comp snd))))
  have m := snd.comp (poly_endpoints.comp (U.pair (a.pair b)))
  have p := poly_ratPowUnary.comp (d.pair m)
  have tst := poly_rat_le.comp (p.pair x)
  have choose := cond tst (nat_succ.comp a) a
  exact (d.pair (x.pair (U.pair (choose.pair b)))).congr fun ⟨degree, target, upper, lo, hi⟩ => by
    by_cases h : (endpoints upper (2 * lo) (2 * hi)).2 ^ degree.length ≤ target
    all_goals simp [rootStep, step, h]

private theorem rootStep_trace (d : List Bool) (x U : ℚ) (a s j : ℕ) :
    rootStep^[j] (d, x, U, a, s) =
      (d, x, U, (step d.length x U)^[j] (a, s)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

private theorem index_growth (d : ℕ) (x U : ℚ) (a s j : ℕ) :
    let p := (step d x U)^[j] (a, s)
    p.1 + 1 ≤ 2 ^ j * (a + 1) ∧ p.2 = 2 ^ j * s := by
  induction j with
  | zero => simp
  | succ j ih =>
    let p := (step d x U)^[j] (a, s)
    change p.1 + 1 ≤ 2 ^ j * (a + 1) ∧ p.2 = 2 ^ j * s at ih
    rw [Function.iterate_succ_apply', pow_succ']
    change (step d x U (p.1, p.2)).1 + 1 ≤ _ ∧ (step d x U (p.1, p.2)).2 = _
    have im := Nat.mul_le_mul_left 2 ih.1
    rw [Nat.mul_assoc]
    dsimp only [step]
    refine ⟨?_, ?_⟩
    · split <;> omega
    · rw [ih.2, Nat.mul_assoc]

private theorem rootLength (w : List Bool) (a : RootState) (j : ℕ) (hj : j ≤ w.length) :
    (rootStateCodec.encode (rootStep^[j] a)).length ≤
      (4 * X + 2 : Polynomial ℕ).eval ((Codec.bits.prod rootStateCodec).encode (w, a)).length := by
  obtain ⟨d, x, U, a, s⟩ := a
  let L := ((Codec.bits.prod rootStateCodec).encode (w, d, x, U, a, s)).length
  obtain ⟨ha, hs⟩ := index_growth d.length x U a s j
  let p := (step d.length x U)^[j] (a, s)
  change p.1 + 1 ≤ 2 ^ j * (a + 1) at ha
  change p.2 = 2 ^ j * s at hs
  have ha' : p.1.size ≤ j + a.size := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have h : a + 1 ≤ 2 ^ a.size := Nat.lt_size_self a
    exact Nat.lt_of_lt_of_le (by omega : p.1 < 2 ^ j * (a + 1))
      (Nat.mul_le_mul_left _ h)
  have hs' : p.2.size ≤ j + s.size := by
    apply Nat.size_le.mpr
    rw [hs, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self s) (by positivity)
  rw [rootStep_trace]
  change (rootStateCodec.encode (d, x, U, p)).length ≤ _
  have hL : L = 2 * w.length + 1 + (2 * d.length + 1 +
      (2 * (citedCodec.encode x).length + 1 +
        (2 * (citedCodec.encode U).length + 1 + (2 * a.size + 1 + s.size)))) := by
    simp only [L, rootStateCodec, endpointInputCodec, indexCodec, Codec.prod_encode_length,
      Codec.bits_encode, Codec.nat_encode_length]
  simp only [rootStateCodec, endpointInputCodec, indexCodec, Codec.prod_encode_length,
    Codec.bits_encode, Codec.nat_encode_length, eval_add, eval_mul, eval_X, eval_ofNat]
  rw [← hL]
  change 2 * d.length + 1 + (2 * (citedCodec.encode x).length + 1 +
    (2 * (citedCodec.encode U).length + 1 + (2 * p.1.size + 1 + p.2.size))) ≤ 4 * L + 2
  omega

/-- Input is the unary precision, unary degree, radicand, and upper endpoint. -/
abbrev rootInputCodec := Codec.bits.prod (Codec.bits.prod (citedCodec.prod citedCodec))

/-- Uniform polynomial bit-time root bisection with unary precision and degree. -/
theorem poly_rootInterval :
    PolyComputable rootInputCodec intervalCodec
      (fun p : List Bool × List Bool × ℚ × ℚ => rootInterval p.2.1.length p.1.length p.2.2.1 p.2.2.2) := by
  have init : PolyComputable rootInputCodec (Codec.bits.prod rootStateCodec)
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, 0, 1)) :=
    fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
      ((snd.comp (snd.comp snd)).pair (const (0, 1)))))
  have run := poly_fuelRun poly_rootStep (4 * X + 2) rootLength
  have finish : PolyComputable rootStateCodec intervalCodec
      (fun s => endpoints s.2.2.1 s.2.2.2.1 s.2.2.2.2) :=
    poly_endpoints.comp (snd.comp snd)
  exact (finish.comp (run.comp init)).congr fun p => by
    dsimp only [Function.comp_apply]
    rw [rootStep_trace]
    rfl

private def unaryAppend (p : List Bool × List Bool) : List Bool :=
  List.replicate p.1.length true ++ p.2

private theorem poly_unaryAppend :
    PolyComputable (Codec.bits.prod Codec.bits) Codec.bits unaryAppend :=
  ⟨_, PolyBit.unaryAppend PolyBit.fst PolyBit.snd, fun p => by simp [unaryAppend]⟩

private def scaleWord (m : ℕ) (w : List Bool) : List Bool := List.replicate (m * w.length) true

private theorem poly_scaleWord (m : ℕ) : PolyComputable Codec.bits Codec.bits (scaleWord m) := by
  exact (PolyEval.poly_precisionWord m 0).congr fun w => by simp [scaleWord]

private theorem inputBits : PolyComputable citedCodec Codec.bits (fun x => citedCodec.encode x) :=
  ⟨_, PolyBit.id, fun _ => rfl⟩

/-- Uniform polynomial bit-time square root with magnitude inferred from the rational input. -/
theorem poly_sqrtRat :
    PolyComputable (Codec.bits.prod citedCodec) intervalCodec
      (fun p => sqrtRat p.1.length p.2) := by
  let c := Codec.bits.prod citedCodec
  have bytes : PolyComputable c Codec.bits (fun p => citedCodec.encode p.2) :=
    inputBits.comp snd
  have precision := poly_unaryAppend.comp (fst.pair bytes)
  have bound := PolyEval.poly_natRat.comp (PolyEval.poly_pow2Unary.comp bytes)
  have init : PolyComputable c rootInputCodec
      (fun p => (unaryAppend (p.1, citedCodec.encode p.2), [true, true], p.2,
        (PolyEval.pow2Unary (citedCodec.encode p.2) : ℚ))) :=
    precision.pair ((const [true, true]).pair (snd.pair bound))
  exact (poly_rootInterval.comp init).congr fun p => by
    simp [sqrtRat, sqrtInterval, sqrtExponent, unaryAppend, PolyEval.pow2Unary, Nat.cast_pow]

/-- Uniform polynomial bit-time computation of the radial lower endpoint. -/
theorem poly_ahatRat :
    PolyComputable (Codec.bits.prod (Codec.bits.prod Codec.nat)) citedCodec
      (fun p : List Bool × List Bool × ℕ => ahatRat p.1.length p.2.1.length p.2.2) := by
  let c := Codec.bits.prod (Codec.bits.prod Codec.nat)
  have d : PolyComputable c Codec.bits (fun p => p.1) := fst
  have q : PolyComputable c Codec.bits (fun p => p.2.1) := fst.comp snd
  have coin : PolyComputable c Codec.nat (fun p => p.2.2) := snd.comp snd
  have den := PolyEval.poly_natRat.comp (PolyEval.poly_pow2Unary.comp ((poly_scaleWord 8).comp q))
  have num := PolyEval.poly_natRat.comp (nat_succ.comp coin)
  have r := poly_rat_div.comp (num.pair den)
  have init : PolyComputable c rootInputCodec
      (fun p => (scaleWord 3 p.2.1, p.1,
        (↑(p.2.2.succ) : ℚ) / (PolyEval.pow2Unary (scaleWord 8 p.2.1) : ℚ), 1)) :=
    ((poly_scaleWord 3).comp q).pair (d.pair (r.pair (const (1 : ℚ))))
  exact (fst.comp (poly_rootInterval.comp init)).congr fun p => by
    simp [ahatRat, radialInput, scaleWord, PolyEval.pow2Unary, Nat.cast_pow]

private abbrev vecCodec := Codec.list citedCodec

private theorem poly_sumSquares :
    PolyComputable vecCodec citedCodec (fun xs : List ℚ => (xs.map fun x => x ^ 2).sum) := by
  let c := Codec.bool.prod (Codec.nat.prod citedCodec)
  have x : PolyComputable c citedCodec (fun p => p.2.2) := snd.comp snd
  have sq := poly_rat_mul.comp (x.pair x)
  refine (PolyElimination.poly_list_sumRat.comp ((list_mapWithIndex sq).comp
    ((const false).pair id))).congr ?_
  intro xs
  congr 1
  apply List.ext_getElem
  · simp
  · simp [pow_two]

/-- The Euclidean upper norm approximation takes polynomial bit time on encoded rational vectors. -/
theorem poly_DnRat :
    PolyComputable (Codec.bits.prod vecCodec) citedCodec
      (fun p : List Bool × List ℚ => DnRat p.1.length p.2) := by
  have h := poly_sqrtRat.comp (((poly_scaleWord 3).comp fst).pair (poly_sumSquares.comp snd))
  exact (snd.comp h).congr fun p => by simp [DnRat, scaleWord]

/-- The A.34 scale approximation takes polynomial bit time with unary adjusted precision. -/
theorem poly_shatRat :
    PolyComputable (Codec.bits.prod citedCodec) citedCodec
      (fun p => shatRat p.1.length p.2) :=
  fst.comp poly_sqrtRat

/-- Uniform bit-time reference scale evaluator with unary public parameters. -/
theorem poly_shatRefRat :
    PolyComputable (Codec.bits.prod (Codec.bits.prod (Codec.bits.prod citedCodec))) citedCodec
      (fun p : List Bool × List Bool × List Bool × ℚ =>
        shatRefRat p.1.length p.2.1.length p.2.2.1.length p.2.2.2) := by
  let c := Codec.bits.prod (Codec.bits.prod (Codec.bits.prod citedCodec))
  have n : PolyComputable c Codec.bits (fun p => p.1) := fst
  have q : PolyComputable c Codec.bits (fun p => p.2.1) := fst.comp snd
  have k : PolyComputable c Codec.bits (fun p => p.2.2.1) := fst.comp (snd.comp snd)
  have v : PolyComputable c citedCodec (fun p => p.2.2.2) := snd.comp (snd.comp snd)
  have nq := poly_unaryAppend.comp (n.pair q)
  have knq := poly_unaryAppend.comp (k.pair (poly_unaryAppend.comp (nq.pair (const [true, true, true]))))
  exact (poly_shatRat.comp (knq.pair v)).congr fun p => by simp [shatRefRat, unaryAppend]

end PurePrivacy1694.PolyEvalRoot
