import Solutions.KSTheorem81
import Solutions.PolyEvalBoxMullerVector

set_option autoImplicit false

/-! Dyadic rational Box–Muller values and the exact `ContractEvaluators` bit encoding. -/

namespace PurePrivacy1694.PolyEval

open Polynomial PolyComputable PolyRational
open KSA37 (GaussTape IsDyadic)
open KST81 (unary encNatPairs encQVec)

private def cutFraction (f : Fraction) : Fraction := (f.negative, f.num / f.den, 0)

private def signedNatRat (neg : Bool) (n : ℕ) : ℚ := bif neg then -(n : ℚ) else (n : ℚ)

private theorem fraction_value (f : Fraction) :
    f.value = signedNatRat f.negative f.num / (f.den : ℚ) := rfl

private theorem cutFraction_error (f : Fraction) :
    |((cutFraction f).value : ℝ) - (f.value : ℝ)| ≤ 1 := by
  have hd : 0 < f.den := Nat.succ_pos _
  have hdR : (0 : ℝ) < (f.den : ℝ) := by exact_mod_cast hd
  have lower : ((f.num / f.den : ℕ) : ℝ) ≤ (f.num : ℝ) / (f.den : ℝ) := by
    apply (le_div_iff₀ hdR).2
    exact_mod_cast Nat.div_mul_le_self f.num f.den
  have upper : (f.num : ℝ) / (f.den : ℝ) < ((f.num / f.den : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hdR).2
    have h : f.num < (f.num / f.den + 1) * f.den := by
      rw [Nat.add_mul, Nat.one_mul]
      have hm := Nat.mod_lt f.num hd
      have hs := Nat.mod_add_div f.num f.den
      rw [Nat.mul_comm f.den (f.num / f.den)] at hs
      omega
    exact_mod_cast h
  rw [fraction_value (cutFraction f), fraction_value f]
  change |((signedNatRat f.negative (f.num / f.den) / 1 : ℚ) : ℝ) -
    ((signedNatRat f.negative f.num / (f.den : ℚ) : ℚ) : ℝ)| ≤ 1
  rw [div_one, Rat.cast_div, Rat.cast_natCast]
  cases hs : f.negative
  · simp only [signedNatRat, Bool.cond_false, Rat.cast_natCast]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [signedNatRat, Bool.cond_true, Rat.cast_neg, Rat.cast_natCast, neg_div]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Project to the dyadic grid by truncating the signed numerator toward zero. -/
def signedDyadic (m : ℕ) (x : ℚ) : ℚ :=
  (cutFraction (ofRat (x * (2 : ℚ) ^ m))).value / (2 : ℚ) ^ m

/-- Signed projection moves a rational by at most one grid spacing. -/
theorem signedDyadic_error (m : ℕ) (x : ℚ) :
    |(signedDyadic m x : ℝ) - (x : ℝ)| ≤ 1 / (2 : ℝ) ^ m := by
  let f := ofRat (x * (2 : ℚ) ^ m)
  have hs : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hf : (f.value : ℝ) = (x : ℝ) * (2 : ℝ) ^ m := by
    simp [f, value_ofRat]
  have herr : ((cutFraction f).value : ℝ) / (2 : ℝ) ^ m - (x : ℝ) =
      (((cutFraction f).value : ℝ) - (f.value : ℝ)) / (2 : ℝ) ^ m := by
    rw [hf]
    field_simp
  simp only [signedDyadic, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  change |((cutFraction f).value : ℝ) / (2 : ℝ) ^ m - (x : ℝ)| ≤ _
  rw [herr, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (cutFraction_error f) hs.le

/-- The signed projection has an integer numerator over a power of two. -/
theorem signedDyadic_isDyadic (m : ℕ) (x : ℚ) : IsDyadic (signedDyadic m x : ℝ) := by
  let f := ofRat (x * (2 : ℚ) ^ m)
  let n := f.num / f.den
  let z : ℤ := bif f.negative then -(n : ℤ) else (n : ℤ)
  refine ⟨z, m, ?_⟩
  change (((cutFraction f).value / (2 : ℚ) ^ m : ℚ) : ℝ) = (z : ℝ) / (2 : ℝ) ^ m
  rw [fraction_value]
  change (((signedNatRat f.negative n / 1) / (2 : ℚ) ^ m : ℚ) : ℝ) =
    (z : ℝ) / (2 : ℝ) ^ m
  cases hs : f.negative <;> simp [signedNatRat, z, hs, Rat.cast_div, Rat.cast_pow]

private theorem poly_cutFraction : PolyComputable codec codec cutFraction := by
  have num : PolyComputable codec Codec.nat Fraction.num := fst.comp snd
  have den : PolyComputable codec Codec.nat Fraction.den := nat_succ.comp (snd.comp snd)
  exact fst.pair ((nat_div.comp (num.pair den)).pair (const 0))

/-- Signed dyadic projection takes polynomial bit work in the unary precision. -/
theorem poly_signedDyadic :
    PolyComputable (Codec.bits.prod citedCodec) citedCodec (fun p => signedDyadic p.1.length p.2) := by
  let src := Codec.bits.prod citedCodec
  have scale : PolyComputable src citedCodec (fun p => (2 : ℚ) ^ p.1.length) :=
    poly_twoPowUnary.comp fst
  have scaled : PolyComputable src citedCodec (fun p => p.2 * (2 : ℚ) ^ p.1.length) :=
    poly_rat_mul.comp (snd.pair scale)
  have cut : PolyComputable src citedCodec
      (fun p => (cutFraction (ofRat (p.2 * (2 : ℚ) ^ p.1.length))).value) :=
    poly_value.comp (poly_cutFraction.comp (poly_ofRat.comp scaled))
  exact poly_rat_div.comp (cut.pair scale)

private def bmPrecision (q : ℕ) : ℕ := 3 * q + 1

/-- A dyadic Box–Muller coordinate for the start, proposal, or reference source. -/
def bmAtQ (n q : ℕ) (t : GaussTape n q) (i : Fin n) : ℚ :=
  let pair := t (KSFinite.pairIdx n i)
  signedDyadic (bmPrecision q)
    (bmCoordinateRat q (decide (i.val % 2 ≠ 0)) (pair.1.val, pair.2.val))

/-- The coordinate accuracy required by the three finite Box–Muller fields. -/
theorem bmAtQ_spec (n q : ℕ) (t : GaussTape n q) (i : Fin n) :
    |(bmAtQ n q t i : ℝ) - KSFinite.finiteBoxMuller q n t i| ≤ 1 / (2 : ℝ) ^ (3 * q) := by
  let pair := t (KSFinite.pairIdx n i)
  let x := bmCoordinateRat q (decide (i.val % 2 ≠ 0)) (pair.1.val, pair.2.val)
  have ha := finiteBMApprox_half_spec q n t i
  rw [finiteBMApprox_coordinate] at ha
  have hb : |(x : ℝ) - KSFinite.finiteBoxMuller q n t i| ≤ 1 / (2 : ℝ) ^ bmPrecision q := ha
  have hs := (abs_sub_le (bmAtQ n q t i : ℝ) (x : ℝ) (KSFinite.finiteBoxMuller q n t i)).trans
    (add_le_add (signedDyadic_error (bmPrecision q) x) hb)
  refine hs.trans_eq ?_
  simp only [bmPrecision, pow_succ]
  ring

/-- The coordinate dyadic property required by all three finite Box–Muller fields. -/
theorem bmAtQ_dyadic (n q : ℕ) (t : GaussTape n q) (i : Fin n) :
    IsDyadic (bmAtQ n q t i : ℝ) :=
  signedDyadic_isDyadic _ _

private abbrev dimCodec := Codec.list Codec.bool

private abbrev dimensionState := Codec.bits.prod dimCodec

private def dimStep (p : List Bool × List Bool) : List Bool × List Bool :=
  bif p.1.isEmpty then p else (p.1.tail, false :: p.2)

private theorem dimLength (u : List Bool) : (dimCodec.encode u).length = 4 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons _ u ih =>
    simp only [Codec.list_encode_cons, Codec.bool_encode, List.length_cons, bitPair_length,
      List.length_nil, ih]
    omega

private theorem dimStep_run (u a : List Bool) :
    dimStep^[u.length] (u, a) = ([], List.replicate u.length false ++ a) := by
  induction u generalizing a with
  | nil => simp
  | cons b u ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change dimStep^[u.length] (u, false :: a) = _
    rw [ih]
    simp [List.replicate_succ']

/-- Convert a raw unary word to a Boolean list in the canonical list codec. -/
theorem poly_unaryBoolList :
    PolyComputable Codec.bits (Codec.list Codec.bool) (fun u => List.replicate u.length false) := by
  have step : PolyComputable dimensionState dimensionState dimStep :=
    cond (bits_isEmpty.comp fst) id ((bits_tail.comp fst).pair
      (list_cons.comp ((const false).pair snd)))
  let Φ (s : List Bool × List Bool) := s.1.length + s.2.length
  have lengthEq (s : List Bool × List Bool) :
      (dimensionState.encode s).length = 2 * s.1.length + 4 * s.2.length + 2 := by
    rw [Codec.prod_encode_length, Codec.bits_encode, dimLength]
    omega
  have lp (s : List Bool × List Bool) : Φ (dimStep s) ≤ Φ s := by
    rcases s with ⟨_ | ⟨b, u⟩, a⟩
    · exact le_rfl
    · change u.length + (a.length + 1) ≤ (u.length + 1) + a.length
      omega
  have run : PolyComputable dimensionState dimensionState
      (fun s => ([], List.replicate s.1.length false ++ s.2)) := by
    apply step.iterate_fixed_of_potential X (4 * X + 2) Φ lp
    · intro s
      rw [lengthEq]
      simp only [eval_add, eval_mul, eval_X, eval_ofNat, Φ]
      omega
    · intro s
      rw [lengthEq]
      dsimp only [Φ]
      omega
    · intro s
      refine ⟨s.1.length, ?_, dimStep_run s.1 s.2, rfl⟩
      rw [eval_X, lengthEq]
      omega
  exact (snd.comp (run.comp (id.pair (const [])))).congr fun u => by simp

private abbrev gaussTapeCodec := Codec.list (Codec.nat.prod Codec.nat)
private abbrev projectedBMCodec := (Codec.bits.prod gaussTapeCodec).prod dimCodec

private def projectedBM (p : (List Bool × List (ℕ × ℕ)) × List Bool) : List ℚ :=
  (bmVectorRat p.1.1.length p.1.2 p.2).map (signedDyadic (bmPrecision p.1.1.length))

private theorem poly_projectedBM :
    PolyComputable projectedBMCodec (Codec.list citedCodec) projectedBM := by
  let roundItem := Codec.bits.prod (Codec.nat.prod citedCodec)
  let roundList := Codec.bits.prod (Codec.list citedCodec)
  have rd : PolyComputable roundItem citedCodec (fun p => signedDyadic p.1.length p.2.2) := by
    obtain ⟨r, hr, er⟩ := poly_signedDyadic
    refine ⟨fun u => r (bitPair (bitFst u) (bitSnd (bitSnd u))),
      PolyBit.comp hr (PolyBit.pair PolyBit.fst (PolyBit.comp PolyBit.snd PolyBit.snd)), ?_⟩
    intro p
    simp only [roundItem, Codec.prod_encode, bitFst_bitPair, bitSnd_bitPair]
    exact er (p.1, p.2.2)
  have roundVec : PolyComputable roundList (Codec.list citedCodec)
      (fun p => p.2.map (signedDyadic p.1.length)) := by
    refine (list_mapWithIndex rd).congr fun p => ?_
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [List.getElem_mapIdx]
  have inputPrecision : PolyComputable projectedBMCodec Codec.bits (fun p => p.1.1) := fst.comp fst
  have outputPrecision : PolyComputable projectedBMCodec Codec.bits
      (fun p => List.replicate (bmPrecision p.1.1.length) true) :=
    (poly_precisionWord 3 1).comp inputPrecision
  obtain ⟨precision, hPrecision, ePrecision⟩ := outputPrecision
  obtain ⟨vec, hVec, eVec⟩ := poly_bmVectorRat
  obtain ⟨round, hRound, eRound⟩ := roundVec
  refine ⟨fun u => round (bitPair (precision u) (vec u)),
    PolyBit.comp hRound (PolyBit.pair hPrecision hVec), ?_⟩
  intro p
  have hv : vec (projectedBMCodec.encode p) =
      citedCodec.list.encode (bmVectorRat p.1.1.length p.1.2 p.2) := eVec p
  change round (bitPair (precision (projectedBMCodec.encode p)) (vec (projectedBMCodec.encode p))) = _
  rw [ePrecision, hv]
  have he := eRound (List.replicate (bmPrecision p.1.1.length) true, bmVectorRat p.1.1.length p.1.2 p.2)
  simpa only [roundList, Codec.prod_encode, List.length_replicate, projectedBM] using he

private def tapeList {n q : ℕ} (t : GaussTape n q) : List (ℕ × ℕ) :=
  List.ofFn fun j => ((t j).1.val, (t j).2.val)

private theorem projectedBM_eq (w : List Bool) (n : ℕ) (t : GaussTape n w.length) :
    projectedBM ((w, tapeList t), List.replicate n false) = List.ofFn (bmAtQ n w.length t) := by
  have hc := bmVectorRat_cast w.length n t
  have injectiveCast : Function.Injective (fun x : ℚ => (x : ℝ)) := Rat.cast_injective
  have exactVec : bmVectorRat w.length (tapeList t) (List.replicate n false) =
      List.ofFn (fun i : Fin n =>
        let pair := t (KSFinite.pairIdx n i)
        bmCoordinateRat w.length (decide (i.val % 2 ≠ 0)) (pair.1.val, pair.2.val)) := by
    apply (List.map_injective_iff.mpr injectiveCast)
    rw [List.map_ofFn]
    rw [show (bmVectorRat w.length (tapeList t) (List.replicate n false)).map
        (fun x : ℚ => (x : ℝ)) = List.ofFn (fun i => finiteBMApprox w.length n t i) from hc]
    simp only [finiteBMApprox_coordinate]
    rfl
  change (bmVectorRat w.length (tapeList t) (List.replicate n false)).map
    (signedDyadic (bmPrecision w.length)) = _
  simp only [exactVec, List.map_ofFn]
  rfl

/-- Exact uniform bit clause for any of the three Box–Muller evaluators. -/
theorem poly_bmAtQ (q : ℕ → ℕ) {qword : List Bool → List Bool} (hw : PolyBit qword)
    (hlen : ∀ n, (qword (unary n)).length = q n) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (t : GaussTape n (q n)),
      f (bitPair (unary n) (encNatPairs t)) = encQVec (bmAtQ n (q n) t) := by
  obtain ⟨dimension, hDimension, eDimension⟩ := poly_unaryBoolList
  obtain ⟨run, hRun, eRun⟩ := poly_projectedBM
  refine ⟨fun u => run (bitPair (bitPair (qword (bitFst u)) (bitSnd u)) (dimension (bitFst u))),
    PolyBit.comp hRun (PolyBit.pair (PolyBit.pair (PolyBit.comp hw PolyBit.fst) PolyBit.snd)
      (PolyBit.comp hDimension PolyBit.fst)), ?_⟩
  intro n t
  simp only [bitFst_bitPair, bitSnd_bitPair]
  have hd := eDimension (unary n)
  have hn : (unary n).length = n := by simp [unary]
  simp only [Codec.bits_encode, hn] at hd
  let w := qword (unary n)
  let t' := tapeList t
  have he := eRun ((w, t'), List.replicate n false)
  simp only [Codec.prod_encode, Codec.bits_encode] at he
  rw [hd]
  change run (bitPair (bitPair w (gaussTapeCodec.encode t')) (dimCodec.encode (List.replicate n false))) = _
  rw [he]
  change _ = KST81.encList citedCodec.encode (List.ofFn (bmAtQ n (q n) t))
  rw [← KST81.listEncode_eq_encList citedCodec]
  have hVec (k : ℕ) (hk : w.length = k) (tape : GaussTape n k) :
      projectedBM ((w, tapeList tape), List.replicate n false) = List.ofFn (bmAtQ n k tape) := by
    subst k
    exact projectedBM_eq w n tape
  rw [hVec (q n) (hlen n) t]

end PurePrivacy1694.PolyEval
