module

public import ListDecoding.PreciseScheduleRuntime
public import ListDecoding.FiniteSketchCompileRuntime
public import ListDecoding.FiniteProjectionRuntime
public import ListDecoding.FiniteStagesRuntime
public import ListDecoding.FiniteCertificateFieldsRuntime

/-! Projection of the actual finite configuration, with each enumeration charged to its public pad. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 3000000

namespace ListDecoding.PaddedPreciseInput

variable {B : PreciseBackend} {K a b : ℕ}

private theorem certificateGramScale_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.certificate.momentGramScale)
      (enc B K a b) encRat := by
  let E := enc B K a b
  have ht := t_polyTime (B := B) hK ha hb
  have hd := d_polyTime (B := B) hK ha hb
  have ha' := alpha_polyTime (B := B) (K := K) (a := a) (b := b)
  have unaryRat {f : PaddedPreciseInput B K a b → ℕ}
      (hf : ComputableInPolyTime f E encUnary) :
      ComputableInPolyTime (fun x => (f x : ℚ)) E encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hf)
  have hHalf := (ComputableInPolyTime.unary_div_const 2).comp ht
  have hCeil := ComputableInPolyTime.rat_natCast.comp
    (natCeil_polyTime' (ComputableInPolyTime.rat_inv.comp ha'))
  have hScale := ComputableInPolyTime.ite additive_polyTime
    (ComputableInPolyTime.const (encOut := encRat) 1) hCeil
  exact (ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_pow' (unaryRat (ComputableInPolyTime.unary_add' hd ht)) hHalf)
      (ComputableInPolyTime.rat_pow' (unaryRat ht) hHalf)) hScale).of_enc_eq fun x => by
    by_cases hm : x.parameters.model = .additive <;>
      simp only [cfg_eq, chooseFiniteParameters, Function.comp_apply, decide_eq_true_eq,
        hm, ite_true, ite_false, Nat.cast_one]

/-- The actual guarded projection has a polynomial-time compiler on the padded precise header
with its separate first-stage tape. -/
theorem finiteProjectionColumns_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b × List Bool =>
      finiteProjectionColumns B.sample B.count B.solve x.1.cfg x.1.d x.1.records x.2)
      (encPair (enc B K a b) encBits) (encOption encOutput) := by
  let _ : Finite B.S := B.stateS
  let _ : Finite B.CS := B.stateCS
  let P := PaddedPreciseInput B K a b
  let A := P × List Bool
  let E := enc B K a b
  let encA := encPair E encBits
  let left := ComputableInPolyTime.fst E encBits
  let hd := d_polyTime (B := B) hK ha hb
  let h := scoreReaders (B := B) hK ha hb
  let c (x : A) := x.1.cfg
  let d (x : A) := x.1.d
  let X (x : A) := x.1.records
  have hshape (x : A) : (c x).score.dimension = (c x).signsSide ^ 2 := rfl
  let signs (x : A) := x.2.take (finiteSignBudget (c x) (d x))
  let suffix (x : A) := x.2.drop (finiteSignBudget (c x) (d x))
  let Z (x : A) := MaxCut.signZ (c x).signsSide
    (MaxCut.signsOf ((c x).signsSide ^ 2) (d x) (signs x))
  let bits := ComputableInPolyTime.snd E encBits
  have hSignBudget := finiteSignBudget_polyTime (c := c) (d := d) (h.side.comp left) (hd.comp left)
  have hSigns : ComputableInPolyTime signs encA encBits :=
    ComputableInPolyTime.bitsTakeWithInput bits hSignBudget
  have hSuffix : ComputableInPolyTime suffix encA encBits :=
    ComputableInPolyTime.bitsDropWithInput bits hSignBudget
  let Zread (x : A) := signMapPackedRead (c x).signsSide (d x) (signs x)
  have hRead := signMapPackedRead_polyTime (h.side.comp left) (hd.comp left) hSigns
  have hZ (x : A) (r : Fin (c x).score.dimension) (i j : ℕ) :
      Zread x r i j = finiteSketchMapRead (c x) (d x) (hshape x) (Z x) r i j :=
    signMapPackedRead_eq (c x) (d x) (signs x) (hshape x) r i j
  have hBnd (x : A) : max (c x).certificate.degree (c x).certificate.layout.order ≤ x.1.enumerationPad ∧
      ((c x).certificate.layout.size + 1) ^ (c x).certificate.degree ≤ x.1.enumerationPad ∧
      ((c x).certificate.layout.dimension + 1) ^ (c x).certificate.layout.order ≤ x.1.enumerationPad ∧
      (2 * (c x).certificate.layout.dimension) ^ (c x).certificate.layout.order ≤ x.1.enumerationPad :=
    x.1.enumerateLayout_bounds hK ha hb (c x).certificate.layout rfl le_rfl le_rfl
  let hn := n_polyTime (B := B) (K := K) (a := a) (b := b)
  let ht := t_polyTime (B := B) hK ha hb
  let ha' := alpha_polyTime (B := B) (K := K) (a := a) (b := b)
  let hR := radius_polyTime (B := B) (K := K) (a := a) (b := b)
  let hAdd := additive_polyTime (B := B) (K := K) (a := a) (b := b)
  have hFar : ComputableInPolyTime (fun x : P => x.cfg.Rbar) E encRat :=
    finiteFarBound_polyTime ht hR hn
  have hDegree : ComputableInPolyTime (fun x : P => x.cfg.certificate.degree) E encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const B.constants.degreeMultiplier) ht
  have hIn := inlierCount_polyTime ha' hn (fun x => x.valid.2.2.2.2.2.1)
  have hIn' : ComputableInPolyTime (fun x : P => x.cfg.certificate.inliers) E encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hIn)
  have hCov : ComputableInPolyTime (fun x : P => x.cfg.certificate.covarianceUpper) E encRat :=
    finiteCovarianceBound_polyTime hAdd ht ha'
  have hMoment : ComputableInPolyTime (fun x : P => x.cfg.certificate.momentUpper) E encRat :=
    finiteModelMomentPower_polyTime hAdd ht ha'
  have hLayout : ComputableInPolyTime (fun x : P => x.cfg.certificate.layout.size) E encUnary :=
    RawCertificate.layoutSize_polyTime enumerationPad_polyTime hn hd ht
      (fun x => (Nat.div_le_self _ _).trans ((le_max_right _ _).trans (hBnd (x, [])).1))
      (fun x => (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (hBnd (x, [])).2.2.1)
  have hRadius : ComputableInPolyTime (fun x : P => x.cfg.certificate.momentRadius) E encRat :=
    finiteCertificateMomentRadius_polyTime (T := fun x : P => x.blocks) (ell := fun x : P => x.bits)
      B.constants hAdd ht ha' hR hn hd hLayout
  have hSketch : ComputableInPolyTime (fun x : A =>
      List.ofFn (finiteSketchWithMap B.sample B.count B.solve (c x) (d x) (X x) (suffix x) (hshape x) (Z x)))
      encA (encList encRat) :=
    finiteSketchWithMap_polyTime B.sample B.count B.solverClock_pos B.solverMachine
      (c := c) (d := d) (X := X) (hscore := hshape) (Z := Z) (Zread := Zread)
      (enumerationPad_polyTime.comp left) (h.dim.comp left) (hn.comp left) (hd.comp left)
      (ht.comp left) (hDegree.comp left) (fun x => (hBnd x).1) (fun x => (hBnd x).2.1)
      (fun x => (hBnd x).2.2.1) (fun x => (hBnd x).2.2.2) hRead hZ
      (h.offset.comp left) (hd.comp left) (records_polyTime.comp left) (hFar.comp left) (hIn'.comp left)
      (hR.comp left) (h.tolerance.comp left) (h.slack.comp left) (hRadius.comp left)
      (hMoment.comp left) ((certificateGramScale_polyTime hK ha hb).comp left) (hCov.comp left)
      (h.levels.comp left) (h.epsilon.comp left) (fun x => x.1.scoreEpsilon_valid)
      (h.radius.comp left) (h.tolerance.comp left) (h.slack.comp left)
      (scoreInverseBound_polyTime.comp left) (fun x => x.1.scoreInverseBound_spec)
      (h.pad.comp left) (h.calls.comp left) (h.count.comp left) hSuffix
  have hBound : ComputableInPolyTime (fun x : P => x.cfg.recoveryBound) E encRat :=
    ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.rat_pow' hR (ComputableInPolyTime.const 2))
  have hRankBin := finiteSketchRank_binary_polyTime hAdd ht ha'
  have hRank : ComputableInPolyTime (fun x : P => min x.cfg.rank x.d) E encUnary :=
    (ComputableInPolyTime.binary_min_unary' hd hRankBin).of_enc_eq fun x =>
      congrArg encUnary (min_comm x.cfg.rank x.d)
  have hP := finiteProjection_polyTime_of_sketch B.sample B.count B.solverClock_pos B.solverMachine
    (c := c) (d := d) (X := X) (hscore := hshape) (hd.comp left) (h.side.comp left)
    bits (hBound.comp left) (h.tolerance.comp left) (hRank.comp left) hSketch
  refine hP.of_enc_eq fun x => ?_
  unfold finiteProjectionColumns
  rw [dite_eq_left (hshape x)]

end ListDecoding.PaddedPreciseInput
