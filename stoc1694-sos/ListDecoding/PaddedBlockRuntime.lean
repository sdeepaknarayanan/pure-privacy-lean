module

public import ListDecoding.PreciseFieldBounds
public import ListDecoding.FiniteTailFieldsRuntime
public import ListDecoding.BlockDecoderRuntime

/-! Public fields and exact deterministic block callbacks on the padded precise domain. -/

@[expose] public section

namespace ListDecoding.PaddedPreciseInput

open Turing.MultiTapeTM ListDecoding.RawCertificate

set_option maxHeartbeats 3000000

variable {B : PreciseBackend} {K a b : ℕ}

private theorem unaryRat {A : Type} {encA : A ↪ List Bool} {n : A → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun a => (n a : ℚ)) encA encRat :=
  ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)

theorem chosenTailFields (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    FiniteTailRuntimeFields (enc B K a b) cfg :=
  chooseFiniteTailRuntimeFields B.constants valid blockShape additive_polyTime (t_polyTime hK ha hb) alpha_polyTime epsilon_polyTime beta_polyTime
    radius_polyTime (inverseBeta_polyTime hK ha hb) n_polyTime (d_polyTime hK ha hb)
      (chosenPadding_polyTime hK ha hb)

theorem blockLayout_bounds (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : PaddedPreciseInput B K a b) :
    max x.cfg.block.degree x.cfg.block.layout.order ≤ x.enumerationPad ∧
    (x.cfg.block.layout.size + 1) ^ x.cfg.block.degree ≤ x.enumerationPad ∧
    (x.cfg.block.layout.dimension + 1) ^ x.cfg.block.layout.order ≤ x.enumerationPad ∧
    (2 * x.cfg.block.layout.dimension) ^ x.cfg.block.layout.order ≤ x.enumerationPad :=
  x.enumerateLayout_bounds hK ha hb x.cfg.block.layout rfl (Nat.div_le_self _ _) (min_le_right _ _)

/-- Fields used by the block solver beyond the common aggregation and schedule readers. -/
structure BlockReaders (B : PreciseBackend) (K a b : ℕ) : Prop where
  records : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.block.layout.records) (enc B K a b) encUnary
  dimension : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.block.layout.dimension) (enc B K a b) encUnary
  order : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.block.layout.order) (enc B K a b) encUnary
  degree : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.block.degree) (enc B K a b) encUnary
  inliers : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.block.inliers) (enc B K a b) encNat
  momentUpper : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.block.momentUpper) (enc B K a b) encRat
  momentGramScale : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.block.momentGramScale) (enc B K a b) encRat
  momentRadius : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.block.momentRadius) (enc B K a b) encRat
  threshold : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.threshold) (enc B K a b) encRat
  accuracy : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.radialAccuracy) (enc B K a b) encRat

theorem chosenBlockReaders (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    BlockReaders B K a b := by
  let E := enc B K a b
  let P := PaddedPreciseInput B K a b
  have ht : ComputableInPolyTime (fun x : P => x.cfg.block.layout.order) E encUnary :=
    t_polyTime hK ha hb
  have hm : ComputableInPolyTime (fun x : P => x.cfg.block.layout.records) E encUnary :=
    ComputableInPolyTime.unary_div' n_polyTime (blocks_polyTime hK ha hb)
  have hTail := chosenTailFields (B := B) hK ha hb
  have hq : ComputableInPolyTime (fun x : P => x.cfg.block.layout.dimension) E encUnary :=
    hTail.dimension
  have hD : ComputableInPolyTime (fun x : P => x.cfg.block.degree) E encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const B.constants.degreeMultiplier) ht
  have hQuart : ComputableInPolyTime (fun x : P => x.parameters.α / 4) E encRat :=
    alpha_polyTime.rat_div' (ComputableInPolyTime.const 4)
  have hI : ComputableInPolyTime (fun x : P => x.cfg.block.inliers) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp (inlierCount_polyTime hQuart hm (fun x => by
      have h := x.valid.2.2.2.2.2.1
      change x.parameters.α / 4 ≤ 1
      linarith only [h]))
  let const (r : ℚ) : ComputableInPolyTime (fun _ : P => r) E encRat := ComputableInPolyTime.const r
  have hPower := finiteModelMomentPower_polyTime additive_polyTime ht alpha_polyTime
  have hM : ComputableInPolyTime (fun x : P => x.cfg.block.momentUpper) E encRat :=
    ((const 3).rat_mul' ((const 2).rat_pow' ht)).rat_mul' hPower
  have hHalf := (ComputableInPolyTime.unary_div_const 2).comp ht
  have hS : ComputableInPolyTime (fun x : P => x.cfg.block.layout.size) E encUnary :=
    layoutSize_polyTime enumerationPad_polyTime hm hq ht
      (fun x => (Nat.div_le_self _ _).trans ((le_max_right _ _).trans (blockLayout_bounds hK ha hb x).1))
      (fun x => (Nat.pow_le_pow_right (by positivity) (Nat.div_le_self _ _)).trans
        (blockLayout_bounds hK ha hb x).2.2.1)
  have hG : ComputableInPolyTime (fun x : P => x.cfg.block.momentGramScale) E encRat :=
    hM.rat_mul' ((unaryRat (ComputableInPolyTime.unary_add' hq ht)).rat_pow' hHalf)
  have hR := (const 1).rat_add' (unaryRat hm) |>.rat_add' (hTail.radiusBar.rat_pow' (ComputableInPolyTime.const 2))
  have hF : ComputableInPolyTime (fun x : P => x.cfg.block.momentRadius) E encRat :=
    (((unaryRat (ComputableInPolyTime.unary_add' hS (ComputableInPolyTime.const 1))).rat_mul' hR).rat_pow'
        ((ComputableInPolyTime.unary_div_const 2).comp hD)).rat_add' (const 1)
  have hThreshold := finiteThreshold_polyTime (d := d) (T := blocks) (ell := bits) B.constants
    additive_polyTime ht alpha_polyTime radius_polyTime n_polyTime
  have hAcc : ComputableInPolyTime (fun x : P => x.cfg.radialAccuracy) E encRat :=
    finiteRadialAccuracy_polyTime (p := fun x : P => x.parameters) (d := fun x => x.d)
      (T := fun x => x.blocks) (ell := fun x => x.bits) B.constants n_polyTime
  exact ⟨hm, hq, ht, hD, hI, hM, hG, hF, hThreshold, hAcc⟩

/-- On its own tape slice and projected rows, the native callback returns the exact finite block list. -/
theorem finiteBlockDecoder_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime
      (fun p : (PaddedPreciseInput B K a b × List Bool) × (ℕ × Output) =>
        finiteBlockDecoder B.solve p.1.1.cfg p.1.2 p.2.1 p.2.2)
      (encPair (encPair (enc B K a b) encBits) (encPair encUnary encOutput)) encOutput := by
  let P := PaddedPreciseInput B K a b
  let E := enc B K a b
  let S := (P × List Bool) × (ℕ × Output)
  let code := encPair (encPair E encBits) (encPair encUnary encOutput)
  let orig := (ComputableInPolyTime.fst E encBits).comp (ComputableInPolyTime.fst (encPair E encBits) (encPair encUnary encOutput))
  let tape := (ComputableInPolyTime.snd E encBits).comp (ComputableInPolyTime.fst (encPair E encBits) (encPair encUnary encOutput))
  let blockIndex := (ComputableInPolyTime.fst encUnary encOutput).comp
    (ComputableInPolyTime.snd (encPair E encBits) (encPair encUnary encOutput))
  let rows := (ComputableInPolyTime.snd encUnary encOutput).comp
    (ComputableInPolyTime.snd (encPair E encBits) (encPair encUnary encOutput))
  let c (p : S) := p.1.1.cfg
  have hTail := chosenTailFields (B := B) hK ha hb
  have h := chosenBlockReaders (B := B) hK ha hb
  have hDraw : ComputableInPolyTime (fun p : S => blockDrawBudget (c p)) code encUnary :=
    (ComputableInPolyTime.unary_mul' hTail.slots hTail.candidateWidth).comp orig
  have hTape := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput tape (ComputableInPolyTime.unary_mul' blockIndex hDraw)) hDraw
  have hRead : ComputableInPolyTime (fun p : (S × ℕ) × ℕ => (p.1.1.2.2.getD p.1.2 []).getD p.2 0)
      (encPair (encPair code encUnary) encUnary) encRat := by
    let first := ComputableInPolyTime.fst (encPair code encUnary) encUnary
    let i := (ComputableInPolyTime.snd code encUnary).comp first
    let j := ComputableInPolyTime.snd (encPair code encUnary) encUnary
    exact ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (rows.comp ((ComputableInPolyTime.fst code encUnary).comp first)) i []) j 0
  exact runBlockDecoder_polyTime (p := fun p : S => (c p).block)
    (X := fun x j k => (x.2.2.getD j []).getD k 0) B.solverClock_pos B.solverMachine
    (enumerationPad_polyTime.comp orig) (h.records.comp orig) (h.dimension.comp orig)
    (h.order.comp orig) (h.degree.comp orig) (h.inliers.comp orig) (hTail.radiusBar.comp orig)
    (h.momentUpper.comp orig) (h.momentGramScale.comp orig) (h.momentRadius.comp orig)
    (h.threshold.comp orig) (hTail.bound.comp orig) (h.accuracy.comp orig)
    (hTail.slots.comp orig) (hTail.candidateWidth.comp orig) hTape hRead
    (fun p => (le_max_left _ _).trans (blockLayout_bounds hK ha hb p.1.1).1)
    (fun p => (blockLayout_bounds hK ha hb p.1.1).2.1)
    (fun p => (le_max_right _ _).trans (blockLayout_bounds hK ha hb p.1.1).1)
    (fun p => (blockLayout_bounds hK ha hb p.1.1).2.2.1)
    (fun p => (blockLayout_bounds hK ha hb p.1.1).2.2.2)

end ListDecoding.PaddedPreciseInput
