module

public import ListDecoding.PaddedPreciseHeaders
public import ListDecoding.RawSelectionRuntime
public import ListDecoding.ScorePublicRuntime

/-! Unary bounds used to enumerate the moment systems and read the tape schedules. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding.PaddedPreciseInput

variable {B : PreciseBackend} {K a b : ℕ}

def enumerationPad (x : PaddedPreciseInput B K a b) : ℕ :=
  (x.pad + 1) ^ (5 * B.constants.degreeMultiplier + 3) *
    (B.constants.degreeMultiplier + 1)

theorem enumerationPad_polyTime :
    ComputableInPolyTime (enumerationPad (B := B) (K := K) (a := a) (b := b))
      (enc B K a b) encUnary :=
  ComputableInPolyTime.unary_mul'
    ((ComputableInPolyTime.unary_pow (5 * B.constants.degreeMultiplier + 3)).comp
      (ComputableInPolyTime.unary_add' pad_polyTime (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.const (B.constants.degreeMultiplier + 1))

theorem enumerateLayout_bounds (x : PaddedPreciseInput B K a b)
    (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (layout : RawCertificate.Layout) (ho : layout.order = x.parameters.t)
    (hn : layout.records ≤ x.n) (hd : layout.dimension ≤ x.d) :
    max x.cfg.certificate.degree layout.order ≤ x.enumerationPad ∧
    (layout.size + 1) ^ x.cfg.certificate.degree ≤ x.enumerationPad ∧
    (layout.dimension + 1) ^ layout.order ≤ x.enumerationPad ∧
    (2 * layout.dimension) ^ layout.order ≤ x.enumerationPad := by
  let H := x.n + x.d ^ x.parameters.t + 1
  let D := B.constants.degreeMultiplier
  have ht : 0 < x.parameters.t := by have := x.valid.2.2.1; omega
  have hH : 2 ≤ H := by have := x.valid.1; unfold H; omega
  have hPow : H ^ x.parameters.t ≤ x.pad := by
    have h := x.workSize_le_pad hK ha hb
    change H ^ x.parameters.t * (x.bits + 1) * (⌈1 / x.parameters.β⌉₊ + 1) ≤ x.pad at h
    exact ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans h
  obtain ⟨_, hl⟩ := blockLayout_size_bound layout x.n x.d x.valid.1 x.valid.2.1
    (ho ▸ x.valid.2.2.1) hn hd
  have hSize : layout.size + 1 ≤ H ^ 5 := by
    simpa only [blockPublicBase, ho, H] using hl
  have hDim : x.d ≤ H := by
    have h := Nat.le_self_pow (Nat.ne_of_gt ht) x.d
    unfold H
    omega
  have hPad (i : ℕ) (hi : i ≤ 5 * D + 3) :
      (H ^ x.parameters.t) ^ i ≤ (x.pad + 1) ^ (5 * D + 3) :=
    (Nat.pow_le_pow_left (hPow.trans (Nat.le_succ _)) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hi)
  have hlead (i : ℕ) (hi : i ≤ 5 * D + 3) : (H ^ x.parameters.t) ^ i ≤ x.enumerationPad :=
    (hPad _ hi).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hBoth : layout.dimension + 1 ≤ H ^ 2 ∧ 2 * layout.dimension ≤ H ^ 2 := by
    have hh := hd.trans hDim
    rw [pow_two]
    exact ⟨(show layout.dimension + 1 ≤ 2 * H by omega).trans (Nat.mul_le_mul_right _ hH),
      (Nat.mul_le_mul_left _ hh).trans (Nat.mul_le_mul_right _ hH)⟩
  have hD : x.cfg.certificate.degree = D * x.parameters.t := rfl
  rw [hD, ho]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hT := (x.fields_le_pad hK ha hb).2.2.1
    have hP : x.parameters.t ≤ (x.pad + 1) ^ (5 * D + 3) :=
      hT.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _))
    unfold enumerationPad
    apply max_le
    · exact (Nat.mul_le_mul (Nat.le_succ D) hP).trans_eq (Nat.mul_comm _ _)
    · exact hP.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · refine (Nat.pow_le_pow_left hSize _).trans ?_
    rw [← pow_mul, show 5 * (D * x.parameters.t) = x.parameters.t * (5 * D) by ring, pow_mul]
    exact hlead _ (by omega)
  · exact (Nat.pow_le_pow_left hBoth.1 _).trans
      (by rw [← pow_mul, Nat.mul_comm 2, pow_mul]; exact hlead _ (by omega))
  · exact (Nat.pow_le_pow_left hBoth.2 _).trans
      (by rw [← pow_mul, Nat.mul_comm 2, pow_mul]; exact hlead _ (by omega))

theorem chosenPadding_le_coins (x : PaddedPreciseInput B K a b) :
    x.cfg.scoreDrawWidth ≤ x.tape.length := by
  rw [x.property.2.1]
  change _ ≤ finiteStageBudget x.cfg x.n x.d x.blocks x.parameters.β
  unfold finiteStageBudget projectionDrawBudget
  omega

theorem chosenPadding_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.scoreDrawWidth)
      (enc B K a b) encUnary := by
  let C := B.constants
  have hd := ComputableInPolyTime.unary_to_binary.comp (d_polyTime (B := B) hK ha hb)
  have ht := t_polyTime (B := B) hK ha hb
  have hn := ComputableInPolyTime.unary_to_binary.comp (n_polyTime (B := B) (K := K) (a := a) (b := b))
  have hL := ComputableInPolyTime.unary_to_binary.comp
    (bits_polyTime (B := B) (K := K) (a := a) (b := b))
  have hV := ComputableInPolyTime.unary_to_binary.comp (inverseBeta_polyTime (B := B) hK ha hb)
  let u (z : ℕ) : ComputableInPolyTime (fun _ : PaddedPreciseInput B K a b => z) (enc B K a b) encUnary :=
    ComputableInPolyTime.const z
  let v (z : ℕ) : ComputableInPolyTime (fun _ : PaddedPreciseInput B K a b => z) (enc B K a b) encNat :=
    ComputableInPolyTime.const z
  have hCore := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' hn (ComputableInPolyTime.binary_pow' hd ht)) (v 1)
  have hCoreP := ComputableInPolyTime.binary_pow' hCore
    (ComputableInPolyTime.unary_mul' (u C.paddingExponent) ht)
  have hL' := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.binary_add' hL (v 1))
    (u C.paddingExponent)
  have hV' := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.binary_add' hV (v 1))
    (u C.paddingExponent)
  have hWidth := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' (v C.paddingConstant) hCoreP) hL') hV'
  exact ComputableInPolyTime.binary_to_unary_bounded hWidth
    (ComputableInPolyTime.length_bits.comp tape_polyTime) chosenPadding_le_coins

end ListDecoding.PaddedPreciseInput
