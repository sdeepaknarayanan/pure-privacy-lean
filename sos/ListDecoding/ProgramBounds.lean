module

public import ListDecoding.InputPadCodec

/-!
# Transferring a polynomial padded execution to the fixed bit bound
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

def inputBitBudget (K a b : ℕ) (x : Input) : ℕ :=
  let (d, _, t, _, _, _, β, _, X) := x
  bitBound K a b X.length d t β (encInput x).length

theorem inputBitBudget_mono {K a b K' a' b' : ℕ}
    (hK : K ≤ K') (ha : a ≤ a') (hb : b ≤ b') (x : Input) :
    inputBitBudget K a b x ≤ inputBitBudget K' a' b' x := by
  rcases x with ⟨d, strong, t, k, α, ε, β, R, X⟩
  unfold inputBitBudget bitBound
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right t ha)))
    (Nat.pow_le_pow_right (Nat.succ_pos _) hb)) (Nat.pow_le_pow_right (Nat.succ_pos _) hb)

theorem inputBitBudget_le_pad (K a b : ℕ) (x : Input) (hd : 0 < x.1) :
    inputBitBudget K a b x ≤ 2 ^ inputPadExponent K a b x (encInput x).length := by
  rcases x with ⟨d, strong, t, k, α, ε, β, R, X⟩
  exact publicPad_dominates_bound hd β

theorem pad_le_inputBitBudget (K a b : ℕ) (x : Input) (hd : 0 < x.1) :
    2 ^ inputPadExponent K a b x (encInput x).length ≤
      inputBitBudget (2 * (K + 1) * 2 ^ (2 * b)) (4 * a) b x := by
  rcases x with ⟨d, strong, t, k, α, ε, β, R, X⟩
  exact publicPad_within_bound hd β

theorem inputLength_le_bitBudget {K a b : ℕ} (hK : 0 < K) (hb : 0 < b) (x : Input) :
    (encInput x).length + 1 ≤ inputBitBudget K a b x := by
  rcases x with ⟨d, strong, t, k, α, ε, β, R, X⟩
  unfold inputBitBudget bitBound
  refine (Nat.le_self_pow (n := b) (by omega) _).trans ?_
  exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hK (Nat.pow_pos (Nat.succ_pos _)))).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))

/-- The polynomial compiler may reject undersized pads. On admitted canonical inputs the
coinciding program inherits uniform bit time, space and coin bounds. -/
theorem runsWithin_of_padded_program {A : Program} {valid : Input → Prop}
    (A_pad : ℕ → Program) (K a b : ℕ) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (hDim : ∀ x, valid x → 0 < x.1)
    (hCoin : ∀ x, valid x → A.coinCount x ≤ inputBitBudget K a b x)
    (hAgree : ∀ x, valid x → ∀ tape : List Bool, tape.length = A.coinCount x →
      ∀ pad, inputBitBudget K a b x ≤ pad →
        (A_pad pad).run (encInput x) tape = A.run (encInput x) tape)
    (hPoly : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) =>
      (A_pad p.1).run p.2.1 p.2.2) encPaddedMainRun encOutput) :
    ∃ K' a' b' : ℕ, 0 < K' ∧ 0 < a' ∧ 0 < b' ∧
      RunsWithin A valid (inputBitBudget K' a' b') := by
  let encPairBits := encPair encBits encBits
  let e (w : List Bool × List Bool) := wordPadExponent K a b w.1
  have he : ComputableInPolyTime e encPairBits encNat :=
    (wordPadExponent_polyTime K a b).comp (by unfold encPairBits; fun_prop)
  have hf : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ =>
      (A_pad p.2).run p.1.1 p.1.2) (encPair encPairBits encUnary) encOutput :=
    hPoly.comp (g := fun p : (List Bool × List Bool) × ℕ => (p.2, p.1))
      (by unfold encPaddedMainRun encPairBits; fun_prop)
  obtain ⟨C, D, hD, c, hm, _⟩ := exists_computableInO_binaryPad hf he
  obtain ⟨k, S, hS, M, hM⟩ := hm
  let J := 2 * (K + 1) * 2 ^ (2 * b)
  let Q := c * (C * 3 ^ D + 1) * J ^ (2 * D)
  have hA : a ≤ 4 * a * (2 * D) := (show a ≤ 4 * a by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  have hB : b ≤ b * (2 * D) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨K + Q, 4 * a * (2 * D), b * (2 * D), by omega, by positivity, by positivity, ?_⟩
  have hcoinBound (x : Input) (hx : valid x) : A.coinCount x ≤
      inputBitBudget (K + Q) (4 * a * (2 * D)) (b * (2 * D)) x :=
    (hCoin x hx).trans (inputBitBudget_mono (Nat.le_add_right _ _) hA hB x)
  refine ⟨hcoinBound, k, S, hS, M, ?_⟩
  intro z
  let x := z.val.1
  let w := (encInput x, z.val.2)
  let P := 2 ^ e w
  let B := inputBitBudget J (4 * a) b x
  have hx : valid x := z.property.1
  have hP : inputBitBudget K a b x ≤ P := by
    simpa only [P, e, w, wordPadExponent_encInput] using inputBitBudget_le_pad K a b x (hDim x hx)
  have hBP : P ≤ B := by
    simpa only [P, e, w, wordPadExponent_encInput, B, J] using
      pad_le_inputBitBudget K a b x (hDim x hx)
  have hLen := (inputLength_le_bitBudget hK hb x).trans hP
  have hTape := (hCoin x hx).trans hP
  have hword : (encPairBits w).length + 1 ≤ 3 * P := by
    simp only [encPairBits, w, length_encPair, encBits_apply, z.property.2]
    change A.coinCount z.val.1 ≤ P at hTape
    omega
  have hPow := Nat.pow_le_pow_left (show P * ((encPairBits w).length + 1) ≤ 3 * B ^ 2 by
    calc
      _ ≤ B * (3 * B) := Nat.mul_le_mul hBP (hword.trans (Nat.mul_le_mul_left _ hBP))
      _ = _ := by ring) D
  have hSize : c * (C * (P * ((encPairBits w).length + 1)) ^ D + 1) ≤
      inputBitBudget (K + Q) (4 * a * (2 * D)) (b * (2 * D)) x := by
    have hBpos : 0 < B := (Nat.two_pow_pos _).trans_le hBP
    have hBD : 1 ≤ (B ^ 2) ^ D := Nat.one_le_pow _ _ (Nat.pow_pos hBpos)
    have hstep : C * (3 * B ^ 2) ^ D + 1 ≤ (C * 3 ^ D + 1) * (B ^ 2) ^ D := by
      rw [mul_pow, Nat.add_mul, Nat.one_mul, Nat.mul_assoc C]
      exact Nat.add_le_add_left hBD _
    calc
      _ ≤ c * (C * (3 * B ^ 2) ^ D + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hPow) _)
      _ ≤ c * ((C * 3 ^ D + 1) * (B ^ 2) ^ D) := Nat.mul_le_mul_left _ hstep
      _ = inputBitBudget Q (4 * a * (2 * D)) (b * (2 * D)) x := by
        rcases x with ⟨d, strong, t, k, α, ε, β, R, X⟩
        simp only [B, Q, inputBitBudget, bitBound, mul_pow, ← pow_mul]
        rw [show 4 * a * t * 2 * D = (4 * a * (2 * D)) * t by ring]
        ring
      _ ≤ _ := inputBitBudget_mono (Nat.le_add_left _ _) le_rfl le_rfl _
  have h := hM w
  have hEq := hAgree x hx z.val.2 z.property.2 P hP
  dsimp only at h
  change M.ComputesInTimeAndSpace
    (((Function.Embedding.subtype _).trans (encPair encInput encBits)) z)
    (encOutput (A.run (encInput z.val.1) z.val.2))
    (inputBitBudget (K + Q) (4 * a * (2 * D)) (b * (2 * D)) z.val.1)
    (inputBitBudget (K + Q) (4 * a * (2 * D)) (b * (2 * D)) z.val.1)
  rw [← hEq]
  exact ⟨h.1, h.2.1.mono hSize, h.2.2.mono hSize⟩

end ListDecoding
