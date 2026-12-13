module

public import ListDecoding.ProgramBounds

/-!
# Finite-bit composition of the main and precise programs

The accepted branch keeps the same dimension, moment order, and failure parameter.
Its record count goes down, and rational preprocessing grows the encoding polynomially.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

def PreciseMachineInput (C_RIP c_RIP C : ℚ) (x : Input) : Prop :=
  ∃ (p : Parameters) (n d T : ℕ) (X : QData n d),
    p.Valid n d 1 ∧ BlockShape p n T ∧ PreciseSamples C_RIP c_RIP C p n d T ∧
      x = mkInput p T X

def PreciseGuarantee (C_RIP c_RIP C : ℚ) (A : Program) : Prop :=
  ∀ (p : Parameters) (n d T : ℕ), p.Valid n d 1 → BlockShape p n T →
    PrivateLists (fun X : QData n d => lawOf A (mkInput p T X)) d p.ε (162 / (p.α : ℝ)) ∧
    ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
      PreciseSamples C_RIP c_RIP C p n d T →
      InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ →
      (lawOf A (mkInput p T X)).toOuterMeasure
        {L | ¬ Hits L μ (91 * errorFactor p.model p.t p.α)} ≤ ENNReal.ofReal p.β

@[simp] theorem inputBitBudget_mkInput (K a b : ℕ) {n d : ℕ} (p : Parameters)
    (T : ℕ) (X : QData n d) :
    inputBitBudget K a b (mkInput p T X) = bitBound K a b n d p.t p.β
      (encInput (mkInput p T X)).length := by
  simp only [inputBitBudget, mkInput, List.length_ofFn]

private theorem inputBitBudget_header {K a b : ℕ} (hK : 0 < K) (ha : 0 < a)
    {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) (hp : p.Valid n d 2) :
    d ≤ inputBitBudget K a b (mkInput p T X) ∧
    p.t ≤ inputBitBudget K a b (mkInput p T X) := by
  rw [inputBitBudget_mkInput]
  let H := n + d ^ p.t + 1
  have hH : 2 ≤ H := by unfold H; have := hp.1; omega
  have hExp : p.t ≤ a * p.t := Nat.le_mul_of_pos_left _ ha
  have hBase : H ^ (a * p.t) ≤ bitBound K a b n d p.t p.β
      (encInput (mkInput p T X)).length := by
    unfold bitBound
    refine ((Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ ?_)).trans
      (Nat.le_mul_of_pos_right _ ?_) <;> positivity
  constructor
  · have ht : 0 < p.t := by have := hp.2.2.1; omega
    have hExp' : 0 < a * p.t := Nat.mul_pos ha ht
    have hd : d ≤ d ^ p.t := Nat.le_self_pow (Nat.ne_of_gt ht) d
    have hh : d ^ p.t ≤ H := by unfold H; omega
    exact hd.trans (hh.trans ((Nat.le_self_pow (Nat.ne_of_gt hExp') H).trans hBase))
  · have ht : p.t ≤ 2 ^ p.t := (Nat.lt_two_pow_self : p.t < 2 ^ p.t).le
    exact ht.trans ((Nat.pow_le_pow_left hH _).trans
      ((Nat.pow_le_pow_right (by omega) hExp).trans hBase))

private theorem inputRecords_length_le_word (x : Input) : (inputRecords x).length ≤
    (encInput x).length := by
  rcases x with ⟨d, strong, t, k, α, ε, β, R, X⟩
  have h := length_le_length_encList (encList encRat) X
  change X.length ≤ (encInput (d, strong, t, k, α, ε, β, R, X)).length
  have hEnc : encInput = encPair encNat (encPair encBool (encPair encNat (encPair encNat
      (encPair encRat (encPair encRat (encPair encRat (encPair encRat
        (encList (encList encRat))))))))) := rfl
  simp only [hEnc, length_encPair]
  omega

private theorem prepareMainInput_budget (K a b : ℕ) :
    ∃ K' b' : ℕ, K ≤ K' ∧ b ≤ b' ∧
      ∀ (x : Input) (T : ℕ), T ≤ (inputRecords x).length →
        inputBitBudget K a b (prepareMainInput x T) ≤ inputBitBudget K' a b' x := by
  obtain ⟨C, D, hLength⟩ := prepareMainInput_polyTime.polyBounded_length.exists_le
  let J := C * 3 ^ D + 1
  refine ⟨K * J ^ b, b * (D + 1), Nat.le_mul_of_pos_right _ (by unfold J; positivity),
    Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  intro x T hT
  let ell := (encInput x).length
  have hTbits : (encNat T).length ≤ ell :=
    (length_encNat_le_self T).trans (hT.trans (inputRecords_length_le_word x))
  have hPair : (encPair encInput encNat (x,T)).length + 1 ≤ 3 * (ell + 1) := by
    simp only [length_encPair]
    change (encNat T).length ≤ ell at hTbits
    dsimp only [ell] at hTbits ⊢
    omega
  have hL : (encInput (prepareMainInput x T)).length + 1 ≤ J * (ell + 1) ^ (D + 1) := by
    have h := (hLength (x, T)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hPair D))
    have hpow : (ell + 1) ^ D ≤ (ell + 1) ^ (D + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hone : 1 ≤ (ell + 1) ^ (D + 1) := Nat.one_le_pow _ _ (Nat.succ_pos ell)
    calc
      _ ≤ C * (3 * (ell + 1)) ^ D + 1 := Nat.add_le_add_right h _
      _ ≤ C * 3 ^ D * (ell + 1) ^ (D + 1) + (ell + 1) ^ (D + 1) := by
        rw [mul_pow, ← Nat.mul_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hpow) hone
      _ = _ := by unfold J; ring
  rcases x with ⟨d, strong, t, k, α, ε, β, R, X⟩
  have hRecords : (((X.take (T * (X.length / T))).map (List.map (· / 2))).length) ≤
      X.length := by simp
  simp only [inputBitBudget, prepareMainInput, bitBound]
  have hSize := Nat.pow_le_pow_left hL b
  have hBeta : (⌈(1 : ℚ) / β⌉₊ + 1) ^ b ≤ (⌈(1 : ℚ) / β⌉₊ + 1) ^ (b * (D + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  calc
    _ ≤ K * (X.length + d ^ t + 1) ^ (a * t) *
        (J * (ell + 1) ^ (D + 1)) ^ b * (⌈(1 : ℚ) / β⌉₊ + 1) ^ (b * (D + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left K
        (Nat.pow_le_pow_left (by omega) _)) hSize) hBeta
    _ = _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (D + 1) b]
      unfold ell
      ring

/-- A source-sized pad still suffices for the exact call made by the accepted main gate. -/
theorem mainRuntime_of_padded_precise {C_RIP c_RIP C : ℚ} {A : Program}
    (A_pad : ℕ → Program) (Kgate K a b : ℕ) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (hCoin : ∀ x, PreciseMachineInput C_RIP c_RIP C x →
      A.coinCount x ≤ inputBitBudget K a b x)
    (hAgree : ∀ x, PreciseMachineInput C_RIP c_RIP C x → ∀ tape : List Bool,
      tape.length = A.coinCount x → ∀ pad, inputBitBudget K a b x ≤ pad →
        (A_pad pad).run (encInput x) tape = A.run (encInput x) tape)
    (hPoly : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) =>
      (A_pad p.1).run p.2.1 p.2.2) encPaddedMainRun encOutput)
    (hGate : ∀ (p : Parameters) (n d : ℕ) (X : QData n d), p.Valid n d 2 →
      mainSampleGate Kgate p n d = true →
      PreciseMachineInput C_RIP c_RIP C (rationalMainCall C p X)) :
    MainRuntime (rationalMainProgram A Kgate C) := by
  obtain ⟨K', b', hKK', hbb', hPrep⟩ := prepareMainInput_budget K a b
  have hK' := hK.trans_le hKK'
  have hb' := hb.trans_le hbb'
  let B_pad (pad : ℕ) : Program :=
    ⟨runPaddedMainWrapper A_pad Kgate C pad, (rationalMainProgram A Kgate C).coinCount⟩
  have hBranch {n d : ℕ} (p : Parameters) (X : QData n d) :
      chosenBlock (chooseMainBlock Kgate C) (mkInput p 0 X) =
        chooseMainBlock Kgate C p n d := by
    simp only [chosenBlock, inputParameters_mkInput, inputRecords_mkInput]
    rfl
  have hCall {n d : ℕ} (p : Parameters) (X : QData n d) (hp : p.Valid n d 2)
      (hg : mainSampleGate Kgate p n d = true) :
      ∃ T : ℕ, chooseMainBlock Kgate C p n d = some T ∧
        PreciseMachineInput C_RIP c_RIP C (prepareMainInput (mkInput p 0 X) T) ∧
        inputBitBudget K a b (prepareMainInput (mkInput p 0 X) T) ≤
          inputBitBudget K' a b' (mkInput p 0 X) := by
    let T := rationalMainBlockCount C p n d
    have heq : prepareMainInput (mkInput p 0 X) T = rationalMainCall C p X :=
      prepareMainInput_mkInput p X T
    have hr := hGate p n d X hp hg
    refine ⟨T, by simp [chooseMainBlock, hg, T], heq ▸ hr, hPrep _ _ ?_⟩
    rw [inputRecords_mkInput]
    obtain ⟨p', m, d', B, Y, hm, hShape, _, he⟩ := hr
    have hTB : T = B := congrArg (fun x : Input => x.2.2.2.1) he
    have hnm : T * (n / T) = m := by
      simpa [rationalMainCall, T, inputRecords_mkInput] using congrArg
        (fun x => (inputRecords x).length) he
    exact hTB.le.trans ((Nat.le_of_dvd hm.1 hShape.2.1).trans (hnm ▸ truncation_le n T))
  apply runsWithin_of_padded_program B_pad K' a b' hK' ha hb' ?_ ?_ ?_
    (runPaddedMainWrapper_polyTime A_pad Kgate C hPoly)
  · rintro x ⟨p, n, d, X, hp, rfl⟩
    exact hp.2.1
  · rintro x ⟨p, n, d, X, hp, rfl⟩
    change (match chosenBlock (chooseMainBlock Kgate C) (mkInput p 0 X) with
      | none => 0
      | some T => A.coinCount (prepareMainInput (mkInput p 0 X) T)) ≤ _
    rw [hBranch]
    by_cases hg : mainSampleGate Kgate p n d = true
    · obtain ⟨T, hT, hAdm, hBound⟩ := hCall p X hp hg
      rw [hT]
      exact (hCoin _ hAdm).trans hBound
    · simp [chooseMainBlock, hg]
  · rintro x ⟨p, n, d, X, hp, rfl⟩ tape htape pad hPad
    let x := mkInput p 0 X
    obtain ⟨hd, ht⟩ := inputBitBudget_header hK' ha p 0 X hp
    change runPaddedMainWrapper A_pad Kgate C pad (encInput x) tape =
      (rationalMainProgram A Kgate C).run (encInput x) tape
    rw [runPaddedMainWrapper_eq_encInput A_pad Kgate C x tape (hd.trans hPad) (ht.trans hPad)]
    change runMainWrapper (A_pad pad) (chooseMainBlock Kgate C) (encInput x) tape =
      runMainWrapper A (chooseMainBlock Kgate C) (encInput x) tape
    unfold runMainWrapper
    simp only [decodeInput_encInput, hBranch, x]
    by_cases hg : mainSampleGate Kgate p n d = true
    · obtain ⟨T, hT, hAdm, hBound⟩ := hCall p X hp hg
      rw [hT]
      have hcoin : tape.length = A.coinCount (prepareMainInput x T) := by
        simpa only [x, rationalMainProgram, mainWrapper, hBranch, hT] using htape
      exact congrArg doubleOutput (hAgree _ hAdm tape hcoin pad (hBound.trans hPad))
    · simp [chooseMainBlock, hg]

/-- The statistical guarantee and finite-bit implementation of the precise stage imply both
rational main theorems with their frozen thresholds and error constants. -/
theorem mainTheorems_of_padded_precise {C_RIP c_RIP C : ℚ} {A : Program}
    (hCRIP : 0 < C_RIP) (hcRIP : 0 < c_RIP) (hC : 0 < C)
    (hStat : PreciseGuarantee C_RIP c_RIP C A)
    (A_pad : ℕ → Program) (K a b : ℕ) (hK : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (hCoin : ∀ x, PreciseMachineInput C_RIP c_RIP C x →
      A.coinCount x ≤ inputBitBudget K a b x)
    (hAgree : ∀ x, PreciseMachineInput C_RIP c_RIP C x → ∀ tape : List Bool,
      tape.length = A.coinCount x → ∀ pad, inputBitBudget K a b x ≤ pad →
        (A_pad pad).run (encInput x) tape = A.run (encInput x) tape)
    (hPoly : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) =>
      (A_pad p.1).run p.2.1 p.2.2) encPaddedMainRun encOutput) :
    Theorem11_6 ∧ Theorem11_7 := by
  obtain ⟨gate, hgate, hCalls, hStats⟩ :=
    exists_rationalMainLaw_spec C_RIP c_RIP C A hCRIP.le hcRIP hC.le hStat
  have hRun := mainRuntime_of_padded_precise A_pad gate K a b hK ha hb hCoin hAgree hPoly
    (fun p n d X hp hg => by
      obtain ⟨p', n', T, X', hV, hB, hS, hE⟩ := hCalls p n d X hp hg
      exact ⟨p', n', d, T, X', hV, hB, hS, hE⟩)
  have hResult (model : Model) : MainTheorem model := by
    have hgateQ : (0 : ℚ) < gate := by exact_mod_cast (show 0 < gate by exact_mod_cast
      (show (0 : ℝ) < gate by linarith))
    refine ⟨1600 * (gate : ℚ), rationalMainProgram A gate C, by positivity, hRun, ?_⟩
    intro p n d hmodel hp
    subst model
    simp only [rationalMainProgram_law]
    simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using hStats p n d hp
  exact ⟨hResult .additive, hResult .strong⟩

end ListDecoding
