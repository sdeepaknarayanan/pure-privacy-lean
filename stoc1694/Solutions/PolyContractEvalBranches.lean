import Solutions.PolyContractEvalCoins
import Solutions.PolyEvalPublicMix
import Solutions.PolyEvalExtensionCoin

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PurePrivacy1694.PolyEval

open KSA37 KST81 PolyComputable PolyRational

variable {d γ ε : ℝ}

private def branchSlope (pub : A37Public d γ ε) : ℕ :=
  Nat.ceil (pub.prm.bσ + 2 * pub.prm.ξ)

private def branchMagnitude (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  branchSlope pub * n + branchSlope pub

private theorem branchMagnitude_bound (pub : A37Public d γ ε) (n : ℕ) :
    |(pub.prm.bσ : ℝ) * (n : ℝ) + 2 * (pub.prm.ξ : ℝ)| ≤ branchMagnitude pub n := by
  have hq := Nat.le_ceil (pub.prm.bσ + 2 * pub.prm.ξ)
  have h : (pub.prm.bσ : ℝ) + 2 * (pub.prm.ξ : ℝ) ≤ (branchSlope pub : ℝ) := by
    exact_mod_cast hq
  have hσ : 0 ≤ (pub.prm.bσ : ℝ) := by exact_mod_cast pub.prm.bσ_nonneg
  have hξ : 0 ≤ (pub.prm.ξ : ℝ) := by exact_mod_cast pub.prm.ξ_pos.le
  rw [abs_of_nonneg (by positivity)]
  simp only [branchMagnitude, Nat.cast_add, Nat.cast_mul]
  have h₁ := mul_le_mul_of_nonneg_right
    (show (pub.prm.bσ : ℝ) ≤ (branchSlope pub : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) n)
  linarith

private def branchData (pub : A37Public d γ ε) (b n : ℕ) : ℕ × ℕ × ℚ :=
  publicCoinData (unary b) (branchMagnitude pub n) n
    pub.prm.εa pub.prm.εp pub.prm.bσ pub.prm.ξ

/-- The rational extension numerator on the public parameters at size `n`. -/
def contractNumV (pub : A37Public d γ ε) (b n : ℕ) (t : ℚ) : ℕ :=
  extensionNum (unary b) (branchData pub b n).2.2 pub.prm.s t

/-- The rational inner-repair numerator on the public parameters at size `n`. -/
def contractNumL (pub : A37Public d γ ε) (b n : ℕ) : ℕ := (branchData pub b n).1

/-- The rational reference numerator on the public parameters at size `n`. -/
def contractNumR (pub : A37Public d γ ε) (b n : ℕ) : ℕ := (branchData pub b n).2.1

section Accuracy

variable (pub : A37Public d γ ε) (b n : ℕ) {Tp : Type}
  (lowerV lowerW : KSMain.Graph n → ℚ)
  (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ)

private theorem branchData_spec :
    let I := inputsAt pub n lowerV lowerW field
    let out := branchData pub b n
    |dyadicProb b out.1 - I.lamIn| ≤ 1 / (2 : ℝ) ^ b ∧
    |dyadicProb b out.2.1 - I.rhoComp| ≤ 1 / (2 : ℝ) ^ b ∧
    |(out.2.2 : ℝ) - I.R2| ≤ 1 / (2 : ℝ) ^ (b + 2) := by
  let I := inputsAt pub n lowerV lowerW field
  have ha : 0 ≤ I.εa := by
    change (0 : ℝ) ≤ (pub.prm.εa : ℝ)
    exact_mod_cast pub.prm.εa_pos.le
  have hap : I.εa ≤ I.εp := by
    change (pub.prm.εa : ℝ) ≤ (pub.prm.εp : ℝ)
    exact_mod_cast pub.prm.εa_le_εp
  have hp : I.εp ≤ 1 := by
    change (pub.prm.εp : ℝ) ≤ 1
    have hs : 0 ≤ (pub.prm.s : ℝ) := by exact_mod_cast pub.prm.s_pos.le
    have hsum : (pub.prm.εp : ℝ) + (pub.prm.s : ℝ) = (pub.prm.εbar : ℝ) := by
      exact_mod_cast pub.prm.εp_add_s
    have hcap : (pub.prm.εbar : ℝ) ≤ 1 := by exact_mod_cast pub.prm.εbar_le_one
    linarith
  have hb : |I.bσ * (n : ℝ) + 2 * I.ξ| ≤ branchMagnitude pub n :=
    branchMagnitude_bound pub n
  simpa only [branchData, unary, List.length_replicate] using
    publicCoinData_spec I (unary b) (branchMagnitude pub n)
      pub.prm.εa pub.prm.εp pub.prm.bσ pub.prm.ξ rfl rfl rfl rfl ha (hap.trans hp) hp hb

/-- The extension field of `FiniteSpec` for the public part of `inputsAt`. -/
theorem contractNumV_spec :
    let I := inputsAt pub n lowerV lowerW field
    ∀ t : ℚ, 0 ≤ t →
      |dyadicProb b (contractNumV pub b n t) - weight I.R2 I.s t| ≤ 1 / (2 : ℝ) ^ b := by
  let I := inputsAt pub n lowerV lowerW field
  have hR := (branchData_spec pub b n lowerV lowerW field).2.2
  have h := extensionNum_spec I (unary b) (branchData pub b n).2.2 pub.prm.s rfl
    (by simpa only [unary, List.length_replicate] using hR)
  simpa only [contractNumV, unary, List.length_replicate] using h

/-- The inner-repair field of `FiniteSpec` for the public part of `inputsAt`. -/
theorem contractNumL_spec :
    |dyadicProb b (contractNumL pub b n) - (inputsAt pub n lowerV lowerW field).lamIn| ≤
      1 / (2 : ℝ) ^ b := (branchData_spec pub b n lowerV lowerW field).1

/-- The reference field of `FiniteSpec` for the public part of `inputsAt`. -/
theorem contractNumR_spec :
    |dyadicProb b (contractNumR pub b n) - (inputsAt pub n lowerV lowerW field).rhoComp| ≤
      1 / (2 : ℝ) ^ b := (branchData_spec pub b n lowerV lowerW field).2.1

end Accuracy

theorem contractNumV_le (pub : A37Public d γ ε) (b n : ℕ) (t : ℚ) :
    contractNumV pub b n t ≤ 2 ^ b := by
  unfold contractNumV extensionNum
  have h := nearCoinNum_le (unary b)
    (extensionCenter ((branchData pub b n).2.2, clippedExp
      ((unary b).length + (citedCodec.encode (branchData pub b n).2.2).length + 2)
      (-(pub.prm.s * t))))
  simpa only [unary, List.length_replicate] using h

theorem contractNumL_le (pub : A37Public d γ ε) (b n : ℕ) :
    contractNumL pub b n ≤ 2 ^ b := by
  unfold contractNumL branchData publicCoinData
  have h := nearCoinNum_le (unary b)
    (mixPublic ((unary b).length + 2) (branchMagnitude pub n) n
      pub.prm.εa pub.prm.εp pub.prm.bσ pub.prm.ξ).1
  simpa only [unary, List.length_replicate] using h

theorem contractNumR_le (pub : A37Public d γ ε) (b n : ℕ) :
    contractNumR pub b n ≤ 2 ^ b := by
  unfold contractNumR branchData publicCoinData
  have h := nearCoinNum_le (unary b)
    (referenceCenter (mixPublic ((unary b).length + 2) (branchMagnitude pub n) n
      pub.prm.εa pub.prm.εp pub.prm.bσ pub.prm.ξ).2)
  simpa only [unary, List.length_replicate] using h

private abbrev dataCodec := Codec.nat.prod (Codec.nat.prod citedCodec)
private abbrev publicArgsCodec :=
  citedCodec.prod (citedCodec.prod (citedCodec.prod citedCodec))

private theorem poly_branchData (pub : A37Public d γ ε) {b : ℕ → ℕ} (hb : UnaryCost b) :
    PolyComputable Codec.bits dataCodec (fun w => branchData pub (b w.length) w.length) := by
  obtain ⟨B, hB, eB⟩ := poly_unaryCost hb
  obtain ⟨M, hM, eM⟩ := poly_precisionWord (branchSlope pub) (branchSlope pub)
  obtain ⟨D, hD, eD⟩ := poly_publicCoinData
  let params := publicArgsCodec.encode (pub.prm.εa, pub.prm.εp, pub.prm.bσ, pub.prm.ξ)
  refine ⟨fun w => D (bitPair (B w) (bitPair (M w) (bitPair w params))),
    PolyBit.comp hD (PolyBit.pair hB (PolyBit.pair hM
      (PolyBit.pair PolyBit.id (PolyBit.const params)))), ?_⟩
  intro w
  change D (bitPair (B w) (bitPair (M w) (bitPair w params))) =
    dataCodec.encode (branchData pub (b w.length) w.length)
  rw [show B w = unary (b w.length) from eB w,
    show M w = unary (branchMagnitude pub w.length) from eM w]
  have he := eD (unary (b w.length), unary (branchMagnitude pub w.length), w,
    pub.prm.εa, pub.prm.εp, pub.prm.bσ, pub.prm.ξ)
  change D (bitPair (unary (b w.length))
    (bitPair (unary (branchMagnitude pub w.length)) (bitPair w params))) = _ at he
  simpa only [dataCodec, branchData, unary, List.length_replicate] using he

/-- The exact uniform bit witness of the extension field in `RatEvaluators.Computable`. -/
theorem poly_contractNumV_field (pub : A37Public d γ ε) (bV : ℕ → ℕ)
    (hV : UnaryCost bV) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (t : ℚ),
      f (bitPair (unary n) (Cited.encRat t)) = Codec.nat.encode (contractNumV pub (bV n) n t) := by
  obtain ⟨W, hW, eW⟩ := poly_unaryCost hV
  obtain ⟨R, hR, eR⟩ := poly_branchData pub hV
  obtain ⟨N, hN, eN⟩ := poly_extensionNum
  let rate := citedCodec.encode pub.prm.s
  have bound : PolyBit (fun w => bitSnd (bitSnd (R (bitFst w)))) :=
    PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd (PolyBit.comp hR PolyBit.fst))
  refine ⟨fun w => N (bitPair (W (bitFst w))
    (bitPair (bitSnd (bitSnd (R (bitFst w)))) (bitPair rate (bitSnd w)))),
    PolyBit.comp hN (PolyBit.pair (PolyBit.comp hW PolyBit.fst)
      (PolyBit.pair bound (PolyBit.pair (PolyBit.const rate) PolyBit.snd))), ?_⟩
  intro n t
  have hw : W (unary n) = unary (bV n) := by simpa only [Codec.bits_encode, unary, List.length_replicate] using eW (unary n)
  have hr : R (unary n) = dataCodec.encode (branchData pub (bV n) n) := by
    simpa only [Codec.bits_encode, unary, List.length_replicate] using eR (unary n)
  simp only [bitFst_bitPair, bitSnd_bitPair, hw, hr, dataCodec, Codec.prod_encode]
  exact eN (unary (bV n), (branchData pub (bV n) n).2.2, pub.prm.s, t)

/-- The exact suffix of the constants field after the reference scale. -/
theorem poly_contractCoinSuffix (pub : A37Public d γ ε) (bL bR : ℕ → ℕ)
    (hL : UnaryCost bL) (hR : UnaryCost bR) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n, f (unary n) =
      bitPair (Codec.nat.encode (contractNumL pub (bL n) n))
        (Codec.nat.encode (contractNumR pub (bR n) n)) := by
  obtain ⟨L, hL, eL⟩ := poly_branchData pub hL
  obtain ⟨R, hR, eR⟩ := poly_branchData pub hR
  refine ⟨fun w => bitPair (bitFst (L w)) (bitFst (bitSnd (R w))),
    PolyBit.pair (PolyBit.comp PolyBit.fst hL)
      (PolyBit.comp PolyBit.fst (PolyBit.comp PolyBit.snd hR)), ?_⟩
  intro n
  have hl : L (unary n) = dataCodec.encode (branchData pub (bL n) n) := by
    simpa only [Codec.bits_encode, unary, List.length_replicate] using eL (unary n)
  have hr : R (unary n) = dataCodec.encode (branchData pub (bR n) n) := by
    simpa only [Codec.bits_encode, unary, List.length_replicate] using eR (unary n)
  simp only [hl, hr, dataCodec, Codec.prod_encode, bitFst_bitPair, bitSnd_bitPair,
    contractNumL, contractNumR]

end PurePrivacy1694.PolyEval
