import Solutions.PolyEvalMixture
import Solutions.PolyEvalExpCost

set_option autoImplicit false
set_option maxHeartbeats 600000

/-! Evaluation of the public repair and reference mixture probabilities. -/

namespace PurePrivacy1694.PolyEval

open KSA37 PolyComputable PolyRational

/-- Inputs hold estimates of the scaled tolerance, two privacy exponentials and
the envelope constant, together with the positive repair rate. -/
abbrev MixInputs := ℚ × ℚ × ℚ × ℚ × ℚ

/-- A stable implementation of the quotient of (A.51) and the outer terms of (A.55).
The outputs hold the repair probability, the numerator of the uniform component,
and the outer domination constant. -/
def mixTerms (v : MixInputs) : ℚ × ℚ × ℚ :=
  let H := clipUnit v.1
  let A := max 1 (min 4 v.2.1)
  let P := max v.2.2.2.2 (v.2.2.1 - 1)
  let K := max 1 v.2.2.2.1
  let X := (1 + A) * H
  let lam := X / (P + X)
  let outB := lam + (1 - lam) * H
  (lam, outB, (1 - lam) * K + outB)

private abbrev mixCodec :=
  citedCodec.prod (citedCodec.prod (citedCodec.prod (citedCodec.prod citedCodec)))

private abbrev termsCodec := citedCodec.prod (citedCodec.prod citedCodec)

private theorem poly_maxRat : PolyComputable (citedCodec.prod citedCodec) citedCodec
    (fun p => max p.1 p.2) :=
  (cond poly_rat_le snd fst).congr fun p => by by_cases h : p.1 ≤ p.2 <;> simp [h, max_def]

private abbrev paramsCodec :=
  citedCodec.prod (citedCodec.prod (citedCodec.prod citedCodec))

private def mixParams (v : MixInputs) : ℚ × ℚ × ℚ × ℚ :=
  (clipUnit v.1, max 1 (min 4 v.2.1), max v.2.2.2.2 (v.2.2.1 - 1), max 1 v.2.2.2.1)

private theorem poly_mixH : PolyComputable mixCodec citedCodec (fun v => clipUnit v.1) :=
  poly_clipUnit.comp fst

private theorem poly_mixA : PolyComputable mixCodec citedCodec (fun v => max 1 (min 4 v.2.1)) :=
  (poly_ratClamp 1 4).comp (fst.comp snd)

private theorem poly_mixP :
    PolyComputable mixCodec citedCodec (fun v => max v.2.2.2.2 (v.2.2.1 - 1)) := by
  obtain ⟨M, hM, eM⟩ := poly_maxRat
  obtain ⟨S, hS, eS⟩ := poly_rat_sub
  have rate : PolyBit (fun w => bitSnd (bitSnd (bitSnd (bitSnd w)))) :=
    PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd PolyBit.snd))
  have estimate : PolyBit (fun w => bitFst (bitSnd (bitSnd w))) :=
    PolyBit.comp PolyBit.fst (PolyBit.comp PolyBit.snd PolyBit.snd)
  refine ⟨fun w => M (bitPair (bitSnd (bitSnd (bitSnd (bitSnd w))))
      (S (bitPair (bitFst (bitSnd (bitSnd w))) (citedCodec.encode 1)))),
    PolyBit.comp hM (PolyBit.pair rate
      (PolyBit.comp hS (PolyBit.pair estimate (PolyBit.const _)))), ?_⟩
  rintro ⟨h, a, p, k, ε⟩
  simp only [mixCodec, Codec.prod_encode, bitFst_bitPair, bitSnd_bitPair]
  have hsub := eS (p, 1)
  change S (bitPair (citedCodec.encode p) (citedCodec.encode 1)) = citedCodec.encode (p - 1)
    at hsub
  rw [hsub]
  exact eM (ε, p - 1)

private theorem poly_mixK : PolyComputable mixCodec citedCodec (fun v => max 1 v.2.2.2.1) := by
  obtain ⟨M, hM, eM⟩ := poly_maxRat
  have estimate : PolyBit (fun w => bitFst (bitSnd (bitSnd (bitSnd w)))) :=
    PolyBit.comp PolyBit.fst (PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd PolyBit.snd))
  refine ⟨fun w => M (bitPair (citedCodec.encode 1) (bitFst (bitSnd (bitSnd (bitSnd w))))),
    PolyBit.comp hM (PolyBit.pair (PolyBit.const _) estimate), ?_⟩
  rintro ⟨h, a, p, k, ε⟩
  simpa only [mixCodec, Codec.prod_encode, bitFst_bitPair, bitSnd_bitPair] using eM (1, k)

private theorem poly_mixParams : PolyComputable mixCodec paramsCodec mixParams :=
  (poly_mixH.pair (poly_mixA.pair (poly_mixP.pair poly_mixK))).congr (fun _ => rfl)

private def mixRepair (v : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let X := (1 + v.2.1) * v.1
  (X / (v.2.2.1 + X), v.1, v.2.2.2)

private theorem poly_mixRepair : PolyComputable paramsCodec termsCodec mixRepair := by
  have one : PolyComputable paramsCodec citedCodec (fun _ => (1 : ℚ)) := const 1
  have H : PolyComputable paramsCodec citedCodec Prod.fst := fst
  have A : PolyComputable paramsCodec citedCodec (fun v => v.2.1) := fst.comp snd
  have P : PolyComputable paramsCodec citedCodec (fun v => v.2.2.1) := fst.comp (snd.comp snd)
  have K : PolyComputable paramsCodec citedCodec (fun v => v.2.2.2) := snd.comp (snd.comp snd)
  have ap := poly_rat_add.comp (one.pair A)
  have X := poly_rat_mul.comp (ap.pair H)
  have den := poly_rat_add.comp (P.pair X)
  have lam := poly_rat_div.comp (X.pair den)
  exact (lam.pair (H.pair K)).congr (fun _ => rfl)

private def mixOuter (v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let lam := v.1
  let rest := 1 - lam
  let b := lam + rest * v.2.1
  (lam, b, rest * v.2.2 + b)

private theorem poly_mixOuter : PolyComputable termsCodec termsCodec mixOuter := by
  have one : PolyComputable termsCodec citedCodec (fun _ => (1 : ℚ)) := const 1
  have lam : PolyComputable termsCodec citedCodec Prod.fst := fst
  have H : PolyComputable termsCodec citedCodec (fun v => v.2.1) := fst.comp snd
  have K : PolyComputable termsCodec citedCodec (fun v => v.2.2) := snd.comp snd
  have rest := poly_rat_sub.comp (one.pair lam)
  have scaledH := poly_rat_mul.comp (rest.pair H)
  have scaledK := poly_rat_mul.comp (rest.pair K)
  have uniformNumerator := poly_rat_add.comp (lam.pair scaledH)
  have envelope := poly_rat_add.comp (scaledK.pair uniformNumerator)
  exact (lam.pair (uniformNumerator.pair envelope)).congr (fun _ => rfl)

/-- All arithmetic after the elementary evaluations is polynomial bit work. -/
theorem poly_mixTerms : PolyComputable mixCodec termsCodec mixTerms :=
  (poly_mixOuter.comp (poly_mixRepair.comp poly_mixParams)).congr (fun _ => rfl)

private theorem clamp_error {a b x y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    |max a (min b x) - y| ≤ |x - y| := by
  have hmin : |min b x - y| ≤ |x - y| := by
    simpa only [min_eq_right hb, sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
      abs_min_sub_min_le_max b x b y
  have hmax : |max a (min b x) - y| ≤ |min b x - y| := by
    simpa only [max_eq_right ha, sub_self, abs_zero, max_eq_right (abs_nonneg (min b x - y))] using
      abs_max_sub_max_le_max a (min b x) a y
  exact hmax.trans hmin

private theorem lowerClamp_error {a x y : ℝ} (ha : a ≤ y) : |max a x - y| ≤ |x - y| := by
  simpa only [max_eq_right ha, sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
    abs_max_sub_max_le_max a x a y

/-- Accuracy of the three public mixture terms. A propagated budget controls
the repair weight, the outer numerator and the outer domination constant. -/
theorem mixTerms_error {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp) (v : MixInputs)
    (hεa0 : 0 ≤ I.εa) (hεa1 : I.εa ≤ 1) (hεp : (v.2.2.2.2 : ℝ) = I.εp)
    (ηH ηA ηP ηK : ℝ)
    (hh : |(v.1 : ℝ) - (2 : ℝ) ^ n * A37Inputs.tauIn n| ≤ ηH)
    (ha : |(v.2.1 : ℝ) - Real.exp I.εa| ≤ ηA)
    (hp : |(v.2.2.1 : ℝ) - Real.exp I.εp| ≤ ηP)
    (hk : |(v.2.2.2.1 : ℝ) - I.Kn| ≤ ηK) :
    let er := (2 * (5 * ηH + ηA) + ηP) / I.εp
    let B := KSCompare.outerB (2 ^ n) I.lamIn (A37Inputs.tauIn n)
    let out := mixTerms v
    |(out.1 : ℝ) - I.lamIn| ≤ er ∧
    |(out.2.1 : ℝ) - B| ≤ er + ηH ∧
    |(out.2.2 : ℝ) - I.R2| ≤ I.Kn * er + ηK + (er + ηH) ∧
    1 ≤ (out.2.2 : ℝ) := by
  dsimp only
  let H := (2 : ℝ) ^ n * A37Inputs.tauIn n
  let A := Real.exp I.εa
  let P := Real.exp I.εp - 1
  let K := I.Kn
  let h : ℝ := clipUnit v.1
  let a : ℝ := max 1 (min 4 (v.2.1 : ℝ))
  let p : ℝ := max I.εp ((v.2.2.1 : ℝ) - 1)
  let k : ℝ := max 1 (v.2.2.2.1 : ℝ)
  let x := (1 + a) * h
  let X := (1 + A) * H
  let lam := x / (p + x)
  let B := I.lamIn + (1 - I.lamIn) * H
  let b := lam + (1 - lam) * h
  let r := (1 - lam) * k + b
  let er := (2 * (5 * ηH + ηA) + ηP) / I.εp
  have hH : H ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by unfold H A37Inputs.tauIn; positivity, ?_⟩
    have he : A37Inputs.tauIn n ≤ (1 / 2 : ℝ) ^ n := by
      unfold A37Inputs.tauIn
      calc
        _ ≤ Real.exp (n * (-1)) :=
          Real.exp_monotone (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        _ = (Real.exp (-1)) ^ n := Real.exp_nat_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_neg_one_lt_half.le _
    calc
      H ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hA : A ∈ Set.Icc (1 : ℝ) 4 := by
    refine ⟨Real.one_le_exp hεa0, ?_⟩
    exact (Real.exp_monotone hεa1).trans (Real.exp_one_lt_three.le.trans (by norm_num))
  have hP : I.εp ≤ P := by
    have := Real.add_one_le_exp I.εp
    dsimp [P]
    linarith
  have hK : 1 ≤ K := by
    have he : 0 ≤ I.bσ * (n : ℝ) + 2 * I.ξ := by
      have := I.bσ_nonneg
      have := I.ξ_nonneg
      positivity
    dsimp [K, A37Inputs.Kn]
    linarith [Real.one_le_exp he]
  have dh : |h - H| ≤ ηH := (clipUnit_error _ hH).trans hh
  have da : |a - A| ≤ ηA := (clamp_error hA.1 hA.2).trans ha
  have dp : |p - P| ≤ ηP := by
    refine (lowerClamp_error hP).trans ?_
    rwa [show (v.2.2.1 : ℝ) - 1 - P = (v.2.2.1 : ℝ) - Real.exp I.εp by unfold P; ring]
  have dk : |k - K| ≤ ηK := (lowerClamp_error hK).trans hk
  have hh0 : 0 ≤ h := by unfold h clipUnit; push_cast; exact le_max_left _ _
  have ha14 : 1 ≤ a ∧ a ≤ 4 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hX : 0 ≤ X := by
    have : 0 ≤ H := hH.1
    have : 0 ≤ A := (Real.exp_pos _).le
    positivity
  have hx : 0 ≤ x := by
    have : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1).trans ha14.1
    positivity
  have hpd : I.εp ≤ p := le_max_left _ _
  have hdk : 1 ≤ k := le_max_left _ _
  have den : 0 < p + x := by linarith [I.εp_pos]
  have Den : 0 < P + X := by linarith [I.εp_pos]
  have hxerr : |x - X| ≤ 5 * ηH + ηA := by
    rw [show x - X = (1 + a) * (h - H) + (a - A) * H by unfold x X; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ha14.1] : 0 ≤ 1+a), abs_of_nonneg hH.1]
    apply add_le_add
    · exact mul_le_mul (by linarith [ha14.2]) dh (abs_nonneg _) (by norm_num)
    · exact (mul_le_of_le_one_right (abs_nonneg _) hH.2).trans da
  have hlid : I.lamIn = X / (P + X) := by
    rw [I.lamIn_eq_paper]
    simp [KS.FiniteRepair.repairWeight, X, A, H, P, mul_left_comm, mul_assoc]
  have hLam : lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx den.le, (div_le_one den).2 (by linarith [I.εp_pos])⟩
  have hLamex : X / (P + X) ∈ Set.Icc (0 : ℝ) 1 := hlid ▸ I.lamIn_mem
  have hLamerr : |lam - I.lamIn| ≤ er := by
    rw [hlid]
    refine (probability_div_error (a := x) den Den.ne' hLamex).trans ?_
    have hd : |p + x - (P + X)| ≤ ηP + (5 * ηH + ηA) := by
      rw [show p + x - (P + X) = (p - P) + (x - X) by ring]
      exact (abs_add_le _ _).trans (add_le_add dp hxerr)
    have hm : |x - X| + |p + x - (P + X)| ≤ 2 * (5 * ηH + ηA) + ηP := by
      linarith
    refine (div_le_div_of_nonneg_right hm den.le).trans ?_
    exact div_le_div_of_nonneg_left ((by positivity : 0 ≤ |x-X| + |p+x-(P+X)|).trans hm)
      I.εp_pos (by linarith)
  have hBerr : |b - B| ≤ er + ηH := by
    rw [show b - B = (lam - I.lamIn) * (1 - H) + (1 - lam) * (h - H) by unfold b B; ring]
    refine (abs_add_le _ _).trans ?_
    have hLamone := hLam.2
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hH.2), abs_of_nonneg (sub_nonneg.mpr hLamone)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (by linarith [hH.1])).trans hLamerr)
      ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [hLam.1])).trans dh)
  have hBid : KSCompare.outerB (2 ^ n) I.lamIn (A37Inputs.tauIn n) = B := by
    unfold KSCompare.outerB B H
    ring
  have hrid : I.R2 = (1 - I.lamIn) * K + B := by
    unfold A37Inputs.R2 KSCompare.outerR KSCompare.outerA K
    rw [hBid]
  have hrerr : |r - I.R2| ≤ K * er + ηK + (er + ηH) := by
    rw [hrid, show r - ((1 - I.lamIn) * K + B) =
      (I.lamIn - lam) * K + (1 - lam) * (k - K) + (b - B) by unfold r; ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hBerr)
    rw [abs_mul, abs_mul, abs_sub_comm I.lamIn lam, abs_of_nonneg (by linarith : 0 ≤ K),
      abs_of_nonneg (sub_nonneg.mpr hLam.2)]
    exact add_le_add (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hLamerr (by linarith : 0 ≤ K))
      ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [hLam.1])).trans dk)
  have hr : 1 ≤ r := by
    have he := mul_le_mul_of_nonneg_left hdk (sub_nonneg.mpr hLam.2)
    have hh := mul_nonneg (sub_nonneg.mpr hLam.2) hh0
    unfold r b
    nlinarith
  rw [hBid]
  simp only [mixTerms, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_min,
    Rat.cast_max, Rat.cast_one, Rat.cast_ofNat, hεp]
  exact ⟨hLamerr, hBerr, hrerr, hr⟩

/-- Rational approximations to the elementary inputs. The first three
parameters are target precision, magnitude bound and graph size. -/
def mixElementary (j B n : ℕ) (εa εp bσ ξ : ℚ) : MixInputs :=
  ((2 : ℚ) ^ n * clippedExp j (-10 * (n : ℚ)),
    (expBounds 1 j εa).1, (expBounds 1 j εp).1,
    4 * (expBounds B j (bσ * (n : ℚ) + 2 * ξ)).1, εp)

private theorem expLower_error (j B : ℕ) (a : ℚ) (ha : |(a : ℝ)| ≤ B) :
    |((expBounds B j a).1 : ℝ) - Real.exp (a : ℝ)| ≤ 1 / (2 : ℝ) ^ j := by
  obtain ⟨hlo, hhi, hw⟩ := expBounds_correct B j ha
  rw [abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
  exact (sub_le_sub_right hhi _).trans hw

/-- The mixture arithmetic error with the elementary evaluators substituted. -/
theorem mixElementary_error {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (j B : ℕ) (εa εp bσ ξ : ℚ) (hεa : (εa : ℝ) = I.εa)
    (hεp : (εp : ℝ) = I.εp) (hbσ : (bσ : ℝ) = I.bσ) (hξ : (ξ : ℝ) = I.ξ)
    (hεa0 : 0 ≤ I.εa) (hεa1 : I.εa ≤ 1) (hεp1 : I.εp ≤ 1)
    (hB : |I.bσ * (n : ℝ) + 2 * I.ξ| ≤ B) :
    let δ := 1 / (2 : ℝ) ^ j
    let ηH := (2 : ℝ) ^ n * δ
    let er := (2 * (5 * ηH + δ) + δ) / I.εp
    let out := mixTerms (mixElementary j B n εa εp bσ ξ)
    |(out.1 : ℝ) - I.lamIn| ≤ er ∧
    |(referenceCenter out.2 : ℝ) - I.rhoComp| ≤
      er + ηH + (I.Kn * er + 4 * δ + (er + ηH)) ∧
    |(out.2.2 : ℝ) - I.R2| ≤ I.Kn * er + 4 * δ + (er + ηH) := by
  dsimp only
  let δ := 1 / (2 : ℝ) ^ j
  let ηH := (2 : ℝ) ^ n * δ
  let e := mixElementary j B n εa εp bσ ξ
  let er := (2 * (5 * ηH + δ) + δ) / I.εp
  have ha : |(εa : ℝ)| ≤ (1 : ℕ) := by
    simpa only [hεa, abs_of_nonneg hεa0, Nat.cast_one] using hεa1
  have hp : |(εp : ℝ)| ≤ (1 : ℕ) := by
    simpa only [hεp, abs_of_nonneg I.εp_pos.le, Nat.cast_one] using hεp1
  have hn0 : (-10 * (n : ℝ)) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hf := clippedExp_error j (-10 * (n : ℚ))
  have htarget : Real.exp ((-10 * (n : ℚ) : ℚ) : ℝ) = A37Inputs.tauIn n := by
    simp [A37Inputs.tauIn]
  rw [htarget, min_eq_right (by unfold A37Inputs.tauIn; simpa using Real.exp_monotone hn0),
    abs_sub_comm] at hf
  have hH : |(e.1 : ℝ) - (2 : ℝ) ^ n * A37Inputs.tauIn n| ≤ ηH := by
    simp only [e, mixElementary, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have hA : |(e.2.1 : ℝ) - Real.exp I.εa| ≤ δ := by
    simpa only [e, mixElementary, hεa] using expLower_error j 1 εa ha
  have hP : |(e.2.2.1 : ℝ) - Real.exp I.εp| ≤ δ := by
    simpa only [e, mixElementary, hεp] using expLower_error j 1 εp hp
  have harg : |((bσ * (n : ℚ) + 2 * ξ : ℚ) : ℝ)| ≤ B := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hbσ, hξ] using hB
  have hK : |(e.2.2.2.1 : ℝ) - I.Kn| ≤ 4 * δ := by
    simp only [e, mixElementary, A37Inputs.Kn, Rat.cast_mul, Rat.cast_ofNat, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hbσ, hξ] using
      expLower_error j B (bσ * (n : ℚ) + 2 * ξ) harg
  obtain ⟨hL, hBB, hR, hr⟩ :=
    mixTerms_error I e hεa0 hεa1 hεp ηH δ δ (4 * δ) hH hA hP hK
  have hd : 0 < ((mixTerms e).2.2 : ℝ) := by linarith
  have hd1 := referenceCenter_error I (mixTerms e).2.1 (mixTerms e).2.2 hd
  have hcomp := hd1.trans ((div_le_self (by positivity) hr).trans (add_le_add hBB hR))
  exact ⟨hL, hcomp, hR⟩

private abbrev elementaryCodec :=
  Codec.bits.prod (Codec.bits.prod (Codec.bits.prod
    (citedCodec.prod (citedCodec.prod (citedCodec.prod citedCodec)))))

/-- Bit cost of the elementary inputs, with unary graph size, argument bound and precision. -/
theorem poly_mixElementary : PolyComputable elementaryCodec mixCodec
    (fun v => mixElementary v.1.length v.2.1.length v.2.2.1.length
      v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2) := by
  have j : PolyComputable elementaryCodec Codec.bits Prod.fst := fst
  have B : PolyComputable elementaryCodec Codec.bits (fun v => v.2.1) := fst.comp snd
  have n : PolyComputable elementaryCodec Codec.bits (fun v => v.2.2.1) := fst.comp (snd.comp snd)
  have p : PolyComputable elementaryCodec
      (citedCodec.prod (citedCodec.prod (citedCodec.prod citedCodec))) (fun v => v.2.2.2) :=
    snd.comp (snd.comp snd)
  have a := (fst : PolyComputable _ citedCodec Prod.fst).comp p
  have ep := (fst : PolyComputable _ citedCodec Prod.fst).comp (snd.comp p)
  have bσ := (fst : PolyComputable _ citedCodec Prod.fst).comp (snd.comp (snd.comp p))
  have ξ := (snd : PolyComputable _ citedCodec Prod.snd).comp (snd.comp (snd.comp p))
  have N := poly_natRat.comp (poly_unaryLength.comp n)
  have nt := poly_rat_mul.comp ((const (-10 : ℚ)).pair N)
  have H := poly_rat_mul.comp ((poly_twoPowUnary.comp n).pair (poly_clippedExp.comp (j.pair nt)))
  have Ae := fst.comp (poly_expBounds.comp ((const [true]).pair (j.pair a)))
  have Pe := fst.comp (poly_expBounds.comp ((const [true]).pair (j.pair ep)))
  have arg := poly_rat_add.comp ((poly_rat_mul.comp (bσ.pair N)).pair
    (poly_rat_mul.comp ((const (2 : ℚ)).pair ξ)))
  have ke := fst.comp (poly_expBounds.comp (B.pair (j.pair arg)))
  have K := poly_rat_mul.comp ((const (4 : ℚ)).pair ke)
  exact H.pair (Ae.pair (Pe.pair (K.pair ep)))

private theorem inverse_le_encoding_power (x : ℚ) (hx : 0 < x) :
    ((x : ℝ)⁻¹) ≤ (2 : ℝ) ^ (citedCodec.encode x).length := by
  have hd : (x.den : ℝ) ≤ (2 : ℝ) ^ (citedCodec.encode x).length := by
    have h : x.den.size ≤ (citedCodec.encode x).length := by rw [citedCodec_length]; omega
    exact_mod_cast ((Nat.lt_size_self x.den).le.trans (Nat.pow_le_pow_right (by decide) h))
  have hnum : (1 : ℝ) ≤ x.num := by
    exact_mod_cast (Int.add_one_le_iff.mpr (Rat.num_pos.mpr hx))
  rw [Rat.cast_def, inv_div]
  exact (div_le_self (by positivity) hnum).trans hd

/-- Guarded public mixture evaluation for target precision `k`. -/
def mixPublic (k B n : ℕ) (εa εp bσ ξ : ℚ) : ℚ × ℚ × ℚ :=
  let j := k + (2 * B + n + (citedCodec.encode εp).length) + 8
  mixTerms (mixElementary j B n εa εp bσ ξ)

/-- The guard is linear in the size, the magnitude bound and the rational
encoding length of the repair rate. Each probability center and the domination
constant have absolute error at most the requested dyadic tolerance. -/
theorem mixPublic_error {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (k B : ℕ) (εa εp bσ ξ : ℚ)
    (hεa : (εa : ℝ) = I.εa) (hεp : (εp : ℝ) = I.εp)
    (hbσ : (bσ : ℝ) = I.bσ) (hξ : (ξ : ℝ) = I.ξ)
    (hεa0 : 0 ≤ I.εa) (hεa1 : I.εa ≤ 1) (hεp1 : I.εp ≤ 1)
    (hB : |I.bσ * (n : ℝ) + 2 * I.ξ| ≤ B) :
    let out := mixPublic k B n εa εp bσ ξ
    |(out.1 : ℝ) - I.lamIn| ≤ 1 / (2 : ℝ) ^ k ∧
    |(referenceCenter out.2 : ℝ) - I.rhoComp| ≤ 1 / (2 : ℝ) ^ k ∧
    |(out.2.2 : ℝ) - I.R2| ≤ 1 / (2 : ℝ) ^ k := by
  dsimp only
  let e := (citedCodec.encode εp).length
  let j := k + (2 * B + n + e) + 8
  let δ := 1 / (2 : ℝ) ^ j
  let A : ℝ := (2 : ℝ) ^ n
  let C : ℝ := (2 : ℝ) ^ e
  let J : ℝ := (2 : ℝ) ^ (2 * B)
  let Q := A * C
  let F := J * Q
  let er := (2 * (5 * (A * δ) + δ) + δ) / I.εp
  have hδ : 0 ≤ δ := by positivity
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hJ : 1 ≤ J := one_le_pow₀ (by norm_num)
  have hAQ : A ≤ Q := le_mul_of_one_le_right (by positivity) hC
  have hQF : Q ≤ F := by unfold F; exact le_mul_of_one_le_left (by positivity) hJ
  have h1F : 1 ≤ F := hA.trans (hAQ.trans hQF)
  have hε0 : 0 < εp := by exact_mod_cast (hεp.symm ▸ I.εp_pos)
  have hi : (I.εp)⁻¹ ≤ C := by simpa only [hεp] using inverse_le_encoding_power εp hε0
  have hK : I.Kn ≤ 4 * J := by
    have harg : I.bσ * (n : ℝ) + 2 * I.ξ ≤ (B : ℝ) := (le_abs_self _).trans hB
    have he := Real.exp_monotone harg
    rw [show (B : ℝ) = (B : ℝ) * 1 by ring, Real.exp_nat_mul] at he
    have hep := pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_three.le.trans (by norm_num : (3 : ℝ) ≤ 2 ^ 2)) B
    have hbound : Real.exp (I.bσ * (n : ℝ) + 2 * I.ξ) ≤ J :=
      he.trans (by simpa only [J, pow_mul] using hep)
    unfold A37Inputs.Kn
    gcongr
  have hnum : 2 * (5 * (A * δ) + δ) + δ ≤ 13 * A * δ := by
    linarith [mul_le_mul_of_nonneg_right hA hδ]
  have her0 : 0 ≤ er := by have := I.εp_pos; positivity
  have her : er ≤ 13 * Q * δ := by
    unfold er Q
    rw [div_eq_mul_inv]
    calc
      _ ≤ (2 * (5 * (A * δ) + δ) + δ) * C :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ (13 * A * δ) * C := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = _ := by ring
  have hδF : δ ≤ F * δ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1F hδ
  have hηF : A * δ ≤ F * δ := mul_le_mul_of_nonneg_right (hAQ.trans hQF) hδ
  have heF : er ≤ 13 * F * δ := her.trans (by
    gcongr)
  have hKE : I.Kn * er ≤ 52 * F * δ := by
    calc
      _ ≤ (4 * J) * (13 * Q * δ) := mul_le_mul hK her her0 (by positivity)
      _ = _ := by unfold F; ring
  have hR : I.Kn * er + 4 * δ + (er + A * δ) ≤ 70 * F * δ := by
    linarith
  have hρ : er + A * δ + (I.Kn * er + 4 * δ + (er + A * δ)) ≤ 84 * F * δ := by
    linarith
  have hscaled : 128 * F * δ ≤ 1 / (2 : ℝ) ^ k := by
    have e₀ : 128 * F * δ = (1 / 2 : ℝ) / (2 : ℝ) ^ k := by
      dsimp [F, Q, J, A, C, δ, j]
      rw [pow_add (2 : ℝ) (k + (2*B+n+e)) 8, pow_add (2 : ℝ) k (2*B+n+e)]
      simp only [pow_add]
      norm_num
      field_simp
      <;> ring
    rw [e₀]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hl, hRef, hR2⟩ := mixElementary_error I j B εa εp bσ ξ hεa hεp hbσ hξ
    hεa0 hεa1 hεp1 hB
  have hFδ : 0 ≤ F * δ := by positivity
  have h13 : 13 * F * δ ≤ 128 * F * δ := by nlinarith
  have h70 : 70 * F * δ ≤ 128 * F * δ := by nlinarith
  have h84 : 84 * F * δ ≤ 128 * F * δ := by nlinarith
  exact ⟨hl.trans (heF.trans (h13.trans hscaled)),
    hRef.trans (hρ.trans (h84.trans hscaled)), hR2.trans (hR.trans (h70.trans hscaled))⟩

/-- Uniform bit cost of the public mixture terms in natural size and precision
and in the rational encodings of the public parameters. -/
theorem poly_mixPublic : PolyComputable elementaryCodec termsCodec
    (fun v => mixPublic v.1.length v.2.1.length v.2.2.1.length
      v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2) := by
  have k : PolyComputable elementaryCodec Codec.bits Prod.fst := fst
  have B : PolyComputable elementaryCodec Codec.bits (fun v => v.2.1) := fst.comp snd
  have n : PolyComputable elementaryCodec Codec.bits (fun v => v.2.2.1) := fst.comp (snd.comp snd)
  have εp : PolyComputable elementaryCodec citedCodec (fun v => v.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have e : PolyComputable citedCodec Codec.bits (fun x => citedCodec.encode x) :=
    ⟨_, PolyBit.id, fun _ => rfl⟩
  have r := (poly_precisionWord 2 0).comp B
  have E := e.comp εp
  have j := (poly_precisionWord 1 8).comp (poly_concatUnary.comp
    (k.pair (poly_concatUnary.comp (r.pair (poly_concatUnary.comp (n.pair E))))))
  exact (poly_mixTerms.comp (poly_mixElementary.comp (j.pair snd))).congr fun p => by
    simp [mixPublic, Nat.add_assoc]

/-- The two public dyadic branch numerators and the domination-constant
approximation reused by the extension coin. -/
def publicCoinData (b : List Bool) (B n : ℕ) (εa εp bσ ξ : ℚ) : ℕ × ℕ × ℚ :=
  let out := mixPublic (b.length + 2) B n εa εp bσ ξ
  (nearCoinNum b out.1, nearCoinNum b (referenceCenter out.2), out.2.2)

/-- Both public branch fields in the exact form of the finite-law
specification. The domination constant has the guard needed by `extensionNum`. -/
theorem publicCoinData_spec {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (b : List Bool) (B : ℕ) (εa εp bσ ξ : ℚ)
    (hεa : (εa : ℝ) = I.εa) (hεp : (εp : ℝ) = I.εp)
    (hbσ : (bσ : ℝ) = I.bσ) (hξ : (ξ : ℝ) = I.ξ)
    (hεa0 : 0 ≤ I.εa) (hεa1 : I.εa ≤ 1) (hεp1 : I.εp ≤ 1)
    (hB : |I.bσ * (n : ℝ) + 2 * I.ξ| ≤ B) :
    let out := publicCoinData b B n εa εp bσ ξ
    |dyadicProb b.length out.1 - I.lamIn| ≤ 1 / (2 : ℝ) ^ b.length ∧
    |dyadicProb b.length out.2.1 - I.rhoComp| ≤ 1 / (2 : ℝ) ^ b.length ∧
    |(out.2.2 : ℝ) - I.R2| ≤ 1 / (2 : ℝ) ^ (b.length + 2) := by
  obtain ⟨hl, hr, hR⟩ := mixPublic_error I (b.length + 2) B εa εp bσ ξ hεa hεp hbσ hξ
    hεa0 hεa1 hεp1 hB
  have hguard : 1 / (2 : ℝ) ^ (b.length + 2) ≤ 1 / (2 : ℝ) ^ (b.length + 1) := by
    simpa only [div_pow, one_pow] using
      (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (Nat.le_succ (b.length + 1)))
  exact ⟨dyadicProb_nearCoinNum_spec b _ I.lamIn_mem (hl.trans hguard),
    dyadicProb_nearCoinNum_spec b _ I.rhoComp_mem (hr.trans hguard), hR⟩

/-- Polynomial bit computation of both public branch numerators. -/
theorem poly_publicCoinData :
    PolyComputable elementaryCodec (Codec.nat.prod (Codec.nat.prod citedCodec))
      (fun v => publicCoinData v.1 v.2.1.length v.2.2.1.length
        v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2) := by
  have b : PolyComputable elementaryCodec Codec.bits Prod.fst := fst
  have prep := ((poly_precisionWord 1 2).comp b).pair
    (snd : PolyComputable elementaryCodec _ Prod.snd)
  have out := poly_mixPublic.comp prep
  have lam := fst.comp out
  have ref := poly_referenceCenter.comp (snd.comp out)
  have R := snd.comp (snd.comp out)
  exact ((poly_nearCoinNum.comp (b.pair lam)).pair
    ((poly_nearCoinNum.comp (b.pair ref)).pair R)).congr fun v => by simp [publicCoinData]

end PurePrivacy1694.PolyEval
