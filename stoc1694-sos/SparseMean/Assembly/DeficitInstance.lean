import SparseMean.Deficit.Volume
import SparseMean.Deficit.ErrBound
import SparseMean.Deficit.ProgA
import SparseMean.Deficit.Shift
import SparseMean.Assembly.RoundCert
import SparseMean.Profile

/-!
# The deficit for the paper's instance: witness and soundness

`SparseMean/Bit/ASSEMBLY_PLAN.md` ("The utility chain (A5)", steps 3–5) and
`SparseMean/Bit/DEFICIT.md` §5. The instance: deficit parameters `P`, equations
`dkEqs n d P.k ηc` (M2's encoding at a real `ηc`, the level with `1 + ηc log(1/ηc) = s̄`), data
`X` (the records of a corruption) and good records `Xs`.

* **(W) Witness** (`certNP_witness`, `cert_witness`, `profile_le_witness`): for every
  `P.L ≥ ‖μ⋆‖₁`, the program is feasible at `T₀ = ⌊η n⌋`, and certifies every `θ` with
  `‖A μ⋆ - θ‖ ≤ r`. The auxiliaries come from the sized certificate of `RoundCert.lean`
  (`exists_sqCert_of_close`) through `dk_extend_norm`; the ball constant `ballBound` suffices.
* **(S) Soundness** (`sound_deficit`, `sound_feasible`): every `Ẽ` satisfying `𝒫^L_T` up to `a`,
  with `η + ⌈T⌉/n ≤ 1/8`, has
  `‖Ẽ[μ̃] - μ⋆‖_{2,k} ≤ (2 + √(20 + 10 C_res)) ψ(η + ⌈T⌉/n) + sErr`, where
  `sErr = √((8/5)(3a)(3 ZdkPoly + Kmain)) + √(a topkSlack)`. The `ℓ₁` consequence is
  `l1_feasible`: `‖Ẽ[μ̃]‖₁ ≤ L + a (√(d + L²) + 4d)`.
* **(S′) Radius form** (`l1_le_of_profile_le`): `profile ≤ 5n/128` gives
  `‖μ⋆‖₁ ≤ L + a₀(√(d + L²) + 4d) + C₀ √k` with
  `C₀ = (2 + √(20 + 10 C_res)) ψ(ρ₁) + sErr(a₀)`, `ρ₁ = η + (5n/128 + 2)/n`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d m : ℕ}

/-! ### Elementary bounds on the data -/

section Data

theorem abs_meanR_le {Rinf : ℝ} (hR0 : 0 ≤ Rinf) {Xs : Fin n → Vec d}
    (hXs : ∀ i a, |Xs i a| ≤ Rinf) (a : Fin d) : |meanR Xs a| ≤ Rinf := by
  unfold meanR
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
  calc (1 / n : ℝ) * |∑ i, Xs i a| ≤ (1 / n : ℝ) * ∑ _i : Fin n, Rinf :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hXs i a)) (by positivity)
    _ = (1 / n * n) * Rinf := by simp; ring
    _ ≤ 1 * Rinf := mul_le_mul_of_nonneg_right (one_div_mul_cast_le n) hR0
    _ = Rinf := one_mul _

theorem abs_coord_le_norm {R : ℝ} {μs : Vec d} (hμ : ‖μs‖ ≤ R) (a : Fin d) : |μs a| ≤ R := by
  have := PiLp.norm_apply_le μs a
  rw [Real.norm_eq_abs] at this
  linarith

theorem sum_coord_sq_le {R : ℝ} {μs : Vec d} (hμ : ‖μs‖ ≤ R) : ∑ j, μs j ^ 2 ≤ R ^ 2 := by
  rw [← norm_sq_eq_sum]
  exact pow_le_pow_left₀ (norm_nonneg _) hμ 2

theorem abs_meanR_sub_le {Rinf R : ℝ} (hR0 : 0 ≤ Rinf) {Xs : Fin n → Vec d}
    (hXs : ∀ i a, |Xs i a| ≤ Rinf) {μs : Vec d} (hμ : ‖μs‖ ≤ R) (a : Fin d) :
    |meanR Xs a - μs a| ≤ Rinf + R := by
  have h1 := abs_meanR_le hR0 hXs a
  have h2 := abs_coord_le_norm hμ a
  have := abs_sub (meanR Xs a) (μs a)
  linarith

theorem sq_meanR_sub_le {Rinf R : ℝ} (hR0 : 0 ≤ Rinf) {Xs : Fin n → Vec d}
    (hXs : ∀ i a, |Xs i a| ≤ Rinf) {μs : Vec d} (hμ : ‖μs‖ ≤ R) (a : Fin d) :
    (meanR Xs a - μs a) ^ 2 ≤ (Rinf + R) ^ 2 := by
  have h := abs_meanR_sub_le hR0 hXs hμ a
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem yW_le {Rinf R : ℝ} (hR0 : 0 ≤ Rinf) {Xs : Fin n → Vec d}
    (hXs : ∀ i a, |Xs i a| ≤ Rinf) {μs : Vec d} (hμ : ‖μs‖ ≤ R) (j : Fin d) :
    yW Xs μs j ≤ (Rinf + R) ^ 2 := by
  have h := sq_meanR_sub_le hR0 hXs hμ j
  rw [yW, show (μs j - meanR Xs j) ^ 2 = (meanR Xs j - μs j) ^ 2 by ring]
  exact h

theorem sum_yW_sq_le {Rinf R : ℝ} (hR0 : 0 ≤ Rinf) {Xs : Fin n → Vec d}
    (hXs : ∀ i a, |Xs i a| ≤ Rinf) {μs : Vec d} (hμ : ‖μs‖ ≤ R) :
    ∑ j, yW Xs μs j ^ 2 ≤ d * (Rinf + R) ^ 4 := by
  calc ∑ j, yW Xs μs j ^ 2 ≤ ∑ _j : Fin d, (Rinf + R) ^ 4 :=
        Finset.sum_le_sum fun j _ => by
          rw [show (Rinf + R) ^ 4 = ((Rinf + R) ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (yW_nonneg Xs μs j) (yW_le hR0 hXs hμ j) 2
    _ = d * (Rinf + R) ^ 4 := by simp

theorem sum_meanDev_sq_le {Rinf R : ℝ} (hR0 : 0 ≤ Rinf) {Xs : Fin n → Vec d}
    (hXs : ∀ i a, |Xs i a| ≤ Rinf) {μs : Vec d} (hμ : ‖μs‖ ≤ R) :
    ∑ a, meanDev μs Xs a ^ 2 ≤ d * (Rinf + R) ^ 2 := by
  calc ∑ a, meanDev μs Xs a ^ 2 ≤ ∑ _a : Fin d, (Rinf + R) ^ 2 :=
        Finset.sum_le_sum fun a _ => by
          rw [meanDev]; exact sq_meanR_sub_le hR0 hXs hμ a
    _ = d * (Rinf + R) ^ 2 := by simp

theorem sum_data_sq_le {Rinf : ℝ} {Xs : Fin n → Vec d} (hXs : ∀ i a, |Xs i a| ≤ Rinf) :
    ∑ i, ∑ a, Xs i a ^ 2 ≤ n * d * Rinf ^ 2 := by
  calc ∑ i, ∑ a, Xs i a ^ 2 ≤ ∑ _i : Fin n, ∑ _a : Fin d, Rinf ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hXs i a) 2
    _ = n * d * Rinf ^ 2 := by simp; ring

/-- `x log(1/x) ≤ 1` for `x > 0` (from `log y ≤ y - 1`). -/
theorem mul_log_inv_le_one {x : ℝ} (hx : 0 < x) : x * Real.log (1 / x) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
  have e : x * (1 / x - 1) = 1 - x := by field_simp
  nlinarith

end Data

/-! ### (W) The witness -/

section Witness

/-- **The ball constant** that suffices for the witness:
`n + n d R∞² + d² (R∞ + R)² + 16 (d + 1)³ + 1 + 2R² + 3d (R∞ + R)⁴`. -/
def ballBound (n d : ℕ) (Rinf R : ℝ) : ℝ :=
  n + n * d * Rinf ^ 2 + (d * (d * (Rinf + R) ^ 2) + 16 * ((d : ℝ) + 1) ^ 3 + 1) + 2 * R ^ 2 +
    3 * (d * (Rinf + R) ^ 4)

/-- **The auxiliaries of the witness**: the sized certificate of rounded records
(`exists_sqCert_of_close`) extended by (P1) (`dk_extend_norm`). -/
theorem exists_aux_dk {k : ℕ} {η₁ ηc ζ : ℝ} (hn : 0 < n) (hk : 1 ≤ k) (hs0 : 0 ≤ sHalf η₁)
    (hζ : 0 ≤ ζ) {μs : Vec d} {Xg Xs : Fin n → Vec d} (hclose : ∀ i a, |Xs i a - Xg i a| ≤ ζ)
    (hM : MinimaxCert k η₁ μs Xg)
    (hlev : sHalf η₁ + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2) ≤ 1 / (2 * Real.exp 1))
    (hηc : 1 + 2 * (sHalf η₁ + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2)) ≤
      1 + ηc * Real.log (1 / ηc)) :
    ∃ aux : DKAux d k → ℝ, (∀ e ∈ dkEqs n d k ηc, eval (yAssign Xs aux) e = 0) ∧
      ∑ x, aux x ^ 2 ≤ d * ∑ a, meanDev μs Xs a ^ 2 + 16 * (d + 1) ^ 3 +
        ηc * Real.log (1 / ηc) := by
  obtain ⟨c, hc⟩ := exists_sqCert_of_close hn hk hs0 hζ hclose hM hlev hηc
  obtain ⟨aux, haux, hnorm⟩ := dk_extend_norm Xs c
  exact ⟨aux, haux, hnorm.trans hc⟩

/-- The squared norm of the witness point is at most `ballBound`. -/
theorem ptNormSq_le_ballBound {k : ℕ} {Rinf R ηc : ℝ} (hR0 : 0 ≤ Rinf) {Xs X : Fin n → Vec d}
    (hXs : ∀ i a, |Xs i a| ≤ Rinf) {μs : Vec d} (hμ : ‖μs‖ ≤ R) (hηc0 : 0 < ηc)
    {aux : DKAux d k → ℝ}
    (haux : ∑ x, aux x ^ 2 ≤ d * ∑ a, meanDev μs Xs a ^ 2 + 16 * (d + 1) ^ 3 +
      ηc * Real.log (1 / ηc)) :
    ∑ v, witPt Xs X μs aux k v ^ 2 ≤ ballBound n d Rinf R := by
  have h1 := ptNormSq_le Xs X μs aux k
  have h2 := sum_data_sq_le hXs
  have h3 := sum_meanDev_sq_le hR0 hXs hμ
  have h4 := sum_coord_sq_le hμ
  have h5 := sum_yW_sq_le hR0 hXs hμ
  have h6 := mul_log_inv_le_one hηc0
  have h3' : (d : ℝ) * ∑ a, meanDev μs Xs a ^ 2 ≤ d * (d * (Rinf + R) ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d)
  unfold ballBound
  linarith

/-- `μ⋆ - μ(X⋆) = -((1/n) ∑ᵢ X⋆ᵢ - μ⋆)` as vectors. -/
theorem sub_meanR_eq_neg (μs : Vec d) (Xs : Fin n → Vec d) :
    μs - WithLp.toLp 2 (meanR Xs) = -((1 / n : ℝ) • ∑ i, Xs i - μs) := by
  ext j
  simp [meanR, Finset.sum_apply]

/-- The top-`k` hypothesis of the witness from resilience condition 1 and `ψ(η) ≤ ψ̄`. -/
theorem topk_of_resilient {k : ℕ} {η Cres psiB : ℝ} {μs : Vec d} {Xs : Fin n → Vec d}
    (hres : Resilient k η Cres μs Xs) (hψ : psi η ≤ psiB) (S : Finset (Fin d))
    (hS : S.card ≤ k) : ∑ j ∈ S, (μs j - meanR Xs j) ^ 2 ≤ psiB ^ 2 := by
  refine topk_of_sparseNorm (ψ := psiB) ?_ S hS
  rw [sub_meanR_eq_neg, sparseNorm_neg]
  exact hres.1.trans hψ

/-- The number of corrupted records is at most `⌊η n⌋`. -/
theorem card_le_floor {η : ℝ} {Xs X : Fin n → Vec d} (hX : IsCorruption η Xs X) :
    ((Finset.univ.filter fun i => X i ≠ Xs i).card : ℝ) ≤ (⌊η * n⌋₊ : ℝ) := by
  exact_mod_cast Nat.le_floor hX

theorem floor_mem_Icc {η : ℝ} (hη1 : η ≤ 1) :
    (⌊η * n⌋₊ : ℝ) ∈ Set.Icc (0 : ℝ) n := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  exact_mod_cast Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- The hypotheses of the witness for the instance: good records `Xs` within `ζ` of samples `Xg`
with the minimax conclusion, `η`-resilient records, an `η`-corruption `X`, and the norms. -/
structure InstHyp (P : Params d m) (η ηc η₁ ζ Cres Rinf : ℝ) (μs : Vec d)
    (Xg Xs X : Fin n → Vec d) : Prop where
  hn : 0 < n
  hk1 : 1 ≤ P.k
  hkd : P.k ≤ d
  hη1 : η ≤ 1
  hηc0 : 0 < ηc
  hs0 : 0 ≤ sHalf η₁
  hζ : 0 ≤ ζ
  close : ∀ i a, |Xs i a - Xg i a| ≤ ζ
  minimax : MinimaxCert P.k η₁ μs Xg
  lev : sHalf η₁ + P.k * (2 * Real.sqrt 2 * ζ + ζ ^ 2) ≤ 1 / (2 * Real.exp 1)
  levc : 1 + 2 * (sHalf η₁ + P.k * (2 * Real.sqrt 2 * ζ + ζ ^ 2)) ≤
    1 + ηc * Real.log (1 / ηc)
  res : Resilient P.k η Cres μs Xs
  corr : IsCorruption η Xs X
  hR0 : 0 ≤ Rinf
  bdd : ∀ i a, |Xs i a| ≤ Rinf
  psiB : psi η ≤ P.psiB
  norm : ‖μs‖ ≤ P.R
  sketch : ∑ i, (∑ j, P.A i j * μs j) ^ 2 ≤ 4 * P.R ^ 2
  ball : ballBound n d Rinf P.R ≤ P.ball
  nuc : 0 ≤ P.nuc

variable {P : Params d m} {η ηc η₁ ζ Cres Rinf : ℝ} {μs : Vec d} {Xg Xs X : Fin n → Vec d}

/-- The witness point with the auxiliaries of `exists_aux_dk`: every hypothesis of
`certNP_ofPoint` at `T₀ = ⌊η n⌋`. -/
theorem exists_witness (H : InstHyp P η ηc η₁ ζ Cres Rinf μs Xg Xs X) (hL : l1Norm μs ≤ P.L) :
    ∃ aux : DKAux d P.k → ℝ, WitHyp Xs X μs P (⌊η * n⌋₊ : ℝ) ∧
      (∀ e ∈ dkEqs n d P.k ηc, eval (yAssign Xs aux) e = 0) ∧
      ∑ v, witPt Xs X μs aux P.k v ^ 2 ≤ P.ball := by
  obtain ⟨aux, haux, hnorm⟩ :=
    exists_aux_dk H.hn H.hk1 H.hs0 H.hζ H.close H.minimax H.lev H.levc
  refine ⟨aux, ⟨H.hk1, H.hkd, card_le_floor H.corr, hL, H.norm, H.sketch,
    topk_of_resilient H.res H.psiB⟩, haux, ?_⟩
  exact (ptNormSq_le_ballBound H.hR0 H.bdd H.norm H.hηc0 hnorm).trans H.ball

/-- **(W)**: for every `P.L ≥ ‖μ⋆‖₁` the program `𝒫^L_{T₀}` with `T₀ = ⌊η n⌋` is feasible. -/
theorem certNP_witness (H : InstHyp P η ηc η₁ ζ Cres Rinf μs Xg Xs X) (hL : l1Norm μs ≤ P.L) :
    CertNP P (dkEqs n d P.k ηc) X (⌊η * n⌋₊ : ℝ) := by
  obtain ⟨aux, hW, heqs, hball⟩ := exists_witness H hL
  exact certNP_ofPoint aux hW heqs hball H.nuc

/-- **(W)**, with proximity: every `θ` with `‖A μ⋆ - θ‖ ≤ r` is `T₀`-certifiable. -/
theorem cert_witness (H : InstHyp P η ηc η₁ ζ Cres Rinf μs Xg Xs X) (hL : l1Norm μs ≤ P.L)
    (hnur : 0 ≤ P.nur) {θ : Fin m → ℝ}
    (hθ : Real.sqrt (∑ i, (∑ j, P.A i j * μs j - θ i) ^ 2) ≤ P.r) :
    Cert P (dkEqs n d P.k ηc) X θ (⌊η * n⌋₊ : ℝ) := by
  obtain ⟨aux, hW, heqs, hball⟩ := exists_witness H hL
  exact cert_ofPoint aux hW heqs hball H.nuc (mul_nonneg hnur (Nat.cast_nonneg _)) hθ

theorem profile_le_of_certNP {ι : Type} [Fintype ι] {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)}
    {T₀ : ℝ} (hT : T₀ ∈ Set.Icc (0 : ℝ) n) (h : CertNP P eqs X T₀) : profile P eqs X ≤ T₀ := by
  classical
  unfold profile
  rw [ite_eq_left ⟨T₀, hT, h⟩]
  exact csInf_le ⟨0, fun T hT' => hT'.1.1⟩ ⟨hT, h⟩

/-- **(W), consequence**: `f_X(L) ≤ ⌊η n⌋` for every `P.L ≥ ‖μ⋆‖₁`. -/
theorem profile_le_witness (H : InstHyp P η ηc η₁ ζ Cres Rinf μs Xg Xs X)
    (hL : l1Norm μs ≤ P.L) : profile P (dkEqs n d P.k ηc) X ≤ (⌊η * n⌋₊ : ℝ) :=
  profile_le_of_certNP (floor_mem_Icc H.hη1) (certNP_witness H hL)

/-- **(W), consequence**: `σ_{X,L}(θ) ≤ ⌊η n⌋` for every `θ` with `‖A μ⋆ - θ‖ ≤ r`. -/
theorem deficit_le_witness (H : InstHyp P η ηc η₁ ζ Cres Rinf μs Xg Xs X)
    (hL : l1Norm μs ≤ P.L) (hnur : 0 ≤ P.nur) {θ : Fin m → ℝ}
    (hθ : Real.sqrt (∑ i, (∑ j, P.A i j * μs j - θ i) ^ 2) ≤ P.r) :
    deficit P (dkEqs n d P.k ηc) X θ ≤ (⌊η * n⌋₊ : ℝ) :=
  deficit_le_of_cert (floor_mem_Icc H.hη1) (cert_witness H hL hnur hθ)

/-- **(W) for every `L ≥ ‖μ⋆‖₁`**, with `P.L := L`. -/
theorem profile_le_witness_L (H : InstHyp P η ηc η₁ ζ Cres Rinf μs Xg Xs X) {L : ℝ}
    (hL : l1Norm μs ≤ L) :
    profile { P with L := L } (dkEqs n d P.k ηc) X ≤ (⌊η * n⌋₊ : ℝ) :=
  profile_le_witness (P := { P with L := L })
    { H with } hL

end Witness

/-! ### (S) Soundness -/

section Sound

variable {P : Params d m}

/-- **The error of (S)**: `√((8/5)(3a)(3 ZdkPoly + Kmain)) + √(a topkSlack)`. The factor `3`
of the first term absorbs the cardinality shift from `T` to `⌈T⌉` (Lemma M). -/
def sErr (P : Params d m) (n : ℕ) (ηc Rinf R a : ℝ) : ℝ :=
  Real.sqrt (8 / 5 * (3 * a) * (3 * ZdkPoly d P.k ηc + Kmain n d Rinf R)) +
    Real.sqrt (a * topkSlack (n := n) (ι := DKAux d P.k) P)

theorem topkSlack_nonneg {ι : Type} [Fintype ι] (P : Params d m) :
    0 ≤ topkSlack (n := n) (ι := ι) P := by
  unfold topkSlack
  refine add_nonneg (coeffNorm_nonneg _) (Finset.sum_nonneg fun j _ => ?_)
  have := coeffNorm_nonneg (tV j : MvPolynomial (DVar n d ι) ℝ)
  have := coeffNorm_nonneg (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ)
  have := coeffNorm_nonneg (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ)
  linarith

/-- The restricted pseudoexpectation's mean is `Ẽ[μ(Y)]`. -/
theorem pEMean_restrict {ι : Type} {ℓ : ℕ} (E : PseudoExpectation (DVar n d ι) ℓ) (j : Fin d) :
    pEMean (pERestrict E (Sum.inl_injective :
      Function.Injective (Sum.inl : PVar n d ι → DVar n d ι))) j = E (meanD j) := by
  simp [pEMean, meanP, meanD, map_sum, yP, yD]

/-- A bound on all `k`-sparse squared partial sums bounds `‖·‖_{2,k}`. -/
theorem sparseNorm_le_of_sum_sq {k : ℕ} {v : Vec d} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ S : Finset (Fin d), S.card ≤ k → ∑ j ∈ S, v j ^ 2 ≤ B ^ 2) : sparseNorm k v ≤ B := by
  refine ciSup_le fun S => ?_
  have := h S.1 S.2
  rw [← norm_restrictTo_sq] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).1 this

/-- **`pEA_sparseNorm_bound` for the DK encoding with the explicit polynomial error**:
`‖Ẽ[μ] - μ⋆‖_{2,k} ≤ √(20 + 10 C_res) ψ(ρ) + √((8/5) a (3 ZdkPoly + Kmain))`. -/
theorem pEA_sparseNorm_explicit {k : ℕ} {X Xs : Fin n → Vec d} {T : ℕ} {a : ℝ}
    {E : PseudoExpectation (PVar n d (DKAux d k)) 8} {ηc η Cres Rinf R : ℝ} {μs : Vec d}
    (hE : E.ApproxSatisfies (progSystemA (dkEncoding n d k ηc).eqs X (T : ℝ)) a) (ha : 0 ≤ a)
    (hn0 : (0 : ℝ) < n) (hη : 0 < η) (hρ8 : η + T / n ≤ 1 / 8) (hC : 0 ≤ Cres)
    (hres : Resilient k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hηc : ηc * Real.log (1 / ηc) ≤ 2 * (η * Real.log (1 / η)))
    (hR0 : 0 ≤ Rinf) (hXb : ∀ i b, |X i b| ≤ Rinf) (hXsb : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ‖μs‖ ≤ R) :
    sparseNorm k (pEMean E - μs) ≤ Real.sqrt (20 + 10 * Cres) * psi (η + T / n) +
      Real.sqrt (8 / 5 * a * (3 * ZdkPoly d k ηc + Kmain n d Rinf R)) := by
  have hTn0 : (0 : ℝ) ≤ T / n := by positivity
  have hρ0 : 0 ≤ η + T / n := by linarith
  have hρ1 : η + T / n ≤ 1 := by linarith
  have hTn : (T : ℝ) ≤ n := by
    have h : (T : ℝ) / n ≤ 1 := by linarith
    rwa [div_le_one hn0] at h
  have hR : 0 ≤ R := (norm_nonneg _).trans hμ
  have hZ0 := Zdk_nonneg (n := n) (d := d) (k := k) ηc
  have hZP : Zdk n d k ηc ≤ ZdkPoly d k ηc := by
    have := Zdk_le (n := n) (d := d) (k := k) ηc
    unfold ZdkPoly; linarith
  have hK0 := Kmain_nonneg n d Rinf R
  refine pEA_sparseNorm_bound hE ha hn0 hη hρ8 hC hres hX (s := 1 + ηc * Real.log (1 / ηc))
    (e₀ := a * Zdk n d k ηc) (by linarith) (mul_nonneg (by positivity) (by linarith))
    (fun u hu hs => pEA_P2 hE ha u hu hs) (fun u hu hs => ?_)
  have hm := mainK_le (ι := DKAux d k) (X := X) (Xs := Xs) (T := (T : ℝ)) (ρ := η + T / n)
    (Nat.cast_nonneg T) hTn hρ0 hρ1 hR0 hR hXb hXsb (abs_coord_le_norm hμ) hu
  have h1 : (η + T / n) * (a * Zdk n d k ηc) ≤ a * ZdkPoly d k ηc :=
    (mul_le_of_le_one_left (by positivity) hρ1).trans (mul_le_mul_of_nonneg_left hZP ha)
  have h2 : a * mainK (DKAux d k) X Xs (T : ℝ) u μs (η + T / n) ≤ a * Kmain n d Rinf R :=
    mul_le_mul_of_nonneg_left hm ha
  nlinarith

/-- The top-`k` part: `‖Ẽ[μ̃] - Ẽ[μ(Y)]‖_{2,k} ≤ ψ̄ + √(a topkSlack)`. -/
theorem sparseNorm_meanT_sub_le {ι : Type} [Fintype ι]
    {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d} {T a : ℝ}
    {E : PseudoExpectation (DVar n d ι) 8} (hE : E.ApproxSatisfies (sys P eqs X T) a)
    (ha : 0 ≤ a) (hkd : P.k ≤ d) (hψ0 : 0 ≤ P.psiB) :
    sparseNorm P.k (WithLp.toLp 2 (meanT E) - pEMean (pERestrict E (Sum.inl_injective :
      Function.Injective (Sum.inl : PVar n d ι → DVar n d ι)))) ≤
      P.psiB + Real.sqrt (a * topkSlack (n := n) (ι := ι) P) := by
  have hts := topkSlack_nonneg (n := n) (ι := ι) P
  have hs0 := Real.sqrt_nonneg (a * topkSlack (n := n) (ι := ι) P)
  have hss := Real.sq_sqrt (mul_nonneg ha hts)
  refine sparseNorm_le_of_sum_sq (by positivity) fun S hS => ?_
  have h := topk_bound_le hE ha hkd S hS
  have e : ∀ j, (WithLp.toLp 2 (meanT E) - pEMean (pERestrict E (Sum.inl_injective :
      Function.Injective (Sum.inl : PVar n d ι → DVar n d ι)))) j =
      meanT E j - E (meanD j) := fun j => by
    rw [PiLp.sub_apply, pEMean_restrict]
  simp only [e]
  nlinarith

/-- **(S) Soundness** for a pseudoexpectation satisfying `𝒫^L_T` up to `a`: with
`ρ = η + ⌈T⌉/n ≤ 1/8`, `‖Ẽ[μ̃] - μ⋆‖_{2,k} ≤ (2 + √(20 + 10 C_res)) ψ(ρ) + sErr`. -/
theorem sound_deficit {ηc η Cres Rinf R a T : ℝ} {μs : Vec d} {X Xs : Fin n → Vec d}
    {E : PseudoExpectation (DVar n d (DKAux d P.k)) 8}
    (hn : 2 ≤ n) (hkd : P.k ≤ d)
    (hE : E.ApproxSatisfies (sys P (dkEqs n d P.k ηc) X T) a) (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hη : 0 < η) (hρ8 : η + (⌈T⌉₊ : ℝ) / n ≤ 1 / 8) (hC : 0 ≤ Cres)
    (hres : Resilient P.k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hηc : ηc * Real.log (1 / ηc) ≤ 2 * (η * Real.log (1 / η)))
    (hR0 : 0 ≤ Rinf) (hXb : ∀ i b, |X i b| ≤ Rinf) (hXsb : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ‖μs‖ ≤ R) (hψ0 : 0 ≤ P.psiB) (hψ : P.psiB ≤ 2 * psi η) :
    sparseNorm P.k (WithLp.toLp 2 (meanT E) - μs) ≤
      (2 + Real.sqrt (20 + 10 * Cres)) * psi (η + (⌈T⌉₊ : ℝ) / n) +
        sErr P n ηc Rinf R a := by
  set Tc := ⌈T⌉₊ with hTc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ : 0 ≤ (Tc : ℝ) - T := sub_nonneg.2 (Nat.le_ceil T)
  have hδ1 : (Tc : ℝ) - T ≤ 1 := by have := Nat.ceil_lt_add_one hT; linarith
  have hsqrt : 1 ≤ Real.sqrt n :=
    Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
  have hfac : 1 + 2 * ((Tc : ℝ) - T) / Real.sqrt n ≤ 3 := by
    have : 2 * ((Tc : ℝ) - T) / Real.sqrt n ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hE2 := approxSatisfies_sys_add hn hδ ha hE
  rw [show T + ((Tc : ℝ) - T) = (Tc : ℝ) by ring] at hE2
  have hE3 := hE2.weaken (show a * (1 + 2 * ((Tc : ℝ) - T) / Real.sqrt n) ≤ 3 * a by nlinarith)
  have hE4 := approxSatisfies_progSystemA hE3
  have h1 := pEA_sparseNorm_explicit (k := P.k) hE4
    (by linarith) hn0 hη hρ8 hC hres hX hηc hR0 hXb hXsb hμ
  have h2 := sparseNorm_meanT_sub_le hE ha hkd hψ0
  have h3 := sparseNorm_add_le P.k (WithLp.toLp 2 (meanT E) - pEMean (pERestrict E
    (Sum.inl_injective : Function.Injective (Sum.inl : PVar n d (DKAux d P.k) → _))))
    (pEMean (pERestrict E (Sum.inl_injective :
      Function.Injective (Sum.inl : PVar n d (DKAux d P.k) → _))) - μs)
  rw [sub_add_sub_cancel] at h3
  have hρη : η ≤ η + (Tc : ℝ) / n := le_add_of_nonneg_right (by positivity)
  have hψρ := psi_mono hη hρη hρ8
  unfold sErr
  nlinarith

/-- **(S) for feasible pseudoexpectations** (`a = slack P T`). -/
theorem sound_feasible {ηc η Cres Rinf R T : ℝ} {μs : Vec d} {X Xs : Fin n → Vec d}
    {E : PseudoExpectation (DVar n d (DKAux d P.k)) 8}
    (hn : 2 ≤ n) (hkd : P.k ≤ d) (hnuc : 0 ≤ P.nuc)
    (hE : Feasible P (dkEqs n d P.k ηc) X T E) (hT : 0 ≤ T)
    (hη : 0 < η) (hρ8 : η + (⌈T⌉₊ : ℝ) / n ≤ 1 / 8) (hC : 0 ≤ Cres)
    (hres : Resilient P.k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hηc : ηc * Real.log (1 / ηc) ≤ 2 * (η * Real.log (1 / η)))
    (hR0 : 0 ≤ Rinf) (hXb : ∀ i b, |X i b| ≤ Rinf) (hXsb : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ‖μs‖ ≤ R) (hψ0 : 0 ≤ P.psiB) (hψ : P.psiB ≤ 2 * psi η) :
    sparseNorm P.k (WithLp.toLp 2 (meanT E) - μs) ≤
      (2 + Real.sqrt (20 + 10 * Cres)) * psi (η + (⌈T⌉₊ : ℝ) / n) +
        sErr P n ηc Rinf R (slack P T) :=
  sound_deficit hn hkd hE (mul_nonneg hnuc (slackF_nonneg _ _)) hT hη hρ8 hC hres hX hηc hR0
    hXb hXsb hμ hψ0 hψ

/-- **(S) in the shape of `Volume.lean`'s `hsound`**, with `ρmax = 1/8 - 1/n` and
`B(T) = (2 + √(20 + 10 C_res)) ψ(η + ⌈T⌉/n) + sErr(slack P T)`. -/
theorem hsound_volume {ηc η Cres Rinf R : ℝ} {μs : Vec d} {X Xs : Fin n → Vec d}
    (hn : 2 ≤ n) (hkd : P.k ≤ d) (hnuc : 0 ≤ P.nuc) (hη : 0 < η) (hC : 0 ≤ Cres)
    (hres : Resilient P.k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hηc : ηc * Real.log (1 / ηc) ≤ 2 * (η * Real.log (1 / η)))
    (hR0 : 0 ≤ Rinf) (hXb : ∀ i b, |X i b| ≤ Rinf) (hXsb : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ‖μs‖ ≤ R) (hψ0 : 0 ≤ P.psiB) (hψ : P.psiB ≤ 2 * psi η) :
    ∀ T : ℝ, 0 ≤ T → T ≤ n → η + T / n ≤ 1 / 8 - 1 / n →
      ∀ E, Feasible P (dkEqs n d P.k ηc) X T E →
        sparseNorm P.k (WithLp.toLp 2 (meanT E) - μs) ≤
          (2 + Real.sqrt (20 + 10 * Cres)) * psi (η + (⌈T⌉₊ : ℝ) / n) +
            sErr P n ηc Rinf R (slack P T) := by
  intro T hT _ hρ E hE
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : (⌈T⌉₊ : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT).le
  have hρ8 : η + (⌈T⌉₊ : ℝ) / n ≤ 1 / 8 := by
    have : (⌈T⌉₊ : ℝ) / n ≤ T / n + 1 / n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hc hn0.le
    linarith
  exact sound_feasible hn hkd hnuc hE hT hη hρ8 hC hres hX hηc hR0 hXb hXsb hμ hψ0 hψ

/-! ### The `ℓ₁` consequence -/

theorem coeffNorm_sV_pm_le {ι : Type} (j : Fin d) :
    coeffNorm (sV j - muT j : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (sV j + muT j : MvPolynomial (DVar n d ι) ℝ) ≤ 4 := by
  have h1 : coeffNorm (sV j - muT j : MvPolynomial (DVar n d ι) ℝ) ≤ 2 := by
    rw [sub_eq_add_neg]
    refine (coeffNorm_add_le _ _).trans ?_
    simp [sV, muT, cand]; norm_num
  have h2 : coeffNorm (sV j + muT j : MvPolynomial (DVar n d ι) ℝ) ≤ 2 := by
    refine (coeffNorm_add_le _ _).trans ?_
    simp [sV, muT, cand]; norm_num
  linarith

/-- **The `ℓ₁` bound**: `‖Ẽ[μ̃]‖₁ ≤ L + a (√(d + L²) + 4d)`. -/
theorem l1_feasible {ι : Type} [Fintype ι] {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)}
    {X : Fin n → Vec d} {T a : ℝ} {E : PseudoExpectation (DVar n d ι) 8}
    (hE : E.ApproxSatisfies (sys P eqs X T) a) (ha : 0 ≤ a) :
    l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + a * (Real.sqrt (d + P.L ^ 2) + 4 * d) := by
  have h := mean_l1_le hE ha
  rw [coeffNorm_gL] at h
  have hs : ∑ j : Fin d, (coeffNorm (sV j - muT j : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (sV j + muT j : MvPolynomial (DVar n d ι) ℝ)) ≤ 4 * d := by
    calc _ ≤ ∑ _j : Fin d, (4 : ℝ) := Finset.sum_le_sum fun j _ => coeffNorm_sV_pm_le j
      _ = 4 * d := by simp; ring
  have := mul_le_mul_of_nonneg_left (add_le_add_left hs (Real.sqrt (d + P.L ^ 2))) ha
  show ∑ j, |meanT E j| ≤ _
  linarith

/-- The `ℓ₁` bound in the shape of `Volume.lean`'s `hl1`, with `ξ = a₀ (√(d + L²) + 4d)` for a
uniform bound `a₀` on the slack. -/
theorem hl1_volume {ι : Type} [Fintype ι] {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)}
    {X : Fin n → Vec d} (hnuc : 0 ≤ P.nuc) {a₀ : ℝ}
    (hslack : ∀ T : ℝ, 0 ≤ T → T ≤ n → slack P T ≤ a₀) :
    ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ E, Feasible P eqs X T E →
      l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + a₀ * (Real.sqrt (d + P.L ^ 2) + 4 * d) := by
  intro T hT hTn E hE
  have ha := mul_nonneg hnuc (slackF_nonneg P.kappa T)
  exact l1_feasible (hE.weaken (hslack T hT hTn)) (ha.trans (hslack T hT hTn))

end Sound

/-! ### (S′) The radius form -/

section Radius

variable {P : Params d m}

/-- A small profile gives a feasible pseudoexpectation at some `T ∈ [0, n]` with
`T < t + 1`. -/
theorem exists_feasible_of_profile_le {ι : Type} [Fintype ι]
    {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d} {t : ℝ}
    (ht : t < n) (h : profile P eqs X ≤ t) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ n ∧ T < t + 1 ∧ ∃ E, Feasible P eqs X T E := by
  classical
  unfold profile at h
  split_ifs at h with hex
  · obtain ⟨T, ⟨⟨hT0, hTn⟩, ⟨E, hE⟩⟩, hlt⟩ := exists_lt_of_csInf_lt
      (s := {T | T ∈ Set.Icc (0 : ℝ) n ∧ CertNP P eqs X T})
      (let ⟨T, hT, hc⟩ := hex; ⟨T, hT, hc⟩) (show _ < t + 1 by linarith)
    exact ⟨T, hT0, hTn, hlt, E, hE⟩
  · linarith

/-- The constant `C₀` of the radius form:
`(2 + √(20 + 10 C_res)) ψ(η + (5n/128 + 2)/n) + sErr(a₀)`. -/
def radC0 (P : Params d m) (n : ℕ) (η ηc Cres Rinf R a₀ : ℝ) : ℝ :=
  (2 + Real.sqrt (20 + 10 * Cres)) * psi (η + (5 * n / 128 + 2) / n) + sErr P n ηc Rinf R a₀

/-- **(S′) The radius form.** If `f_X(L) ≤ 5n/128` then
`‖μ⋆‖₁ ≤ L + a₀ (√(d + L²) + 4d) + C₀ √k`, for a `k`-sparse `μ⋆`, a uniform bound `a₀` on the
slack over `[0, n]`, and `η + (5n/128 + 2)/n ≤ 1/8`. -/
theorem l1_le_of_profile_le {ηc η Cres Rinf R a₀ : ℝ} {μs : Vec d} {X Xs : Fin n → Vec d}
    (hn : 2 ≤ n) (hkd : P.k ≤ d) (hnuc : 0 ≤ P.nuc)
    (hslack : ∀ T : ℝ, 0 ≤ T → T ≤ n → slack P T ≤ a₀)
    (hprof : profile P (dkEqs n d P.k ηc) X ≤ 5 * n / 128)
    (hη : 0 < η) (hρ₁ : η + (5 * n / 128 + 2) / n ≤ 1 / 8) (hC : 0 ≤ Cres)
    (hres : Resilient P.k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hηc : ηc * Real.log (1 / ηc) ≤ 2 * (η * Real.log (1 / η)))
    (hR0 : 0 ≤ Rinf) (hXb : ∀ i b, |X i b| ≤ Rinf) (hXsb : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ‖μs‖ ≤ R) (hψ0 : 0 ≤ P.psiB) (hψ : P.psiB ≤ 2 * psi η) (hsp : IsSparse P.k μs) :
    l1Norm μs ≤ P.L + a₀ * (Real.sqrt (d + P.L ^ 2) + 4 * d) +
      radC0 P n η ηc Cres Rinf R a₀ * Real.sqrt P.k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨T, hT0, hTn, hTlt, E, hE⟩ :=
    exists_feasible_of_profile_le (show 5 * (n : ℝ) / 128 < n by linarith) hprof
  have ha : slack P T ≤ a₀ := hslack T hT0 hTn
  have ha0 : 0 ≤ slack P T := mul_nonneg hnuc (slackF_nonneg _ _)
  have hE' := hE.weaken ha
  have hc : (⌈T⌉₊ : ℝ) ≤ 5 * n / 128 + 2 := by
    have := Nat.ceil_lt_add_one hT0; linarith
  have hcρ : η + (⌈T⌉₊ : ℝ) / n ≤ η + (5 * n / 128 + 2) / n := by
    have := div_le_div_of_nonneg_right hc hn0.le; linarith
  have hS := sound_deficit hn hkd hE' (ha0.trans ha) hT0 hη (hcρ.trans hρ₁) hC hres hX hηc
    hR0 hXb hXsb hμ hψ0 hψ
  have hL1 := l1_feasible hE' (ha0.trans ha)
  have hψρ := psi_mono (by positivity) hcρ hρ₁
  have hS' : sparseNorm P.k (WithLp.toLp 2 (meanT E) - μs) ≤ radC0 P n η ηc Cres Rinf R a₀ := by
    unfold radC0
    have := mul_le_mul_of_nonneg_left hψρ (by positivity : (0 : ℝ) ≤ 2 + Real.sqrt (20 + 10 * Cres))
    linarith
  have hl := l1_le_of_sparseNorm hsp (WithLp.toLp 2 (meanT E))
  have := mul_le_mul_of_nonneg_left hS' (Real.sqrt_nonneg (P.k : ℝ))
  nlinarith

end Radius

end SparseMean.Deficit
