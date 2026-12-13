import SparseMean.Assembly.UtilSampler
import SparseMean.Assembly.SampleSize

/-!
# The absolute constants of the algorithm (`tuneOf`)

The record `Tune` of `Concrete.lean`, built from the cited constants `C_res` (of
`GaussianCore`), `C_A` (of `SparseRIP`) and `Cp` (of `HKMNPure`), with every field explicit:

* `M = ⌈30 + 20 C_res⌉` (`resNat`), a natural number with `√(20 + 10(2 C_res + 1)) ≤ M`;
* `C_rob = 8 (2 + M)` (`crobOf`), so `C_rob ≥ 8 (2 + √(20 + 10 (2 C_res + 1)))`;
* `c = 1/(3600 C_rob)` (`cOf`);
* `C_A = ⌈C_A⌉`, `C_p = ⌈Cp⌉`;
* `C₀ = 2 + M`;
* `K_ν = KnuS = 10^10`, `E_ν = EnuS = 12`.

## The conditions without `n`

* `tuneOf_c_pos`, `tuneOf_c_le`: `0 < c ≤ 1/12`;
* `tuneOf_Crob_ge`: `8 (2 + √(20 + 10 (2 C_res + 1))) ≤ C_rob`;
* `tuneOf_del0_le`: `72 δ̄₀ ≤ α` for `0 < α ≤ c`. From `δ̄₀ ≤ 2 C_rob ψ(7 η̂)`
  (`delta0Q_bounds`), `7 η̂ ≤ 14 η`, `log(1/(7η̂)) ≤ log(1/η) ≤ log(1/c) + 2 log(1/α) ≤ 3 log(1/α)`
  and `η √(log(1/α)) = cα`: `ψ(7η̂) ≤ 14 √3 cα ≤ (49/2) cα`, so `72 δ̄₀ ≤ 3528 C_rob c α ≤ α`.
* `c0_big`: the condition `C0_big` of `RadConds`. Its left side is bounded by a constant: the
  soundness error `radErr` is `K₁' ψ(η̂ + 5/128 + 2/n) + sErr(ν₀)` with
  `K₁' = 2 + √(20 + 10 (2 C_res + 1))`; the argument of `ψ` is at most `11/128 ≤ 1/8`, so
  `ψ(·) ≤ 1/2`; and `sErr(ν₀) ≤ δ̄₀/100`, `ν₀ (√(d + kR²) + 4d) ≤ δ̄₀/200` (`sErr_le`, `xi_le`).
  So the left side is at most `K₁'/2 + 1 ≤ K₁' ≤ C₀`. This uses only `ValidIn` and `SampConds`.
-/

open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit SparseMean.TM SparseMean.Deficit

/-! ### The definitions -/

/-- `M = ⌈30 + 20 C_res⌉`. -/
def resNat (Cres : ℝ) : ℕ := ⌈30 + 20 * Cres⌉₊

/-- `C_rob = 8 (2 + M)`. -/
def crobOf (Cres : ℝ) : ℚ := 8 * (2 + (resNat Cres : ℚ))

/-- `c = 1/(3600 C_rob)`. -/
def cOf (Cres : ℝ) : ℚ := 1 / (3600 * crobOf Cres)

/-- **The absolute constants**, from the cited constants `C_res`, `C_A`, `Cp`. -/
def tuneOf (Cres CA Cp : ℝ) : Tune where
  c := cOf Cres
  Crob := crobOf Cres
  CA := (⌈CA⌉₊ : ℚ)
  C0 := 2 + (resNat Cres : ℚ)
  Knu := KnuS
  Enu := EnuS
  Cp := ⌈Cp⌉₊

/-! ### The conditions without `n` -/

section Facts

variable {Cres CA Cp : ℝ}

theorem crobOf_ge_sixteen (Cres : ℝ) : 16 ≤ crobOf Cres := by
  unfold crobOf
  have : (0 : ℚ) ≤ resNat Cres := Nat.cast_nonneg _
  linarith

theorem crobOf_pos (Cres : ℝ) : 0 < crobOf Cres := by
  have := crobOf_ge_sixteen Cres
  linarith

theorem crobOf_cast (Cres : ℝ) : ((crobOf Cres : ℚ) : ℝ) = 8 * (2 + (resNat Cres : ℝ)) := by
  unfold crobOf
  push_cast
  ring

theorem cOf_cast (Cres : ℝ) : ((cOf Cres : ℚ) : ℝ) = 1 / (3600 * ((crobOf Cres : ℚ) : ℝ)) := by
  unfold cOf
  push_cast
  ring

/-- `C_rob c = 1/3600`. -/
theorem crob_mul_c (Cres : ℝ) :
    ((crobOf Cres : ℚ) : ℝ) * ((cOf Cres : ℚ) : ℝ) = 1 / 3600 := by
  have h : (0 : ℝ) < ((crobOf Cres : ℚ) : ℝ) := by exact_mod_cast crobOf_pos Cres
  rw [cOf_cast]
  field_simp

theorem tuneOf_c_pos : 0 < (tuneOf Cres CA Cp).c := by
  show 0 < cOf Cres
  unfold cOf
  have := crobOf_pos Cres
  positivity

theorem tuneOf_c_le : (tuneOf Cres CA Cp).c ≤ 1 / 12 := by
  show cOf Cres ≤ 1 / 12
  unfold cOf
  have := crobOf_ge_sixteen Cres
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem tuneOf_c_le_real : ((tuneOf Cres CA Cp).c : ℝ) ≤ 1 / 12 := by
  have := (Rat.cast_le (K := ℝ)).2 (tuneOf_c_le (Cres := Cres) (CA := CA) (Cp := Cp))
  push_cast at this
  exact this

theorem tuneOf_c_pos_real : (0 : ℝ) < ((tuneOf Cres CA Cp).c : ℝ) := by
  exact_mod_cast tuneOf_c_pos

theorem tuneOf_Crob_pos : 0 < (tuneOf Cres CA Cp).Crob := crobOf_pos Cres

/-- `K₁' = 2 + √(20 + 10 (2 C_res + 1)) ≤ 2 + M = C₀`. -/
theorem K1_le_resNat (hCres : 0 ≤ Cres) :
    2 + Real.sqrt (20 + 10 * (2 * Cres + 1)) ≤ 2 + (resNat Cres : ℝ) := by
  have h1 : Real.sqrt (20 + 10 * (2 * Cres + 1)) ≤ 20 + 10 * (2 * Cres + 1) :=
    sqrt_le_self_sz (by linarith)
  have h2 : 30 + 20 * Cres ≤ (resNat Cres : ℝ) := Nat.le_ceil _
  linarith

theorem tuneOf_C0_cast : (((tuneOf Cres CA Cp).C0 : ℚ) : ℝ) = 2 + (resNat Cres : ℝ) := by
  show (((2 + (resNat Cres : ℚ)) : ℚ) : ℝ) = _
  push_cast
  ring

theorem tuneOf_C0_nonneg : 0 ≤ (tuneOf Cres CA Cp).C0 := by
  show 0 ≤ 2 + (resNat Cres : ℚ)
  have : (0 : ℚ) ≤ resNat Cres := Nat.cast_nonneg _
  linarith

/-- **`C_rob ≥ 8 (2 + √(20 + 10 (2 C_res + 1)))`.** -/
theorem tuneOf_Crob_ge (hCres : 0 ≤ Cres) :
    8 * (2 + Real.sqrt (20 + 10 * (2 * Cres + 1))) ≤ (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ) := by
  show _ ≤ ((crobOf Cres : ℚ) : ℝ)
  rw [crobOf_cast]
  have := K1_le_resNat hCres
  linarith

/-- `C₀ ≥ K₁' = 2 + √(20 + 10 (2 C_res + 1))`. -/
theorem tuneOf_C0_ge (hCres : 0 ≤ Cres) :
    2 + Real.sqrt (20 + 10 * (2 * Cres + 1)) ≤ (((tuneOf Cres CA Cp).C0 : ℚ) : ℝ) := by
  rw [tuneOf_C0_cast]
  exact K1_le_resNat hCres

theorem tuneOf_CA_ge : CA ≤ (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) := by
  show CA ≤ (((⌈CA⌉₊ : ℕ) : ℚ) : ℝ)
  push_cast
  exact Nat.le_ceil _

theorem tuneOf_CA_nonneg : 0 ≤ (tuneOf Cres CA Cp).CA := by
  show (0 : ℚ) ≤ ((⌈CA⌉₊ : ℕ) : ℚ)
  exact Nat.cast_nonneg _

theorem tuneOf_Cp_ge : Cp ≤ ((tuneOf Cres CA Cp).Cp : ℝ) := Nat.le_ceil _

theorem tuneOf_Knu : KnuS ≤ (tuneOf Cres CA Cp).Knu := le_rfl

theorem tuneOf_Enu : EnuS ≤ (tuneOf Cres CA Cp).Enu := le_rfl

theorem tuneOf_OK : (tuneOf Cres CA Cp).OK := ⟨tuneOf_c_pos.le, tuneOf_Crob_pos.le⟩

/-- **`72 δ̄₀ ≤ α`** for `0 < α ≤ c`, with `δ̄₀ = delta0Q C_rob η̂`, `η̂ = etaQ c α`. -/
theorem tuneOf_del0_le {α : ℚ} (hα0 : 0 < α) (hαc : α ≤ (tuneOf Cres CA Cp).c) :
    72 * ((del0Hat (tuneOf Cres CA Cp) α : ℚ) : ℝ) ≤ α := by
  set T := tuneOf Cres CA Cp with hT
  have hc0 : 0 < T.c := tuneOf_c_pos
  have hc12 : T.c ≤ 1 / 12 := tuneOf_c_le
  have hc12R : (T.c : ℝ) ≤ 1 / 12 := tuneOf_c_le_real
  have hc0R : (0 : ℝ) < T.c := tuneOf_c_pos_real
  have hα0R : (0 : ℝ) < α := by exact_mod_cast hα0
  have hαcR : (α : ℝ) ≤ T.c := by exact_mod_cast hαc
  obtain ⟨hη0, hηh, hηh2, hηh64, hηq⟩ := UtilRad.etaHat_facts hc0 hc12 hα0 hαc
  set η := etaOf T.c α with hηdef
  set ηh : ℝ := ((etaHat T α : ℚ) : ℝ) with hηhdef
  have hCrob0 : 0 ≤ T.Crob := tuneOf_Crob_pos.le
  have h7 : 7 * etaHat T α ≤ 1 / 4 := by
    have : ((7 * etaHat T α : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hb := (delta0Q_bounds hCrob0 hηq h7).2
  have hdd : ((del0Hat T α : ℚ) : ℝ) = ((delta0Q T.Crob (etaHat T α) : ℚ) : ℝ) := rfl
  rw [← hdd, delta0] at hb
  -- the dummy size hypotheses give `log(1/η) ≤ log(1/c) + 2 log(1/α)`
  have H : SizeHyp 2 1 (1 : ℝ) (1 / 20 : ℝ) (α : ℝ) (2 : ℝ) (T.c : ℝ) :=
    { hk := le_rfl
      hkd := by norm_num
      hd := le_rfl
      hε0 := by norm_num
      hε1 := le_rfl
      hβ0 := by norm_num
      hβ1 := by norm_num
      hα0 := hα0R
      hαc := hαcR
      hc := by linarith
      hR := le_rfl }
  set L := Real.log (1 / (α : ℝ)) with hL
  have hL1 : 1 ≤ L := H.L_ge
  have hlogη := H.log_inv_eta_le
  have hlogc : Real.log (1 / (T.c : ℝ)) ≤ L :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hα0R hαcR)
  have h7pos : 0 < 7 * ηh := by positivity
  have hlog7 : Real.log (1 / (7 * ηh)) ≤ Real.log (1 / η) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hη0 (by linarith))
  have hlog3 : Real.log (1 / (7 * ηh)) ≤ 3 * L := by linarith
  have hsL : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hsq : Real.sqrt (Real.log (1 / (7 * ηh))) ≤ 7 / 4 * Real.sqrt L := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hηsL : η * Real.sqrt L = (T.c : ℝ) * α := H.eta_mul_sqrtL
  have hpsi : psi (7 * ηh) ≤ 49 / 2 * ((T.c : ℝ) * α) := by
    unfold psi
    have h1 : 7 * ηh * Real.sqrt (Real.log (1 / (7 * ηh))) ≤ 14 * η * (7 / 4 * Real.sqrt L) :=
      mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
    have e : 14 * η * (7 / 4 * Real.sqrt L) = 49 / 2 * (η * Real.sqrt L) := by ring
    rw [e, hηsL] at h1
    exact h1
  have hcm := crob_mul_c Cres
  have hCrobR : (0 : ℝ) ≤ T.Crob := by exact_mod_cast hCrob0
  have hCc : (T.Crob : ℝ) * T.c = 1 / 3600 := hcm
  have h2 : (T.Crob : ℝ) * psi (7 * ηh) ≤ (T.Crob : ℝ) * (49 / 2 * ((T.c : ℝ) * α)) :=
    mul_le_mul_of_nonneg_left hpsi hCrobR
  have e2 : (T.Crob : ℝ) * (49 / 2 * ((T.c : ℝ) * α)) = 49 / 2 * ((T.Crob : ℝ) * T.c) * α := by
    ring
  rw [e2, hCc] at h2
  linarith

end Facts

/-! ### The condition `C0_big` of `RadConds` -/

section C0Big

variable {T : Tune} {k d : ℕ} {R ε α β : ℚ} {n : ℕ} {Cres : ℝ}

/-- `ψ(x) ≤ 1/2` for `0 < x ≤ 1/8`. -/
theorem psi_le_half {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 8) : psi x ≤ 1 / 2 := by
  have := psi_mono hx0 hx le_rfl
  have hl : Real.log (1 / (1 / 8 : ℝ)) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 8) by norm_num)
    norm_num at this ⊢; linarith
  have hs : Real.sqrt (Real.log (1 / (1 / 8 : ℝ))) ≤ 3 := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith
  have : psi (1 / 8 : ℝ) ≤ 1 / 2 := by
    unfold psi; nlinarith [Real.sqrt_nonneg (Real.log (1 / (1 / 8 : ℝ)))]
  linarith

/-- **`C0_big` of `RadConds`.** On valid parameters with `SampConds` (at the resilience constant
`2 C_res + 1`), the soundness error `radErr` and the solver-slack term are at most
`K₁'/2 + 1 ≤ K₁'`, for `K₁' = 2 + √(20 + 10 (2 C_res + 1))`; so any `C₀ ≥ K₁'` works. The bound
does not depend on `n, d, k, R, ε, α, β`. -/
theorem c0_big (hv : ValidIn T (k, d, R, ε, α, β) n)
    (hS : SampConds T k d R ε α β n (2 * Cres + 1))
    (hC0 : 2 + Real.sqrt (20 + 10 * (2 * Cres + 1)) ≤ (T.C0 : ℝ)) :
    UtilRad.radErr T Cres k d R ε α β n +
      ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) *
        (Real.sqrt (d + k * (R : ℝ) ^ 2) + 4 * d) ≤ T.C0 := by
  obtain ⟨hk1, hkd, hd, -, -, -, -, -, -, hR2, hn⟩ := validIn_real hv
  obtain ⟨hδ0, hδs, -⟩ := del0_facts hv hS
  obtain ⟨hN1, hnN, hdN, hRbN, hNδ, hν⟩ := nuBase_facts hv hS
  obtain ⟨hψB0, -, hψB1⟩ := psiB_facts hv hS
  obtain ⟨-, hηcabs⟩ := etaC_facts hv hS
  obtain ⟨hη0, -⟩ := eta_facts hv hS
  have hRRb := Rbar_facts hv
  set P := (qpar Cst.dp (mkCst T k d R ε α β 0 n, ([] : List (List ℚ)), (0 : ℚ))).toParams
    with hP
  set ηc := etaC (sbClamp (sbarQ (etaHat T α))) with hηcdef
  set η : ℝ := ((etaHat T α : ℚ) : ℝ) with hηdef
  set δ : ℝ := ((del0Hat T α : ℚ) : ℝ) with hδdef
  set ν : ℝ := ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) with hνdef
  set N := nuBase n d (RbarQ R n d β) (del0Hat T α) with hNdef
  set Rb : ℝ := ((RbarQ R n d β : ℚ) : ℝ) with hRbdef
  have hν0 : 0 < ν := by
    rw [hνdef]; exact_mod_cast nu0Q_pos T n d (RbarQ R n d β) (del0Hat T α)
  have hd1 : 1 ≤ d := by omega
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hRN : (R : ℝ) ≤ N := by linarith
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  -- the soundness error
  have hPk : P.k = k := rfl
  have hPψ : P.psiB = ((psiQ (etaHat T α) : ℚ) : ℝ) := rfl
  have hZ := zdkPoly_le (k := P.k) (ηc := ηc) hd1 hkd hdN hηcabs
  have hK := kmain_le (n := n) (d := d) (Rinf := Rb) (R := R) hnN hdN hN1
    (by linarith) (by linarith)
  have hsErr : sErr P n ηc Rb R ν ≤ δ / 100 :=
    sErr_le P hN1 hν0.le hν hδ0.le hNδ le_rfl hZ hK (by rw [hPψ]; exact hψB0)
      (by rw [hPψ]; exact hψB1) hkd' hdN
  -- the `ψ` term
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : η + (5 * n / 128 + 2) / n ≤ 1 / 8 := by
    have e : (5 * (n : ℝ) / 128 + 2) / n = 5 / 128 + 2 / n := by field_simp
    have h2 : 2 / (n : ℝ) ≤ 2 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn64
    rw [e]
    linarith [hS.eta_le]
  have hx0 : 0 < η + (5 * n / 128 + 2) / n := by positivity
  have hψ := psi_le_half hx0 hx
  set K1 := 2 + Real.sqrt (20 + 10 * (2 * Cres + 1)) with hK1
  have hK10 : 2 ≤ K1 := two_le_K1 _
  have hrad : UtilRad.radErr T Cres k d R ε α β n ≤ K1 * (1 / 2) + δ / 100 := by
    have e : UtilRad.radErr T Cres k d R ε α β n =
        K1 * psi (η + (5 * n / 128 + 2) / n) + sErr P n ηc Rb R ν := rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left hψ (by linarith : (0 : ℝ) ≤ K1)
    linarith
  -- the solver-slack term
  set Lm : ℝ := Real.sqrt k * R with hLm
  have hsk : Real.sqrt k ≤ N := by
    have : Real.sqrt k ≤ k := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    linarith
  have hLm0 : 0 ≤ Lm := by positivity
  have hLmN : Lm ≤ 2 * N ^ 2 := by
    have : Lm ≤ N * N := mul_le_mul hsk hRN hR0 (by linarith)
    nlinarith
  have hxi := xi_le (d := d) hN1 hν0.le hν hδ0.le hNδ hLm0 hLmN hdN
  have hLsq : Lm ^ 2 = k * (R : ℝ) ^ 2 := by
    rw [hLm, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hLsq] at hxi
  linarith

end C0Big

end SparseMean.Assembly
