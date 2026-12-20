module

public import ListDecoding.PublicRoots
public import ListDecoding.Recovery
public import MaxCut.StageTails

/-! The cited random-sign event for the program's actual fair sign tape. -/

@[expose] public section

namespace ListDecoding

open MaxCut Recovery PurePrivacy1694 PurePrivacy1694.SBMPartial.Cited
open scoped ENNReal

/-- The full projection tape has a uniform sign prefix, independent of the
number of fair bits reserved for the private sampler. -/
theorem finiteSignArrayLaw_prefix (s d tail : ℕ) :
    (MaxCut.coins (s ^ 2 * (d * d) + tail)).map
      (fun tape => MaxCut.signsOf (s ^ 2) d (tape.take (s ^ 2 * (d * d)))) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (s ^ 2) → Fin d → Fin d → Bool) := by
  rw [show (fun tape => MaxCut.signsOf (s ^ 2) d (List.take (s ^ 2 * (d * d)) tape)) =
    MaxCut.signsOf (s ^ 2) d ∘ List.take (s ^ 2 * (d * d)) by rfl,
    ← PMF.map_comp, MaxCut.coins_map_take, MaxCut.coins_map_signsOf]

/-- The chosen rational constants bound failure of the actual sign tape. -/
def FiniteSignRIPBudget (C_RIP c_RIP : ℚ) : Prop :=
  ∀ (p : Parameters) {n d : ℕ}, p.Valid n d 1 →
    let s := finiteSketchSide C_RIP c_RIP p d
    (MaxCut.coins (s ^ 2 * (d * d))).toOuterMeasure
      {bits | ¬ RIP (realSketch (signZ s (signsOf (s ^ 2) d bits))) (4 * finiteRecoveryRank p) (1 / 10)}
      ≤ ENNReal.ofReal ((p.β : ℝ) / 8)

private theorem log_div_beta_le_clogQ {β : ℚ} (hβ : 0 < β) :
    Real.log (16 / (β : ℝ)) ≤ (MaxCut.clogQ (16 / β) : ℝ) := by
  let u := MaxCut.clogQ ((16 : ℚ) / β)
  have hb : (0 : ℝ) < β := by exact_mod_cast hβ
  have hReal : (16 : ℝ) / (β : ℝ) ≤ (2 : ℝ) ^ u := by
    exact_mod_cast (MaxCut.le_two_pow_clogQ ((16 : ℚ) / β))
  have hLog := Real.log_le_log (show (0 : ℝ) < 16 / (β : ℝ) by positivity) hReal
  rw [Real.log_pow] at hLog
  have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ (u : ℝ) * Real.log 2 := hLog
    _ ≤ u := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg u)

set_option maxHeartbeats 3000000 in
/-- At fixed distortion, a rational upper bound for the cited size constant
also absorbs its exponential prefactor. A rational lower bound for the
cited rate then suffices at every valid input. -/
theorem exists_finiteSignRIPBudget (h : Cited.RandomSignRIP) :
    ∃ C_RIP c_RIP : ℚ, 1 ≤ C_RIP ∧ 0 < c_RIP ∧ FiniteSignRIPBudget C_RIP c_RIP := by
  obtain ⟨A₀, D₀, c₀, hA₀, hD₀, hc₀, hCite⟩ := h (1 / 10) (by norm_num) (by norm_num)
  let K := max 1 (max D₀ (A₀ / c₀))
  obtain ⟨C_RIP, hK, _⟩ := exists_rat_btwn (lt_add_one K)
  obtain ⟨c_RIP, hcR, hcR₀⟩ := exists_rat_btwn hc₀
  have hC₁ : 1 ≤ (C_RIP : ℝ) := (le_max_left _ _).trans hK.le
  have hC₀ : (0 : ℝ) < C_RIP := zero_lt_one.trans_le hC₁
  have hDR : D₀ ≤ (C_RIP : ℝ) := (le_max_left D₀ (A₀ / c₀)).trans ((le_max_right _ _).trans hK.le)
  have hAdiv : A₀ / c₀ ≤ (C_RIP : ℝ) := (le_max_right D₀ (A₀ / c₀)).trans
    ((le_max_right _ _).trans hK.le)
  refine ⟨C_RIP, c_RIP, by exact_mod_cast hC₁, by exact_mod_cast hcR, ?_⟩
  intro p n d hv
  let r := finiteRecoveryRank p
  let l := MaxCut.clogQ (16 / p.β)
  let s := finiteSketchSide C_RIP c_RIP p d
  let m := s ^ 2
  let R := min (4 * r) d
  obtain ⟨_, hd, ht, _, hα, _, _, _, hβ, _, _, _⟩ := hv
  have hβR : (0 : ℝ) < p.β := by exact_mod_cast hβ
  have hr : 0 < r := by
    unfold r
    rw [finiteRecoveryRank_eq p (by omega) hα, recoveryRank]
    apply Nat.ceil_pos.mpr
    have ha : (0 : ℝ) < p.α := by exact_mod_cast hα
    split <;> positivity
  have hR₁ : 1 ≤ R := le_min (by omega) hd
  have hRd : R ≤ d := min_le_right _ _
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hRr : (R : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast (show R ≤ 4 * r from min_le_left _ _)
  let q : ℚ := 4 * C_RIP * (d : ℚ) * (r : ℚ) + (l : ℚ) / c_RIP
  have hq : 0 < q := by
    have hC : 0 < C_RIP := by exact_mod_cast hC₀
    have hc : 0 < c_RIP := by exact_mod_cast hcR
    unfold q
    positivity
  have hM : 4 * (C_RIP : ℝ) * (d : ℝ) * (r : ℝ) + (l : ℝ) / (c_RIP : ℝ) ≤ (m : ℝ) := by
    have hceil := (ceilPowerRoot_spec (power := 2) (by decide) hq).1
    change q ≤ ((s : ℕ) : ℚ) ^ 2 at hceil
    have hh : (q : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hceil
    simpa only [q, m, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_div,
      Nat.cast_pow] using hh
  have hCore : 4 * (C_RIP : ℝ) * (d : ℝ) * (r : ℝ) ≤ (m : ℝ) :=
    (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (l : ℝ) / (c_RIP : ℝ))).trans hM
  have hDim : D₀ * (d : ℝ) * (R : ℝ) ≤ (m : ℝ) := by
    refine le_trans ?_ hCore
    calc
      _ ≤ (C_RIP : ℝ) * (d : ℝ) * (4 * (r : ℝ)) := by gcongr
      _ = _ := by ring
  have hLarge : (C_RIP : ℝ) ≤ 4 * (C_RIP : ℝ) * (d : ℝ) * (r : ℝ) := by
    calc _ = 1 * (C_RIP : ℝ) * 1 * 1 := by ring
         _ ≤ _ := by gcongr; norm_num
  have hAbsorb : A₀ ≤ c₀ * (4 * (C_RIP : ℝ) * (d : ℝ) * (r : ℝ)) := by
    have hh := (div_le_iff₀ hc₀).mp hAdiv
    rw [mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hLarge hc₀.le)
  have hLogBudget : (l : ℝ) ≤ c₀ * ((l : ℝ) / (c_RIP : ℝ)) := by
    calc
      _ = (c_RIP : ℝ) * ((l : ℝ) / (c_RIP : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcR₀.le (by positivity)
  have hExpArg : Real.log (A₀ * (16 / (p.β : ℝ))) ≤ c₀ * (m : ℝ) := by
    have hlogA : Real.log A₀ ≤ A₀ := (Real.log_le_sub_one_of_pos hA₀).trans (by linarith)
    calc
      _ = Real.log A₀ + Real.log (16 / (p.β : ℝ)) := Real.log_mul hA₀.ne' (by positivity)
      _ ≤ A₀ + (l : ℝ) := add_le_add hlogA (log_div_beta_le_clogQ hβ)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hM hc₀.le
        linarith only [hh, hAbsorb, hLogBudget]
  have hExp : A₀ * Real.exp (-c₀ * (m : ℝ)) ≤ (p.β : ℝ) / 8 := by
    have harg := Real.exp_le_exp.2 (show -c₀ * (m : ℝ) ≤ -Real.log (A₀ * (16 / (p.β : ℝ))) by linarith only [hExpArg])
    rw [Real.exp_neg, Real.exp_log (by positivity)] at harg
    calc
      _ ≤ A₀ * (A₀ * (16 / (p.β : ℝ)))⁻¹ := mul_le_mul_of_nonneg_left harg hA₀.le
      _ = (p.β : ℝ) / 16 := by field_simp
      _ ≤ _ := by linarith only [hβR]
  let P := Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin d → Fin d → Bool)
  let good : Set (Fin m → Fin d → Fin d → Bool) := {ξ | RankRIP R (1 / 10) ξ}
  have hevent := hCite d m R hd hR₁ hRd hDim
  have hbad : P.toOuterMeasure goodᶜ ≤ ENNReal.ofReal ((p.β : ℝ) / 8) := by
    exact (MaxCut.eventProb_compl_le P good hevent).trans (ENNReal.ofReal_le_ofReal hExp)
  let bad : Set (Fin m → Fin d → Fin d → Bool) :=
    {ξ | ¬ RIP (realSketch (signZ s ξ)) (4 * r) (1 / 10)}
  have hbad_subset : bad ⊆ goodᶜ := by
    intro ξ hξ hgood
    exact hξ (rip_of_rankRIP (le_refl R) hgood)
  have hprob := (P.toOuterMeasure.mono hbad_subset).trans hbad
  change (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin d → Fin d → Bool)).toOuterMeasure bad ≤ _ at hprob
  rw [← MaxCut.coins_map_signsOf m d, PMF.toOuterMeasure_map_apply] at hprob
  exact hprob

/-- The same probability bound at the fields used by the executable. -/
theorem finiteSignRIP_failure (c : FiniteConstants) (hRIP : FiniteSignRIPBudget c.C_RIP c.c_RIP)
    (p : Parameters) {n d : ℕ} (T ell : ℕ) (hv : p.Valid n d 1) :
    let cfg := chooseFiniteParameters c p n d T ell
    let s := cfg.signsSide
    (MaxCut.coins (s ^ 2 * (d * d))).toOuterMeasure
      {bits | ¬ RIP (realSketch (signZ s (signsOf (s ^ 2) d bits))) (4 * finiteRecoveryRank p) (1 / 10)}
      ≤ ENNReal.ofReal ((p.β : ℝ) / 8) := hRIP p hv

/-- The failure estimate also applies when the sign tape is read as a
prefix of the full fair projection tape. -/
theorem finiteSignRIP_failure_prefix (c : FiniteConstants) (hRIP : FiniteSignRIPBudget c.C_RIP c.c_RIP)
    (p : Parameters) {n d : ℕ} (T ell tail : ℕ) (hv : p.Valid n d 1) :
    let cfg := chooseFiniteParameters c p n d T ell
    let s := cfg.signsSide
    let a := s ^ 2 * (d * d)
    (MaxCut.coins (a + tail)).toOuterMeasure
      {bits | ¬ RIP (realSketch (signZ s (signsOf (s ^ 2) d (bits.take a)))) (4 * finiteRecoveryRank p) (1 / 10)}
      ≤ ENNReal.ofReal ((p.β : ℝ) / 8) := by
  intro cfg s a
  have h := finiteSignRIP_failure c hRIP p T ell hv
  change (MaxCut.coins a).toOuterMeasure _ ≤ _ at h
  rw [← MaxCut.coins_map_take a tail, PMF.toOuterMeasure_map_apply] at h
  exact h

end ListDecoding
