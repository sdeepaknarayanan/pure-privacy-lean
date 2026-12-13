import SparseMean.Utility
import SparseMean.SampleSize

/-!
# Theorem 10.1 at law level

`theorem10_1_law : SparseSound F → SparseRIP → Theorem10_1_Law F` (proof of `thm:sparse-main`).
-/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace SparseMean

theorem matMap_idMatrix {d : ℕ} (x : Vec d) : matMap (idMatrix d d) x = x := by
  ext i
  simp [matMap, idMatrix, Fin.val_inj]

theorem idMatrix_isRIP {m d : ℕ} (h : m = d) (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsRIP s δ (matMap (idMatrix m d)) := by
  subst h
  intro x _
  rw [matMap_idMatrix]
  constructor <;> nlinarith [sq_nonneg ‖x‖]

theorem signProb_empty (m d : ℕ) : signProb m d ∅ = 0 := by simp [signProb]

/-- (E1) fails with probability at most `β/8` (proof of Theorem 10.1, "Failure probability of
(E1)"). -/
theorem map_event {CA : ℝ} (hCA : 2 ≤ CA)
    (hRIP : ∀ (s d m : ℕ) (β : ℝ), 1 ≤ s → s ≤ d → 2 ≤ d → 0 < β → β < 1 →
      CA * (s * Real.log d + Real.log (1 / β)) ≤ m →
      signProb m d {σ | ¬ IsRIP s (1 / 10) (matMap (signMatrix σ))} ≤ ENNReal.ofReal β)
    {d k : ℕ} {β : ℝ} (hk : 1 ≤ k) (hd : 2 ≤ d) (hβ : 0 < β) (hβ1 : β < 1 / 10) :
    signProb (sketchDim CA d k β) d {σ | ¬ IsRIP (2 * k) (1 / 10) (sketchMap σ)} ≤
      ENNReal.ofReal (β / 8) := by
  set m := sketchDim CA d k β with hm
  set x := 2 * CA * (k * Real.log d + Real.log (8 / β)) with hx
  by_cases hmd : m = d
  · have : {σ : Fin m → Fin d → Bool | ¬ IsRIP (2 * k) (1 / 10) (sketchMap σ)} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      unfold sketchMap
      simp only [hmd, ↓reduceIte]
      exact idMatrix_isRIP hmd _ (by norm_num)
    rw [this, signProb_empty]
    exact bot_le
  · have hmx : m = ⌈x⌉₊ := by
      rcases le_total d ⌈x⌉₊ with h | h
      · exact absurd (by rw [hm]; unfold sketchDim; exact min_eq_left h) hmd
      · rw [hm]; unfold sketchDim; exact min_eq_right h
    have hlog8 : 0 ≤ Real.log (8 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
    have hlogd2 : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2k : 2 * k ≤ d := by
      by_contra h
      push Not at h
      apply hmd
      have hdk : (d : ℝ) < 2 * k := by exact_mod_cast h
      have hxd : (d : ℝ) < x := by
        have e0 : 2 * CA * (k * Real.log d) ≤ x := by
          rw [hx]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * CA) hlog8]
        have hkl : (k : ℝ) * Real.log 2 ≤ k * Real.log d :=
          mul_le_mul_of_nonneg_left hlogd2 (by linarith)
        have hkl0 : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
        have e1 : 4 * ((k : ℝ) * Real.log 2) ≤ 2 * CA * (k * Real.log d) := by nlinarith
        have e2 : 2 * (k : ℝ) < 4 * ((k : ℝ) * Real.log 2) := by nlinarith
        linarith
      have hdc : d ≤ ⌈x⌉₊ := by
        have := Nat.le_ceil x
        exact_mod_cast (lt_of_lt_of_le hxd this).le
      rw [hm]; unfold sketchDim; exact min_eq_left hdc
    have hset : {σ : Fin m → Fin d → Bool | ¬ IsRIP (2 * k) (1 / 10) (sketchMap σ)} =
        {σ | ¬ IsRIP (2 * k) (1 / 10) (matMap (signMatrix σ))} := by
      ext σ
      simp only [Set.mem_ofPred_eq, sketchMap, hmd, ↓reduceIte]
    rw [hset]
    refine hRIP (2 * k) d m (β / 8) (by omega) h2k hd (by positivity) (by linarith) ?_
    rw [show 1 / (β / 8) = 8 / β by field_simp, hmx]
    have := Nat.le_ceil x
    have : (↑(2 * k) : ℝ) = 2 * k := by push_cast; ring
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ CA) hlog8]

/-! ### Constants -/

/-- `B₁ = |log(1/(C_rob c))|`. -/
def constB1 (Crob c : ℝ) : ℝ := |Real.log (1 / (Crob * c))|
/-- `B₀ = log(4 + C₀) + B₁`. -/
def constB0 (Crob c : ℝ) : ℝ := Real.log (4 + constC0 Crob) + constB1 Crob c
/-- `E₁ = 2 + log(1/c)`. -/
def constE1 (c : ℝ) : ℝ := 2 + Real.log (1 / c)
/-- `M₀ = 4 C_A + 1`. -/
def constM0 (CA : ℝ) : ℝ := 4 * CA + 1
/-- The constant `C` of Theorem 10.1. -/
def constC (Csnd Crob CA c : ℝ) : ℝ :=
  2 * Csnd / c ^ 2 + 2048 + 16 * (constB0 Crob c + 2) / c +
    (64 * constM0 CA + 11 * (2 + constE1 c)) / c +
    (512 * constM0 CA * (1 + constB1 Crob c) + 512 * (2 + constE1 c)) + 1536 * constM0 CA

/-- The constant `c` of Theorem 10.1. -/
def constc (Crob : ℝ) : ℝ := min (1 / 64) (1 / (50400 * Crob ^ 2))

/-- The sample size (10.1) implies all conditions used in the proof of Theorem 10.1 after (E2):
the slack conditions of Lemma 10.11 and the conditions of Fact 10.15 in the form of Lemma 10.16. -/
theorem sample_conditions {Csnd Crob CA c : ℝ} (hCsnd : 0 < Csnd) (hCrob : 0 < Crob)
    (hCA : 2 ≤ CA) (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    {n d k : ℕ} {ε β α R : ℝ} (hk : 1 ≤ k) (hd : 2 ≤ d) (hε : 0 < ε)
    (hβ : 0 < β) (hβ1 : β < 1 / 10) (hα : 0 < α) (hαc : α ≤ c) (hR2 : 2 ≤ R)
    (hδ1 : delta0 Crob (etaOf c α) ≤ 1)
    (hδlow : Crob * (c * α) ≤ delta0 Crob (etaOf c α))
    (hn : constC Csnd Crob CA c * sampleBound d k ε β α R ≤ n) :
    0 < n ∧
    (Real.log ((coarseJ R : ℝ) + 1) + Real.log (1 / (β / 4 / 2))) / (ε / 4 / 2) ≤ n / 128 ∧
    (Real.log ((fineJ Crob (etaOf c α) : ℝ) + 1) + Real.log (1 / (β / 4 / 2))) / (ε / 4 / 2) ≤
      etaOf c α * n / 2 ∧
    (∀ η' : ℝ, 3 * etaOf c α ≤ η' → η' ≤ 1 / 8 - etaOf c α →
      8 * ((sketchDim CA d k β : ℝ) * Real.log (9 * η' / etaOf c α) +
        Real.log (1 / (β / 4 * (3 * etaOf c α)))) / (ε / 4 * η') ≤ n) ∧
    (∀ η' : ℝ, 1 / 8 - etaOf c α < η' → η' ≤ 1 →
      8 * ((sketchDim CA d k β : ℝ) * Real.log (3 * R / delta0 Crob (etaOf c α)) +
        Real.log (1 / (β / 4 * (3 * etaOf c α)))) / (ε / 4 * η') ≤ n) := by
  set η := etaOf c α with hηdef
  obtain ⟨hη0, hη64, hψη, hlogη⟩ := eta_facts hc0 hc64 hα hαc
  have hα64 : α ≤ 1 / 64 := hαc.trans hc64
  set δ0 := delta0 Crob η with hδ0def
  have hδ0pos : 0 < δ0 := lt_of_lt_of_le (by positivity) hδlow
  -- constants
  have hB1 : 0 ≤ constB1 Crob c := abs_nonneg _
  have hC0 : 0 ≤ constC0 Crob := mul_nonneg hCrob.le (psi_nonneg (by norm_num))
  have hB0 : 0 ≤ constB0 Crob c := add_nonneg (Real.log_nonneg (by linarith)) hB1
  have hE1 : 2 ≤ constE1 c := by
    have : 0 ≤ Real.log (1 / c) := log_inv_nonneg hc0 (by linarith)
    unfold constE1; linarith
  have hM0 : 0 ≤ constM0 CA := by unfold constM0; linarith
  set C := constC Csnd Crob CA c with hCdef
  set k1 := 2 * Csnd / c ^ 2
  set k3 := 16 * (constB0 Crob c + 2) / c
  set k4 := (64 * constM0 CA + 11 * (2 + constE1 c)) / c
  set k5 := 512 * constM0 CA * (1 + constB1 Crob c) + 512 * (2 + constE1 c)
  set k6 := 1536 * constM0 CA
  have hk1 : 0 ≤ k1 := by positivity
  have hk3 : 0 ≤ k3 := by positivity
  have hk4 : 0 ≤ k4 := by have := hE1; positivity
  have hk5 : 0 ≤ k5 := by have := hE1; positivity
  have hk6 : 0 ≤ k6 := by positivity
  have hCsum : C = k1 + 2048 + k3 + k4 + k5 + k6 := rfl
  -- the three terms of the sample size
  set a := Real.log (1 / α) with ha
  set s := Real.sqrt a with hs
  set lb := Real.log (1 / β) with hlb
  set kd := (k : ℝ) * Real.log d with hkd'
  set Q := kd + Real.log (1 / (α * β)) with hQ
  have ha1 : 1 ≤ a := one_le_log_inv_alpha hα hα64
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 ha1
  have hsα : s ≤ 1 / α := sqrt_log_le_inv hα (by linarith)
  have hss : s * s = a := Real.mul_self_sqrt (by linarith)
  have hlb1 : 1 ≤ lb := one_le_logInv_beta hβ hβ1
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hkd0 : 0 ≤ kd := by positivity
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hQab : Real.log (1 / (α * β)) = a + lb := by
    rw [show 1 / (α * β) = 1 / α * (1 / β) by field_simp, Real.log_mul (by positivity)
      (by positivity)]
  have hsα1 : 1 ≤ s / α := by rw [le_div_iff₀ hα]; linarith
  set T1 := ((k : ℝ) ^ 2 * Real.log d + lb) / α ^ 2
  set T2 := s / (α * ε) * Q
  set T3 := Real.log R / ε * (kd + lb)
  have hQge : kd + a + lb ≤ Q := by rw [hQ, hQab]; linarith
  have hT1 : 0 ≤ T1 := by positivity
  have hT2 : 0 ≤ T2 := by have : 0 ≤ Q := by linarith
                          positivity
  have hT3 : 0 ≤ T3 := by positivity
  have hsb : sampleBound d k ε β α R = T1 + T2 + T3 := rfl
  rw [hsb] at hn
  have hCpos : 0 < C := by rw [hCsum]; positivity
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hCT : C * T1 + C * T2 + C * T3 ≤ n := by
    have e : C * (T1 + T2 + T3) = C * T1 + C * T2 + C * T3 := by ring
    linarith
  have hCT1 := mul_nonneg hCpos.le hT1
  have hCT2 := mul_nonneg hCpos.le hT2
  have hCT3 := mul_nonneg hCpos.le hT3
  have hle1 : ∀ x : ℝ, x ≤ C → x * T1 ≤ n := fun x hx => by
    have := mul_le_mul_of_nonneg_right hx hT1; linarith
  have hle2 : ∀ x : ℝ, x ≤ C → x * T2 ≤ n := fun x hx => by
    have := mul_le_mul_of_nonneg_right hx hT2; linarith
  have hle23 : ∀ x y : ℝ, x ≤ C → y ≤ C → x * T2 + y * T3 ≤ n := fun x y hx hy => by
    have := mul_le_mul_of_nonneg_right hx hT2
    have := mul_le_mul_of_nonneg_right hy hT3
    linarith
  have hT2e : Q ≤ T2 * ε := by
    have : T2 * ε = s / α * Q := by simp only [T2]; field_simp
    rw [this]; nlinarith
  have hT2lb : lb / ε ≤ T2 := by rw [div_le_iff₀ hε]; linarith
  have hT2a : (kd + lb) * a ≤ T2 * ε := by
    have h1 : a ≤ s / α := by
      rw [← hss]; calc s * s ≤ s * (1 / α) := mul_le_mul_of_nonneg_left hsα (by linarith)
        _ = s / α := by ring
    have : T2 * ε = s / α * Q := by simp only [T2]; field_simp
    rw [this]
    calc (kd + lb) * a ≤ (kd + lb) * (s / α) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ Q * (s / α) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = s / α * Q := by ring
  -- the slack conditions of Lemma 10.11
  have hτc : (Real.log ((coarseJ R : ℝ) + 1) + Real.log (1 / (β / 4 / 2))) / (ε / 4 / 2) ≤
      n / 128 := by
    refine le_trans (cond_coarse hR2 hβ hβ1 hε) ?_
    have hT3R : Real.log R / ε ≤ T3 := by
      calc Real.log R / ε = Real.log R / ε * 1 := by ring
        _ ≤ T3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have := hle23 2048 2048 (by rw [hCsum]; linarith) (by rw [hCsum]; linarith)
    linarith
  have hτf : (Real.log ((fineJ Crob η : ℝ) + 1) + Real.log (1 / (β / 4 / 2))) / (ε / 4 / 2) ≤
      η * n / 2 :=
    le_trans (cond_fine hCrob hc0 hα hβ hβ1 hε hδ1 hδlow)
      (fine_final hB0 ha1 (by linarith) hs1 hc0 hα hε (by linarith)
        (hle2 k3 (by rw [hCsum]; linarith)))
  -- the conditions of Fact 10.15
  have hm := sketchDim_le (by linarith) (by omega : 1 ≤ d) hβ hβ1 (CA := CA) (k := k)
  obtain ⟨hℓ0, hℓ⟩ := ell_bounds hβ hβ1 hη0 hη64 hlogη
  have hEM1 : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ 1 / 8 - η →
      8 * ((sketchDim CA d k β : ℝ) * Real.log (9 * η' / η) +
        Real.log (1 / (β / 4 * (3 * η)))) / (ε / 4 * η') ≤ n := fun η' h3 _ =>
    le_trans (cond_em1 (Nat.cast_nonneg _) hη0 hε hℓ0 h3)
      (em1_final hm hℓ hE1 hM0 hkd0 (by linarith) (by linarith) hQge hs1 hc0 hα hε
        (hle2 k4 (by rw [hCsum]; linarith)))
  obtain ⟨hlog3R, hlog3R'⟩ := log3R_bounds hR2 hδ1 hCrob hc0 hα hδlow ha1
  have hT3e : T3 * ε = Real.log R * (kd + lb) := by simp only [T3]; field_simp
  have hEM2' := em2_condition (E1 := constE1 c) hm (Nat.cast_nonneg _) hlog3R hlog3R' hℓ0 hℓ hM0
    (abs_nonneg _) (by linarith) (by linarith) hkd0 (by linarith) hη64 hε hT2a
    (by linarith) hT3e (hle23 k5 k6 (by rw [hCsum]; linarith) (by rw [hCsum]; linarith))
  have hEM2 : ∀ η' : ℝ, 1 / 8 - η < η' → η' ≤ 1 →
      8 * ((sketchDim CA d k β : ℝ) * Real.log (3 * R / δ0) +
        Real.log (1 / (β / 4 * (3 * η)))) / (ε / 4 * η') ≤ n := fun η' h8 _ => hEM2' η' h8
  exact ⟨hnpos, hτc, hτf, hEM1, hEM2⟩

/-- (E3) and (E4) fail with probability at most `β/2` on (E1) and (E2), for the parameters of
Theorem 10.1 under the sample size (10.1). -/
theorem inner_bound (F : CertFamily) {Csnd Crob CA c : ℝ} (hCsnd : 0 < Csnd) (hCrob : 0 < Crob)
    (hCA : 2 ≤ CA) (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    {n d k : ℕ} {ε β α R : ℝ} (hk : 1 ≤ k) (hd : 2 ≤ d) (hε : 0 < ε)
    (hβ : 0 < β) (hβ1 : β < 1 / 10) (hα : 0 < α) (hαc : α ≤ c) (hR2 : 2 ≤ R)
    (hδ1 : delta0 Crob (etaOf c α) ≤ 1) (h60 : 60 * delta0 Crob (etaOf c α) ≤ α)
    (hδlow : Crob * (c * α) ≤ delta0 Crob (etaOf c α))
    (hn : constC Csnd Crob CA c * sampleBound d k ε β α R ≤ n)
    (μs : Vec d) (hμ : IsSparse k μs) (hμR : ‖μs‖ ≤ R)
    (A : Vec d →ₗ[ℝ] Vec (sketchDim CA d k β)) (hσ' : IsRIP (2 * k) (1 / 10) A)
    (X : Fin n → Vec d) (hsound : SoundConclusions F k R (etaOf c α) Crob A μs X) :
    algLaw F k R (etaOf c α) ε Crob A X
        {o | ¬ ((∃ z : Vec d, ‖A z - o.2‖ ≤ 10 * delta0 Crob (etaOf c α)) ∧
          ∀ z : Vec d, IsBPMin A o.2 (10 * delta0 Crob (etaOf c α)) z → ‖z - μs‖ ≤ α)}
      ≤ ENNReal.ofReal (β / 2) := by
  obtain ⟨hη0, hη64, -, -⟩ := eta_facts hc0 hc64 hα hαc
  obtain ⟨hnpos, hτc, hτf, hEM1, hEM2⟩ := sample_conditions hCsnd hCrob hCA hc0 hc64 hk hd hε
    hβ hβ1 hα hαc hR2 hδ1 hδlow hn
  exact utility_fixed hk hnpos hR2 hη0 hη64 hε hβ (by linarith) hCrob hδ1 h60 hsound hσ' hμ hμR
    hτc hτf hEM1 hEM2

/-- The utility part of Theorem 10.1 for fixed parameters. -/
theorem utility_main (F : CertFamily) {Csnd Crob CA c : ℝ} (hCsnd : 0 < Csnd) (hCrob : 0 < Crob)
    (hCA : 2 ≤ CA) (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    (hSound : ∀ (n d m k : ℕ) (R η β : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (μs : Vec d),
      1 ≤ k → k ≤ d → 2 ≤ d → 2 ≤ R → 0 < η → η ≤ 1 / 8 → 0 < β → β < 1 →
      IsSparse k μs → ‖μs‖ ≤ R → ‖A μs‖ ≤ 2 * R →
      Csnd * (k ^ 2 * Real.log d + Real.log (1 / β)) / psi η ^ 2 ≤ n →
      sampleLaw μs n
          {Xs | ¬ ∀ X : Fin n → Vec d, IsCorruption η Xs X →
            SoundConclusions F k R η Crob A μs X} ≤ ENNReal.ofReal β)
    (hRIPc : ∀ (s d m : ℕ) (β : ℝ), 1 ≤ s → s ≤ d → 2 ≤ d → 0 < β → β < 1 →
      CA * (s * Real.log d + Real.log (1 / β)) ≤ m →
      signProb m d {σ | ¬ IsRIP s (1 / 10) (matMap (signMatrix σ))} ≤ ENNReal.ofReal β)
    {n d k : ℕ} {ε β α R : ℝ} (hk : 1 ≤ k) (hkd : k ≤ d) (hd : 2 ≤ d) (hε : 0 < ε)
    (hβ : 0 < β) (hβ1 : β < 1 / 10) (hα : 0 < α) (hαc : α ≤ c) (hR2 : 2 ≤ R)
    (hδ1 : delta0 Crob (etaOf c α) ≤ 1) (h60 : 60 * delta0 Crob (etaOf c α) ≤ α)
    (hδlow : Crob * (c * α) ≤ delta0 Crob (etaOf c α))
    (hn : constC Csnd Crob CA c * sampleBound d k ε β α R ≤ n)
    (μs : Vec d) (hμ : IsSparse k μs) (hμR : ‖μs‖ ≤ R) :
    ∃ Gmap : Set (Fin (sketchDim CA d k β) → Fin d → Bool),
      signProb _ d Gmapᶜ ≤ ENNReal.ofReal (β / 8) ∧
      ∀ σ ∈ Gmap, ∃ Gdata : Set (Fin n → Vec d),
        sampleLaw μs n Gdataᶜ ≤ ENNReal.ofReal (β / 4) ∧
        ∀ Xs ∈ Gdata, ∀ η₀ : ℝ, η₀ ≤ etaOf c α → ∀ X : Fin n → Vec d,
          IsCorruption η₀ Xs X →
          algLaw F k R (etaOf c α) ε Crob (sketchMap σ) X
              {o | ¬ ((∃ z : Vec d, ‖sketchMap σ z - o.2‖ ≤ 10 * delta0 Crob (etaOf c α)) ∧
                ∀ z : Vec d, IsBPMin (sketchMap σ) o.2 (10 * delta0 Crob (etaOf c α)) z →
                  ‖z - μs‖ ≤ α)}
            ≤ ENNReal.ofReal (β / 2) := by
  set η := etaOf c α with hηdef
  obtain ⟨hη0, hη64, hψη, _⟩ := eta_facts hc0 hc64 hα hαc
  have hB1 : 0 ≤ constB1 Crob c := abs_nonneg _
  have hC0 : 0 ≤ constC0 Crob := mul_nonneg hCrob.le (psi_nonneg (by norm_num))
  have hB0 : 0 ≤ constB0 Crob c := add_nonneg (Real.log_nonneg (by linarith)) hB1
  have hE1 : 2 ≤ constE1 c := by
    have : 0 ≤ Real.log (1 / c) := log_inv_nonneg hc0 (by linarith)
    unfold constE1; linarith
  have hM0 : 0 ≤ constM0 CA := by unfold constM0; linarith
  -- `n ≥ k₁ T₁`
  have hT23 : 0 ≤ sampleBound d k ε β α R - ((k : ℝ) ^ 2 * Real.log d + Real.log (1 / β)) / α ^ 2 := by
    have hα64 : α ≤ 1 / 64 := hαc.trans hc64
    have ha1 := one_le_log_inv_alpha hα hα64
    have hlb1 := one_le_logInv_beta hβ hβ1
    have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hQab : Real.log (1 / (α * β)) = Real.log (1 / α) + Real.log (1 / β) := by
      rw [show 1 / (α * β) = 1 / α * (1 / β) by field_simp, Real.log_mul (by positivity)
        (by positivity)]
    unfold sampleBound
    rw [hQab]
    have : 0 ≤ Real.sqrt (Real.log (1 / α)) / (α * ε) *
        (k * Real.log d + (Real.log (1 / α) + Real.log (1 / β))) := by positivity
    have : 0 ≤ Real.log R / ε * (k * Real.log d + Real.log (1 / β)) := by positivity
    linarith
  have hT1 : 0 ≤ ((k : ℝ) ^ 2 * Real.log d + Real.log (1 / β)) / α ^ 2 := by
    have hlb1 := one_le_logInv_beta hβ hβ1
    have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    positivity
  have hk1C : 2 * Csnd / c ^ 2 ≤ constC Csnd Crob CA c := by
    unfold constC
    have : 0 ≤ 16 * (constB0 Crob c + 2) / c := by positivity
    have : 0 ≤ (64 * constM0 CA + 11 * (2 + constE1 c)) / c := by have := hE1; positivity
    have : 0 ≤ 512 * constM0 CA * (1 + constB1 Crob c) + 512 * (2 + constE1 c) := by
      have := hE1; positivity
    have : 0 ≤ 1536 * constM0 CA := by positivity
    linarith
  have hk1T : 2 * Csnd / c ^ 2 * (((k : ℝ) ^ 2 * Real.log d + Real.log (1 / β)) / α ^ 2) ≤ n := by
    have h1 := mul_le_mul_of_nonneg_right hk1C hT1
    have h2 := mul_le_mul_of_nonneg_left hT23 (le_trans (by positivity) hk1C)
    nlinarith
  -- (E1)
  refine ⟨{σ | IsRIP (2 * k) (1 / 10) (sketchMap σ)},
    map_event hCA hRIPc hk hd hβ hβ1, ?_⟩
  intro σ hσ
  set A := sketchMap σ
  have hσ' : IsRIP (2 * k) (1 / 10) A := hσ
  have hA2 := norm_le_two_of_rip hσ'
  have hAμ : ‖A μs‖ ≤ 2 * R := by have := hA2 μs hμ; linarith
  -- (E2)
  have hN1 : Csnd * ((k : ℝ) ^ 2 * Real.log d + Real.log (1 / (β / 4))) / psi η ^ 2 ≤ n :=
    le_trans (cond_sound hCsnd.le hc0 hα hβ hβ1 (by positivity) hψη) hk1T
  have hsnd := hSound n d (sketchDim CA d k β) k R η (β / 4) A μs hk hkd hd hR2 hη0
    (by linarith) (by positivity) (by linarith) hμ hμR hAμ hN1
  refine ⟨{Xs | ∀ X : Fin n → Vec d, IsCorruption η Xs X →
    SoundConclusions F k R η Crob A μs X}, hsnd, ?_⟩
  intro Xs hXs η₀ hη₀ X hX
  have hXη : IsCorruption η Xs X := le_trans hX
    (mul_le_mul_of_nonneg_right hη₀ (Nat.cast_nonneg n))
  exact inner_bound F hCsnd hCrob hCA hc0 hc64 hk hd hε hβ hβ1 hα hαc hR2 hδ1 h60 hδlow hn
    μs hμ hμR A hσ' X (hXs X hXη)

/-- **Theorem 10.1** (`thm:sparse-main`) at law level, from Lemma 10.6 (`SparseSound`, proved for
`paperFamily` in `Robust/Sound.lean`) and Fact 6.26 (`SparseRIP`, cited). -/
theorem theorem10_1_law (F : CertFamily) (hS : SparseSound F) (hR : SparseRIP) :
    Theorem10_1_Law F := by
  obtain ⟨Csnd, Crob, hCsnd, hCrob, hSound⟩ := hS
  obtain ⟨CA, hCA, hRIPc⟩ := hR
  set c : ℝ := constc Crob with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc64 : c ≤ 1 / 64 := min_le_left _ _
  have hcC : Crob * Real.sqrt (14 * c) ≤ 1 / 60 := by
    have h1 : c ≤ 1 / (50400 * Crob ^ 2) := min_le_right _ _
    have h2 : Real.sqrt (14 * c) ≤ Real.sqrt (1 / (3600 * Crob ^ 2)) :=
      Real.sqrt_le_sqrt (by
        calc 14 * c ≤ 14 * (1 / (50400 * Crob ^ 2)) := by linarith
          _ = 1 / (3600 * Crob ^ 2) := by field_simp; norm_num)
    have h3 : Real.sqrt (1 / (3600 * Crob ^ 2)) = 1 / (60 * Crob) := by
      rw [show 1 / (3600 * Crob ^ 2) = (1 / (60 * Crob)) ^ 2 by field_simp; norm_num,
        Real.sqrt_sq (by positivity)]
    rw [h3] at h2
    calc Crob * Real.sqrt (14 * c) ≤ Crob * (1 / (60 * Crob)) :=
          mul_le_mul_of_nonneg_left h2 hCrob.le
      _ = 1 / 60 := by field_simp
  have hB1 : 0 ≤ constB1 Crob c := abs_nonneg _
  have hC0 : 0 ≤ constC0 Crob := mul_nonneg hCrob.le (psi_nonneg (by norm_num))
  have hB0 : 0 ≤ constB0 Crob c := add_nonneg (Real.log_nonneg (by linarith)) hB1
  have hE1 : 2 ≤ constE1 c := by
    have : 0 ≤ Real.log (1 / c) := log_inv_nonneg hc0 (by linarith)
    unfold constE1; linarith
  have hM0 : 0 ≤ constM0 CA := by unfold constM0; linarith
  have hCpos : 0 < constC Csnd Crob CA c := by
    unfold constC; have := hE1; positivity
  refine ⟨constC Csnd Crob CA c, c, Crob, CA, hCpos, hc0, hCrob, by linarith, ?_⟩
  intro n d k ε β α R hk hkd hd hε hε1 hβ hβ1 hα hαc hR2
  set η := etaOf c α with hηdef
  obtain ⟨hη0, hη64, hψη, _⟩ := eta_facts hc0 hc64 hα hαc
  have hψ7 := psi_seven_eta_le hc0 hc64 hα hαc
  have hδup : delta0 Crob η ≤ α / 60 := by
    have : delta0 Crob η ≤ Crob * (Real.sqrt (14 * c) * α) :=
      mul_le_mul_of_nonneg_left hψ7 hCrob.le
    nlinarith
  have hα64 : α ≤ 1 / 64 := hαc.trans hc64
  have hδ1 : delta0 Crob η ≤ 1 := by linarith
  have h60 : 60 * delta0 Crob η ≤ α := by linarith
  have hδlow : Crob * (c * α) ≤ delta0 Crob η := by
    have : psi η ≤ psi (7 * η) := psi_mono hη0 (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left (hψη.trans this) hCrob.le
  refine ⟨?_, ?_⟩
  · intro A
    refine ⟨fun X => algLaw_isProbability k (by linarith) hε.le A X, ?_⟩
    intro Ω _ post hpost
    exact PureDP.map (algLaw_pureDP k hη0 (by linarith) (by linarith) hε.le hCrob.le A) hpost
  · intro hn μs hμ hμR
    exact utility_main F hCsnd hCrob hCA hc0 hc64 hSound hRIPc hk hkd hd hε hβ hβ1 hα hαc hR2
      hδ1 h60 hδlow hn μs hμ hμR

end SparseMean
