import SparseMean.Privacy
import SparseMean.Arith

/-!
# Utility of Algorithm 10.18 on the good events (proof of Theorem 10.1)

* `accurate_of_good`: "Accuracy on the good events": on (E1)–(E4) step 5 is feasible and every
  minimizer is within `60 δ₀` of `μ⋆`.
* `utility_fixed`: for a fixed sketch with (E1), fixed samples with (E2) and a fixed corruption,
  (E3) and (E4) fail with probability at most `β/2` (Lemma 10.11 with `β/4`, Lemma 10.16 and
  Fact 10.15 with `3η`, `ε/4`, `β/4`), under explicit sample-size conditions.
-/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace SparseMean

variable {F : CertFamily} {n d m : ℕ}

theorem norm_le_two_of_rip {k : ℕ} {A : Vec d →ₗ[ℝ] Vec m} (h : IsRIP (2 * k) (1 / 10) A) :
    ∀ x : Vec d, IsSparse k x → ‖A x‖ ≤ 2 * ‖x‖ := by
  intro x hx
  have := (h x (isSparse_mono (by omega) hx)).2
  have h2 : ‖A x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The law of the transcript on an arbitrary event. -/
theorem algLaw_apply_any (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (B : Set (ℝ × Vec m)) :
    algLaw F k R η ε Crob A X B =
      ∑ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
        ENNReal.ofReal (coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2) *
          thetaLaw F k R η ε Crob A X (radiusOf k Crob η q.1 q.2)
            (Prod.mk (radiusOf k Crob η q.1 q.2) ⁻¹' B) := by
  unfold algLaw
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_apply, (measurableEmbedding_prodMk_left _).map_apply, smul_eq_mul]

/-- **Accuracy on the good events** (proof of Theorem 10.1). -/
theorem accurate_of_good {k : ℕ} (hk : 1 ≤ k) {R η Crob α : ℝ} {A : Vec d →ₗ[ℝ] Vec m}
    {μs : Vec d} {X : Fin n → Vec d} (hn : 0 < n) (hη : 0 < η) (hη64 : η ≤ 1 / 64)
    (hC : 0 < Crob) (h60 : 60 * delta0 Crob η ≤ α)
    (hsound : SoundConclusions F k R η Crob A μs X) (hRIP : IsRIP (2 * k) (1 / 10) A)
    (hμ : IsSparse k μs) {L : ℝ} (hLL : L ≤ l1Norm μs + Real.sqrt k * delta0 Crob η)
    {θ : Vec m} (hθ : (score F k R η A X L (delta0 Crob η) θ : ℝ) ≤ 2 * (3 * η) * n) :
    (∃ z : Vec d, ‖A z - θ‖ ≤ 10 * delta0 Crob η) ∧
      ∀ z : Vec d, IsBPMin A θ (10 * delta0 Crob η) z → ‖z - μs‖ ≤ α := by
  set δ0 := delta0 Crob η with hδ0
  have hδ0pos : 0 < δ0 := mul_pos hC (psi_pos (by linarith) (by linarith))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hlt : score F k R η A X L δ0 θ < n := by
    have : (score F k R η A X L δ0 θ : ℝ) < n := by nlinarith
    exact_mod_cast this
  obtain ⟨x, hx, hθx⟩ := score_spec hlt
  set T := ⌊6 * η * n⌋₊
  have hTn : T ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hsT : score F k R η A X L δ0 θ ≤ T := Nat.le_floor (by linarith)
  have hxT : x ∈ F.M k R η A X T ∩ l1Ball d L := ⟨F.mono k R η A X _ _ hsT hx.1, hx.2⟩
  have hTr : (T : ℝ) / n ≤ 6 * η := by
    rw [div_le_iff₀ hnR]; exact Nat.floor_le (by positivity)
  have hρ7 : η + T / n ≤ 7 * η := by linarith
  have hsk' := sketch_lemma F (by omega) hsound (norm_le_two_of_rip hRIP) hμ hTn
    (by linarith) hLL hxT
  have hψ : psi (η + T / n) ≤ psi (7 * η) :=
    psi_mono (by positivity) hρ7 (by linarith)
  have h2 : 2 * (Real.sqrt k * δ0) / Real.sqrt k = 2 * δ0 := by field_simp
  have hfeas : ‖A μs - θ‖ ≤ 10 * δ0 := by
    have h1 : ‖A x - A μs‖ ≤ 8 * δ0 := by
      have := mul_le_mul_of_nonneg_left hψ hC.le
      have e : Crob * psi (7 * η) = δ0 := rfl
      rw [h2] at hsk'
      linarith
    calc ‖A μs - θ‖ = ‖(θ - A x) + (A x - A μs)‖ := by rw [← norm_neg]; congr 1; abel
      _ ≤ ‖θ - A x‖ + ‖A x - A μs‖ := norm_add_le _ _
      _ ≤ 10 * δ0 := by linarith
  refine ⟨⟨μs, hfeas⟩, fun z hz => ?_⟩
  have := bp_minimizer_bound (by omega) hRIP hμ hfeas hz
  linarith

/-- (E3) and (E4) fail with probability at most `β/2`, for a fixed sketch satisfying (E1), fixed
samples satisfying (E2) and a fixed `η`-corruption `X`, under the slack conditions of
Lemma 10.11 and the conditions of Fact 10.15 in the form given by Lemma 10.16. -/
theorem utility_fixed {k : ℕ} (hk : 1 ≤ k) {R η ε β Crob α : ℝ} {A : Vec d →ₗ[ℝ] Vec m}
    {μs : Vec d} {X : Fin n → Vec d} (hn : 0 < n) (hR : 2 ≤ R) (hη : 0 < η)
    (hη64 : η ≤ 1 / 64) (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β < 1) (hC : 0 < Crob)
    (hδ1 : delta0 Crob η ≤ 1) (h60 : 60 * delta0 Crob η ≤ α)
    (hsound : SoundConclusions F k R η Crob A μs X) (hRIP : IsRIP (2 * k) (1 / 10) A)
    (hμ : IsSparse k μs) (hμR : ‖μs‖ ≤ R)
    (hτc : (Real.log ((coarseJ R : ℝ) + 1) + Real.log (1 / (β / 4 / 2))) / (ε / 4 / 2) ≤ n / 128)
    (hτf : (Real.log ((fineJ Crob η : ℝ) + 1) + Real.log (1 / (β / 4 / 2))) / (ε / 4 / 2) ≤
      η * n / 2)
    (hEM1 : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ 1 / 8 - η →
      8 * (m * Real.log (9 * η' / η) + Real.log (1 / (β / 4 * (3 * η)))) / (ε / 4 * η') ≤ n)
    (hEM2 : ∀ η' : ℝ, 1 / 8 - η < η' → η' ≤ 1 →
      8 * (m * Real.log (3 * R / delta0 Crob η) + Real.log (1 / (β / 4 * (3 * η)))) /
        (ε / 4 * η') ≤ n) :
    algLaw F k R η ε Crob A X
        {o | ¬ ((∃ z : Vec d, ‖A z - o.2‖ ≤ 10 * delta0 Crob η) ∧
          ∀ z : Vec d, IsBPMin A o.2 (10 * delta0 Crob η) z → ‖z - μs‖ ≤ α)} ≤
      ENNReal.ofReal (β / 2) := by
  classical
  set δ0 := delta0 Crob η with hδ0
  have hδ0pos : 0 < δ0 := mul_pos hC (psi_pos (by linarith) (by linarith))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hR0 : 0 < R := by linarith
  set Θ := Metric.closedBall (0 : Vec m) (3 * R)
  set bad := {o : ℝ × Vec m | ¬ ((∃ z : Vec d, ‖A z - o.2‖ ≤ 10 * δ0) ∧
          ∀ z : Vec d, IsBPMin A o.2 (10 * δ0) z → ‖z - μs‖ ≤ α)}
  -- (E4) for a good radius
  have hE4 : ∀ L : ℝ, 0 ≤ L → RadiusGood F k R η Crob A μs X L →
      thetaLaw F k R η ε Crob A X L (Prod.mk L ⁻¹' bad) ≤ ENNReal.ofReal (β / 4) := by
    intro L hL0 hgood
    set S : Vec m → ℝ := fun θ => (score F k R η A X L δ0 θ : ℝ)
    obtain ⟨hvol1, hvol2, hvol3⟩ := volume_lemma hk hn hη hη64 hC hδ1 (by linarith) hsound
      (norm_le_two_of_rip hRIP) hμ hL0 hgood.1 hgood.2 (F := F) (m := m)
    set v := volume (Metric.closedBall (0 : Vec m) δ0)
    have hv0 : 0 < v := Metric.measure_closedBall_pos _ _ hδ0pos
    have hvtop : v ≠ ⊤ := measure_closedBall_lt_top.ne
    have hVfin : ∀ t, scoreVol F k R η Crob A X L t ≠ ⊤ := fun t =>
      ne_top_of_le_ne_top (volume_Theta_ne_top R) (measure_mono Set.inter_subset_left)
    have hVreal : ∀ t, sublevelVol Θ S (t * n) = (scoreVol F k R η Crob A X L t).toReal :=
      fun t => rfl
    have hVmono : ∀ t t', t ≤ t' → (scoreVol F k R η Crob A X L t).toReal ≤
        (scoreVol F k R η Crob A X L t').toReal := fun t t' h =>
      ENNReal.toReal_mono (hVfin t') (measure_mono (Set.inter_subset_inter_right _
        fun θ (hθ : (score F k R η A X L δ0 θ : ℝ) ≤ t * n) =>
          (show (score F k R η A X L δ0 θ : ℝ) ≤ t' * n by nlinarith)))
    have hvr : 0 < v.toReal := ENNReal.toReal_pos hv0.ne' hvtop
    have hV3 : v.toReal ≤ (scoreVol F k R η Crob A X L (3 * η)).toReal :=
      ENNReal.toReal_mono (hVfin _) hvol1
    have hV3pos : 0 < (scoreVol F k R η Crob A X L (3 * η)).toReal := lt_of_lt_of_le hvr hV3
    have hup : ∀ η' (c : ℝ), 0 ≤ c → scoreVol F k R η Crob A X L η' ≤ ENNReal.ofReal c * v →
        Real.log ((scoreVol F k R η Crob A X L η').toReal /
          (scoreVol F k R η Crob A X L (3 * η)).toReal) ≤ Real.log c ∨
        (scoreVol F k R η Crob A X L η').toReal = 0 := by
      intro η' c hc h
      by_cases h0 : (scoreVol F k R η Crob A X L η').toReal = 0
      · exact Or.inr h0
      left
      have hpos : 0 < (scoreVol F k R η Crob A X L η').toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have h1 : (scoreVol F k R η Crob A X L η').toReal ≤ c * v.toReal := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvtop) h
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this
      have hcpos : 0 < c := by
        by_contra hc0
        have : c = 0 := le_antisymm (not_lt.1 hc0) hc
        rw [this, zero_mul] at h1
        linarith
      refine Real.log_le_log (div_pos hpos hV3pos) ?_
      rw [div_le_iff₀ hV3pos]
      nlinarith
    have hℓ : 0 ≤ Real.log (1 / (β / 4 * (3 * η))) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
    have hcond : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ 1 →
        8 * (Real.log (sublevelVol Θ S (η' * n) / sublevelVol Θ S (3 * η * n)) +
          Real.log (1 / (β / 4 * (3 * η)))) / (ε / 4 * η') ≤ n := by
      intro η' h3 h1
      rw [hVreal, hVreal]
      have hη'pos : 0 < η' := by linarith
      have hden : 0 < ε / 4 * η' := by positivity
      have hratio_pos : 0 < (scoreVol F k R η Crob A X L η').toReal /
          (scoreVol F k R η Crob A X L (3 * η)).toReal :=
        div_pos (lt_of_lt_of_le hV3pos (hVmono _ _ h3)) hV3pos
      by_cases hcase : η' ≤ 1 / 8 - η
      · have hc : 0 ≤ (9 * η' / η) ^ m := by positivity
        rcases hup η' _ hc (hvol2 η' h3 hcase) with hl | h0
        · rw [Real.log_pow] at hl
          refine le_trans ?_ (hEM1 η' h3 hcase)
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        · exact absurd h0 (ne_of_gt (lt_of_lt_of_le hV3pos (hVmono _ _ h3)))
      · rw [not_le] at hcase
        have hc : 0 ≤ (3 * R / δ0) ^ m := by positivity
        rcases hup η' _ hc (hvol3 η') with hl | h0
        · rw [Real.log_pow] at hl
          refine le_trans ?_ (hEM2 η' hcase h1)
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        · exact absurd h0 (ne_of_gt (lt_of_lt_of_le hV3pos (hVmono _ _ h3)))
    have htail := gibbs_tail Θ Metric.isClosed_closedBall.measurableSet (volume_Theta_ne_top R)
      S n (Nat.cast_nonneg n) (fun θ _ => Nat.cast_nonneg _)
      (fun θ _ => by
        show (score F k R η A X L δ0 θ : ℝ) ≤ n
        exact_mod_cast score_le_n (F := F) k R η A X L δ0 θ)
      (fun t => score_sublevel_null k R η A X L δ0 Θ t) (ε := ε / 4) (η := 3 * η) (β := β / 4)
      (by positivity) (by positivity) (by linarith) (by positivity) (by linarith)
      (by rw [hVreal]; exact hV3pos) hcond
    refine le_trans (measure_mono ?_) htail
    intro θ hθ
    simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq] at hθ
    simp only [Set.mem_ofPred_eq, S]
    intro hgoodθ
    exact hθ (accurate_of_good hk hn hη hη64 hC h60 hsound hRIP hμ hgood.2 hgoodθ)
  -- (E3)
  have hE3 := radius_select hk (F := F) (A := A) (X := X) (ε := ε) hR0.le hη hη64 hε
    (by positivity) (by linarith) hC hsound hμ hμR hτc hτf
  -- assemble
  rw [algLaw_apply_any]
  have hprob : ∀ L, thetaLaw F k R η ε Crob A X L (Prod.mk L ⁻¹' bad) ≤ 1 := fun L => by
    have := thetaLaw_isProbability (F := F) k (η := η) (Crob := Crob) hR0 hε.le A X L
    exact prob_le_one
  have hpq : ∀ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
      0 ≤ coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2 := fun q =>
    mul_nonneg (coarseMass_nonneg k R η ε A X _) (fineMass_nonneg k R η ε Crob A X _ _)
  calc ∑ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
        ENNReal.ofReal (coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2) *
          thetaLaw F k R η ε Crob A X (radiusOf k Crob η q.1 q.2)
            (Prod.mk (radiusOf k Crob η q.1 q.2) ⁻¹' bad)
      ≤ ∑ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
        (ENNReal.ofReal (coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2) *
            ENNReal.ofReal (β / 4) +
          if ¬ RadiusGood F k R η Crob A μs X (radiusOf k Crob η q.1 q.2) then
            ENNReal.ofReal (coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2)
          else 0) := by
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hg : RadiusGood F k R η Crob A μs X (radiusOf k Crob η q.1 q.2)
        · simp only [hg, not_true_eq_false, ↓reduceIte, add_zero]
          exact mul_le_mul_right (hE4 _ (fineGrid_nonneg k (delta0_nonneg hC.le hη.le) _ _) hg) _
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          calc _ ≤ ENNReal.ofReal (coarseMass F k R η ε A X q.1 *
                fineMass F k R η ε Crob A X q.1 q.2) * 1 := mul_le_mul_right (hprob _) _
            _ ≤ _ := by rw [mul_one]; exact le_add_self
    _ = ENNReal.ofReal (∑ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
            coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2) *
          ENNReal.ofReal (β / 4) +
        ENNReal.ofReal (∑ q ∈ Finset.univ.filter
          (fun q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1) =>
            ¬ RadiusGood F k R η Crob A μs X (radiusOf k Crob η q.1 q.2)),
          coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter,
          ENNReal.ofReal_sum_of_nonneg fun q _ => hpq q,
          ENNReal.ofReal_sum_of_nonneg fun q _ => hpq q]
    _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal (β / 4) + ENNReal.ofReal (β / 4) := by
        rw [sum_radiusMass]
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hE3)
    _ = ENNReal.ofReal (β / 2) := by
        rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end SparseMean
