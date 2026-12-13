module

public import MaxCut.Privacy

@[expose] public section

/-!
# Failure probabilities of the stages

* `rel_tail`: the executed release has total error at least `T` with probability at most
  `e^{n a} · 2n/(λ T)`;
* `rip_tail`: the sign map fails the cited RIP with probability at most `A e^{-c k}`;
* `walk_tail`: the walk ends more than `2(k log 2 + t + 1)/λ` below the best score with probability
  at most `e^{-t}`;
* `attempts_tail`: all `J + 1` independent attempts have deficit at least `u` with probability at
  most `(E/u)^{J+1}`, `E` the expected deficit of one attempt;
* `sel_tail`: if some attempt is within `u` of `OPT`, the selected cut is more than
  `u + (log (J+1) + t)/log β_S` below `OPT` with probability at most `e^{a_S} e^{-t}`.
-/

set_option autoImplicit false

open SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial PurePrivacy1694.SBMPartial.Grid
  SBM1694FiniteWalk PurePrivacy1694.SBM

open scoped ENNReal

namespace MaxCut

open Classical

variable {n : ℕ}

theorem rel_tail (hn : 0 < n) (q : ℕ) {β : ℚ} (hβ : 1 < β) (G : SimpleGraph (Fin n)) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : (n : ℝ) * (2 ^ q : ℝ)⁻¹ ≤ a * ((β⁻¹ ^ n / n : ℚ) : ℝ) / 16)
    {T : ℝ} (hT : 0 < T) :
    (relConc hn q β G).toOuterMeasure {z | T ≤ ∑ i, |(((z i : Fin n) : ℕ) : ℝ) - G.degree i|} ≤
      ENNReal.ofReal (Real.exp (n * a)) * ENNReal.ofReal (n * (2 / Real.log β) / T) := by
  have henv := relConc_envelope hn q hβ.le G ha ha1 hq
  refine (henv.toOuterMeasure_le _).trans ?_
  gcongr
  exact release_error_tail hn (Real.log_pos (by exact_mod_cast hβ)) G hT

theorem eventProb_compl_le {α : Type*} (p : PMF α) (S : Set α) {c : ℝ}
    (h : 1 - c ≤ KSMain.eventProb p S) : p.toOuterMeasure Sᶜ ≤ ENNReal.ofReal c := by
  unfold KSMain.eventProb at h
  have hS := toOuterMeasure_le_one p S
  have hsum : p.toOuterMeasure S + p.toOuterMeasure Sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    rw [← PMF.tsum_coe p]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]
  have hne : p.toOuterMeasure S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hS
  have hc : p.toOuterMeasure Sᶜ = 1 - p.toOuterMeasure S := by
    rw [← hsum, ENNReal.add_sub_cancel_left hne]
  rw [hc]
  have : (1 : ℝ) - (p.toOuterMeasure S).toReal ≤ c := by linarith
  rw [← ENNReal.ofReal_toReal (a := 1 - p.toOuterMeasure S) (by
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_sub_of_le hS ENNReal.one_ne_top, ENNReal.toReal_one]
  exact this

theorem eventProb_le {α : Type*} (p : PMF α) (S : Set α) {c : ℝ} (h : KSMain.eventProb p S ≤ c) :
    p.toOuterMeasure S ≤ ENNReal.ofReal c := by
  unfold KSMain.eventProb at h
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one p S))]
  exact ENNReal.ofReal_le_ofReal h

/-- The probability that all attempts fail. -/
theorem attempts_tail {J : ℕ} (p : PMF (Fin n → Bool)) (S : Set (Fin n → Bool)) {c : ℝ≥0∞}
    (hS : p.toOuterMeasure S ≤ c) :
    (Cslib.Probability.PMF.pi fun _ : Fin (J + 1) ↦ p).toOuterMeasure {x | ∀ j, x j ∈ S} ≤
      c ^ (J + 1) := by
  rw [pi_forall_mem]
  calc ∏ _j : Fin (J + 1), p.toOuterMeasure S ≤ ∏ _j : Fin (J + 1), c :=
        Finset.prod_le_prod' fun j _ ↦ hS
    _ = c ^ (J + 1) := by simp

theorem cutOf_ofFn (x : Fin n → Bool) : cutOf (n := n) (List.ofFn x) = x := by
  funext i
  simp [cutOf]

/-- The selection keeps a good cut. -/
theorem sel_tail {P : Par} {aR aS : ℝ} (h : PrivOK P n aR aS) (G : SimpleGraph (Fin n))
    (cuts : Fin (P.J + 1) → Fin n → Bool) {u t : ℝ}
    (hgood : ∃ j, (opt G : ℝ) - u < cutSize G (cuts j)) (hβS : 1 < P.βS) :
    (selLaw P G cuts).toOuterMeasure {y | (cutSize G (cutOf y) : ℝ) <
        opt G - u - 1 / Real.log P.βS * (Real.log (P.J + 1 : ℕ) + t)} ≤
      ENNReal.ofReal (Real.exp aS) * ENNReal.ofReal (Real.exp (-t)) := by
  have hβ0 : (0 : ℚ) < P.βS := by linarith
  have hlog : 0 < Real.log P.βS := Real.log_pos (by exact_mod_cast hβS)
  set εS : ℝ := 4 * Real.log P.βS
  have hεS : 0 < εS := by positivity
  have henv : Envelope (selectLaw εS cuts G)
      ((blockLaw P.qS).map (catDraw (Nat.succ_pos P.J) P.qS (selProb P.βS cuts G))) aS := by
    refine catDraw_envelope (Nat.succ_pos P.J) P.qS _ (selectLaw_eq_selProb hβ0 cuts G)
      (selProb_nonneg hβ0 cuts G) (sum_selProb hβ0 cuts G) (p₀ := ((P.βS⁻¹ ^ (n ^ 2) /
        (P.J + 1 : ℕ) : ℚ) : ℝ)) (by
        have : (0 : ℚ) ≤ P.βS⁻¹ ^ (n ^ 2) / (P.J + 1 : ℕ) := by positivity
        exact_mod_cast this) (fun j ↦ ?_) h.haS0 h.haS1 h.hqS
    exact_mod_cast floor_le_selProb h.hβS cuts G (fun j ↦ cutSize_le_sq G (cuts j)) j
  have hutil := selection_utility hεS cuts G t
  obtain ⟨j₀, hj₀⟩ := hgood
  have hmax : (cutSize G (cuts j₀) : ℝ) ≤ Cslib.Privacy.optUtility
      (fun (G : SimpleGraph (Fin n)) j ↦ (cutSize G (cuts j) : ℝ)) G :=
    Cslib.Privacy.le_optUtility (fun (G : SimpleGraph (Fin n)) j ↦ (cutSize G (cuts j) : ℝ)) G j₀
  have hsub : (fun j ↦ List.ofFn (cuts j)) ⁻¹' {y | (cutSize G (cutOf y) : ℝ) <
        opt G - u - 1 / Real.log P.βS * (Real.log (P.J + 1 : ℕ) + t)} ⊆
      {j | (cutSize G (cuts j) : ℝ) ≤ Cslib.Privacy.optUtility
        (fun (G : SimpleGraph (Fin n)) j ↦ (cutSize G (cuts j) : ℝ)) G -
          4 / εS * (Real.log (P.J + 1 : ℕ) + t)} := by
    intro j hj
    simp only [Set.mem_preimage, Set.mem_setOf_eq, cutOf_ofFn] at hj ⊢
    have e : 4 / εS = 1 / Real.log P.βS := by simp only [εS]; field_simp
    rw [e]
    linarith
  unfold selLaw
  rw [PMF.toOuterMeasure_map_apply]
  refine (toOuterMeasure_mono' _ hsub).trans ?_
  refine (henv.toOuterMeasure_le _).trans ?_
  gcongr

end MaxCut
