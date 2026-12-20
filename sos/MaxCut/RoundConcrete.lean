module

public import MaxCut.RoundTab
public import MaxCut.SelectConcrete

@[expose] public section

/-!
# The executed rounding process

One executed step reads two blocks: the seed `j` from the rational seed probabilities `pw`
(`catDraw`) and the sign `c` from the rational probability `probTab T j true` (`signDraw`); the table
is then conditioned exactly (`condTab`). `runRound` runs steps along a tape of blocks.

* `ex_pick_le`, `ex_catDraw_le`, `ex_signDraw_le`: an executed draw changes the expectation of a
  function bounded by `M` by at most `(m+1)² 2^{-q} M` compared with the rational law;
* `ex_runRound_le`: after `h` executed steps from a table valid in degree `2 + 2h`, the expectation of
  `ofReal ∘ F` is at most `ofReal (expAfterT pw h F T) + h e M`, `e = (4 + N²) 2^{-q}` the per-step
  error, for `0 ≤ F ≤ M`.
-/

set_option autoImplicit false

open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

open Classical

/-! ### Executed draws in expectation -/

theorem idealAtom_nonneg {m : ℕ} {lower : Fin m → ℚ} (hlo : ∀ i, 0 ≤ lower i)
    (hsum1 : ∑ i, (lower i : ℝ) ≤ 1) (o : Option (Fin m)) : 0 ≤ idealAtom lower o := by
  cases o with
  | some i => simp only [idealAtom, withRemainder]; exact_mod_cast hlo i
  | none => simp only [idealAtom, withRemainder]; linarith

theorem ex_pick_le {m : ℕ} (q : ℕ) (lower : Fin m → ℚ) (hlo : ∀ i, 0 ≤ lower i)
    (hsum1 : ∑ i, (lower i : ℝ) ≤ 1) (hsum : (transitionCounts q lower).sum = 2 ^ q)
    (g : Option (Fin m) → ℝ≥0∞) {M : ℝ≥0∞} (hg : ∀ o, g o ≤ M) :
    ex (roundedOptionLaw q lower hsum) g ≤
      ∑ o, ENNReal.ofReal (idealAtom lower o) * g o +
        ENNReal.ofReal ((m + 1) * ((m + 1) * (2 ^ q : ℝ)⁻¹)) * M := by
  set err : ℝ := (m + 1) * (2 ^ q : ℝ)⁻¹
  have herr : 0 ≤ err := by positivity
  rw [ex_fintype]
  have hatom : ∀ o, roundedOptionLaw q lower hsum o ≤
      ENNReal.ofReal (idealAtom lower o) + ENNReal.ofReal err := by
    intro o
    have h := abs_le.1 (abs_mass_sub_idealAtom_le q lower hlo hsum1 hsum o)
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ o),
      ← ENNReal.ofReal_add (idealAtom_nonneg hlo hsum1 o) herr]
    exact ENNReal.ofReal_le_ofReal (by unfold mass at h; linarith [h.2])
  calc ∑ o, roundedOptionLaw q lower hsum o * g o
      ≤ ∑ o, (ENNReal.ofReal (idealAtom lower o) * g o + ENNReal.ofReal err * M) := by
        refine Finset.sum_le_sum fun o _ ↦ ?_
        calc roundedOptionLaw q lower hsum o * g o
            ≤ (ENNReal.ofReal (idealAtom lower o) + ENNReal.ofReal err) * g o := by
              gcongr; exact hatom o
          _ = ENNReal.ofReal (idealAtom lower o) * g o + ENNReal.ofReal err * g o := add_mul _ _ _
          _ ≤ _ := by gcongr; exact hg o
    _ = ∑ o, ENNReal.ofReal (idealAtom lower o) * g o +
          ENNReal.ofReal ((m + 1) * err) * M := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_option,
          Fintype.card_fin, nsmul_eq_mul]
        congr 1
        have : ENNReal.ofReal ((m + 1) * err) = ((m : ℝ≥0∞) + 1) * ENNReal.ofReal err := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rw [this]; push_cast; ring

variable {N : ℕ}

theorem ex_catDraw_le (hN : 0 < N) (q : ℕ) {pr : Fin N → ℚ} (hpr0 : ∀ z, 0 ≤ pr z)
    (hsum : ∑ z, pr z = 1) (H : Fin N → ℝ≥0∞) {M : ℝ≥0∞} (hH : ∀ z, H z ≤ M) :
    ex ((blockLaw q).map (catDraw hN q pr)) H ≤
      ∑ z, ENNReal.ofReal (pr z) * H z +
        ENNReal.ofReal (N * (N * (2 ^ q : ℝ)⁻¹)) * M := by
  set lower : Fin (N - 1) → ℚ := fun i ↦ pr ((oe hN).symm (some i))
  have hsumR : ∑ z, (pr z : ℝ) = 1 := by exact_mod_cast hsum
  have hsplit := hsumR
  rw [← (oe hN).symm.sum_comp, Fintype.sum_option] at hsplit
  have hlo : ∀ i, 0 ≤ lower i := fun i ↦ hpr0 _
  have hsum1 : ∑ i, (lower i : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ pr ((oe hN).symm none) := by exact_mod_cast hpr0 _
    simp only [lower]; linarith
  have hts := transitionCounts_sum_of q lower hlo hsum1
  have hideal : ∀ o, idealAtom lower o = pr ((oe hN).symm o) := by
    intro o
    cases o with
    | some i => rfl
    | none => simp only [idealAtom, withRemainder, lower]; linarith
  have hlaw : (blockLaw q).map (catDraw hN q pr) = (roundedOptionLaw q lower hts).map (oe hN).symm := by
    rw [← blockLaw_map_pick q _ hts, PMF.map_comp]; rfl
  rw [hlaw, ex_map]
  have h := ex_pick_le q lower hlo hsum1 hts (H ∘ (oe hN).symm) (fun o ↦ hH _)
  have hN' : (((N - 1 : ℕ) : ℝ) + 1) = N := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hN'] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [← (oe hN).symm.sum_comp]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [hideal]
  rfl

/-- A sign draw: `true` with probability (about) `p`. -/
def signDraw (q : ℕ) (p : ℚ) (b : BitBlock q) : Bool := (pick q (fun _ : Fin 1 ↦ p) b).isSome

theorem ex_signDraw_le (q : ℕ) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : Bool → ℝ≥0∞)
    {M : ℝ≥0∞} (hH : ∀ c, H c ≤ M) :
    ex ((blockLaw q).map (signDraw q p)) H ≤
      ENNReal.ofReal p * H true + ENNReal.ofReal (1 - p) * H false +
        ENNReal.ofReal (2 * (2 * (2 ^ q : ℝ)⁻¹)) * M := by
  have hlo : ∀ i : Fin 1, 0 ≤ (fun _ : Fin 1 ↦ p) i := fun _ ↦ hp0
  have hsum1 : ∑ i : Fin 1, (((fun _ : Fin 1 ↦ p) i : ℚ) : ℝ) ≤ 1 := by
    simp; exact_mod_cast hp1
  have hts := transitionCounts_sum_of q _ hlo hsum1
  have hlaw : (blockLaw q).map (signDraw q p) = (roundedOptionLaw q _ hts).map Option.isSome := by
    rw [← blockLaw_map_pick q _ hts, PMF.map_comp]; rfl
  rw [hlaw, ex_map]
  have h := ex_pick_le q _ hlo hsum1 hts (H ∘ Option.isSome) (fun o ↦ hH _)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.sum_option]
  simp only [idealAtom, withRemainder, Function.comp, Option.isSome_none, Option.isSome_some,
    Finset.univ_unique, Finset.sum_singleton]
  norm_num
  ring

/-! ### Executed steps -/

variable {n : ℕ}

/-- One executed step from two blocks. -/
def stepConc (hn : 0 < n) (q : ℕ) (pw : Fin n → ℚ) (T : Tab n) (bs bc : BitBlock q) : Tab n :=
  condTab T (catDraw hn q pw bs) (signDraw q (probTab T (catDraw hn q pw bs) true) bc)

/-- Run executed steps along a tape, two blocks per step. -/
def runRound (hn : 0 < n) (q : ℕ) (pw : Fin n → ℚ) : Tab n → List (BitBlock q) → Tab n
  | T, bs :: bc :: rest => runRound hn q pw (stepConc hn q pw T bs bc) rest
  | T, _ => T

theorem ex_runRound_succ (hn : 0 < n) (q : ℕ) (pw : Fin n → ℚ) (h : ℕ) (T : Tab n)
    (f : Tab n → ℝ≥0∞) :
    ex (tapeLaw q (2 * (h + 1))) (f ∘ runRound hn q pw T) =
      ex (blockLaw q) fun bs ↦ ex (blockLaw q) fun bc ↦
        ex (tapeLaw q (2 * h)) (f ∘ runRound hn q pw (stepConc hn q pw T bs bc)) := by
  rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, tapeLaw, ex_bind]
  refine congrArg _ (funext fun bs ↦ ?_)
  rw [ex_map, tapeLaw, ex_bind]
  refine congrArg _ (funext fun bc ↦ ?_)
  rw [ex_map]
  rfl

theorem ex_le_const {α : Type*} (p : PMF α) {f : α → ℝ≥0∞} {M : ℝ≥0∞} (h : ∀ x, f x ≤ M) :
    ex p f ≤ M := (ex_mono p h).trans (ex_const p M).le

/-- Validity facts used along the run. -/
theorem probTab_nonneg {T : Tab n} {d : ℕ} (hT : Valid (ofTab T) d) (hd : 2 ≤ d) (j : Fin n)
    (c : Bool) : (0 : ℝ) ≤ probTab T j c := by
  rw [← prob_ofTab]; exact prob_nonneg hT hd j c

theorem probTab_add {T : Tab n} {d : ℕ} (hT : Valid (ofTab T) d) (hd : 2 ≤ d) (j : Fin n) :
    (probTab T j true : ℝ) + probTab T j false = 1 := by
  rw [← prob_ofTab, ← prob_ofTab]; exact prob_add hT hd j

theorem valid_condTab {T : Tab n} {d : ℕ} (hT : Valid (ofTab T) d) (hd : 2 ≤ d) (j : Fin n)
    (c : Bool) : Valid (ofTab (condTab T j c)) (d - 2) := by
  rw [← cond_ofTab]; exact valid_cond hT hd j c

theorem probTab_false_eq {T : Tab n} {d : ℕ} (hT : Valid (ofTab T) d) (hd : 2 ≤ d) (j : Fin n) :
    (probTab T j false : ℝ) = 1 - probTab T j true := by
  linarith [probTab_add hT hd j]

variable (pw : Fin n → ℚ)

theorem expAfterT_nonneg (hpw : ∀ j, 0 ≤ pw j) {F : Tab n → ℝ} (hF : ∀ T, 0 ≤ F T) :
    ∀ (h : ℕ) (T : Tab n), Valid (ofTab T) (2 + 2 * h) →
      0 ≤ expAfterT (fun j ↦ (pw j : ℝ)) h F T := by
  intro h
  induction h with
  | zero => intro T _; exact hF T
  | succ h ih =>
    intro T hT
    rw [expAfterT_succ, stepAvgT]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (by exact_mod_cast hpw j) ?_
    have hv : ∀ c, Valid (ofTab (condTab T j c)) (2 + 2 * h) := fun c ↦ by
      have := valid_condTab hT (by omega) j c
      rwa [show 2 + 2 * (h + 1) - 2 = 2 + 2 * h by omega] at this
    exact add_nonneg (mul_nonneg (probTab_nonneg hT (by omega) j true) (ih _ (hv true)))
      (mul_nonneg (probTab_nonneg hT (by omega) j false) (ih _ (hv false)))

/-- **The executed process against the ideal one.** -/
theorem ex_runRound_le (hn : 0 < n) (q : ℕ) (hpw : ∀ j, 0 ≤ pw j) (hpw1 : ∑ j, pw j = 1)
    {F : Tab n → ℝ} (hF0 : ∀ T, 0 ≤ F T) {M : ℝ} (hFM : ∀ T, F T ≤ M) :
    ∀ (h : ℕ) (T : Tab n), Valid (ofTab T) (2 + 2 * h) →
      ex (tapeLaw q (2 * h)) ((fun T' ↦ ENNReal.ofReal (F T')) ∘ runRound hn q pw T) ≤
        ENNReal.ofReal (expAfterT (fun j ↦ (pw j : ℝ)) h F T) +
          h * (ENNReal.ofReal ((4 + n * n) * (2 ^ q : ℝ)⁻¹) * ENNReal.ofReal M) := by
  have hM0 : 0 ≤ M := (hF0 0).trans (hFM 0)
  set f : Tab n → ℝ≥0∞ := fun T' ↦ ENNReal.ofReal (F T')
  have hfM : ∀ T', f T' ≤ ENNReal.ofReal M := fun T' ↦ ENNReal.ofReal_le_ofReal (hFM T')
  have hbound : ∀ (h : ℕ) (T : Tab n),
      ex (tapeLaw q (2 * h)) (f ∘ runRound hn q pw T) ≤ ENNReal.ofReal M :=
    fun h T ↦ ex_le_const _ fun _ ↦ hfM _
  set e : ℝ≥0∞ := ENNReal.ofReal ((4 + n * n) * (2 ^ q : ℝ)⁻¹)
  intro h
  induction h with
  | zero =>
    intro T _
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero]
    show ex (tapeLaw q 0) _ ≤ _
    rw [tapeLaw, ex_pure]
    rfl
  | succ h ih =>
    intro T hT
    have hd : 2 ≤ 2 + 2 * (h + 1) := by omega
    have hv : ∀ j c, Valid (ofTab (condTab T j c)) (2 + 2 * h) := fun j c ↦ by
      have := valid_condTab hT hd j c
      rwa [show 2 + 2 * (h + 1) - 2 = 2 + 2 * h by omega] at this
    rw [ex_runRound_succ]
    set Mr : ℝ≥0∞ := ENNReal.ofReal M
    set D : Tab n → ℝ≥0∞ := fun T' ↦ ex (tapeLaw q (2 * h)) (f ∘ runRound hn q pw T')
    set E : Tab n → ℝ := expAfterT (fun j ↦ (pw j : ℝ)) h F
    set X : ℝ≥0∞ := h * (e * Mr)
    set es : ℝ≥0∞ := ENNReal.ofReal (2 * (2 * (2 ^ q : ℝ)⁻¹))
    set ec : ℝ≥0∞ := ENNReal.ofReal (n * (n * (2 ^ q : ℝ)⁻¹))
    have hDM : ∀ T', D T' ≤ Mr := hbound h
    have hE0 : ∀ j c, 0 ≤ E (condTab T j c) := fun j c ↦
      expAfterT_nonneg pw hpw hF0 h _ (hv j c)
    -- factor through the seed
    have hstep : (fun bs ↦ ex (blockLaw q) fun bc ↦ D (stepConc hn q pw T bs bc)) =
        (fun j ↦ ex ((blockLaw q).map (signDraw q (probTab T j true)))
          fun c ↦ D (condTab T j c)) ∘ catDraw hn q pw := by
      funext bs; simp only [Function.comp, ex_map]; rfl
    rw [hstep, ← ex_map]
    set S : Fin n → ℝ := fun j ↦ (probTab T j true : ℝ) * E (condTab T j true) +
      (probTab T j false : ℝ) * E (condTab T j false)
    have hS0 : ∀ j, 0 ≤ S j := fun j ↦ add_nonneg
      (mul_nonneg (probTab_nonneg hT hd j true) (hE0 j true))
      (mul_nonneg (probTab_nonneg hT hd j false) (hE0 j false))
    have hG : ∀ j, ex ((blockLaw q).map (signDraw q (probTab T j true)))
        (fun c ↦ D (condTab T j c)) ≤ ENNReal.ofReal (S j) + X + es * Mr := by
      intro j
      have hpt := probTab_nonneg hT hd j true
      have hpf := probTab_nonneg hT hd j false
      have hpa := probTab_add hT hd j
      have hp0 : (0 : ℚ) ≤ probTab T j true := by exact_mod_cast hpt
      have hp1 : probTab T j true ≤ 1 := by
        have : (probTab T j true : ℝ) ≤ 1 := by linarith
        exact_mod_cast this
      refine (ex_signDraw_le q hp0 hp1 _ (fun c ↦ hDM _)).trans ?_
      have ht := ih _ (hv j true)
      have hf := ih _ (hv j false)
      have hq1 : (1 - (probTab T j true : ℝ)) = probTab T j false := by linarith
      rw [hq1]
      have hone : ENNReal.ofReal (probTab T j true : ℝ) + ENNReal.ofReal (probTab T j false : ℝ) = 1 := by
        rw [← ENNReal.ofReal_add hpt hpf, hpa, ENNReal.ofReal_one]
      calc ENNReal.ofReal (probTab T j true : ℝ) * D (condTab T j true) +
            ENNReal.ofReal (probTab T j false : ℝ) * D (condTab T j false) + es * Mr
          ≤ ENNReal.ofReal (probTab T j true : ℝ) * (ENNReal.ofReal (E (condTab T j true)) + X) +
            ENNReal.ofReal (probTab T j false : ℝ) * (ENNReal.ofReal (E (condTab T j false)) + X) +
              es * Mr := by gcongr
        _ = ENNReal.ofReal (probTab T j true : ℝ) * ENNReal.ofReal (E (condTab T j true)) +
            ENNReal.ofReal (probTab T j false : ℝ) * ENNReal.ofReal (E (condTab T j false)) +
            (ENNReal.ofReal (probTab T j true : ℝ) + ENNReal.ofReal (probTab T j false : ℝ)) * X +
              es * Mr := by ring
        _ = ENNReal.ofReal (S j) + X + es * Mr := by
            rw [hone, one_mul, ← ENNReal.ofReal_mul hpt, ← ENNReal.ofReal_mul hpf,
              ← ENNReal.ofReal_add (mul_nonneg hpt (hE0 j true)) (mul_nonneg hpf (hE0 j false))]
    have hGM : ∀ j, ex ((blockLaw q).map (signDraw q (probTab T j true)))
        (fun c ↦ D (condTab T j c)) ≤ Mr := fun j ↦ ex_le_const _ fun c ↦ hDM _
    have hseed := ex_catDraw_le hn q hpw hpw1 _ hGM
    have hpwR : ∀ j, (0 : ℝ) ≤ pw j := fun j ↦ by exact_mod_cast hpw j
    have hpw1R : ∑ j, ENNReal.ofReal (pw j : ℝ) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hpwR j]
      have : ∑ j, (pw j : ℝ) = 1 := by exact_mod_cast hpw1
      rw [this, ENNReal.ofReal_one]
    have hstepAvg : expAfterT (fun j ↦ (pw j : ℝ)) (h + 1) F T = ∑ j, (pw j : ℝ) * S j := by
      rw [expAfterT_succ, stepAvgT]
    have hee : es + ec = e := by
      simp only [es, ec, e]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    refine hseed.trans ?_
    calc ∑ j, ENNReal.ofReal (pw j : ℝ) * ex ((blockLaw q).map (signDraw q (probTab T j true)))
            (fun c ↦ D (condTab T j c)) + ec * Mr
        ≤ ∑ j, ENNReal.ofReal (pw j : ℝ) * (ENNReal.ofReal (S j) + (X + es * Mr)) + ec * Mr := by
          gcongr with j
          rw [← add_assoc]; exact hG j
      _ = ∑ j, ENNReal.ofReal (pw j : ℝ) * ENNReal.ofReal (S j) +
            (∑ j, ENNReal.ofReal (pw j : ℝ)) * (X + es * Mr) + ec * Mr := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ENNReal.ofReal (expAfterT (fun j ↦ (pw j : ℝ)) (h + 1) F T) + X + (es + ec) * Mr := by
          rw [hpw1R, one_mul, hstepAvg, ENNReal.ofReal_sum_of_nonneg
            (fun j _ ↦ mul_nonneg (hpwR j) (hS0 j))]
          simp only [ENNReal.ofReal_mul (hpwR _)]
          ring
      _ = _ := by
          rw [hee]; simp only [X]; push_cast; ring

end MaxCut
