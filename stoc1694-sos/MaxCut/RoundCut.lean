module

public import MaxCut.RoundConcrete

@[expose] public section

/-!
# Rounding the vertices

From the final table `T`, vertex `i` is put on side `true` with probability (about)
`pᵢ = (1 + T{i})/2`, independently (`cutDraw`). The executed probability is
`p̃ᵢ = dyadicProbability q pᵢ`, and the expected cut is `ecut μ̃`, `μ̃ᵢ = 2 p̃ᵢ - 1`
(`sum_cutLaw_mul_cutSize`), within `2 m 2^{-q}` of `ecut` of the means (`ecut_sub_le`).

Also: monotonicity and constants for the process on tables (`expAfterT_mono`,
`expAfterT_const_sub`).
-/

set_option autoImplicit false

open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

open Classical

variable {n : ℕ}

/-! ### Products of independent coordinates -/

theorem sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (φ : ∀ i, α i → ℝ) :
    ∑ x, (Cslib.Probability.PMF.pi p x).toReal * ∏ k, φ k (x k) =
      ∏ k, ∑ a, (p k a).toReal * φ k a := by
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]

theorem sum_pi_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β]
    (p : ι → PMF β) {i j : ι} (hij : i ≠ j) (g h : β → ℝ) :
    ∑ x, (Cslib.Probability.PMF.pi p x).toReal * (g (x i) * h (x j)) =
      (∑ a, (p i a).toReal * g a) * ∑ b, (p j b).toReal * h b := by
  set φ : ι → β → ℝ := fun k ↦ if k = i then g else if k = j then h else fun _ ↦ 1
  have hx : ∀ x : ι → β, g (x i) * h (x j) = ∏ k, φ k (x k) := by
    intro x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, φ k (x k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have h1 := (Finset.mem_erase.1 hk).1
        have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [φ, h1, h2]
    simp [φ, hij.symm, hrest]
  simp_rw [hx]
  rw [sum_pi_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ a, (p k a).toReal * φ k a = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have h1 := (Finset.mem_erase.1 hk).1
      have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      simp only [φ, h1, h2, if_false, mul_one]
      exact mass_sum (p k)
  simp [φ, hij.symm, hrest]

/-! ### The vertex coins -/

/-- The side probabilities `(1 + T{i})/2`. -/
def vtxProb (T : Tab n) (i : Fin n) : ℚ := (1 + T {i}) / 2

/-- The cut from the final table and one block per vertex. -/
def cutDraw (q : ℕ) (T : Tab n) (B : Fin n → BitBlock q) : Fin n → Bool :=
  fun i ↦ signDraw q (vtxProb T i) (B i)

/-- Its law. -/
noncomputable def cutLaw (q : ℕ) (T : Tab n) : PMF (Fin n → Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → BitBlock q)).map (cutDraw q T)

theorem cutLaw_eq_pi (q : ℕ) (T : Tab n) :
    cutLaw q T = Cslib.Probability.PMF.pi fun i ↦ (blockLaw q).map (signDraw q (vtxProb T i)) := by
  rw [cutLaw, ← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map]
  rfl

/-- The law of one sign draw, for `0 ≤ p ≤ 1`. -/
theorem signDraw_true (q : ℕ) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (((blockLaw q).map (signDraw q p)) true).toReal = dyadicProbability q p ∧
      (((blockLaw q).map (signDraw q p)) false).toReal = 1 - dyadicProbability q p := by
  have hlo : ∀ i : Fin 1, 0 ≤ (fun _ : Fin 1 ↦ p) i := fun _ ↦ hp0
  have hsum1 : ∑ i : Fin 1, (((fun _ : Fin 1 ↦ p) i : ℚ) : ℝ) ≤ 1 := by
    simp; exact_mod_cast hp1
  have hts := transitionCounts_sum_of q _ hlo hsum1
  have hlaw : (blockLaw q).map (signDraw q p) = (roundedOptionLaw q _ hts).map Option.isSome := by
    rw [← blockLaw_map_pick q _ hts, PMF.map_comp]; rfl
  have hm := fun o ↦ roundedOptionLaw_mass q (fun _ : Fin 1 ↦ p) hts o
  rw [hlaw]
  have hT : ((roundedOptionLaw q _ hts).map Option.isSome) true =
      roundedOptionLaw q (fun _ : Fin 1 ↦ p) hts (some 0) := by
    rw [PMF.map_apply, tsum_eq_single (some 0)]
    · simp
    · intro o ho
      cases o with
      | none => simp
      | some i => exact absurd (by rw [Subsingleton.elim i 0]) ho
  have hF : ((roundedOptionLaw q _ hts).map Option.isSome) false =
      roundedOptionLaw q (fun _ : Fin 1 ↦ p) hts none := by
    rw [PMF.map_apply, tsum_eq_single none]
    · simp
    · intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some i => simp
  rw [hT, hF]
  have h1 := hm (some 0)
  have h2 := hm none
  simp only [mass, withRemainder, Finset.univ_unique, Finset.sum_singleton] at h1 h2
  exact ⟨h1, h2⟩

/-- `μ̃ᵢ = 2 p̃ᵢ - 1`. -/
noncomputable def muT (q : ℕ) (T : Tab n) (i : Fin n) : ℝ :=
  2 * (dyadicProbability q (vtxProb T i) : ℝ) - 1

theorem side_expect (q : ℕ) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ c, (((blockLaw q).map (signDraw q p)) c).toReal * side c =
      2 * (dyadicProbability q p : ℝ) - 1 := by
  obtain ⟨h1, h2⟩ := signDraw_true q hp0 hp1
  rw [Fintype.sum_bool, h1, h2]
  simp [side]; ring

/-- **The expected executed cut is `ecut μ̃`.** -/
theorem sum_cutLaw_mul_cutSize (G : SimpleGraph (Fin n)) (q : ℕ) (T : Tab n)
    (hT : ∀ i, 0 ≤ vtxProb T i ∧ vtxProb T i ≤ 1) :
    ∑ x, (cutLaw q T x).toReal * (cutSize G x : ℝ) = ecut G (muT q T) := by
  rw [cutLaw_eq_pi]
  set P := Cslib.Probability.PMF.pi fun i ↦ (blockLaw q).map (signDraw q (vtxProb T i))
  have hsum1 : ∑ x, (P x).toReal = 1 := mass_sum P
  set S : (Fin n → Bool) → ℝ := fun x ↦ ∑ i, ∑ j, adjM G i j * (side (x i) * side (x j))
  have e1 : ∀ x : Fin n → Bool, (P x).toReal * (cutSize G x : ℝ) =
      (P x).toReal * (numEdges G / 2) - ((P x).toReal * S x) / 4 := by
    intro x
    rw [cutSize_eq]
    ring
  have e2 : ∀ x : Fin n → Bool, (P x).toReal * S x =
      ∑ i, ∑ j, adjM G i j * ((P x).toReal * (side (x i) * side (x j))) := by
    intro x
    simp only [S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl fun x _ ↦ e1 x, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1,
    one_mul, ← Finset.sum_div, ecut]
  simp only [e2]
  congr 2
  rw [Finset.sum_comm]
  simp only [frob, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  by_cases hij : i = j
  · subst hij
    have : adjM G i i = 0 := by simp [adjM]
    simp [this]
  · have hpair := sum_pi_pair (fun i ↦ (blockLaw q).map (signDraw q (vtxProb T i))) hij side side
    rw [side_expect q (hT i).1 (hT i).2, side_expect q (hT j).1 (hT j).2] at hpair
    simp only [muT]
    rw [hpair]

/-! ### The process on tables: monotonicity and constants -/

section Process

variable (pw : Fin n → ℚ) (hpw : ∀ j, 0 ≤ pw j) (hpw1 : ∑ j, pw j = 1)
include hpw

theorem expAfterT_mono {F G : Tab n → ℝ} (hFG : ∀ T, Valid (ofTab T) 2 → F T ≤ G T) :
    ∀ (h : ℕ) (T : Tab n), Valid (ofTab T) (2 + 2 * h) →
      expAfterT (fun j ↦ (pw j : ℝ)) h F T ≤ expAfterT (fun j ↦ (pw j : ℝ)) h G T := by
  intro h
  induction h with
  | zero => intro T hT; exact hFG T (by simpa using hT)
  | succ h ih =>
    intro T hT
    rw [expAfterT_succ, expAfterT_succ, stepAvgT, stepAvgT]
    have hd : 2 ≤ 2 + 2 * (h + 1) := by omega
    have hv : ∀ j c, Valid (ofTab (condTab T j c)) (2 + 2 * h) := fun j c ↦ by
      have := valid_condTab hT hd j c
      rwa [show 2 + 2 * (h + 1) - 2 = 2 + 2 * h by omega] at this
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hpw j)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _ (hv j true)) (probTab_nonneg hT hd j true))
      (mul_le_mul_of_nonneg_left (ih _ (hv j false)) (probTab_nonneg hT hd j false))

include hpw1 in
theorem expAfterT_const_sub (c : ℝ) (G : Tab n → ℝ) :
    ∀ (h : ℕ) (T : Tab n), Valid (ofTab T) (2 + 2 * h) →
      expAfterT (fun j ↦ (pw j : ℝ)) h (fun T' ↦ c - G T') T =
        c - expAfterT (fun j ↦ (pw j : ℝ)) h G T := by
  have hpw1R : ∑ j, (pw j : ℝ) = 1 := by exact_mod_cast hpw1
  intro h
  induction h with
  | zero => intro T _; rfl
  | succ h ih =>
    intro T hT
    rw [expAfterT_succ, expAfterT_succ, stepAvgT, stepAvgT]
    have hd : 2 ≤ 2 + 2 * (h + 1) := by omega
    have hv : ∀ j c, Valid (ofTab (condTab T j c)) (2 + 2 * h) := fun j c ↦ by
      have := valid_condTab hT hd j c
      rwa [show 2 + 2 * (h + 1) - 2 = 2 + 2 * h by omega] at this
    have e : ∀ j, (pw j : ℝ) * (probTab T j true *
        expAfterT (fun j ↦ (pw j : ℝ)) h (fun T' ↦ c - G T') (condTab T j true) +
        probTab T j false *
          expAfterT (fun j ↦ (pw j : ℝ)) h (fun T' ↦ c - G T') (condTab T j false)) =
        (pw j : ℝ) * c - (pw j : ℝ) * (probTab T j true *
          expAfterT (fun j ↦ (pw j : ℝ)) h G (condTab T j true) +
          probTab T j false * expAfterT (fun j ↦ (pw j : ℝ)) h G (condTab T j false)) := by
      intro j
      rw [ih _ (hv j true), ih _ (hv j false)]
      have := probTab_add hT hd j
      linear_combination (pw j : ℝ) * c * this
    rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_sub_distrib, ← Finset.sum_mul, hpw1R,
      one_mul]

end Process

/-! ### Dyadic means -/

theorem vtxProb_mem {T : Tab n} {d : ℕ} (hT : Valid (ofTab T) d) (hd : 2 ≤ d) (i : Fin n) :
    0 ≤ vtxProb T i ∧ vtxProb T i ≤ 1 := by
  have h := mean_sq_le_one hT hd i
  rw [mean_ofTab] at h
  have h' := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : ((T {i} : ℚ) : ℝ) * T {i} ≤ 1)
  have h2 := abs_le.1 h'
  unfold vtxProb
  constructor
  · have : (-1 : ℝ) ≤ T {i} := h2.1
    have : (-1 : ℚ) ≤ T {i} := by exact_mod_cast this
    linarith
  · have : ((T {i} : ℚ) : ℝ) ≤ 1 := h2.2
    have : T {i} ≤ 1 := by exact_mod_cast this
    linarith

theorem muT_bounds (q : ℕ) {T : Tab n} {d : ℕ} (hT : Valid (ofTab T) d) (hd : 2 ≤ d) (i : Fin n) :
    -1 ≤ muT q T i ∧ muT q T i ≤ mean (ofTab T) i ∧
      mean (ofTab T) i - muT q T i ≤ 2 * (2 ^ q : ℝ)⁻¹ := by
  obtain ⟨h0, h1⟩ := vtxProb_mem hT hd i
  have hb := dyadicProbability_bounds q (vtxProb T i) (vtxProb T i) 0 (by exact_mod_cast h0) le_rfl
    (by simp)
  have hnn : (0 : ℝ) ≤ dyadicProbability q (vtxProb T i) := by
    exact_mod_cast dyadicProbability_nonneg q _
  rw [mean_ofTab]
  simp only [muT, vtxProb] at hb hnn ⊢
  push_cast at hb hnn ⊢
  refine ⟨by linarith, by linarith [hb.1], by linarith [hb.2]⟩

theorem mean_abs_le_one {T : Tab n} {d : ℕ} (hT : Valid (ofTab T) d) (hd : 2 ≤ d) (i : Fin n) :
    |mean (ofTab T) i| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by nlinarith [mean_sq_le_one hT hd i])

/-- **Executed means lose at most `2 m 2^{-q}`.** -/
theorem ecut_muT_ge (G : SimpleGraph (Fin n)) (q : ℕ) {T : Tab n} {d : ℕ}
    (hT : Valid (ofTab T) d) (hd : 2 ≤ d) :
    ecut G (mean (ofTab T)) - 2 * numEdges G * (2 ^ q : ℝ)⁻¹ ≤ ecut G (muT q T) := by
  set μ := mean (ofTab T)
  set ν := muT q T
  set ε : ℝ := (2 ^ q : ℝ)⁻¹
  have hε : 0 ≤ ε := by positivity
  have hpair : ∀ i j, |ν i * ν j - μ i * μ j| ≤ 4 * ε := by
    intro i j
    obtain ⟨a1, a2, a3⟩ := muT_bounds q hT hd i
    obtain ⟨b1, b2, b3⟩ := muT_bounds q hT hd j
    have hμi := abs_le.1 (mean_abs_le_one hT hd i)
    have hμj := abs_le.1 (mean_abs_le_one hT hd j)
    have hνj : |ν j| ≤ 1 := abs_le.2 ⟨b1, by linarith [hμj.2]⟩
    have e : ν i * ν j - μ i * μ j = (ν i - μ i) * ν j + μ i * (ν j - μ j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |ν i - μ i| ≤ 2 * ε := by rw [abs_sub_comm, abs_le]; constructor <;> linarith
    have h2 : |ν j - μ j| ≤ 2 * ε := by rw [abs_sub_comm, abs_le]; constructor <;> linarith
    have h3 : |μ i| ≤ 1 := mean_abs_le_one hT hd i
    nlinarith [abs_nonneg (ν i - μ i), abs_nonneg (ν j - μ j), abs_nonneg (μ i), abs_nonneg (ν j)]
  have hA0 : ∀ i j, 0 ≤ adjM G i j := fun i j ↦ by unfold adjM; split_ifs <;> norm_num
  simp only [ecut, frob, Matrix.vecMulVec_apply]
  have hsum : ∑ i, ∑ j, adjM G i j * (ν i * ν j) ≤
      ∑ i, ∑ j, adjM G i j * (μ i * μ j) + 2 * numEdges G * (4 * ε) := by
    have hm := sum_adjM_one G
    have : ∑ i, ∑ j, adjM G i j * (ν i * ν j) - ∑ i, ∑ j, adjM G i j * (μ i * μ j) ≤
        ∑ i, ∑ j, adjM G i j * (4 * ε) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpair i j)) (hA0 i j)
    have e2 : ∑ i, ∑ j, adjM G i j * (4 * ε) = 2 * numEdges G * (4 * ε) := by
      rw [← hm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  linarith

end MaxCut
