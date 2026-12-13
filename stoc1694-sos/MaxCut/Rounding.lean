module

public import MaxCut.PE

/-!
# Lemma 9.16: weighted propagation rounding, in expectation

Seeds are drawn with probabilities `pwⱼ ≥ 0`, `∑ⱼ pwⱼ = 1`. One step of the process draws a seed
`j`, then a sign `c` with probability `π_c = L(p_c²)`, and conditions on `xⱼ = c`. The expectation
of a function `F` of the state after one step is `stepAvg pw F L`, and after `g` steps
`expAfter pw g F L = (stepAvg pw)^[g] F L`.

For the potential `Φ(L) = ∑ᵢ pwᵢ (1 - μᵢ²)` and the global correlation
`κ(L) = ∑ᵢₖ pwᵢ pwₖ Cᵢₖ²`:
* `stepAvg_potential_le`: one step decreases `Φ` by at least `κ` in expectation;
* `expAfter_linear`: the process preserves every degree-`≤ 2` value of `L` in expectation;
* `sum_expAfter_kappa_le`: `∑_{g < ℓ} E κ(L_g) ≤ 1` (telescoping);
* `expAfter_sq_le`: `(E F)² ≤ E F²` (Jensen).
-/

@[expose] public section

open MvPolynomial Matrix

namespace MaxCut

variable {n : ℕ}

section Process

variable (pw : Fin n → ℝ)

/-- One step in expectation. -/
noncomputable def stepAvg (F : Fnl n → ℝ) (L : Fnl n) : ℝ :=
  ∑ j, pw j * (prob L j true * F (cond L j true) + prob L j false * F (cond L j false))

/-- `g` steps in expectation. -/
noncomputable def expAfter (g : ℕ) (F : Fnl n → ℝ) : Fnl n → ℝ := (stepAvg pw)^[g] F

/-- The potential `Φ(L) = ∑ᵢ pwᵢ (1 - μᵢ²)`. -/
noncomputable def potential (L : Fnl n) : ℝ := ∑ i, pw i * (1 - mean L i ^ 2)

/-- The global correlation `κ(L) = ∑ᵢₖ pwᵢ pwₖ Cᵢₖ²`. -/
noncomputable def kappa (L : Fnl n) : ℝ := ∑ i, ∑ k, pw i * pw k * pcov L i k ^ 2

theorem stepAvg_add (F G : Fnl n → ℝ) (L : Fnl n) :
    stepAvg pw (F + G) L = stepAvg pw F L + stepAvg pw G L := by
  simp only [stepAvg, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem stepAvg_smul (a : ℝ) (F : Fnl n → ℝ) (L : Fnl n) :
    stepAvg pw (a • F) L = a * stepAvg pw F L := by
  simp only [stepAvg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem expAfter_add (F G : Fnl n → ℝ) :
    ∀ g L, expAfter pw g (F + G) L = expAfter pw g F L + expAfter pw g G L := by
  intro g
  induction g with
  | zero => intro L; rfl
  | succ g ih =>
    intro L
    simp only [expAfter, Function.iterate_succ_apply'] at ih ⊢
    rw [show (stepAvg pw)^[g] (F + G) = (stepAvg pw)^[g] F + (stepAvg pw)^[g] G from
      funext fun L ↦ ih L, stepAvg_add]

theorem expAfter_smul (a : ℝ) (F : Fnl n → ℝ) :
    ∀ g L, expAfter pw g (a • F) L = a * expAfter pw g F L := by
  intro g
  induction g with
  | zero => intro L; rfl
  | succ g ih =>
    intro L
    simp only [expAfter, Function.iterate_succ_apply'] at ih ⊢
    rw [show (stepAvg pw)^[g] (a • F) = a • (stepAvg pw)^[g] F from
      funext fun L ↦ ih L, stepAvg_smul]

variable {pw} (hpw0 : ∀ j, 0 ≤ pw j) (hpw1 : ∑ j, pw j = 1)
include hpw0 hpw1

theorem stepAvg_mono {D : ℕ} {F G : Fnl n → ℝ} (hFG : ∀ L', Valid L' D → F L' ≤ G L')
    {L : Fnl n} (hL : Valid L (D + 2)) : stepAvg pw F L ≤ stepAvg pw G L := by
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hpw0 j)
  have h2 : 2 ≤ D + 2 := by omega
  gcongr
  · exact prob_nonneg hL h2 j true
  · exact hFG _ (by simpa using valid_cond hL h2 j true)
  · exact prob_nonneg hL h2 j false
  · exact hFG _ (by simpa using valid_cond hL h2 j false)

theorem expAfter_mono {D : ℕ} {F G : Fnl n → ℝ} (hFG : ∀ L', Valid L' D → F L' ≤ G L') :
    ∀ g : ℕ, ∀ L, Valid L (D + 2 * g) → expAfter pw g F L ≤ expAfter pw g G L := by
  intro g
  induction g with
  | zero => intro L hL; exact hFG L (by simpa using hL)
  | succ g ih =>
    intro L hL
    simp only [expAfter, Function.iterate_succ_apply']
    exact stepAvg_mono hpw0 hpw1 (D := D + 2 * g) (fun L' hL' ↦ ih L' hL')
      (by rw [show D + 2 * g + 2 = D + 2 * (g + 1) by ring]; exact hL)

theorem expAfter_congr {D : ℕ} {F G : Fnl n → ℝ} (hFG : ∀ L', Valid L' D → F L' = G L')
    (g : ℕ) (L : Fnl n) (hL : Valid L (D + 2 * g)) : expAfter pw g F L = expAfter pw g G L :=
  le_antisymm (expAfter_mono hpw0 hpw1 (fun L' h ↦ (hFG L' h).le) g L hL)
    (expAfter_mono hpw0 hpw1 (fun L' h ↦ (hFG L' h).ge) g L hL)

theorem stepAvg_const {L : Fnl n} {D : ℕ} (hL : Valid L (D + 2)) (a : ℝ) :
    stepAvg pw (fun _ ↦ a) L = a := by
  have h2 : 2 ≤ D + 2 := by omega
  simp only [stepAvg]
  rw [show (∑ j, pw j * (prob L j true * a + prob L j false * a)) = ∑ j, pw j * a from
    Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, prob_add hL h2, one_mul],
    ← Finset.sum_mul, hpw1, one_mul]

theorem expAfter_const (a : ℝ) : ∀ g L, Valid L (2 * g) → expAfter pw g (fun _ ↦ a) L = a := by
  intro g
  induction g with
  | zero => intro L _; rfl
  | succ g ih =>
    intro L hL
    simp only [expAfter, Function.iterate_succ_apply'] at ih ⊢
    have hcongr : ∀ c : Bool, ∀ j, (stepAvg pw)^[g] (fun _ ↦ a) (cond L j c) = a := by
      intro c j
      exact ih _ (by
        have := valid_cond hL (by omega) j c
        rwa [show 2 * (g + 1) - 2 = 2 * g by omega] at this)
    simp only [stepAvg, hcongr]
    rw [show (∑ j, pw j * (prob L j true * a + prob L j false * a)) = ∑ j, pw j * a from
      Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, prob_add hL (by omega), one_mul],
      ← Finset.sum_mul, hpw1, one_mul]

/-- **The process preserves `L` on average** on polynomials of degree at most `2`. -/
theorem expAfter_linear {f : Poly n} (hf : f.totalDegree ≤ 2) :
    ∀ g L, Valid L (6 + 2 * g) → expAfter pw g (fun L' ↦ L' f) L = L f := by
  intro g
  induction g with
  | zero => intro L _; rfl
  | succ g ih =>
    intro L hL
    simp only [expAfter, Function.iterate_succ_apply]
    have hstep : ∀ L', Valid L' 6 → stepAvg pw (fun L' ↦ L' f) L' = L' f := by
      intro L' hL'
      simp only [stepAvg]
      rw [show (∑ j, pw j * (prob L' j true * cond L' j true f +
          prob L' j false * cond L' j false f)) = ∑ j, pw j * L' f from
        Finset.sum_congr rfl fun j _ ↦ by rw [sum_prob_cond hL' j (by omega)],
        ← Finset.sum_mul, hpw1, one_mul]
    have := expAfter_congr hpw0 hpw1 hstep g L
      (hL.mono (by omega))
    simp only [expAfter] at this ih
    rw [this]
    exact ih L (hL.mono (by omega))

end Process

/-! ### The potential drop -/

/-- The real inequality behind the potential drop: `a₊²/π₊ + a₋²/π₋ ≥ a² + (x - a m)²` for
`π_± = (1 ± m)/2`, `a_± = (a ± x)/2`, `m² ≤ 1`, and `a_± = 0` whenever `π_± = 0`. -/
theorem potential_key {a x m : ℝ} (hm : m ^ 2 ≤ 1) (hp : 1 + m = 0 → a + x = 0)
    (hn : 1 - m = 0 → a - x = 0) :
    a ^ 2 + (x - a * m) ^ 2 ≤
      ((a + x) / 2) ^ 2 / ((1 + m) / 2) + ((a - x) / 2) ^ 2 / ((1 - m) / 2) := by
  have h1 : 0 ≤ 1 + m := by nlinarith
  have h2 : 0 ≤ 1 - m := by nlinarith
  rcases h1.eq_or_lt with h1e | h1p
  · have hm' : m = -1 := by linarith
    have hx : x = -a := by linarith [hp h1e.symm]
    subst hm' hx
    norm_num <;> nlinarith
  rcases h2.eq_or_lt with h2e | h2p
  · have hm' : m = 1 := by linarith
    have hx : x = a := by linarith [hn h2e.symm]
    subst hm' hx
    norm_num <;> nlinarith
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  have hq : 0 < 1 - m ^ 2 := by nlinarith
  nlinarith [sq_nonneg (x - a * m), mul_pos h1p h2p, sq_nonneg m]

variable {pw : Fin n → ℝ} (hpw0 : ∀ j, 0 ≤ pw j) (hpw1 : ∑ j, pw j = 1)
include hpw0 hpw1

theorem stepAvg_potential_le {L : Fnl n} {D : ℕ} (hL : Valid L (D + 4)) :
    stepAvg pw (potential pw) L ≤ potential pw L - kappa pw L := by
  have h2 : 2 ≤ D + 4 := by omega
  have h4 : 4 ≤ D + 4 := by omega
  -- the expected squared conditioned mean
  have hkey : ∀ j i, mean L i ^ 2 + pcov L i j ^ 2 ≤
      prob L j true * mean (cond L j true) i ^ 2 + prob L j false * mean (cond L j false) i ^ 2 := by
    intro j i
    have hpt := prob_eq hL h2 j true
    have hpf := prob_eq hL h2 j false
    have hLi : ∀ c, L (indic j c) = (1 + sgn c * mean L j) / 2 := by
      intro c
      simp only [indic, mean]
      rw [show C (1 / 2) * (1 + C (sgn c) * X j) = (1 / 2 : ℝ) • (1 : Poly n) +
        (1 / 2 * sgn c) • X j by rw [smul_eq_C_mul, smul_eq_C_mul, C_mul]; ring]
      rw [map_add, map_smul, map_smul, hL.1, smul_eq_mul, smul_eq_mul]
      ring
    have hmc := mean_cond hL h4 j
    have hterm : ∀ c, prob L j c * mean (cond L j c) i ^ 2 =
        ((mean L i + sgn c * L (X j * X i)) / 2) ^ 2 / prob L j c := by
      intro c
      rw [← hmc c i]
      by_cases hp : prob L j c = 0
      · simp [hp]
      · field_simp
    rw [hterm, hterm, hpt, hpf, hLi, hLi]
    simp only [sgn, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
    have hXji : L (X j * X i) = pcov L i j + mean L i * mean L j := by
      simp only [pcov]; rw [mul_comm (X j)]; ring
    rw [hXji]
    have hm2 := mean_sq_le_one hL h2 j
    have hcp : ∀ c, prob L j c = 0 → mean L i + sgn c * L (X j * X i) = 0 := by
      intro c hp
      have := hmc c i
      rw [hp, zero_mul] at this
      linarith
    have := potential_key (a := mean L i) (x := pcov L i j + mean L i * mean L j)
      (m := mean L j) hm2
      (fun h ↦ by
        have := hcp true (by rw [hpt, hLi]; simp [sgn, h])
        simpa [sgn, hXji] using this)
      (fun h ↦ by
        have := hcp false (by rw [hpf, hLi]; simp [sgn]; linarith)
        simp only [sgn, Bool.false_eq_true, if_false, neg_one_mul] at this
        rw [hXji] at this
        linarith)
    convert this using 2 <;> ring
  simp only [stepAvg, potential, kappa]
  -- rewrite each one-step term
  have hj : ∀ j, prob L j true * (∑ i, pw i * (1 - mean (cond L j true) i ^ 2)) +
      prob L j false * (∑ i, pw i * (1 - mean (cond L j false) i ^ 2)) ≤
      ∑ i, pw i * (1 - mean L i ^ 2) - ∑ i, pw i * pcov L i j ^ 2 := by
    intro j
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsum := prob_add hL h2 j
    have := hkey j i
    nlinarith [hpw0 i]
  calc ∑ j, pw j * (prob L j true * ∑ i, pw i * (1 - mean (cond L j true) i ^ 2) +
        prob L j false * ∑ i, pw i * (1 - mean (cond L j false) i ^ 2))
      ≤ ∑ j, pw j * (∑ i, pw i * (1 - mean L i ^ 2) - ∑ i, pw i * pcov L i j ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hj j) (hpw0 j)
    _ = ∑ i, pw i * (1 - mean L i ^ 2) - ∑ i, ∑ k, pw i * pw k * pcov L i k ^ 2 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpw1, one_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring

theorem potential_nonneg {L : Fnl n} {d : ℕ} (hL : Valid L d) (hd : 2 ≤ d) :
    0 ≤ potential pw L :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpw0 i) (by linarith [mean_sq_le_one hL hd i])

theorem potential_le_one {L : Fnl n} : potential pw L ≤ 1 := by
  calc potential pw L ≤ ∑ i, pw i := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [hpw0 i, sq_nonneg (mean L i)]
    _ = 1 := hpw1

/-- Telescoping: `E Φ(L_g) ≤ Φ(L) - ∑_{g' < g} E κ(L_{g'})`. -/
theorem expAfter_potential_le :
    ∀ g L, Valid L (4 + 2 * g) →
      expAfter pw g (potential pw) L ≤
        potential pw L - ∑ g' ∈ Finset.range g, expAfter pw g' (kappa pw) L := by
  intro g
  induction g with
  | zero => intro L _; simp [expAfter]
  | succ g ih =>
    intro L hL
    have hstep : ∀ L', Valid L' 4 →
        stepAvg pw (potential pw) L' ≤ (potential pw - kappa pw) L' :=
      fun L' hL' ↦ stepAvg_potential_le hpw0 hpw1 (D := 0) (by simpa using hL')
    have h1 := expAfter_mono hpw0 hpw1 hstep g L (hL.mono (by omega))
    simp only [expAfter, Function.iterate_succ_apply] at h1 ⊢
    rw [sub_eq_add_neg, show (potential pw + -kappa pw) = potential pw + (-1 : ℝ) • kappa pw by
      simp] at h1
    have hadd := expAfter_add (pw := pw) (potential pw) ((-1 : ℝ) • kappa pw) g L
    have hsm := expAfter_smul (pw := pw) (-1) (kappa pw) g L
    simp only [expAfter] at hadd hsm
    rw [hadd, hsm] at h1
    have := ih L (hL.mono (by omega))
    simp only [expAfter] at this
    rw [Finset.sum_range_succ]
    linarith

/-- **Jensen**: `(E F)² ≤ E F²`. -/
theorem expAfter_sq_le (F : Fnl n → ℝ) :
    ∀ g L, Valid L (2 * g) → expAfter pw g F L ^ 2 ≤ expAfter pw g (fun L' ↦ F L' ^ 2) L := by
  intro g
  induction g with
  | zero => intro L _; simp [expAfter]
  | succ g ih =>
    intro L hL
    simp only [expAfter, Function.iterate_succ_apply'] at ih ⊢
    have hv : ∀ j c, Valid (cond L j c) (2 * g) := fun j c ↦ by
      have := valid_cond hL (by omega) j c
      rwa [show 2 * (g + 1) - 2 = 2 * g by omega] at this
    set u : Fin n → Bool → ℝ := fun j c ↦ (stepAvg pw)^[g] F (cond L j c)
    set v : Fin n → Bool → ℝ := fun j c ↦ (stepAvg pw)^[g] (fun L' ↦ F L' ^ 2) (cond L j c)
    have huv : ∀ j c, u j c ^ 2 ≤ v j c := fun j c ↦ ih _ (hv j c)
    simp only [stepAvg]
    change (∑ j, pw j * (prob L j true * u j true + prob L j false * u j false)) ^ 2 ≤
      ∑ j, pw j * (prob L j true * v j true + prob L j false * v j false)
    -- weighted Jensen over the pairs `(j, c)`
    set w : Fin n × Bool → ℝ := fun jc ↦ pw jc.1 * prob L jc.1 jc.2
    have hw0 : ∀ jc, 0 ≤ w jc := fun jc ↦
      mul_nonneg (hpw0 _) (prob_nonneg hL (by omega) _ _)
    have hw1 : ∑ jc, w jc = 1 := by
      simp only [w, Fintype.sum_prod_type, Fintype.sum_bool, ← mul_add]
      rw [show (∑ x, pw x * (prob L x true + prob L x false)) = ∑ x, pw x from
        Finset.sum_congr rfl fun j _ ↦ by rw [prob_add hL (by omega), mul_one], hpw1]
    have eu : ∑ j, pw j * (prob L j true * u j true + prob L j false * u j false) =
        ∑ jc, w jc * u jc.1 jc.2 := by
      simp only [w, Fintype.sum_prod_type, Fintype.sum_bool]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have ev : ∑ j, pw j * (prob L j true * v j true + prob L j false * v j false) =
        ∑ jc, w jc * v jc.1 jc.2 := by
      simp only [w, Fintype.sum_prod_type, Fintype.sum_bool]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [eu, ev]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun jc ↦ Real.sqrt (w jc))
      (fun jc ↦ Real.sqrt (w jc) * u jc.1 jc.2)
    have e1 : ∀ jc, Real.sqrt (w jc) * (Real.sqrt (w jc) * u jc.1 jc.2) = w jc * u jc.1 jc.2 :=
      fun jc ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw0 jc)]
    have e2 : ∀ jc, Real.sqrt (w jc) ^ 2 = w jc := fun jc ↦ Real.sq_sqrt (hw0 jc)
    have e3 : ∀ jc, (Real.sqrt (w jc) * u jc.1 jc.2) ^ 2 = w jc * u jc.1 jc.2 ^ 2 :=
      fun jc ↦ by rw [mul_pow, e2]
    simp only [e1, e2, e3, hw1, one_mul] at hcs
    exact hcs.trans (Finset.sum_le_sum fun jc _ ↦
      mul_le_mul_of_nonneg_left (huv _ _) (hw0 jc))

/-- `∑_{g < ℓ} E κ(L_g) ≤ 1`. -/
theorem sum_expAfter_kappa_le {ℓ : ℕ} {L : Fnl n} (hL : Valid L (4 + 2 * ℓ)) :
    ∑ g ∈ Finset.range ℓ, expAfter pw g (kappa pw) L ≤ 1 := by
  have h := expAfter_potential_le hpw0 hpw1 ℓ L hL
  have hnn : 0 ≤ expAfter pw ℓ (potential pw) L := by
    have := expAfter_mono hpw0 hpw1 (D := 2) (F := fun _ ↦ 0) (G := potential pw)
      (fun L' hL' ↦ potential_nonneg hpw0 hpw1 hL' le_rfl) ℓ L (hL.mono (by omega))
    rw [expAfter_const hpw0 hpw1 0 ℓ L (hL.mono (by omega))] at this
    exact this
  have := potential_le_one hpw0 hpw1 (L := L)
  linarith

end MaxCut
