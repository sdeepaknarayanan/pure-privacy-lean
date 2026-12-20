module

public import ListDecoding.DecoderBlockMoment

/-! Public precision bounds for the complete numerical moment error. -/

@[expose] public section

namespace ListDecoding

open SoS.Solver RawCertificate Finset
open scoped BigOperators

noncomputable section

private theorem bias_mul {B x y : ℝ} {i j : ℕ} (hB : 0 ≤ B)
    (hy₀ : 0 ≤ y) (hx : x ≤ B ^ i) (hy : y ≤ B ^ j) : x * y ≤ B ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul hx hy hy₀ (pow_nonneg hB _)

private theorem bias_pow {B x : ℝ} {i : ℕ} (hx₀ : 0 ≤ x) (hx : x ≤ B ^ i) (p : ℕ) :
    x ^ p ≤ B ^ (i * p) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ hx₀ hx p

private theorem bias_add {B x y : ℝ} {i j : ℕ} (hB : 2 ≤ B)
    (hx : x ≤ B ^ i) (hy : y ≤ B ^ j) : x + y ≤ B ^ (max i j + 1) := by
  have hb : 1 ≤ B := by linarith
  have hp : 0 ≤ B ^ max i j := pow_nonneg (by linarith) _
  calc
    _ ≤ B ^ max i j + B ^ max i j :=
      add_le_add (hx.trans (pow_le_pow_right₀ hb (le_max_left _ _)))
        (hy.trans (pow_le_pow_right₀ hb (le_max_right _ _)))
    _ = 2 * B ^ max i j := by ring
    _ ≤ B * B ^ max i j := mul_le_mul_of_nonneg_right hB hp
    _ = _ := (pow_succ' B _).symm

private theorem homogeneous_length_le (n t : ℕ) :
    (homogeneousExponents n t).length ≤ (n + 1) ^ t :=
  (List.length_filter_le _ _).trans (Mono.length_all_le n t)

/-- Under the paper's public dimension, moment-scale and coefficient bounds, the
entire quadratic residual is at most a single fixed power of the public base. -/
theorem decoder_block_square_bias_le (a : Layout) (I : Finset (Fin a.records)) (k : ℕ)
    {B bound gramScale Bv Bψ : ℝ}
    (hB : 3 ≤ B) (hd : (a.dimension : ℝ) ≤ B) (hm : (a.records : ℝ) ≤ B)
    (hI : I.Nonempty) (horder : a.order = 2 * (k + 1))
    (ht : (a.order : ℝ) ≤ B ^ 2)
    (hb₀ : 0 ≤ bound) (hb : bound ≤ B ^ (4 * a.order))
    (hg₀ : 0 ≤ gramScale) (hg : gramScale ≤ B ^ (8 * a.order))
    (hv₀ : 0 ≤ Bv) (hv : Bv ≤ B ^ 2)
    (hψ₀ : 0 ≤ Bψ) (hψ : Bψ ≤ B ^ 6) :
    decoderBlockSquareBias a I k bound gramScale Bv Bψ ≤ B ^ (20 * a.order) := by
  let t := 2 * (k + 1)
  let s := k + 1
  let q := (a.dimension : ℝ)
  let M := (a.directionBasis.length : ℝ)
  let N := ((homogeneousExponents a.dimension a.order).toFinset.card : ℝ)
  let R := (((Finset.univ : Finset (Fin a.records)) \ I).card : ℝ) / I.card
  let C₀ := (2 : ℝ) ^ (2 * k + 1)
  let Eoutside := 25 * Bψ ^ t
  let Etri := 25 * (2 : ℝ) ^ (4 * s) * Bψ ^ t
  let Ec₁ := 2 * (M * gramScale * (M * Bv ^ s) ^ 2)
  let Ec₂ := N * (Bv ^ (2 * t) + 1)
  let Eg := 2 * ((q + 1) ^ s * Bv ^ (2 * s)) * (bound * ((a.dimension + 2 * s : ℕ) : ℝ) ^ s)
  have htEq : a.order = t := horder
  have hts : t = 2 * s := rfl
  have htmin : 2 ≤ t := by dsimp [t]; omega
  have hts' : s ≤ t := by omega
  rw [htEq] at ht hb hg ⊢
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hB₂ : 2 ≤ B := by linarith only [hB]
  have hpad {i j : ℕ} (h : i ≤ j) : B ^ i ≤ B ^ j := pow_le_pow_right₀ hB₁ h
  have h2 : (2 : ℝ) ≤ B ^ 1 := by simpa using hB₂
  have h1 : (1 : ℝ) ≤ B ^ 0 := by simp
  have h3pow : (3 : ℝ) ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by norm_num) hB 3
  have h25 : (25 : ℝ) ≤ B ^ 3 := by linarith only [h3pow]
  have hq1 : q + 1 ≤ B ^ 2 := by
    have hh := bias_add hB₂ (show q ≤ B ^ 1 by simpa [q] using hd) h1
    exact hh
  have htR : (t : ℝ) ≤ B ^ 2 := ht
  have hqt : ((a.dimension + 2 * s : ℕ) : ℝ) ≤ B ^ 3 := by
    have h := bias_add hB₂ (show q ≤ B ^ 1 by simpa [q] using hd) htR
    have hq : ((a.dimension + 2 * s : ℕ) : ℝ) = q + t := by
      rw [hts]
      exact Nat.cast_add _ _
    rw [hq]
    exact h
  have hMa : M ≤ B ^ t := by
    have hml := homogeneous_length_le a.dimension (a.order / 2)
    have hhalf : a.order / 2 = s := by omega
    rw [hhalf] at hml
    have hml' : M ≤ (q + 1) ^ s := by
      dsimp [M, Layout.directionBasis, q]
      rw [hhalf]
      exact_mod_cast hml
    exact hml'.trans ((bias_pow (by dsimp [q]; positivity) hq1 s).trans (hpad (by omega)))
  have hNa : N ≤ B ^ (2 * t) := by
    have hnl := (List.toFinset_card_le (homogeneousExponents a.dimension a.order)).trans
      (homogeneous_length_le a.dimension a.order)
    rw [htEq] at hnl
    have hnl' : N ≤ (q + 1) ^ t := by
      dsimp [N, q]
      rw [htEq]
      exact_mod_cast hnl
    exact hnl'.trans (bias_pow (by dsimp [q]; positivity) hq1 t)
  have hR : R ≤ B ^ 1 := by
    have hr : (((Finset.univ : Finset (Fin a.records)) \ I).card : ℝ) ≤ a.records := by
      have hr' := Finset.card_le_univ (Finset.univ \ I : Finset (Fin a.records))
      rw [Fintype.card_fin] at hr'
      exact_mod_cast hr'
    have hk : (1 : ℝ) ≤ I.card := by exact_mod_cast hI.card_pos
    dsimp only [R]
    rw [pow_one]
    calc
      _ ≤ (((Finset.univ : Finset (Fin a.records)) \ I).card : ℝ) := by
        apply (div_le_iff₀ (by linarith only [hk])).mpr
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hk
      _ ≤ _ := hr.trans hm
  have hC₀ : C₀ ≤ B ^ t := by
    dsimp [C₀]
    exact (pow_le_pow_left₀ (by norm_num) hB₂ _).trans (hpad (by dsimp [t]; omega))
  have heo : Eoutside ≤ B ^ (8 * t) := by
    have h := bias_mul hB₀ (pow_nonneg hψ₀ _) h25 (bias_pow hψ₀ hψ t)
    exact h.trans (hpad (by omega))
  have htri : Etri ≤ B ^ (10 * t) := by
    have hleft := bias_mul hB₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) h25
      (pow_le_pow_left₀ (by norm_num) hB₂ (4 * s))
    have h := bias_mul hB₀ (pow_nonneg hψ₀ _) hleft (bias_pow hψ₀ hψ t)
    exact h.trans (hpad (by omega))
  have hEc₁ : Ec₁ ≤ B ^ (14 * t) := by
    have hMB := bias_mul hB₀ (pow_nonneg hv₀ _) hMa (bias_pow hv₀ hv s)
    have hMB' : M * Bv ^ s ≤ B ^ (2 * t) := hMB.trans (hpad (by omega))
    have hMG := bias_mul hB₀ hg₀ hMa hg
    have hleft := bias_mul hB₀ (sq_nonneg _) hMG (bias_pow (by dsimp [M]; positivity) hMB' 2)
    have h := bias_mul hB₀ (by dsimp [M]; positivity : 0 ≤ M * gramScale * (M * Bv ^ s) ^ 2)
      h2 hleft
    exact h.trans (hpad (by omega))
  have hEc₂ : Ec₂ ≤ B ^ (7 * t) := by
    have hsum := bias_add hB₂ (bias_pow hv₀ hv (2 * t)) h1
    have h := bias_mul hB₀ (by positivity : 0 ≤ Bv ^ (2 * t) + 1) hNa hsum
    exact h.trans (hpad (by omega))
  have hEg : Eg ≤ B ^ (10 * t) := by
    have hL := bias_mul hB₀ (pow_nonneg hv₀ _) (bias_pow (by dsimp [q]; positivity) hq1 s)
      (bias_pow hv₀ hv (2 * s))
    have hL' := bias_mul hB₀ (by dsimp [q]; positivity : 0 ≤ (q + 1) ^ s * Bv ^ (2 * s))
      h2 hL
    have hR' := bias_mul hB₀ (by positivity : 0 ≤ ((a.dimension + 2 * s : ℕ) : ℝ) ^ s)
      hb (bias_pow (Nat.cast_nonneg _) hqt s)
    have h := bias_mul hB₀ (by positivity : 0 ≤ bound * ((a.dimension + 2 * s : ℕ) : ℝ) ^ s)
      hL' hR'
    exact h.trans (hpad (by omega))
  have hRout := bias_mul hB₀ (by dsimp [Eoutside]; positivity) hR heo
  have hOut := bias_add hB₂ hRout heo
  have hEc := bias_add hB₂ hEc₁ hEc₂
  have hContent : R * Eoutside + Eoutside + (Ec₁ + Ec₂) ≤ B ^ (16 * t) :=
    (bias_add hB₂ hOut hEc).trans (hpad (by omega))
  have hC := bias_mul hB₀ (by dsimp [R, Eoutside, Ec₁, Ec₂, M, N]; positivity) hC₀ hContent
  have hG := bias_mul hB₀ (by dsimp [Eg, q]; positivity) hC₀ hEg
  have hf := bias_add hB₂ (bias_add hB₂ htri hC) hG
  have hf' := hf.trans (hpad (by omega : max (max (10 * t) (t + 16 * t) + 1) (t + 10 * t) + 1 ≤ 20 * t))
  change Etri + C₀ * (R * Eoutside + Eoutside + (Ec₁ + Ec₂)) + C₀ * Eg ≤ _
  exact hf'

/-- The remaining numerator, dropped-term and polynomial-norm budgets are
bounded by fixed powers of the same public base. -/
theorem decoder_block_other_biases_le (d k : ℕ) {B Bv : ℝ}
    (hB : 3 ≤ B) (hd : (d : ℝ) ≤ B) (ht : (2 * (k + 1) : ℕ) ≤ B ^ 2)
    (hv₀ : 0 ≤ Bv) (hv : Bv ≤ B ^ 2) :
    let s := k + 1
    let t := 2 * s
    decoderBlockRetainedBias d k Bv ≤ B ^ (8 * t) ∧
      2 * (d : ℝ) ^ s * Bv ^ t ≤ B ^ (3 * t) ∧
      ((d : ℝ) * Bv ^ 2) ^ s ≤ B ^ (3 * t) := by
  let s := k + 1
  let t := 2 * s
  let q := (d : ℝ)
  let Q := max 2 q * Bv
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hB₂ : 2 ≤ B := by linarith only [hB]
  have hpad {i j : ℕ} (h : i ≤ j) : B ^ i ≤ B ^ j := pow_le_pow_right₀ hB₁ h
  have hts : t = 2 * s := rfl
  have htmin : 2 ≤ t := by dsimp [t, s]; omega
  have h2 : (2 : ℝ) ≤ B ^ 1 := by simpa using hB₂
  have h1 : (1 : ℝ) ≤ B ^ 0 := by simp
  have h8 : (8 : ℝ) ≤ B ^ 2 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hB 2
    linarith only [hp]
  have hq : q ≤ B ^ 1 := by simpa [q] using hd
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hs : (s : ℝ) ≤ B ^ 2 := by
    have ht' : (t : ℝ) ≤ B ^ 2 := ht
    have hts' : (s : ℝ) ≤ t := by exact_mod_cast (show s ≤ t by omega)
    exact hts'.trans ht'
  have hq1 : q + 1 ≤ B ^ 2 := bias_add hB₂ hq h1
  have hQ : Q ≤ B ^ 3 := bias_mul hB₀ hv₀ (max_le h2 hq) hv
  have hQ₀ : 0 ≤ Q := by dsimp [Q]; positivity
  have hR₁ : 8 * (s : ℝ) ^ 2 * Q ^ t ≤ B ^ (6 * t) := by
    have hl := bias_mul hB₀ (sq_nonneg _) h8 (bias_pow (Nat.cast_nonneg _) hs 2)
    have h := bias_mul hB₀ (pow_nonneg hQ₀ _) hl (bias_pow hQ₀ hQ t)
    exact h.trans (hpad (by omega))
  have hR₂ : q ^ 2 * (q + 1) ^ s * Q ^ t ≤ B ^ (5 * t) := by
    have hl := bias_mul hB₀ (by positivity : 0 ≤ (q + 1) ^ s) (bias_pow hq₀ hq 2)
      (bias_pow (by positivity) hq1 s)
    have h := bias_mul hB₀ (pow_nonneg hQ₀ _) hl (bias_pow hQ₀ hQ t)
    exact h.trans (hpad (by omega))
  have hR₃ : 2 * q ^ s * Bv ^ t ≤ B ^ (3 * t) := by
    have hl := bias_mul hB₀ (pow_nonneg hq₀ _) h2 (bias_pow hq₀ hq s)
    have h := bias_mul hB₀ (pow_nonneg hv₀ _) hl (bias_pow hv₀ hv t)
    exact h.trans (hpad (by omega))
  have hP : (q * Bv ^ 2) ^ s ≤ B ^ (3 * t) := by
    have h := bias_mul hB₀ (sq_nonneg _) hq (bias_pow hv₀ hv 2)
    exact (bias_pow (by positivity) h s).trans (hpad (by omega))
  exact ⟨(bias_add hB₂ (bias_add hB₂ hR₁ hR₂) hR₃).trans (hpad (by omega)), hR₃, hP⟩

/-- Bound the exact error after using the outer precision `2h` for the solver's
accepted residual and the original cutoff `h` for its retained indices. -/
theorem decoder_block_combine_biases {B h K E Bp Er Ed n nr nd : ℝ} {t : ℕ}
    (hB : 3 ≤ B) (ht : 2 ≤ t) (hh : 0 ≤ h) (hh' : h ≤ 1 / 4)
    (hK : K ≤ B ^ (5 * t)) (hE : E ≤ B ^ (20 * t))
    (hP₀ : 0 ≤ Bp) (hP : Bp ≤ B ^ (3 * t))
    (hEr : Er ≤ B ^ (8 * t)) (hEd : Ed ≤ B ^ (3 * t))
    (hn : 0 ≤ n) (hn' : n ≤ B) (hr : 0 ≤ nr) (hr' : nr ≤ B) (hd : 0 ≤ nd) (hd' : nd ≤ B) :
    n * (2 * h) * (4 * K + Real.sqrt (2 * (E + 2 * Bp ^ 2))) +
      nr * (2 * h) ^ 2 * Er + nd * (2 * h) ^ 2 * Ed ≤ h * B ^ (30 * t) := by
  let h' := 2 * h
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hB₂ : 2 ≤ B := by linarith only [hB]
  have hpad {i j : ℕ} (h : i ≤ j) : B ^ i ≤ B ^ j := pow_le_pow_right₀ hB₁ h
  have h2 : (2 : ℝ) ≤ B ^ 1 := by simpa using hB₂
  have h4 : (4 : ℝ) ≤ B ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hB 2
    linarith only [this]
  have hK' : 4 * K ≤ B ^ (6 * t) := by
    have h := mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 4)
    exact (h.trans (bias_mul hB₀ (pow_nonneg hB₀ _) h4 le_rfl)).trans (hpad (by omega))
  have hP' : 2 * Bp ^ 2 ≤ B ^ (7 * t) :=
    (bias_mul hB₀ (sq_nonneg _) h2 (bias_pow hP₀ hP 2)).trans (hpad (by omega))
  have hE' : 2 * (E + 2 * Bp ^ 2) ≤ B ^ (22 * t) := by
    have h := mul_le_mul_of_nonneg_left (bias_add hB₂ hE hP') (by norm_num : (0 : ℝ) ≤ 2)
    exact (h.trans (bias_mul hB₀ (pow_nonneg hB₀ _) h2 le_rfl)).trans (hpad (by omega))
  have hs : Real.sqrt (2 * (E + 2 * Bp ^ 2)) ≤ B ^ (11 * t) := by
    have h := Real.sqrt_le_sqrt hE'
    rw [show 22 * t = (11 * t) * 2 by omega, pow_mul, Real.sqrt_sq (pow_nonneg hB₀ _)] at h
    exact h
  have hNp : 4 * K + Real.sqrt (2 * (E + 2 * Bp ^ 2)) ≤ B ^ (12 * t) :=
    (bias_add hB₂ hK' hs).trans (hpad (by omega))
  have hh₀ : 0 ≤ h' := by dsimp [h']; positivity
  have hh₂ : h' ^ 2 ≤ h' := by
    dsimp only [h']
    nlinarith only [mul_nonneg hh (show 0 ≤ 1 - 2 * h by linarith only [hh'])]
  have hterm₁ : n * h' * (4 * K + Real.sqrt (2 * (E + 2 * Bp ^ 2))) ≤ h' * B ^ (13 * t) := by
    rw [mul_right_comm n h', mul_comm _ h']
    apply mul_le_mul_of_nonneg_left _ hh₀
    have h := mul_le_mul_of_nonneg_left hNp hn
    exact (h.trans (bias_mul hB₀ (pow_nonneg hB₀ _) (show n ≤ B ^ 1 by simpa using hn') le_rfl)).trans
      (hpad (by omega))
  have hterm₂ : nr * h' ^ 2 * Er ≤ h' * B ^ (9 * t) := by
    rw [mul_right_comm nr (h' ^ 2), mul_comm _ (h' ^ 2)]
    have h := (mul_le_mul_of_nonneg_left hEr hr).trans
      ((bias_mul hB₀ (pow_nonneg hB₀ _) (by simpa using hr') le_rfl).trans (hpad (by omega : 1 + 8 * t ≤ 9 * t)))
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hh₂ (pow_nonneg hB₀ _))
  have hterm₃ : nd * h' ^ 2 * Ed ≤ h' * B ^ (4 * t) := by
    rw [mul_right_comm nd (h' ^ 2), mul_comm _ (h' ^ 2)]
    have h := (mul_le_mul_of_nonneg_left hEd hd).trans
      ((bias_mul hB₀ (pow_nonneg hB₀ _) (by simpa using hd') le_rfl).trans (hpad (by omega : 1 + 3 * t ≤ 4 * t)))
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hh₂ (pow_nonneg hB₀ _))
  change _ * h' * _ + _ * h' ^ 2 * _ + _ * h' ^ 2 * _ ≤ _
  calc
    _ ≤ h' * B ^ (13 * t) + h' * B ^ (9 * t) + h' * B ^ (4 * t) :=
      add_le_add (add_le_add hterm₁ hterm₂) hterm₃
    _ ≤ h' * B ^ (14 * t) := by
      rw [← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hh₀
      exact (bias_add hB₂ (bias_add hB₂ (le_rfl : B ^ (13 * t) ≤ _) (le_rfl : B ^ (9 * t) ≤ _))
        (le_rfl : B ^ (4 * t) ≤ _)).trans (hpad (by omega))
    _ = h * (2 * B ^ (14 * t)) := by dsimp [h']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((bias_mul hB₀ (pow_nonneg hB₀ _) h2 le_rfl).trans (hpad (by omega))) hh

/-- The paper's rational selected moment coefficient and Gram normalization
fit the public bounds in both contamination models. -/
theorem decoder_source_moment_coefficient_bounds (d k : ℕ) {B γ : ℝ}
    (hB : 3 ≤ B) (hd : (d : ℝ) ≤ B) (ht : (2 * (k + 1) : ℕ) ≤ B ^ 2)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ B) :
    let s := k + 1
    let t := 2 * s
    let K := (3 : ℝ) * (2 : ℝ) ^ t * (t : ℝ) ^ s * γ
    K ≤ B ^ (4 * t) ∧ K * ((d + t : ℕ) : ℝ) ^ s ≤ B ^ (8 * t) := by
  let s := k + 1
  let t := 2 * s
  let K := (3 : ℝ) * (2 : ℝ) ^ t * (t : ℝ) ^ s * γ
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hB₂ : 2 ≤ B := by linarith only [hB]
  have hpad {i j : ℕ} (h : i ≤ j) : B ^ i ≤ B ^ j := pow_le_pow_right₀ hB₁ h
  have htmin : 2 ≤ t := by dsimp [t, s]; omega
  have hk : K ≤ B ^ (4 * t) := by
    have h1 := bias_mul hB₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t)
      (show (3 : ℝ) ≤ B ^ 1 by simpa using hB) (pow_le_pow_left₀ (by norm_num) hB₂ t)
    have h2 := bias_mul hB₀ (pow_nonneg (Nat.cast_nonneg t) s) h1
      (bias_pow (Nat.cast_nonneg t) ht s)
    have h3 := bias_mul hB₀ hγ₀ h2 (show γ ≤ B ^ 1 by simpa using hγ)
    exact h3.trans (hpad (by omega))
  have hqd : ((d + t : ℕ) : ℝ) ≤ B ^ 3 := by
    rw [Nat.cast_add]
    exact bias_add hB₂ (show (d : ℝ) ≤ B ^ 1 by simpa using hd) ht
  exact ⟨hk, (bias_mul hB₀ (by positivity : 0 ≤ ((d + t : ℕ) : ℝ) ^ s) hk
    (bias_pow (Nat.cast_nonneg _) hqd s)).trans (hpad (by omega))⟩

/-- The third decoder estimate with the paper's public error envelope.
The arithmetic proof permits the absolute exponent constant to be `30`. -/
theorem decoder_block_third_estimate_public (a : Layout) (observations : ℕ → ℕ → ℚ)
    (μ : Vec a.dimension) (I J : Finset (Fin a.records)) (k D : ℕ) (bound gramScale : ℚ)
    {L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ} {h B : ℝ}
    (hI : I.Nonempty) (horder : a.order = 2 * (k + 1))
    (hcert : MomentBound (decoderBlockData a observations) I μ a.order bound)
    (hL : L 1 = 1) (hh : 0 ≤ h) (hh' : h ≤ 1 / 4)
    (hB : 3 ≤ B) (hd : (a.dimension : ℝ) ≤ B) (hm : (a.records : ℝ) ≤ B)
    (ht : (a.order : ℝ) ≤ B ^ 2)
    (hbound : 0 ≤ bound) (hGram : 0 ≤ gramScale)
    (hb : (bound : ℝ) ≤ B ^ (4 * a.order)) (hg : (gramScale : ℝ) ≤ B ^ (8 * a.order))
    (hμ : ∀ j, |μ j| ≤ B)
    (hdata : ∀ (i : Fin a.records) (j : Fin a.dimension), |(observations i j : ℝ)| ≤ B)
    (hD : 3 * (a.order + 1) ≤ D)
    (hpos : LocalCertificate L D 1 (h ^ 2 + (h ^ 2) ^ 2))
    (hbool : ∀ i : Fin a.records, LocalCertificate L D ((decoderBlockWeight a i) ^ 2 - decoderBlockWeight a i)
      (h ^ 2 + (h ^ 2) ^ 2))
    (hbool' : ∀ i : Fin a.records, LocalCertificate L D (-((decoderBlockWeight a i) ^ 2 - decoderBlockWeight a i))
      (h ^ 2 + (h ^ 2) ^ 2))
    (hrows : ∀ g ∈ blockMomentEquationsRaw a I.card bound gramScale observations,
      LocalCertificate L D (g.toPoly a.size) (h ^ 2 + (h ^ 2) ^ 2) ∧
      LocalCertificate L D (-(g.toPoly a.size)) (h ^ 2 + (h ^ 2) ^ 2))
    (hret : ∀ i ∈ J, 0 < L (decoderBlockWeight a i) ∧
      ‖decoderConditionedError L (decoderBlockWeight a i) (decoderBlockCenteredCoordinate a μ)‖ ≤ 3 * B) :
    (∑ i ∈ I ∩ J, L (decoderBlockWeight a i) *
      ‖decoderConditionedError L (decoderBlockWeight a i) (decoderBlockCenteredCoordinate a μ)‖ ^ a.order) ≤
      (I.card : ℝ) * ((2 : ℝ) ^ a.order * bound) + h * B ^ (30 * a.order) := by
  let V := B ^ 2
  let P := 2 * (a.dimension : ℝ) * V ^ 2
  let s := k + 1
  let t := a.order
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hB₂ : 2 ≤ B := by linarith only [hB]
  have hs : t = 2 * s := horder
  have htmin : 2 ≤ t := by omega
  have hV₀ : 0 ≤ V := sq_nonneg B
  have hV₁ : 1 ≤ V := one_le_pow₀ hB₁
  have hR : 1 + B ≤ V := by
    dsimp only [V]
    nlinarith only [hB, mul_nonneg hB₀ (show 0 ≤ B - 3 by linarith only [hB])]
  have hP : P ≤ B ^ 6 := by
    have h1 := bias_mul hB₀ (Nat.cast_nonneg a.dimension) (show (2 : ℝ) ≤ B ^ 1 by simpa using hB₂)
      (show (a.dimension : ℝ) ≤ B ^ 1 by simpa using hd)
    exact bias_mul hB₀ (by positivity : 0 ≤ V ^ 2) h1 (bias_pow hV₀ (le_rfl : V ≤ B ^ 2) 2)
  obtain ⟨hv, hf, hg₁⟩ := decoder_block_polynomial_coeff_bounds a observations μ hR hμ hdata
  have hh₁ : h ≤ 1 := by linarith only [hh']
  have hRet' (i : Fin a.records) (hi : i ∈ J) : 0 < L (decoderBlockWeight a i) ∧
      ‖decoderConditionedError L (decoderBlockWeight a i) (decoderBlockCenteredCoordinate a μ)‖ ≤
        max 2 (a.dimension : ℝ) * V := by
    obtain ⟨h₀, h₁⟩ := hret i hi
    refine ⟨h₀, h₁.trans ?_⟩
    calc
      _ ≤ 2 * V := by dsimp only [V]; nlinarith only [hB, mul_nonneg hB₀ (show 0 ≤ B - 3 by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hV₀
  have hraw := decoder_block_third_estimate a observations μ I J k D bound gramScale
    hI horder hcert hL (show 0 ≤ 2 * h by positivity) (show 2 * h ≤ 1 / 2 by linarith only [hh'])
    hbound hGram hV₁ hv hf hg₁ (by omega) (decoder_local_of_outer_slack hh hh₁ hpos)
    (fun i => decoder_local_of_outer_slack hh hh₁ (hbool i))
    (fun i => decoder_local_of_outer_slack hh hh₁ (hbool' i))
    (fun g h => ⟨decoder_local_of_outer_slack hh hh₁ (hrows g h).1,
      decoder_local_of_outer_slack hh hh₁ (hrows g h).2, by
        have hg := blockMomentEquationsRaw_degree_le a I.card bound gramScale observations (by omega) g h
        omega⟩) hRet'
  have hbound' : (0 : ℝ) ≤ bound := by exact_mod_cast hbound
  have hGram' : (0 : ℝ) ≤ gramScale := by exact_mod_cast hGram
  have hE := decoder_block_square_bias_le a I k hB hd hm hI horder ht hbound' hb hGram' hg
    hV₀ (le_rfl : V ≤ _) (by dsimp [P]; positivity : 0 ≤ P) hP
  have ht' : ((2 * (k + 1) : ℕ) : ℝ) ≤ B ^ 2 := by rwa [← horder]
  obtain ⟨hEr, hEd, hBp⟩ := decoder_block_other_biases_le a.dimension k hB hd ht' hV₀ (le_rfl : V ≤ _)
  have hmS (S : Finset (Fin a.records)) : (S.card : ℝ) ≤ B := by
    have hs := Finset.card_le_univ S
    rw [Fintype.card_fin] at hs
    exact (Nat.cast_le (α := ℝ)).mpr hs |>.trans hm
  have hK : (2 : ℝ) ^ t * bound ≤ B ^ (5 * t) := by
    have hb' : (bound : ℝ) ≤ B ^ (4 * t) := hb
    have h := bias_mul hB₀ hbound' (pow_le_pow_left₀ (by norm_num) hB₂ t) hb'
    simpa only [show t + 4 * t = 5 * t by omega] using h
  have hF := decoder_block_combine_biases hB htmin hh hh' hK hE
    (by positivity : 0 ≤ ((a.dimension : ℝ) * V ^ 2) ^ s)
    (by simpa only [hs] using hBp) (by simpa only [hs] using hEr) (by simpa only [hs] using hEd)
    (Nat.cast_nonneg I.card) (hmS I) (Nat.cast_nonneg (I ∩ J).card) (hmS (I ∩ J))
    (Nat.cast_nonneg (I \ (I ∩ J)).card) (hmS (I \ (I ∩ J)))
  dsimp only at hraw
  nlinarith only [hraw, hF]

end

end ListDecoding
