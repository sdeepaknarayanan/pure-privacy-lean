import SparseMean.Robust.Chain

/-!
# The bound in a fixed sparse direction (the proof of Lemma 10.6, part 2)

`pE_main_ineq` is (10.16), `pE_direction_bound` the bound
`⟨Ẽ[μ] - μ⋆, u⟩² ≤ (15 + 10 C_res) ψ(ρ)²` after pseudoexpectation Cauchy–Schwarz.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

/-! ### Real-number facts -/

/-- `x log(1/x)` is increasing on `(0, 1/8]`. -/
theorem xlog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 8) :
    x * Real.log (1 / x) ≤ y * Real.log (1 / y) := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hLy := one_le_log_inv hy0 hy
  have hLx : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [hLx]
  have : x * Real.log (y / x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left hlog hx.le
    have e : x * (y / x - 1) = y - x := by field_simp
    linarith
  nlinarith

theorem psi_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : psi x ^ 2 = x ^ 2 * Real.log (1 / x) := by
  rw [psi, mul_pow, Real.sq_sqrt (log_inv_nonneg hx0 hx1)]

/-- For a `k`-sparse unit vector `u`, `|⟨v, u⟩| ≤ ‖v‖_{2,k}`. -/
theorem abs_inner_le_sparseNorm {d k : ℕ} (v u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u) :
    |inner ℝ v u| ≤ sparseNorm k v := by
  have hu' : restrictTo (supp u) u = u := restrictTo_of_supp_subset (subset_refl _)
  have e : inner ℝ v u = inner ℝ (restrictTo (supp u) v) u := by
    conv_lhs => rw [← hu']
    rw [inner_eq_sum, inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ supp u <;> simp [h]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hu, mul_one]
  exact norm_restrictTo_le_sparseNorm hs v

/-- A bound on `⟨v, u⟩²` for all `k`-sparse unit vectors bounds `‖v‖_{2,k}`. -/
theorem sparseNorm_le_of_inner {d k : ℕ} (v : Vec d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u → inner ℝ v u ^ 2 ≤ B ^ 2) :
    sparseNorm k v ≤ B := by
  refine ciSup_le fun S => ?_
  set w := restrictTo S.1 v
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact hB
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  set u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hwpos.ne']
  have hus : IsSparse k u :=
    isSparse_of_supp_subset ((supp_smul_subset _ _).trans (supp_restrictTo_subset _ _)) S.2
  have hvw : inner ℝ v w = ‖w‖ ^ 2 := by
    rw [norm_sq_eq_sum, inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : i ∈ S.1 <;> simp [w, h, sq]
  have hinner : inner ℝ v u = ‖w‖ := by
    rw [real_inner_smul_right, hvw]; field_simp
  have := h u hu hus
  rw [hinner] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).1 this

theorem sum_one_sub_wStar {n d : ℕ} (X Xs : Fin n → Vec d) :
    ∑ i, (1 - wStar X Xs i) = ((Finset.univ.filter fun i => X i ≠ Xs i).card : ℝ) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wStar
  split_ifs with h1 h2 <;> simp_all

theorem inner_mean_sub {n d : ℕ} (hn : (n : ℝ) ≠ 0) (Xs : Fin n → Vec d) (μs u : Vec d) :
    inner ℝ ((1 / n : ℝ) • ∑ i, Xs i - μs) u = (1 / n : ℝ) * ∑ i, inner ℝ (Xs i - μs) u := by
  have : (1 / n : ℝ) • ∑ i, Xs i - μs = (1 / n : ℝ) • ∑ i, (Xs i - μs) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hn, one_smul]
  rw [this, real_inner_smul_left, sum_inner]

/-! ### The chain -/

variable {n d : ℕ} {ι : Type}

section Main

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d} {T : ℕ}
  {E : PseudoExpectation (PVar n d ι) 8} (hE : E.Satisfies (progSystem eqs X T))
include hE

/-- **(10.16)**: `(1 - 3ρ) Ẽ[⟨μ - μ⋆, u⟩²] ≤ 3ψ(η)² + 6ρ η log(1/η) + 6 C_res ρ² log(1/ρ)`. -/
theorem pE_main_ineq {k : ℕ} {η Cres : ℝ} {μs : Vec d} (hn : (n : ℝ) ≠ 0) (hn0 : (0 : ℝ) < n)
    (hη : 0 < η) (hρ8 : η + T / n ≤ 1 / 8) (hres : Resilient k η Cres μs Xs)
    (hX : IsCorruption η Xs X) (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u)
    (hP2 : 0 ≤ E (C (1 + η * Real.log (1 / η)) - ∑ a, ∑ b, C (u a * u b) * covP a b)) :
    (1 - 3 * (η + T / n)) * E (mP u μs ^ 2) ≤
      3 * psi η ^ 2 + 6 * (η + T / n) * (η * Real.log (1 / η)) +
        6 * Cres * ((η + T / n) ^ 2 * Real.log (1 / (η + T / n))) := by
  classical
  set ρ := η + T / n with hρ
  set ws := wStar X Xs
  set b := bP (d := d) (ι := ι) ws
  set x := xL (n := n) (ι := ι) u μs
  set c : Fin n → ℝ := fun i => inner ℝ (Xs i - μs) u
  set cbar : ℝ := (1 / n : ℝ) * ∑ i, c i
  set m := mP (n := n) (ι := ι) u μs
  set ηl := η * Real.log (1 / η)
  set κl := ρ * Real.log (1 / ρ)
  have hρ0 : 0 < ρ := by have : (0 : ℝ) ≤ T / n := by positivity
                         linarith
  have hTn : (T : ℝ) / n ≤ ρ := by linarith
  obtain ⟨hres1, hres2, hres3, -⟩ := hres
  -- the number of corrupted points
  set q : ℕ := T + (Finset.univ.filter fun i => X i ≠ Xs i).card
  have hqR : (q : ℝ) = T + ∑ i, (1 - ws i) := by
    simp only [q, ws, sum_one_sub_wStar, Nat.cast_add]
  have hqρ : (q : ℝ) ≤ ρ * n := by
    rw [hqR, sum_one_sub_wStar]
    have := hX
    unfold IsCorruption at this
    have : (T : ℝ) = T / n * n := by field_simp
    nlinarith
  have hqn : q < n := by
    have : (q : ℝ) < n := by nlinarith
    exact_mod_cast this
  -- Step A: the split (10.17)
  set P1 := C (1 / n : ℝ) * ∑ i, b i * x i
  set P2 := C (1 / n : ℝ) * ∑ i, b i * C (c i)
  set N := C (1 / n : ℝ) * ∑ i, C (ws i) * (wP i * (x i - C (c i)))
  have hsplit : m = C cbar + P1 - P2 + N := by
    rw [show m = C (1 / n : ℝ) * ∑ i, x i from mP_eq_avg hn u μs]
    have e : ∀ i, x i = C (c i) + b i * x i - b i * C (c i) +
        C (ws i) * (wP i * (x i - C (c i))) := fun i => by
      simp only [b, bP]; ring
    rw [Finset.sum_congr rfl fun i _ => e i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cbar, P1, P2, N, C_mul, map_sum]
    ring
  -- Step B: three squares (10.18)
  have hN : ∀ r : MvPolynomial (PVar n d ι) ℝ, DegLE 6 r → E (N * r) = 0 := fun r hr => by
    have : N * r = (r * C (1 / n : ℝ)) * ∑ i, C (ws i) * (wP i * (x i - C (c i))) := by
      simp only [N]; ring
    rw [this]
    exact pE_null_sum hE ((hr.mul (DegLE.C (k := 0) _)).mono (by norm_num)) u μs
  have degP1 : DegLE 2 P1 :=
    DegLE.C_mul _ (DegLE.sum _ fun i _ => (degLE_bP _ i).mul (degLE_xL u μs i))
  have degP2 : DegLE 2 P2 :=
    DegLE.C_mul _ (DegLE.sum _ fun i _ => ((degLE_bP _ i).mul (DegLE.C (k := 1) _)))
  have degN : DegLE 2 N :=
    DegLE.C_mul _ (DegLE.sum _ fun i _ => DegLE.C_mul _ ((DegLE.wP i).mul
      ((degLE_xL u μs i).sub (DegLE.C _))))
  have hB : E (m ^ 2) ≤ 3 * cbar ^ 2 + 3 * E (P1 ^ 2) + 3 * E (P2 ^ 2) := by
    have e1 : m ^ 2 = (C cbar + P1 - P2) ^ 2 + N * (2 * (C cbar + P1 - P2) + N) := by
      rw [hsplit]; ring
    have e2 : 3 * C cbar ^ 2 + 3 * P1 ^ 2 + 3 * P2 ^ 2 - (C cbar + P1 - P2) ^ 2 =
        (C cbar - P1) ^ 2 + (C cbar + P2) ^ 2 + (P1 + P2) ^ 2 := by ring
    have h0 := hN (2 * (C cbar + P1 - P2) + N) (by
      have : DegLE 2 (2 * (C cbar + P1 - P2) + N) := by
        refine ((?_ : DegLE 2 (2 * (C cbar + P1 - P2))).add degN)
        have h2 : (2 : MvPolynomial (PVar n d ι) ℝ) = C 2 := (map_ofNat C 2).symm
        rw [h2]; exact DegLE.C_mul _ (((DegLE.C _).add degP1).sub degP2)
      exact this.mono (by norm_num))
    have hsq : 0 ≤ E ((C cbar - P1) ^ 2 + (C cbar + P2) ^ 2 + (P1 + P2) ^ 2) := by
      rw [map_add, map_add]
      exact add_nonneg (add_nonneg
        (pE_sq_nonneg (E := E) (((DegLE.C _).sub degP1).mono (by norm_num)))
        (pE_sq_nonneg (E := E) (((DegLE.C _).add degP2).mono (by norm_num))))
        (pE_sq_nonneg (E := E) ((degP1.add degP2).mono (by norm_num)))
    rw [← e2] at hsq
    have hc : E (C cbar ^ 2) = cbar ^ 2 := by rw [← C_pow, PseudoExpectation.map_C]
    rw [e1, map_add, h0, add_zero]
    have : E (3 * C cbar ^ 2 + 3 * P1 ^ 2 + 3 * P2 ^ 2 - (C cbar + P1 - P2) ^ 2) =
        3 * cbar ^ 2 + 3 * E (P1 ^ 2) + 3 * E (P2 ^ 2) - E ((C cbar + P1 - P2) ^ 2) := by
      simp only [map_sub, map_add, show (3 : MvPolynomial (PVar n d ι) ℝ) = C 3 from
        (map_ofNat C 3).symm,
        PseudoExpectation.map_C_mul, hc]
    linarith
  -- Step C: Cauchy–Schwarz and Lemma 10.22, part 4 (10.19)
  set S := C (1 / n : ℝ) * ∑ i, b i * x i ^ 2
  set S' := C (1 / n : ℝ) * ∑ i, b i * C (c i) ^ 2
  have hCS : ∀ f : Fin n → MvPolynomial (PVar n d ι) ℝ, (∀ i, DegLE 1 (f i)) →
      E ((C (1 / n : ℝ) * ∑ i, b i * f i) ^ 2) ≤ ρ * E (C (1 / n : ℝ) * ∑ i, b i * f i ^ 2) ∧
        0 ≤ E (C (1 / n : ℝ) * ∑ i, b i * f i ^ 2) := fun f hf => by
    obtain ⟨h1, h2⟩ := pE_weighted (Xs := Xs) hE f hf
    rw [← hqR] at h1
    have e1 : E ((C (1 / n : ℝ) * ∑ i, b i * f i) ^ 2) =
        (1 / n) ^ 2 * E ((∑ i, b i * f i) ^ 2) := by
      rw [mul_pow, ← C_pow, PseudoExpectation.map_C_mul]
    have e2 : E (C (1 / n : ℝ) * ∑ i, b i * f i ^ 2) = 1 / n * E (∑ i, b i * f i ^ 2) := by
      rw [PseudoExpectation.map_C_mul]
    rw [e1, e2]
    refine ⟨?_, by positivity⟩
    have h3 : (q : ℝ) * E (∑ i, b i * f i ^ 2) ≤ ρ * n * E (∑ i, b i * f i ^ 2) :=
      mul_le_mul_of_nonneg_right hqρ h2
    have h4 : (1 / n : ℝ) ^ 2 * E ((∑ i, b i * f i) ^ 2) ≤
        (1 / n) ^ 2 * (ρ * n * E (∑ i, b i * f i ^ 2)) :=
      mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
    have e3 : (1 / n : ℝ) ^ 2 * (ρ * n * E (∑ i, b i * f i ^ 2)) =
        ρ * (1 / n * E (∑ i, b i * f i ^ 2)) := by field_simp
    linarith
  obtain ⟨hP1, hS0⟩ := hCS x fun i => degLE_xL u μs i
  obtain ⟨hP2', hS'0⟩ := hCS (fun i => C (c i)) fun i => DegLE.C _
  -- Step D: the tails via Lemma 10.23 (10.13)
  have hS' : E S' ≤ Cres * κl := by
    have hsel := pE_selector hE (fun i => c i ^ 2) (fun i => sq_nonneg _) (Cres * κl * n) q hqR
      hqn (fun B hBq => by
        have hB : (B.card : ℝ) ≤ ρ * n := le_trans (by exact_mod_cast hBq) hqρ
        have hTn0 : (0 : ℝ) ≤ T / n := by positivity
        have := hres3 ρ (by linarith) hρ8 u hu hs B hB
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn0] at this
        exact this)
    have e : E S' = 1 / n * E (∑ i, C (c i ^ 2) * b i) := by
      simp only [S', PseudoExpectation.map_C_mul]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by rw [C_pow]; ring
    rw [e]
    calc 1 / n * E (∑ i, C (c i ^ 2) * b i) ≤ 1 / n * (Cres * κl * n) :=
          mul_le_mul_of_nonneg_left hsel (by positivity)
      _ = Cres * κl := by field_simp
  -- Step E: the replaced points (10.14)–(10.15)
  have hS : E S ≤ E (m ^ 2) + 2 * ηl + Cres * κl := by
    have hid : ∑ i, b i * x i ^ 2 = ∑ i, x i ^ 2 - ∑ i, C (c i ^ 2) + ∑ i, b i * C (c i) ^ 2 -
        ∑ i, (x i + C (c i)) * (C (ws i) * (wP i * (x i - C (c i)))) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, bP, C_pow]; ring
    have hnull : E (∑ i, (x i + C (c i)) * (C (ws i) * (wP i * (x i - C (c i))))) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ =>
        pE_null hE (((degLE_xL u μs i).add (DegLE.C _)).mono (by norm_num)) u μs i
    have havg := avg_xL_sq (ι := ι) hn u μs
    have hcov : E (∑ a, ∑ b, C (u a * u b) * covP (n := n) (ι := ι) a b) ≤ 1 + ηl := by
      rw [map_sub, PseudoExpectation.map_C] at hP2; linarith
    have hc2 := hres2 u hu hs
    have eS : E S = E (C (1 / n : ℝ) * ∑ i, x i ^ 2) - 1 / n * ∑ i, c i ^ 2 + E S' := by
      have h1 : E S = 1 / n * (E (∑ i, x i ^ 2) - ∑ i, c i ^ 2 + E (∑ i, b i * C (c i) ^ 2) -
          E (∑ i, (x i + C (c i)) * (C (ws i) * (wP i * (x i - C (c i)))))) := by
        simp only [S]
        rw [PseudoExpectation.map_C_mul, hid, map_sub, map_add, map_sub, ← map_sum C,
          PseudoExpectation.map_C]
      have h2 : E (C (1 / n : ℝ) * ∑ i, x i ^ 2) = 1 / n * E (∑ i, x i ^ 2) :=
        PseudoExpectation.map_C_mul _ _ _
      have h3 : E S' = 1 / n * E (∑ i, b i * C (c i) ^ 2) := PseudoExpectation.map_C_mul _ _ _
      rw [h1, h2, h3, hnull]
      ring
    rw [eS, havg, map_add]
    linarith
  -- Step F: combine
  have hcbar : cbar ^ 2 ≤ psi η ^ 2 := by
    have h1 := abs_inner_le_sparseNorm ((1 / n : ℝ) • ∑ i, Xs i - μs) u hu hs
    rw [inner_mean_sub hn] at h1
    have h2 : |cbar| ≤ psi η := h1.trans hres1
    have := sq_abs cbar
    nlinarith [abs_nonneg cbar]
  have e1 : E (P1 ^ 2) ≤ ρ * E S := hP1
  have e2 : E (P2 ^ 2) ≤ ρ * E S' := hP2'
  have h3 : ρ * E S ≤ ρ * (E (m ^ 2) + 2 * ηl + Cres * κl) := mul_le_mul_of_nonneg_left hS hρ0.le
  have h4 : ρ * E S' ≤ ρ * (Cres * κl) := mul_le_mul_of_nonneg_left hS' hρ0.le
  have hκ : ρ * κl = ρ ^ 2 * Real.log (1 / ρ) := by simp only [κl]; ring
  nlinarith

end Main

end SparseMean
