module

public import ListDecoding.Statement
public import ListDecoding.DecoderMomentTransfer
public import SumOfSquares.Toolkit.Nonnegativity.Reznick.Hobson

/-! Gaussian coefficient control for homogeneous numerical moment certificates. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS SoS.Gaussian Finset
open scoped BigOperators Nat

noncomputable section

private theorem expect_hermite_creation_mul {σ : Type*} [DecidableEq σ]
    (α : σ →₀ ℕ) (i : σ) (hi : α i ≠ 0) (p : MvPolynomial σ ℝ) :
    Real.sqrt (α i : ℝ) * Gaussian.expect (hermiteMv α * p) =
      Gaussian.expect (hermiteMv (α - Finsupp.single i 1) * pderiv i p) := by
  have h := congrArg (fun q : MvPolynomial σ ℝ => Gaussian.expect (q * p))
    (X_mul_sub_pderiv_hermiteMv_tsub hi)
  rw [sub_mul, expect_sub, mul_assoc, expect_X_mul, pderiv_mul, expect_add,
    add_sub_cancel_left, mul_assoc, expect_C_mul] at h
  exact h.symm

private theorem degree_tsub_single_one {σ : Type*} [DecidableEq σ]
    {α : σ →₀ ℕ} {i : σ} (hi : α i ≠ 0) :
    (α - Finsupp.single i 1).degree + 1 = α.degree := by
  have h : α - Finsupp.single i 1 + Finsupp.single i 1 = α :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  calc
    _ = (α - Finsupp.single i 1).degree + (Finsupp.single i 1).degree := by rw [Finsupp.degree_single]
    _ = _ := by rw [← map_add, h]

private theorem expect_hermite_mul_monomial_top {σ : Type*} [DecidableEq σ]
    (α β : σ →₀ ℕ) (r : ℝ) (hd : β.degree ≤ α.degree) :
    Gaussian.expect (hermiteMv α * monomial β r) =
      if α = β then r * Real.sqrt (fact α) else 0 := by
  induction hα : α.degree using Nat.strong_induction_on generalizing α β r with
  | ind n ih =>
    by_cases hz : α = 0
    · have hb : β = 0 := by
        apply (Finsupp.degree_eq_zero_iff β).mp
        simpa [hz] using hd
      subst α
      subst β
      simp [fact, hermiteMv_zero, expect_C]
    have hs : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hz
    obtain ⟨i, hi⟩ := hs
    have hi₀ := Finsupp.mem_support_iff.mp hi
    have hsqrt : 0 < Real.sqrt (α i : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hi₀)
    have hα' := degree_tsub_single_one hi₀
    apply mul_left_cancel₀ hsqrt.ne'
    rw [expect_hermite_creation_mul α i hi₀, pderiv_monomial]
    by_cases hbi : β i = 0
    · have hab : α ≠ β := fun h => hi₀ (h ▸ hbi)
      simp [hbi, hab, expect_zero]
    · have hβ' := degree_tsub_single_one hbi
      have hl : (α - Finsupp.single i 1).degree < n := by omega
      have hle : (β - Finsupp.single i 1).degree ≤ (α - Finsupp.single i 1).degree := by omega
      rw [ih _ hl _ _ _ hle rfl]
      by_cases hab : α = β
      · subst β
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hαeq : α - Finsupp.single i 1 + Finsupp.single i 1 = α :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi₀))
        have hfact : fact α = (α i : ℝ) * fact (α - Finsupp.single i 1) := by
          conv_lhs => rw [← hαeq, fact_add_single_one]
          congr 1
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          change ((α i - 1 : ℕ) : ℝ) + 1 = (α i : ℝ)
          exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi₀)
        rw [hfact, Real.sqrt_mul (Nat.cast_nonneg _)]
        linear_combination -(r * Real.sqrt (fact (α - Finsupp.single i 1))) *
          Real.sq_sqrt (Nat.cast_nonneg (α i) : 0 ≤ (α i : ℝ))
      · have heq : α - Finsupp.single i 1 ≠ β - Finsupp.single i 1 := by
          intro hab'
          apply hab
          have ha : α - Finsupp.single i 1 + Finsupp.single i 1 = α :=
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi₀))
          have hb : β - Finsupp.single i 1 + Finsupp.single i 1 = β :=
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hbi))
          exact ha.symm.trans (by rw [hab', hb])
        rw [ite_eq_right heq, ite_eq_right hab, mul_zero]

/-- On the highest supported degree, Gaussian pairing with a Hermite polynomial
recovers the corresponding ordinary coefficient. -/
theorem decoder_gaussian_top_coefficient {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℝ) (α : σ →₀ ℕ) (hd : p.totalDegree ≤ α.degree) :
    Gaussian.expect (hermiteMv α * p) = p.coeff α * Real.sqrt (fact α) := by
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum, expect_sum]
  have h (β : σ →₀ ℕ) (hb : β ∈ p.support) :
      Gaussian.expect (hermiteMv α * monomial β (p.coeff β)) =
        if β = α then p.coeff β * Real.sqrt (fact α) else 0 := by
    have hh := expect_hermite_mul_monomial_top α β (p.coeff β) ((le_totalDegree hb).trans hd)
    by_cases hab : β = α
    · subst β
      simpa using hh
    · simpa [hab, Ne.symm hab] using hh
  rw [sum_congr rfl h, sum_ite_eq']
  by_cases ha : α ∈ p.support
  · simp [ha]
  · simp [ha, notMem_support_iff.mp ha]

/-- The ordinary coefficient norm of a homogeneous polynomial is dominated by
its squared standard-Gaussian norm. -/
theorem decoder_homogeneous_coeffNorm_sq_le_gaussian {σ : Type*} [Fintype σ] {s : ℕ}
    (p : MvPolynomial σ ℝ) (hp : p.IsHomogeneous s) :
    coeffNorm p ^ 2 ≤ Gaussian.expect (p ^ 2) := by
  classical
  obtain ⟨a, ha⟩ := exists_eq_sum_hermiteMv p
  have hexp : p = ∑ α ∈ a.support, C (a α) * hermiteMv α := by
    simpa only [Finsupp.sum, Algebra.algebraMap_self, MvPolynomial.map_id] using ha
  have hS := expect_sum_C_mul_hermiteMv_sq a.support a
  rw [Algebra.algebraMap_self] at hS
  simp only [MvPolynomial.map_id] at hS
  rw [← hexp] at hS
  have hpair (α : σ →₀ ℕ) : Gaussian.expect (hermiteMv α * p) = a α := by
    rw [hexp, Finset.mul_sum, expect_sum]
    have hterm (β : σ →₀ ℕ) (hb : β ∈ a.support) :
        Gaussian.expect (hermiteMv α * (C (a β) * hermiteMv β)) =
          if β = α then a β else 0 := by
      rw [mul_left_comm, expect_C_mul, expect_hermiteMv_mul]
      by_cases h : β = α
      · subst β
        simp
      · simp [h, Ne.symm h]
    rw [sum_congr rfl hterm, sum_ite_eq']
    by_cases h : α ∈ a.support
    · simp [h]
    · simp [h, Finsupp.notMem_support_iff.mp h]
  have hnorm (α : σ →₀ ℕ) (hα : α ∈ p.support) : a α = p.coeff α * Real.sqrt (fact α) := by
    rw [← hpair α]
    have hd := hp (mem_support_iff.mp hα)
    have hd' : α.degree = s := by rw [Finsupp.degree_eq_weight_one]; exact hd
    exact decoder_gaussian_top_coefficient p α (by rw [hd']; exact hp.totalDegree_le)
  have hfac (α : σ →₀ ℕ) : 1 ≤ fact α := by
    rw [fact_eq_prod]
    simpa using (prod_le_prod₀ (s := Finset.univ) (f := fun _ : σ => (1 : ℝ))
      (g := fun i => (Nat.factorial (α i) : ℝ))
      (fun _ _ => zero_le_one) (fun i _ => by
        exact_mod_cast (show 1 ≤ Nat.factorial (α i) from Nat.factorial_pos _)))
  have hsub : p.support ⊆ a.support := by
    intro α hα
    rw [Finsupp.mem_support_iff, hnorm α hα]
    exact mul_ne_zero (mem_support_iff.mp hα) (Real.sqrt_pos.mpr (fact_pos α)).ne'
  rw [coeffNorm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), hS]
  calc
    _ ≤ ∑ α ∈ p.support, (a α) ^ 2 := by
      apply sum_le_sum
      intro α hα
      rw [hnorm α hα, mul_pow, Real.sq_sqrt (fact_pos α).le]
      exact le_mul_of_one_le_right (sq_nonneg _) (hfac α)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- A homogeneous SOS admits homogeneous square roots with Gram trace at
most its standard-Gaussian expectation. -/
theorem decoder_homogeneous_sos_gram_trace {σ : Type*} [Fintype σ] {s : ℕ}
    (p : MvPolynomial σ ℝ) (hp : p.IsHomogeneous (2 * s)) (hSOS : IsSumSq p) :
    ∃ l : List (MvPolynomial σ ℝ), p = (l.map fun q => q ^ 2).sum ∧
      (∀ q ∈ l, q.IsHomogeneous s) ∧
      (l.map fun q => coeffNorm q ^ 2).sum ≤ Gaussian.expect p := by
  classical
  obtain ⟨l, hsum, hdegree⟩ := hSOS.exists_list_of_totalDegree_le hp.totalDegree_le
  let m := l.map (homogeneousComponent s)
  have hhom : ∀ q ∈ m, q.IsHomogeneous s := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact homogeneousComponent_isHomogeneous s p
  have hr : p = (m.map fun q => q ^ 2).sum := by
    have h := congrArg (homogeneousComponent (2 * s)) hsum
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hp), ite_eq_left rfl,
      map_list_sum, List.map_map] at h
    rw [h]
    dsimp only [m]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro q hq
    have hq' := hdegree q hq
    rw [Function.comp_apply, Function.comp_apply, homogeneousComponent_mul_self (by omega), pow_two]
  have hsumTrace (r : List (MvPolynomial σ ℝ)) (h : ∀ q ∈ r, q.IsHomogeneous s) :
      (r.map fun q => coeffNorm q ^ 2).sum ≤ Gaussian.expect ((r.map fun q => q ^ 2).sum) := by
    induction r with
    | nil => simp [expect_zero]
    | cons q r ih =>
      simp only [List.map_cons, List.sum_cons, expect_add]
      exact add_le_add (decoder_homogeneous_coeffNorm_sq_le_gaussian q (h q List.mem_cons_self))
        (ih fun p hp => h p (List.mem_cons_of_mem _ hp))
  exact ⟨m, hr, hhom, hr ▸ hsumTrace m hhom⟩

private theorem decoder_gaussian_expect_normSq_pow {σ : Type*} [Fintype σ] (s : ℕ) :
    Gaussian.expect (Reznick.normSq ^ s : MvPolynomial σ ℝ) =
      ∏ j ∈ range s, ((Fintype.card σ + 2 * j : ℕ) : ℝ) := by
  induction s with
  | zero => simp [expect_one]
  | succ s ih =>
    rw [pow_succ', Reznick.expect_normSq_mul (Reznick.isHomogeneous_normSq.pow s), ih,
      prod_range_succ, smul_eq_mul, mul_comm]

private theorem decoder_gaussian_expect_square_nonneg {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) : 0 ≤ Gaussian.expect (p ^ 2) :=
  (Gaussian.isSumSq_expect_sq p).nonneg

private theorem decoder_direction_homogeneous {d : ℕ} (x : Vec d) : (direction x).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

/-- The certified inlier gap has homogeneous square roots with the source's
Gaussian trace upper bound. -/
theorem decoder_cleanMoment_gram_budget {m d s : ℕ} {A : Data m d} {I : Finset (Fin m)}
    {μ : Vec d} {K : ℝ} (hK : 0 ≤ K) (hcert : MomentBound A I μ (2 * s) K) :
    ∃ l : List (Poly d),
      C K * normPower d (2 * s) - empiricalMoment A I μ (2 * s) = (l.map fun q => q ^ 2).sum ∧
      (∀ q ∈ l, q.IsHomogeneous s) ∧
      (l.map fun q => coeffNorm q ^ 2).sum ≤ K * (((d + 2 * s : ℕ) : ℝ) ^ s) := by
  have hN : normPower d (2 * s) = (Reznick.normSq : Poly d) ^ s := by
    rw [normPower, show 2 * s / 2 = s by omega]
    rfl
  have hNhom : (normPower d (2 * s)).IsHomogeneous (2 * s) := hN ▸ Reznick.isHomogeneous_normSq.pow s
  have hMhom : (empiricalMoment A I μ (2 * s)).IsHomogeneous (2 * s) := by
    unfold empiricalMoment
    apply IsHomogeneous.C_mul
    apply IsHomogeneous.sum
    intro i hi
    simpa using (decoder_direction_homogeneous (A i - μ)).pow (2 * s)
  obtain ⟨_, _, hproof⟩ := hcert
  obtain ⟨l, hl, hhom, htrace⟩ := decoder_homogeneous_sos_gram_trace _
    ((hNhom.C_mul K).sub hMhom) hproof.isSumSq_of_empty
  have hmoment : 0 ≤ Gaussian.expect (empiricalMoment A I μ (2 * s)) := by
    rw [empiricalMoment, expect_C_mul, expect_sum]
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    apply sum_nonneg
    intro i hi
    rw [mul_comm 2 s, pow_mul]
    exact decoder_gaussian_expect_square_nonneg _
  have hnorm : Gaussian.expect (normPower d (2 * s)) ≤ (((d + 2 * s : ℕ) : ℝ) ^ s) := by
    rw [hN, decoder_gaussian_expect_normSq_pow, ← Finset.card_range s, ← Finset.prod_const]
    simp only [Finset.card_range, Fintype.card_fin]
    apply prod_le_prod₀ (fun j _ => Nat.cast_nonneg _)
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact_mod_cast (show d + 2 * j ≤ d + 2 * s by omega)
  rw [expect_sub, expect_C_mul] at htrace
  exact ⟨l, hl, hhom, by linarith only [htrace, hmoment, mul_le_mul_of_nonneg_left hnorm hK]⟩

/-- The actual certified inlier moment gap remains approximately nonnegative
after substituting a polynomial direction and multiplying by a selector. -/
theorem decoder_cleanMoment_local_lower {σ : Type*} {m d s D : ℕ}
    {A : Data m d} {I : Finset (Fin m)} {μ : Vec d} {K δ B : ℝ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hB : 1 ≤ B) (hcert : MomentBound A I μ (2 * s) K)
    (v : Fin d → MvPolynomial σ ℝ) (hd : ∀ j, (v j).totalDegree ≤ 1)
    (hvB : ∀ j, coeffNorm1 (v j) ≤ B)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (w : MvPolynomial σ ℝ)
    (hpos : LocalCertificate L D 1 δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1) (hD : 2 + 2 * s ≤ D) :
    -(2 * δ * (((d : ℝ) + 1) ^ s * B ^ (2 * s)) * (K * (((d + 2 * s : ℕ) : ℝ) ^ s))) ≤
      L (w * aeval v (C K * normPower d (2 * s) - empiricalMoment A I μ (2 * s))) := by
  obtain ⟨l, hl, hhom, htrace⟩ := decoder_cleanMoment_gram_budget hK hcert
  let Φ : Poly d →ₐ[ℝ] MvPolynomial σ ℝ := aeval v
  let q (i : Fin l.length) := Φ l[i]
  let A₀ := ((d : ℝ) + 1) ^ s * B ^ (2 * s)
  let E := K * (((d + 2 * s : ℕ) : ℝ) ^ s)
  let G := C K * normPower d (2 * s) - empiricalMoment A I μ (2 * s)
  have hdeg (i : Fin l.length) : (q i).totalDegree ≤ s := by
    have hh := totalDegree_aeval_le (D := 1) l[i] (fun j _ => hd j)
    exact hh.trans (by simpa only [Nat.mul_one] using (hhom l[i] (List.getElem_mem i.isLt)).totalDegree_le)
  have hM : Φ G = ∑ i : Fin l.length, C (1 : ℝ) * q i ^ 2 := by
    change Φ (C K * normPower d (2 * s) - empiricalMoment A I μ (2 * s)) = _
    rw [hl, map_list_sum, List.map_map]
    simp only [map_one, one_mul]
    change (l.map (fun p => Φ (p ^ 2))).sum = ∑ i : Fin l.length, (Φ l[i]) ^ 2
    simp only [map_pow]
    exact (Fin.sum_univ_fun_getElem l (fun p => (Φ p) ^ 2)).symm
  have hlocal := decoder_local_substituted_moment_lower hδ hpos hbool hbool' hw hw₁
    (Finset.univ : Finset (Fin l.length)) (∅ : Finset Unit) (fun _ => (1 : ℝ))
    q (fun _ => 0) (fun _ => 0) (by simpa only [sum_empty, add_zero] using hM)
    (fun i _ => ⟨zero_le_one, by have := hdeg i; omega⟩) (by simp)
  simp only [one_mul, sum_empty, mul_zero, add_zero] at hlocal
  have hnorm (i : Fin l.length) : coeffNorm1 (q i) ^ 2 ≤ A₀ * coeffNorm l[i] ^ 2 := by
    have hqi : l[i].totalDegree ≤ s := (hhom l[i] (List.getElem_mem i.isLt)).totalDegree_le
    have h₁ : coeffNorm1 (q i) ≤ coeffNorm1 l[i] * B ^ s :=
      (coeffNorm1_aeval_le v hB hvB l[i]).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB hqi) (coeffNorm1_nonneg _))
    have h₂ := pow_le_pow_left₀ (coeffNorm1_nonneg _) h₁ 2
    rw [mul_pow, ← pow_mul, mul_comm s 2] at h₂
    have hcard : (l[i].support.card : ℝ) ≤ ((d : ℝ) + 1) ^ s := by
      have hcard := (card_support_le l[i]).trans (Nat.pow_le_pow_right (by simp) hqi)
      rw [Fintype.card_fin] at hcard
      exact_mod_cast hcard
    have h₃ := (coeffNorm1_sq_le_card_support_mul_coeffNorm_sq l[i]).trans
      (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
    exact h₂.trans ((mul_le_mul_of_nonneg_right h₃ (by rw [pow_mul]; positivity)).trans_eq (by
      dsimp only [A₀]
      ring))
  have hsum : (∑ i : Fin l.length, coeffNorm1 (q i) ^ 2) ≤ A₀ * E := by
    calc
      _ ≤ ∑ i : Fin l.length, A₀ * coeffNorm l[i] ^ 2 := sum_le_sum fun i _ => hnorm i
      _ = A₀ * (l.map fun p => coeffNorm p ^ 2).sum := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_fun_getElem l (fun p => coeffNorm p ^ 2)
      _ ≤ A₀ * E := mul_le_mul_of_nonneg_left htrace (by dsimp only [A₀]; rw [pow_mul B]; positivity)
  change -(2 * δ * A₀ * E) ≤ L (w * Φ G)
  nlinarith only [hlocal, mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * δ by positivity)]

end

end ListDecoding
