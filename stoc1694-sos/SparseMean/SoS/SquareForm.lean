import SparseMean.SoS.Defs

/-!
# Monomials of bounded degree, and certificates of (10.4) in square form

* `monSet d t`: the monomials in `v, z` of degree at most `t`; `Mon d t` the corresponding type.
* `sum_mon_eq`, `coeffNorm_sq_eq`: a polynomial of degree at most `t` is the combination of these
  monomials with its coefficients, and its squared coefficient norm is the sum over them.
* `sqCert_of_certBounded`: a degree-`4` proof of (10.4) from `𝒜_k` is a certificate in the form of
  Equation (3) of DKKPP22 (plus the multiplier of `k - ∑ zᵢ`), with squares of polynomials of degree
  at most `2` (resp. at most `(4 - deg g)/2`), the step "by Fact 30 we can assume" of DKKPP22.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {d : ℕ}

/-! ### Monomials -/

/-- The monomials in the free variables of degree at most `t`. -/
def monSet (d t : ℕ) : Finset (FVar d →₀ ℕ) :=
  ((Finset.univ : Finset (FVar d → Fin (t + 1))).image
    (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)))).filter (fun m => m.degree ≤ t)

theorem mem_monSet {t : ℕ} {m : FVar d →₀ ℕ} : m ∈ monSet d t ↔ m.degree ≤ t := by
  simp only [monSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro h
  refine ⟨fun i => ⟨m i, Nat.lt_succ_of_le ((Finsupp.le_degree i m).trans h)⟩, ?_⟩
  ext i
  simp

/-- The type of monomials of degree at most `t`. -/
abbrev Mon (d t : ℕ) := {m : FVar d →₀ ℕ // m ∈ monSet d t}

theorem degree_eq_sum (m : FVar d →₀ ℕ) : m.degree = m.sum fun _ e => e := rfl

theorem support_subset_monSet {t : ℕ} {p : MvPolynomial (FVar d) ℝ} (hp : p.totalDegree ≤ t) :
    p.support ⊆ monSet d t := fun s hs =>
  mem_monSet.2 (by rw [degree_eq_sum]; exact (le_totalDegree hs).trans hp)

/-- A polynomial of degree at most `t` is `∑_{a ∈ Mon t} p_a X^a`. -/
theorem sum_mon_eq {t : ℕ} {p : MvPolynomial (FVar d) ℝ} (hp : p.totalDegree ≤ t) :
    ∑ a : Mon d t, C (p.coeff a.1) * monomial a.1 1 = p := by
  rw [Finset.sum_coe_sort (monSet d t) (fun a => C (p.coeff a) * monomial a 1)]
  simp_rw [C_mul_monomial, mul_one]
  conv_rhs => rw [p.as_sum]
  symm
  refine Finset.sum_subset (support_subset_monSet hp) fun a _ ha => ?_
  rw [notMem_support_iff] at ha
  simp [ha]

/-- The squared coefficient norm of a polynomial of degree at most `t` is `∑_{a ∈ Mon t} p_a²`. -/
theorem coeffNorm_sq_eq {t : ℕ} {p : MvPolynomial (FVar d) ℝ} (hp : p.totalDegree ≤ t) :
    coeffNorm p ^ 2 = ∑ a : Mon d t, p.coeff a.1 ^ 2 := by
  rw [coeffNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_coe_sort (monSet d t) (fun a => p.coeff a ^ 2)]
  refine Finset.sum_subset (support_subset_monSet hp) fun a _ ha => ?_
  rw [notMem_support_iff] at ha
  simp [ha]

/-! ### Degrees of the axioms -/

theorem totalDegree_gPoly_le (k : ℕ) : (gPoly d k).totalDegree ≤ 1 := by
  unfold gPoly
  refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  simp [zX]

theorem totalDegree_axPoly_le (l : AxIdx d) : (axPoly l).totalDegree ≤ 2 := by
  rcases l with i | i | u
  · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp [zX]))
    exact (totalDegree_pow _ _).trans (by simp [zX])
  · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp [vX]))
    exact (totalDegree_mul _ _).trans (by simp [vX, zX])
  · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by simp [vX])

/-! ### From a proof to a certificate in square form -/

theorem sum_fin_get {R : Type*} [AddCommMonoid R] {α : Type*} (L : List α) (g : α → R) :
    ∑ j : Fin L.length, g (L.get j) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Fin.sum_univ_succ]

theorem pos_split {k : ℕ} (L : List (Finset (MvPolynomial (FVar d) ℝ) × MvPolynomial (FVar d) ℝ))
    (hsub : ∀ t ∈ L, (t.1 : Set (MvPolynomial (FVar d) ℝ)) ⊆ {gPoly d k})
    (hsq : ∀ t ∈ L, IsSumSq t.2) (hdeg : ∀ t ∈ L, t.2.totalDegree + ∑ p ∈ t.1, p.totalDegree ≤ 4) :
    ∃ s₀ s₁ : MvPolynomial (FVar d) ℝ, IsSumSq s₀ ∧ IsSumSq s₁ ∧ s₀.totalDegree ≤ 4 ∧
      s₁.totalDegree + (gPoly d k).totalDegree ≤ 4 ∧
      (L.map fun t => t.2 * ∏ p ∈ t.1, p).sum = s₀ + gPoly d k * s₁ := by
  classical
  induction L with
  | nil => exact ⟨0, 0, IsSumSq.zero, IsSumSq.zero, by simp,
      by simpa using (totalDegree_gPoly_le (d := d) k).trans (by norm_num), by simp⟩
  | cons t L ih =>
    obtain ⟨s₀, s₁, h₀, h₁, d₀, d₁, he⟩ := ih (fun t ht => hsub t (List.mem_cons_of_mem _ ht))
      (fun t ht => hsq t (List.mem_cons_of_mem _ ht))
      (fun t ht => hdeg t (List.mem_cons_of_mem _ ht))
    have ht := hdeg t (List.mem_cons_self ..)
    have hs := hsq t (List.mem_cons_self ..)
    rcases Finset.subset_singleton_iff.1 (show t.1 ⊆ {gPoly d k} from fun p hp => by
      simpa using hsub t (List.mem_cons_self ..) hp) with h | h
    · rw [h] at ht
      refine ⟨t.2 + s₀, s₁, hs.add h₀, h₁, ?_, d₁, ?_⟩
      · exact (totalDegree_add _ _).trans (max_le (by simpa using ht) d₀)
      · rw [List.map_cons, List.sum_cons, he, h]; simp; ring
    · rw [h] at ht
      refine ⟨s₀, t.2 + s₁, h₀, hs.add h₁, d₀, ?_, ?_⟩
      · have := totalDegree_add t.2 s₁
        simp only [Finset.sum_singleton] at ht
        omega
      · rw [List.map_cons, List.sum_cons, he, h]; simp; ring

theorem ideal_split (L : List (MvPolynomial (FVar d) ℝ × MvPolynomial (FVar d) ℝ))
    (hmem : ∀ t ∈ L, t.1 ∈ Set.range (axPoly (d := d)))
    (hdeg : ∀ t ∈ L, t.2.totalDegree + t.1.totalDegree ≤ 4) :
    ∃ p : AxIdx d → MvPolynomial (FVar d) ℝ,
      (∀ l, (p l).totalDegree + (axPoly l).totalDegree ≤ 4) ∧
      (L.map fun t => t.2 * t.1).sum = ∑ l, axPoly l * p l := by
  classical
  induction L with
  | nil => exact ⟨0, fun l => by simpa using (totalDegree_axPoly_le l).trans (by norm_num),
      by simp⟩
  | cons t L ih =>
    obtain ⟨p, hp, he⟩ := ih (fun t ht => hmem t (List.mem_cons_of_mem _ ht))
      (fun t ht => hdeg t (List.mem_cons_of_mem _ ht))
    obtain ⟨l₀, hl₀⟩ := hmem t (List.mem_cons_self ..)
    have ht := hdeg t (List.mem_cons_self ..)
    refine ⟨fun l => p l + if l = l₀ then t.2 else 0, fun l => ?_, ?_⟩
    · by_cases hl : l = l₀
      · subst hl
        simp only [↓reduceIte]
        have h1 := totalDegree_add (p l) t.2
        have h2 := hp l
        have h3 : (axPoly l).totalDegree = t.1.totalDegree := by rw [hl₀]
        rcases le_total (p l).totalDegree t.2.totalDegree with h | h
        · rw [max_eq_right h] at h1; omega
        · rw [max_eq_left h] at h1; omega
      · simp only [hl, ↓reduceIte, add_zero]; exact hp l
    · rw [List.map_cons, List.sum_cons, he]
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hl₀]
      ring

/-- A degree-`4` proof of (10.4) gives a certificate in square form. -/
theorem sqCert_of_certBounded {n k : ℕ} {η : ℝ} {y : Fin n → Vec d} (h : CertBounded k η y) :
    Nonempty (SqCert d k η (covR y)) := by
  classical
  obtain ⟨_, _, c, hval, hdeg, -, -⟩ := h
  obtain ⟨s₀, s₁, h₀, h₁, d₀, d₁, hpos⟩ := pos_split (k := k) c.pos
    (fun t ht => c.subset_ineq t ht) c.isSumSq_pos hdeg.1
  obtain ⟨p, hp, hid⟩ := ideal_split c.ideal.terms c.ideal.mem_eq
    (fun t ht => hdeg.2 t ht)
  obtain ⟨L₀, hL₀, hL₀d⟩ := IsSumSq.exists_list_of_totalDegree_le h₀ d₀
  obtain ⟨L₁, hL₁, hL₁d⟩ := IsSumSq.exists_list_of_totalDegree_le h₁ (ℓ := 4 - (gPoly d k).totalDegree)
    (by omega)
  refine ⟨⟨p, L₀.length, L₀.get, L₁.length, L₁.get, hp, fun j => hL₀d _ (List.get_mem _ _),
    fun j => by have := hL₁d _ (List.get_mem L₁ j); omega, ?_⟩⟩
  have e0 : ∑ j : Fin L₀.length, L₀.get j ^ 2 = s₀ := by
    rw [hL₀, ← sum_fin_get]; simp [sq]
  have e1 : ∑ j : Fin L₁.length, L₁.get j ^ 2 = s₁ := by
    rw [hL₁, ← sum_fin_get]; simp [sq]
  rw [e0, e1, ← hval, Certificate.value, Certificate.posValue, hpos, IdealCertificate.value, hid]
  ring

end SparseMean
