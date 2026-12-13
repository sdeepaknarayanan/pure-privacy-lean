import SparseMean.SoS.Defs
import SparseMean.Basic
import SparseMean.Psi

/-!
# Certifiable means form a `CertFamily` (Lemma 10.6 and Lemma 10.11, part 1)

For every encoding with the paper's properties:

* `certMeans_convex`, `certMeans_mono`, `zero_mem_certMeans`: Lemma 10.6 (`lem:sparse-basic`);
* `certMeans_neighbor`: the inclusion `𝓜_T(X) ⊆ 𝓜_{T+1}(X')` for neighbors in the first part of
  Lemma 10.11 (`lem:sparse-profile`), by the substitution `w_j = 0`;
* `sosFamily`: the resulting `CertFamily`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {σ : Type*} {ℓ : ℕ}

/-! ### Pseudoexpectations: convex combinations and substitutions -/

/-- The convex combination `t Ẽ₁ + (1 - t) Ẽ₂` of pseudoexpectations. -/
def pEConvex (E₁ E₂ : PseudoExpectation σ ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    PseudoExpectation σ ℓ where
  toLinearMap := t • E₁.toLinearMap + (1 - t) • E₂.toLinearMap
  map_one' := by simp
  isPosSemidef g hg := by
    have := E₁.map_mul_self_nonneg hg
    have := E₂.map_mul_self_nonneg hg
    simp only [LinearMap.add_apply, LinearMap.smul_apply, PseudoExpectation.coe_toLinearMap,
      smul_eq_mul]
    have : 0 ≤ 1 - t := by linarith
    positivity

@[simp] theorem pEConvex_apply (E₁ E₂ : PseudoExpectation σ ℓ) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (f : MvPolynomial σ ℝ) :
    pEConvex E₁ E₂ h0 h1 f = t * E₁ f + (1 - t) * E₂ f := rfl

theorem pEConvex_satisfies {E₁ E₂ : PseudoExpectation σ ℓ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    {A : System σ} (hE₁ : E₁.Satisfies A) (hE₂ : E₂.Satisfies A) :
    (pEConvex E₁ E₂ h0 h1).Satisfies A := by
  refine ⟨fun S hS s hs hd => ?_, fun h hh r hd => ?_⟩
  · have := hE₁.1 S hS s hs hd
    have := hE₂.1 S hS s hs hd
    rw [pEConvex_apply]
    have : 0 ≤ 1 - t := by linarith
    positivity
  · rw [pEConvex_apply, hE₁.2 h hh r hd, hE₂.2 h hh r hd]; ring

/-- The image of a sum of squares under a ring homomorphism is a sum of squares. -/
theorem isSumSq_map {τ : Type*} (φ : MvPolynomial σ ℝ →+* MvPolynomial τ ℝ)
    {s : MvPolynomial σ ℝ} (hs : IsSumSq s) : IsSumSq (φ s) := by
  obtain ⟨L, rfl⟩ := IsSumSq.exists_list hs
  rw [map_list_sum, List.map_map]
  convert IsSumSq.list_sum_mul_self (L.map φ) using 2
  simp [Function.comp_def]

/-- The pseudoexpectation `f ↦ Ẽ (φ f)` for a substitution `φ` of variables by polynomials of
degree at most `1`. -/
def pESubst (E : PseudoExpectation σ ℓ) (g : σ → MvPolynomial σ ℝ)
    (hg : ∀ v, (g v).totalDegree ≤ 1) : PseudoExpectation σ ℓ where
  toLinearMap := E.toLinearMap.comp (aeval g).toLinearMap
  map_one' := by simp
  isPosSemidef f hf := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      PseudoExpectation.coe_toLinearMap]
    refine E.map_mul_self_nonneg (le_trans ?_ hf)
    have := MvPolynomial.totalDegree_aeval_le (f := g) (D := 1) f fun i _ => hg i
    omega

@[simp] theorem pESubst_apply (E : PseudoExpectation σ ℓ) (g : σ → MvPolynomial σ ℝ)
    (hg : ∀ v, (g v).totalDegree ≤ 1) (f : MvPolynomial σ ℝ) :
    pESubst E g hg f = E (aeval g f) := rfl

theorem totalDegree_aeval_le_one {g : σ → MvPolynomial σ ℝ} (hg : ∀ v, (g v).totalDegree ≤ 1)
    (f : MvPolynomial σ ℝ) : (aeval g f).totalDegree ≤ f.totalDegree := by
  have := MvPolynomial.totalDegree_aeval_le (f := g) (D := 1) f fun i _ => hg i
  omega

/-! ### The cardinality constraint -/

section Card

variable {n d : ℕ} {ι : Type}

theorem cardPoly_totalDegree_le_one (T : ℕ) :
    (cardPoly (d := d) (ι := ι) n T).totalDegree ≤ 1 := by
  unfold cardPoly
  refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  simp [wP]

theorem one_le_cardPoly_totalDegree (hn : 0 < n) (T : ℕ) :
    1 ≤ (cardPoly (d := d) (ι := ι) n T).totalDegree := by
  classical
  by_contra h
  have h0 : (cardPoly (d := d) (ι := ι) n T).totalDegree = 0 := by omega
  have hc := totalDegree_eq_zero_iff_eq_C.1 h0
  have e0 := congrArg (eval (fun _ : PVar n d ι => (0 : ℝ))) hc
  have e1 := congrArg (eval (Sum.elim (fun i : Fin n => if i = ⟨0, hn⟩ then (1 : ℝ) else 0)
    (fun _ => 0))) hc
  simp only [cardPoly, wP, map_add, map_sum, eval_X, eval_C, Finset.sum_const_zero,
    zero_add, Sum.elim_inl] at e0 e1
  rw [Finset.sum_ite_eq'] at e1
  simp at e1

theorem cardPoly_totalDegree_le (T T' : ℕ) :
    (cardPoly (d := d) (ι := ι) n T).totalDegree ≤
      (cardPoly (d := d) (ι := ι) n T').totalDegree := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [cardPoly, Finset.univ_eq_empty, Finset.sum_empty, zero_add, totalDegree_C,
      le_refl]
  · exact (cardPoly_totalDegree_le_one T).trans (one_le_cardPoly_totalDegree hn T')

end Card

/-! ### Lemma 10.6 -/

section Basic

variable {n d m : ℕ} {ι : Type} (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))

theorem pEMean_convex (E₁ E₂ : PseudoExpectation (PVar n d ι) 8) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : pEMean (pEConvex E₁ E₂ h0 h1) = t • pEMean E₁ + (1 - t) • pEMean E₂ := by
  ext a
  simp [pEMean]

/-- **Lemma 10.6** (`lem:sparse-basic`), part 1: `𝓜_T(X)` is convex. -/
theorem certMeans_convex (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (T : ℕ) : Convex ℝ (certMeans eqs k R η A X T) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨E₁, hE₁, h1₁, h2₁, h3₁⟩ := hx₁
  obtain ⟨E₂, hE₂, h1₂, h2₂, h3₂⟩ := hx₂
  have hb' : b = 1 - a := by linarith
  subst hb'
  have ha1 : a ≤ 1 := by linarith
  refine ⟨pEConvex E₁ E₂ ha ha1, pEConvex_satisfies ha ha1 hE₁ hE₂, ?_, ?_, ?_⟩
  · rw [pEMean_convex]
    have e : a • x₁ + (1 - a) • x₂ - (a • pEMean E₁ + (1 - a) • pEMean E₂) =
        a • (x₁ - pEMean E₁) + (1 - a) • (x₂ - pEMean E₂) := by
      simp only [smul_sub]; abel
    rw [e]
    refine (sparseNorm_add_le k _ _).trans ?_
    rw [sparseNorm_smul, sparseNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    have := mul_le_mul_of_nonneg_left h1₁ ha
    have := mul_le_mul_of_nonneg_left h1₂ hb
    nlinarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  · rw [map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith

theorem progSystem_satisfies_mono {ℓ : ℕ} {E : PseudoExpectation (PVar n d ι) ℓ}
    {X : Fin n → Vec d} {T T' : ℕ} (hTT : T ≤ T') (hE : E.Satisfies (progSystem eqs X T)) :
    E.Satisfies (progSystem eqs X T') := by
  classical
  refine ⟨fun S hS s hs hd => ?_, fun h hh r hd => hE.2 h hh r hd⟩
  rcases Finset.subset_singleton_iff.1 (show S ⊆ {cardPoly n T'} from fun p hp => by
    simpa [progSystem] using hS hp) with rfl | rfl
  · exact hE.1 ∅ (by simp) s hs (by simpa using hd)
  · have e : cardPoly (d := d) (ι := ι) n T' = cardPoly n T + C ((T' : ℝ) - T) := by
      unfold cardPoly; rw [add_assoc, ← C_add]; congr 2; ring
    simp only [Finset.prod_singleton, Finset.sum_singleton] at hd ⊢
    rw [e, mul_add, map_add]
    have h1 := hE.1 {cardPoly n T} (by simp [progSystem]) s hs (by
      simp only [Finset.sum_singleton]
      exact le_trans (by have := cardPoly_totalDegree_le (d := d) (ι := ι) (n := n) T T'; omega) hd)
    simp only [Finset.prod_singleton] at h1
    have h2 := hE.1 ∅ (by simp) s hs (by simp; omega)
    simp only [Finset.prod_empty, mul_one] at h2
    have hC : E (s * C ((T' : ℝ) - T)) = ((T' : ℝ) - T) * E s := by
      rw [mul_comm, PseudoExpectation.map_C_mul]
    rw [hC]
    have : (0 : ℝ) ≤ (T' : ℝ) - T := by have : (T : ℝ) ≤ T' := by exact_mod_cast hTT
                                        linarith
    have := mul_nonneg this h2
    linarith

/-- **Lemma 10.6** (`lem:sparse-basic`), part 2: `𝓜_T(X) ⊆ 𝓜_{T'}(X)` for `T ≤ T'`. -/
theorem certMeans_mono (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    {T T' : ℕ} (hTT : T ≤ T') : certMeans eqs k R η A X T ⊆ certMeans eqs k R η A X T' := by
  rintro x ⟨E, hE, h1, h2, h3⟩
  exact ⟨E, progSystem_satisfies_mono eqs hTT hE, h1, h2, h3⟩

theorem sparseNorm_zero (k : ℕ) : sparseNorm k (0 : Vec d) = 0 :=
  le_antisymm (ciSup_le fun S => by
    have : restrictTo S.1 (0 : Vec d) = 0 := by ext i; simp
    rw [this, norm_zero]) (sparseNorm_nonneg k 0)

theorem covR_zero : covR (fun _ : Fin n => (0 : Vec d)) = fun _ _ => 0 := by
  funext a b; simp [covR, meanR]

/-- Zero points certify (10.4) when `η ∈ (0, 1]`. -/
theorem certBounded_zero {k : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    CertBounded k η (fun _ : Fin n => (0 : Vec d)) := by
  have hc : 0 ≤ 1 + η * Real.log (1 / η) := by
    have : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    positivity
  refine ⟨0, coeffNorm1 (C (1 + η * Real.log (1 / η)) : MvPolynomial (FVar d) ℝ),
    (Derives.of_isSumSq _ (isSumSq_C hc) (by rw [totalDegree_C]; omega) le_rfl).congr ?_⟩
  simp [certPoly, covR_zero]

end Basic

/-- **Lemma 10.6** (`lem:sparse-basic`), part 3: `0 ∈ 𝓜_n(X)`. -/
theorem zero_mem_certMeans {n d m : ℕ} {k : ℕ} {η : ℝ} (enc : SparseEncoding n d k η)
    (R : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    (hR : 0 ≤ R) : (0 : Vec d) ∈ certMeans enc.eqs k R η A X n := by
  obtain ⟨aux, haux⟩ := enc.extend _ (certBounded_zero (n := n) (d := d) hη (by linarith))
  set y0 : PVar n d enc.Aux → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) aux)
  have hy0 : y0 ∘ Sum.inr = yAssign (fun _ : Fin n => (0 : Vec d)) aux := by
    funext v; rcases v with v | v <;> simp [y0, yAssign]
  have hsat : (PseudoExpectation.ofPoint 8 y0).Satisfies (progSystem enc.eqs X n) := by
    refine PseudoExpectation.satisfies_ofPoint (fun p hp => ?_) (fun h hh => ?_)
    · simp only [progSystem, Set.mem_singleton_iff] at hp
      subst hp
      simp [cardPoly, wP, y0]
    · simp only [progSystem, Set.mem_union, Set.mem_range, Set.mem_image] at hh
      rcases hh with (⟨i, rfl⟩ | ⟨p, rfl⟩) | ⟨e, he, rfl⟩
      · simp [wP, y0]
      · simp [wP, y0]
      · rw [eval_rename, hy0]; exact haux e he
  refine ⟨_, hsat, ?_, by simp [hR], by simp; linarith⟩
  have hmean : pEMean (PseudoExpectation.ofPoint 8 y0) = 0 := by
    ext a; simp [pEMean, meanP, yP, y0]
  rw [hmean, sub_zero, sparseNorm_zero]
  exact psi_nonneg hη.le

/-! ### The neighbor inclusion (Lemma 10.11, part 1) -/

section Neighbor

variable {n d m : ℕ} {ι : Type}

/-- The substitution `w_j = 0`. -/
def substW (j : Fin n) : PVar n d ι → MvPolynomial (PVar n d ι) ℝ :=
  Sum.elim (fun i => if i = j then 0 else X (Sum.inl i)) (fun v => X (Sum.inr v))

theorem substW_deg (j : Fin n) (v : PVar n d ι) : (substW j v).totalDegree ≤ 1 := by
  rcases v with i | v
  · simp only [substW, Sum.elim_inl]; split_ifs <;> simp
  · simp [substW]

theorem aeval_substW_wP (j i : Fin n) :
    aeval (substW (d := d) (ι := ι) j) (wP i) = if i = j then 0 else wP i := by
  simp only [wP, aeval_X, substW, Sum.elim_inl]

theorem aeval_substW_inr (j : Fin n) (f : MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ) :
    aeval (substW (d := d) (ι := ι) j) (rename Sum.inr f) = rename Sum.inr f := by
  rw [aeval_rename]
  have : (substW (d := d) (ι := ι) j ∘ Sum.inr) = X ∘ Sum.inr := by
    funext v; simp [substW]
  rw [this, rename_eq_aeval]

theorem aeval_substW_yP (j : Fin n) (i : Fin n) (a : Fin d) :
    aeval (substW (d := d) (ι := ι) j) (yP i a) = yP i a := by
  simp [yP, substW]

theorem aeval_substW_meanP (j : Fin n) (a : Fin d) :
    aeval (substW (d := d) (ι := ι) j) (meanP a) = meanP a := by
  simp [meanP, aeval_substW_yP, map_sum]

theorem sum_ite_ne_eq {R : Type*} [AddCommGroup R] (f : Fin n → R) (j : Fin n) :
    ∑ i, (if i = j then 0 else f i) = ∑ i, f i - f j := by
  have h : ∀ i, f i = (if i = j then 0 else f i) + (if i = j then f i else 0) := by
    intro i; split_ifs <;> simp
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [Finset.sum_congr rfl (fun i _ => h i)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- **Lemma 10.11** (`lem:sparse-profile`), part 1: `𝓜_T(X) ⊆ 𝓜_{T+1}(X')` for neighbors
`X, X'` and `T < n`. -/
theorem certMeans_neighbor (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)) (k : ℕ)
    (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X X' : Fin n → Vec d) (T : ℕ) (hXX : Neighbor X X')
    (hT : T < n) : certMeans eqs k R η A X T ⊆ certMeans eqs k R η A X' (T + 1) := by
  classical
  rintro x ⟨E, hE, h1, h2, h3⟩
  obtain ⟨j, hj⟩ := hXX
  set φ := aeval (R := ℝ) (substW (d := d) (ι := ι) j)
  have hφdeg : ∀ f, (φ f).totalDegree ≤ f.totalDegree := totalDegree_aeval_le_one (substW_deg j)
  set E' := pESubst E (substW (d := d) (ι := ι) j) (substW_deg j)
  have hn : 0 < n := by omega
  have hmean : pEMean E' = pEMean E := by
    ext a; simp [E', pEMean, aeval_substW_meanP]
  refine ⟨E', ⟨fun S hS s hs hd => ?_, fun h hh r hd => ?_⟩, by rw [hmean]; exact h1, h2, h3⟩
  · rcases Finset.subset_singleton_iff.1 (show S ⊆ {cardPoly n (T + 1)} from fun p hp => by
      simpa [progSystem] using hS hp) with rfl | rfl
    · simp only [Finset.prod_empty, mul_one]
      exact E.nonneg_of_isSumSq (isSumSq_map φ.toRingHom hs) (by
        simpa using (hφdeg s).trans (by simpa using hd))
    · simp only [Finset.prod_singleton, Finset.sum_singleton] at hd ⊢
      show 0 ≤ E (φ (s * cardPoly n (T + 1)))
      rw [map_mul]
      have hdeg1 : (cardPoly (d := d) (ι := ι) n (T + 1)).totalDegree = 1 :=
        le_antisymm (cardPoly_totalDegree_le_one _) (one_le_cardPoly_totalDegree hn _)
      have hs7 : (φ s).totalDegree ≤ 7 := by have := hφdeg s; omega
      obtain ⟨L, hL, hLdeg⟩ := IsSumSq.exists_list_of_totalDegree_le
        (isSumSq_map φ.toRingHom hs) (ℓ := 7) hs7
      have hL' : φ s = (L.map fun q => q * q).sum := hL
      have hs6 : (φ s).totalDegree ≤ 6 := by
        rw [hL']
        refine totalDegree_list_sum_le fun p hp => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have := hLdeg q hq
        exact (totalDegree_mul _ _).trans (by omega)
      have hcard : φ (cardPoly n (T + 1)) =
          cardPoly (d := d) (ι := ι) n T + (1 - wP j) := by
        simp only [cardPoly, φ, map_add, map_sum, aeval_substW_wP, aeval_C]
        rw [sum_ite_ne_eq]
        have : ((↑(T + 1) : ℝ) - n) = ((T : ℝ) - n) + 1 := by push_cast; ring
        rw [this, MvPolynomial.algebraMap_eq, C_add, C_1]
        ring
      rw [hcard, mul_add, map_add]
      have hA : 0 ≤ E (φ s * cardPoly n T) := by
        have := hE.1 {cardPoly n T} (by simp [progSystem]) (φ s) (isSumSq_map φ.toRingHom hs)
          (by simp only [Finset.sum_singleton]
              have := cardPoly_totalDegree_le_one (d := d) (ι := ι) (n := n) T
              omega)
        simpa using this
      have hsplit : φ s * (1 - wP j) =
          (L.map fun q => (q * (1 - wP j)) * (q * (1 - wP j))).sum -
            φ s * (wP j ^ 2 - wP j) := by
        have e : (L.map fun q => (q * (1 - wP j)) * (q * (1 - wP j))).sum =
            (L.map fun q => q * q).sum * (1 - wP j) ^ 2 := by
          rw [← List.sum_map_mul_right]
          congr 1
          exact List.map_congr_left fun q _ => by ring
        rw [e, hL']
        ring
      have hB : 0 ≤ E ((L.map fun q => (q * (1 - wP j)) * (q * (1 - wP j))).sum) := by
        rw [map_list_sum, List.map_map]
        refine List.sum_nonneg fun t ht => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
        refine E.map_mul_self_nonneg ?_
        have hq3 := hLdeg q hq
        have : (1 - wP (d := d) (ι := ι) j).totalDegree ≤ 1 := by
          refine (totalDegree_sub _ _).trans (max_le (by simp) (by simp [wP]))
        have := totalDegree_mul q (1 - wP (d := d) (ι := ι) j)
        omega
      have hC : E (φ s * (wP j ^ 2 - wP j)) = 0 :=
        hE.2 _ (by simp [progSystem]) (φ s) (by
          have : (wP (d := d) (ι := ι) j ^ 2 - wP j).totalDegree ≤ 2 := by
            refine (totalDegree_sub _ _).trans (max_le ?_ (by simp [wP]))
            exact (totalDegree_pow _ _).trans (by simp [wP])
          omega)
      rw [hsplit, map_sub, hC, sub_zero]
      linarith
  · show E (φ (r * h)) = 0
    rw [map_mul]
    have hr := hφdeg r
    simp only [progSystem, Set.mem_union, Set.mem_range, Set.mem_image] at hh
    rcases hh with (⟨i, rfl⟩ | ⟨⟨i, a⟩, rfl⟩) | ⟨e, he, rfl⟩
    · by_cases hij : i = j
      · subst hij; simp [φ, aeval_substW_wP]
      · have e1 : φ (wP i ^ 2 - wP i) = wP i ^ 2 - wP i := by
          simp [φ, aeval_substW_wP, hij]
        rw [e1]
        exact hE.2 _ (by simp [progSystem]) _ (by omega)
    · by_cases hij : i = j
      · subst hij; simp [φ, aeval_substW_wP]
      · have e1 : φ (wP i * (yP i a - C (X' i a))) = wP i * (yP i a - C (X i a)) := by
          simp [φ, aeval_substW_wP, aeval_substW_yP, hij, hj i hij]
        rw [e1]
        refine hE.2 _ ?_ _ ?_
        · simp only [progSystem, Set.mem_union, Set.mem_range]
          exact Or.inl (Or.inr ⟨(i, a), rfl⟩)
        · have : (wP (d := d) (ι := ι) i * (yP i a - C (X i a))).totalDegree =
              (wP (d := d) (ι := ι) i * (yP i a - C (X' i a))).totalDegree := by
            rw [hj i hij]
          have hd' : r.totalDegree + (wP (d := d) (ι := ι) i * (yP i a - C (X' i a))).totalDegree
              ≤ 8 := hd
          omega
    · rw [show φ (rename Sum.inr e) = rename Sum.inr e from aeval_substW_inr j e]
      exact hE.2 _ (by simp only [progSystem, Set.mem_union, Set.mem_image]; exact Or.inr ⟨e, he, rfl⟩)
        _ (by omega)

end Neighbor

/-- **The certifiable means of the paper as a `CertFamily`**: for an encoding of (10.4) for each
`n, d, k, η` (`SparseEncoding`), the family `𝓜_T(X)` of Definition 10.5 has the properties of
Lemma 10.6, the neighbor inclusion of Lemma 10.11 and the link bound of (10.5). -/
def sosFamily (enc : ∀ (n d k : ℕ) (η : ℝ), SparseEncoding n d k η) : CertFamily where
  M {n d _} k R η A X T := certMeans (enc n d k η).eqs k R η A X T
  convex k R η A X T := certMeans_convex _ k R η A X T
  mono k R η A X T T' h := certMeans_mono _ k R η A X h
  zero_mem k R η A X hη hη8 hR := zero_mem_certMeans _ R A X hη hη8 hR
  neighbor k R η A X X' T hXX hT := certMeans_neighbor _ k R η A X X' T hXX hT
  sketch_le k R η A X T x hx := by
    obtain ⟨E, -, -, -, h⟩ := hx
    exact h

end SparseMean
