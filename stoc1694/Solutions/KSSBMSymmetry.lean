import Solutions.KSRelabel

set_option autoImplicit false

/-!
# Symmetries of the stochastic block model

Relabelling the vertices of `G ∼ SBM(d, γ, x)` by a permutation `π` gives
`SBM(d, γ, x ∘ π⁻¹)`, and exchanging the names of the two communities does not
change the model. Any two balanced labellings differ by a permutation of the
vertices. In particular a balanced labelling has a permutation that exchanges
its two communities.

These are the measure-level facts behind "the probability estimates are
uniform over balanced planted vectors" in Lemma 8.8 and Proposition 8.5 of
STOC 2027 submission 1694 (printed pp.68-70).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-! ## The action of a vertex permutation on unordered pairs -/

/-- The pair with endpoints `i ≠ j`, stored with its smaller endpoint first. -/
private def mkEdge (i j : Fin n) (h : i ≠ j) : Edge n :=
  if h' : i < j then ⟨(i, j), h'⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h') (Ne.symm h)⟩

private theorem mkEdge_of_lt {i j : Fin n} (h : i ≠ j) (h' : i < j) :
    mkEdge i j h = ⟨(i, j), h'⟩ :=
  dif_pos h'

private theorem mkEdge_of_gt {i j : Fin n} (h : i ≠ j) (h' : j < i) :
    mkEdge i j h = ⟨(j, i), h'⟩ :=
  dif_neg (not_lt_of_gt h')

private theorem adj_eq_mkEdge (G : Graph n) (i j : Fin n) (h : i ≠ j) :
    adj G i j = G (mkEdge i j h) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [mkEdge_of_lt h h']
    unfold adj
    rw [dif_pos h']
  · rw [mkEdge_of_gt h h']
    unfold adj
    rw [dif_neg (not_lt_of_gt h'), dif_pos h']

private theorem perm_ne (σ : Equiv.Perm (Fin n)) (e : Edge n) : σ e.val.1 ≠ σ e.val.2 :=
  fun h => (ne_of_lt e.property) (σ.injective h)

/-- The image of the pair `{i, j}` under a vertex permutation `σ` is `{σ i, σ j}`. -/
private def edgeMap (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  mkEdge (σ e.val.1) (σ e.val.2) (perm_ne σ e)

private theorem edgeMap_edgeMap (σ τ : Equiv.Perm (Fin n)) (h : ∀ i, σ (τ i) = i)
    (e : Edge n) : edgeMap σ (edgeMap τ e) = e := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  have hσ : σ (τ i) < σ (τ j) := by
    rw [h, h]
    exact hij
  rcases lt_or_gt_of_ne (perm_ne τ ⟨(i, j), hij⟩) with h1 | h1
  · have e1 : edgeMap τ ⟨(i, j), hij⟩ = ⟨(τ i, τ j), h1⟩ := mkEdge_of_lt _ h1
    rw [e1]
    exact (mkEdge_of_lt _ hσ).trans (Subtype.ext (Prod.ext (h i) (h j)))
  · have e1 : edgeMap τ ⟨(i, j), hij⟩ = ⟨(τ j, τ i), h1⟩ := mkEdge_of_gt _ h1
    rw [e1]
    exact (mkEdge_of_gt _ hσ).trans (Subtype.ext (Prod.ext (h i) (h j)))

/-- The permutation of the unordered pairs induced by `π⁻¹`. -/
private def edgeEquiv (π : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := edgeMap π.symm
  invFun := edgeMap π
  left_inv := edgeMap_edgeMap π π.symm π.apply_symm_apply
  right_inv := edgeMap_edgeMap π.symm π π.symm_apply_apply

private theorem relabel_eq_comp (π : Equiv.Perm (Fin n)) (G : Graph n) :
    relabel π G = G ∘ edgeEquiv π :=
  funext fun e => adj_eq_mkEdge G _ _ (perm_ne π.symm e)

/-! ## Reindexing a product measure -/

private theorem pi_map_comp_equiv (μ : Edge n → Measure Bool) [∀ e, SigmaFinite (μ e)]
    (ρ : Edge n ≃ Edge n) :
    (Measure.pi μ).map (fun G : Graph n => G ∘ ρ) = Measure.pi fun e => μ (ρ e) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun G : Graph n => G ∘ ρ) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply (ρ e)
  have hpre : (fun G : Graph n => G ∘ ρ) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun e => s (ρ.symm e) := by
    ext G
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h e
      simpa using h (ρ.symm e)
    · intro h e
      simpa using h (ρ e)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  refine (Equiv.prod_comp ρ fun e => μ e (s (ρ.symm e))).symm.trans ?_
  simp only [Equiv.symm_apply_apply]

/-! ## The edge probabilities -/

private theorem edgeProb_mkEdge (d γ : ℝ) (x : Label n) (i j : Fin n) (h : i ≠ j) :
    (edgeProb d γ x (mkEdge i j h) : ℝ) =
      max 0 (min 1 (d / n * (1 + γ * sign (x i) * sign (x j)))) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [mkEdge_of_lt h h']
    rfl
  · rw [mkEdge_of_gt h h', mul_right_comm γ]
    rfl

private theorem edgeProb_edgeEquiv (d γ : ℝ) (x : Label n) (π : Equiv.Perm (Fin n))
    (e : Edge n) : edgeProb d γ x (edgeEquiv π e) = edgeProb d γ (x ∘ π.symm) e :=
  Subtype.ext (edgeProb_mkEdge d γ x _ _ (perm_ne π.symm e))

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private theorem edgeProb_compl (d γ : ℝ) (x : Label n) (e : Edge n) :
    edgeProb d γ (fun i => !x i) e = edgeProb d γ x e := by
  have hs : γ * sign (!x e.val.1) * sign (!x e.val.2) =
      γ * sign (x e.val.1) * sign (x e.val.2) := by
    rw [sign_not, sign_not]
    ring
  apply Subtype.ext
  show max 0 (min 1 (d / n * (1 + γ * sign (!x e.val.1) * sign (!x e.val.2)))) =
    max 0 (min 1 (d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2))))
  rw [hs]

/-! ## The two symmetries of the model -/

/-- Relabelling the vertices of an SBM graph gives the SBM with relabelled communities. -/
theorem sbmMeasure_map_relabel (d γ : ℝ) (x : Label n) (π : Equiv.Perm (Fin n)) :
    (sbmMeasure d γ x).map (relabel π) = sbmMeasure d γ (x ∘ π.symm) := by
  have hrel : relabel π = fun G : Graph n => G ∘ edgeEquiv π := funext (relabel_eq_comp π)
  unfold sbmMeasure
  rw [hrel, pi_map_comp_equiv]
  simp only [edgeProb_edgeEquiv]

/-- Exchanging the names of the two communities does not change the SBM. -/
theorem sbmMeasure_compl (d γ : ℝ) (x : Label n) :
    sbmMeasure d γ (fun i => !x i) = sbmMeasure d γ x := by
  unfold sbmMeasure
  simp only [edgeProb_compl]

/-! ## Balanced labellings -/

private theorem sum_sign_eq (x : Label n) :
    ∑ i, sign (x i) =
      ((Finset.univ.filter fun i => x i = true).card : ℝ) -
        ((Finset.univ.filter fun i => x i = false).card : ℝ) := by
  have h : ∀ i, sign (x i) =
      (if x i = true then (1 : ℝ) else 0) - (if x i = false then (1 : ℝ) else 0) := by
    intro i
    cases x i <;> simp [sign]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_boole]

/-- In a balanced labelling each community holds exactly half of the vertices. -/
private theorem two_mul_card_fiber {x : Label n} (hx : Balanced x) (b : Bool) :
    2 * Fintype.card {i // x i = b} = n := by
  have h1 : (Finset.univ.filter fun i => x i = true).card =
      (Finset.univ.filter fun i => x i = false).card := by
    have h := sum_sign_eq x
    rw [show ∑ i, sign (x i) = 0 from hx] at h
    exact_mod_cast sub_eq_zero.mp h.symm
  have h2 : (Finset.univ.filter fun i => x i = true).card +
      (Finset.univ.filter fun i => x i = false).card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => x i = true)
    simpa using h
  rw [Fintype.card_subtype]
  cases b <;> omega

/-- Any two balanced labellings differ by a permutation of the vertices. -/
theorem exists_perm_of_balanced {x y : Label n} (hx : Balanced x) (hy : Balanced y) :
    ∃ π : Equiv.Perm (Fin n), y = x ∘ π := by
  have hcard : ∀ b : Bool, Fintype.card {i // y i = b} = Fintype.card {i // x i = b} := by
    intro b
    have h1 := two_mul_card_fiber hx b
    have h2 := two_mul_card_fiber hy b
    omega
  let e : ∀ b : Bool, {i // y i = b} ≃ {i // x i = b} :=
    fun b => Fintype.equivOfCardEq (hcard b)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

/-- A balanced labelling has a permutation exchanging its two communities. -/
theorem exists_perm_compl_of_balanced {x : Label n} (hx : Balanced x) :
    ∃ π : Equiv.Perm (Fin n), x ∘ π = fun i => !x i := by
  have hy : Balanced (fun i => !x i) := by
    have h0 : ∑ i, sign (x i) = 0 := hx
    show ∑ i, sign (!x i) = 0
    simp only [sign_not, Finset.sum_neg_distrib, h0, neg_zero]
  obtain ⟨π, hπ⟩ := exists_perm_of_balanced hx hy
  exact ⟨π, hπ.symm⟩

end PurePrivacy1694.KSCert
