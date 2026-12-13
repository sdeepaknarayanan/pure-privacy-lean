import Solutions.SBMPartialHatProduct
import Solutions.SBMPartialGridGap

set_option autoImplicit false

open scoped BigOperators
open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Grid

private theorem endpoints_change_iff {k M : ℕ} (e : ForwardEdge k M) (j : Fin k) :
    lowerVertex e j ≠ upperVertex e j ↔ j = e.1 := by
  by_cases h : j = e.1
  · subst j
    simp only [iff_true]
    intro he
    have hc := congrArg Fin.val he
    simp [lowerVertex, upperVertex] at hc
  · simp [lowerVertex, upperVertex, h]

theorem forward_adjacent {k M : ℕ} (e : ForwardEdge k M) :
    Adjacent (lowerVertex e) (upperVertex e) := by
  refine ⟨e.1, Or.inl ?_, ?_⟩
  · simp [lowerVertex, upperVertex]
  · intro j hj
    exact not_ne_iff.mp ((endpoints_change_iff e j).not.mpr hj)

private theorem exists_forward {k M : ℕ} {v w : Vertex k M} (i : Fin k)
    (hup : (v i).val + 1 = (w i).val) (hrest : ∀ j, j ≠ i → v j = w j) :
    ∃ e : ForwardEdge k M, lowerVertex e = v ∧ upperVertex e = w := by
  have hi : (v i).val < M := by
    have hw := (w i).isLt
    omega
  let e : ForwardEdge k M := ⟨i, ⟨(v i).val, hi⟩, fun j => v j.val⟩
  refine ⟨e, ?_, ?_⟩
  · funext j
    by_cases hj : j = i
    · subst j
      apply Fin.ext
      simp [e, lowerVertex]
    · simp [e, lowerVertex, hj]
  · funext j
    by_cases hj : j = i
    · subst j
      apply Fin.ext
      simpa [e, upperVertex] using hup
    · simpa [e, upperVertex, hj] using hrest j hj

private theorem forward_injective {k M : ℕ} {e e' : ForwardEdge k M}
    (hlo : lowerVertex e = lowerVertex e') (hhi : upperVertex e = upperVertex e') : e = e' := by
  have hcoord : e.1 = e'.1 := by
    apply (endpoints_change_iff e' e.1).1
    rw [← hlo, ← hhi]
    exact (endpoints_change_iff e e.1).2 rfl
  rcases e with ⟨i, a, p⟩
  rcases e' with ⟨j, b, q⟩
  change i = j at hcoord
  subst j
  apply congrArg (Sigma.mk i)
  apply Prod.ext
  · apply Fin.ext
    have h := congrArg (fun v : Vertex k M => (v i).val) hlo
    simpa [lowerVertex] using h
  · funext j
    have h := congrFun hlo j.val
    simpa [lowerVertex, j.prop] using h

private theorem forward_not_reversed {k M : ℕ} {e e' : ForwardEdge k M}
    (hlo : lowerVertex e = upperVertex e') (hhi : upperVertex e = lowerVertex e') : False := by
  have hcoord : e.1 = e'.1 := by
    apply (endpoints_change_iff e' e.1).1
    rw [← hlo, ← hhi]
    exact Ne.symm ((endpoints_change_iff e e.1).2 rfl)
  rcases e with ⟨i, a, p⟩
  rcases e' with ⟨j, b, q⟩
  change i = j at hcoord
  subst j
  have h₁ := congrArg (fun v : Vertex k M => (v i).val) hlo
  have h₂ := congrArg (fun v : Vertex k M => (v i).val) hhi
  simp [lowerVertex, upperVertex] at h₁ h₂
  omega

private abbrev Directed (k M : ℕ) :=
  {p : Vertex k M × Vertex k M // Adjacent p.1 p.2}

private def toDirected {k M : ℕ} (p : ForwardEdge k M × Bool) : Directed k M :=
  if p.2 then
    ⟨(lowerVertex p.1, upperVertex p.1), forward_adjacent p.1⟩
  else
    ⟨(upperVertex p.1, lowerVertex p.1), adjacent_symm.symm _ _ (forward_adjacent p.1)⟩

private theorem toDirected_bijective (k M : ℕ) :
    Function.Bijective (toDirected (k := k) (M := M)) := by
  constructor
  · rintro ⟨e, a⟩ ⟨e', b⟩ h
    have h₁ := congrArg (fun p : Directed k M => p.val.1) h
    have h₂ := congrArg (fun p : Directed k M => p.val.2) h
    cases a <;> cases b
    · simp only [toDirected, Bool.false_eq_true, if_false] at h₁ h₂
      exact congrArg (fun e => (e, false)) (forward_injective h₂ h₁)
    · simp only [toDirected, Bool.false_eq_true, if_false, if_true] at h₁ h₂
      exact (forward_not_reversed h₂ h₁).elim
    · simp only [toDirected, Bool.false_eq_true, if_false, if_true] at h₁ h₂
      exact (forward_not_reversed h₁ h₂).elim
    · simp only [toDirected, if_true] at h₁ h₂
      exact congrArg (fun e => (e, true)) (forward_injective h₁ h₂)
  · rintro ⟨⟨v, w⟩, i, hstep, hrest⟩
    rcases hstep with hup | hdown
    · obtain ⟨e, hlo, hhi⟩ := exists_forward i hup hrest
      refine ⟨(e, true), Subtype.ext ?_⟩
      simp [toDirected, hlo, hhi]
    · obtain ⟨e, hlo, hhi⟩ := exists_forward i hdown (fun j hj => (hrest j hj).symm)
      refine ⟨(e, false), Subtype.ext ?_⟩
      simp [toDirected, hlo, hhi]

/-- The same edge energy counted once per forward edge. -/
noncomputable def forwardEdgeEnergy {k M : ℕ} (π : PMF (Vertex k M)) (f : Vertex k M → ℝ) : ℝ :=
  ∑ e : ForwardEdge k M, (mass π (lowerVertex e) + mass π (upperVertex e)) *
    (f (upperVertex e) - f (lowerVertex e)) ^ 2

/-- The interpolant's forward-edge form is exactly the ideal chain's directed
edge sum with the factor one half. -/
theorem edgeEnergy_eq_forward {k M : ℕ} (π : PMF (Vertex k M)) (f : Vertex k M → ℝ) :
    edgeEnergy π f = forwardEdgeEnergy π f := by
  classical
  unfold forwardEdgeEnergy
  let a : Vertex k M × Vertex k M → ℝ :=
    fun p => (mass π p.1 + mass π p.2) * (f p.1 - f p.2) ^ 2
  let e := Equiv.ofBijective toDirected (toDirected_bijective k M)
  have hdir :
      edgeEnergy π f = (∑ p : Directed k M, a p.val) / 2 := by
    unfold edgeEnergy
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ, a]
  rw [hdir, ← e.sum_comp (fun p => a p.val), Fintype.sum_prod_type]
  have hsum (e' : ForwardEdge k M) : (∑ b : Bool, a (e (e', b)).val) =
      2 * ((mass π (lowerVertex e') + mass π (upperVertex e')) *
        (f (upperVertex e') - f (lowerVertex e')) ^ 2) := by
    rw [Fintype.sum_bool]
    simp only [e, Equiv.ofBijective_apply, toDirected, Bool.false_eq_true, if_false, if_true, a]
    ring
  simp_rw [hsum, ← Finset.mul_sum]
  ring

end PurePrivacy1694.SBMPartial.Grid
