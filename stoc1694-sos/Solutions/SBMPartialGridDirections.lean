module

public import Solutions.SBMPartialGridNeighbors

@[expose] public section

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Grid

/-- Numerical order of the two directions for each coordinate. -/
def direction {k : ℕ} (i : Fin (2 * k)) : Fin k × Bool :=
  (⟨i.val / 2, by have := i.isLt; omega⟩, decide (i.val % 2 = 1))

def directionIndex {k : ℕ} (d : Fin k × Bool) : Fin (2 * k) :=
  ⟨2 * d.1.val + (if d.2 then 1 else 0), by
    have h := d.1.isLt
    cases d.2 <;> simp <;> omega⟩

theorem direction_directionIndex {k : ℕ} (d : Fin k × Bool) :
    direction (directionIndex d) = d := by
  rcases d with ⟨i, b⟩
  cases b
  · apply Prod.ext
    · apply Fin.ext
      simp [direction, directionIndex]
    · simp [direction, directionIndex]
  · apply Prod.ext
    · apply Fin.ext
      simp [direction, directionIndex]
      omega
    · simp [direction, directionIndex]

theorem directionIndex_direction {k : ℕ} (i : Fin (2 * k)) :
    directionIndex (direction i) = i := by
  apply Fin.ext
  change 2 * (i.val / 2) + (if decide (i.val % 2 = 1) then 1 else 0) = i.val
  by_cases hi : i.val % 2 = 1
  · simp [hi]
    omega
  · simp [hi]
    omega

/-- The direction encoding used by the finite neighbor table. -/
def directionEquiv (k : ℕ) : Fin (2 * k) ≃ Fin k × Bool where
  toFun := direction
  invFun := directionIndex
  left_inv := directionIndex_direction
  right_inv := direction_directionIndex

theorem next_of_other {k M : ℕ} (v : Vertex k M) (d : Fin k × Bool) {j : Fin k}
    (hj : j ≠ d.1) :
    next v d j = v j := by
  unfold next
  split_ifs <;> simp [Function.update_of_ne hj]

theorem next_at_of_forward {k M : ℕ} {v : Vertex k M} (d : Fin k × Bool)
    (hd : d.2 = true) (hchange : next v d ≠ v) :
    (next v d d.1).val = (v d.1).val + 1 := by
  unfold next at hchange ⊢
  simp only [hd, if_true] at hchange ⊢
  split_ifs with h
  · simp [Function.update_self]
  · exact (hchange (dif_neg h)).elim

theorem next_at_of_backward {k M : ℕ} {v : Vertex k M} (d : Fin k × Bool)
    (hd : d.2 = false) (hchange : next v d ≠ v) :
    (next v d d.1).val + 1 = (v d.1).val := by
  unfold next at hchange ⊢
  simp only [hd, Bool.false_eq_true, if_false] at hchange ⊢
  split_ifs with h
  · simp only [Function.update_self]
    change (v d.1).val - 1 + 1 = (v d.1).val
    omega
  · exact (hchange (dif_neg h)).elim

/-- A valid proposal is a grid edge. All other proposals stay in place. -/
theorem adjacent_of_next_ne {k M : ℕ} {v : Vertex k M} (d : Fin k × Bool)
    (hchange : next v d ≠ v) : Adjacent v (next v d) := by
  refine ⟨d.1, ?_, fun j hj => (next_of_other v d hj).symm⟩
  cases hb : d.2 with
  | false => exact Or.inr (next_at_of_backward d hb hchange)
  | true => exact Or.inl (next_at_of_forward d hb hchange).symm

theorem next_changes_coordinate {k M : ℕ} {v : Vertex k M} (d : Fin k × Bool)
    (hchange : next v d ≠ v) : next v d d.1 ≠ v d.1 := by
  intro he
  apply hchange
  funext j
  by_cases hj : j = d.1
  · subst j
    exact he
  · exact next_of_other v d hj

/-- Distinct directions can coincide only when they both propose staying. -/
theorem directions_eq_of_next_eq {k M : ℕ} {v : Vertex k M}
    {d e : Fin k × Bool} (hd : next v d ≠ v) (he : next v e ≠ v)
    (h : next v d = next v e) : d = e := by
  have hpos : d.1 = e.1 := by
    by_contra hne
    apply next_changes_coordinate d hd
    rw [h, next_of_other v e hne]
  apply Prod.ext hpos
  cases hdB : d.2 <;> cases heB : e.2
  · rfl
  · have hlo := next_at_of_backward d hdB hd
    have hhi := next_at_of_forward e heB he
    rw [h, hpos] at hlo
    omega
  · have hhi := next_at_of_forward d hdB hd
    have hlo := next_at_of_backward e heB he
    rw [h, hpos] at hhi
    omega
  · rfl

/-- On the off-diagonal support, each adjacent vertex corresponds to exactly
one entry of the numerical direction table. -/
theorem directionIndex_unique {k M : ℕ} {v w : Vertex k M} (h : Adjacent v w) :
    ∃! i : Fin (2 * k), next v (direction i) = w := by
  obtain ⟨d, hd⟩ := exists_next_of_adjacent h
  refine ⟨directionIndex d, by simpa only [direction_directionIndex] using hd, ?_⟩
  intro i hi
  have hw : w ≠ v := fun e => adjacent_irrefl v (e ▸ h)
  have hx : direction i = d :=
    directions_eq_of_next_eq (hi.symm ▸ hw) (hd.symm ▸ hw) (hi.trans hd.symm)
  simpa only [directionIndex_direction] using congrArg directionIndex hx

end PurePrivacy1694.SBMPartial.Grid
