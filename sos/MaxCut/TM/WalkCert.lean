module

public import MaxCut.TM.Walk
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial

@[expose] public section

/-!
# Polynomial-time certificates for the walk

For a solver function `sv` computable in polynomial time on (unary pad, input), the endpoints
`enclW`, the table `walkLowerW` and one step `walkStepW` are computable in polynomial time.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver

namespace MaxCut.TM

/-- The solver's inputs and outputs, in cslib-frontier's encodings. -/
abbrev encIn' : (ℕ × Input) ↪ List Bool := encPair encUnary (encPair encPr (encPair encRat encRat))

abbrev encOut' : Output ↪ List Bool := encOption encRP

theorem enclL_elim (sv : ℕ × Input → Output) (N n k : ℕ) (adj : List Bool) (ZL bL : List ℚ) (lp : ℚ)
    (D : ℕ) (η γ θ : ℚ) (uL : List ℚ) :
    enclL sv N n k adj ZL bL lp D η γ θ uL =
      (sv (N, (scoreProblemL n k adj ZL bL lp uL D, η, γ))).elim (0, 0) fun out ↦
        (-(tabCutL n D θ out adj + ((List.range k).map fun l ↦ tabPenL n D θ out ZL bL lp uL l ^ 2).sum),
          -(evalCutL n out adj + ((List.range k).map fun l ↦ evalPenL n out ZL bL lp uL l ^ 2).sum) + γ) := by
  unfold enclL
  cases sv (N, (scoreProblemL n k adj ZL bL lp uL D, η, γ)) <;> rfl

section

variable {sv : ℕ × Input → Output} (hsv : ComputableInPolyTime sv encIn' encOut')
include hsv

theorem enclW_polyTime :
    ComputableInPolyTime (fun p : WP × List ℚ ↦ enclW sv p.1 p.2) (encPair encWP (encList encRat))
      (encPair encRat encRat) := by
  unfold enclW
  simp only [enclL_elim]
  refine ComputableInPolyTime.optionElimWithInput (encB := encRP) ?_ (by polytime) ?_
  · have hP : ComputableInPolyTime (fun p : WP × List ℚ ↦
        scoreProblemL p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2.1 p.1.2.1.2.2 p.1.2.2.1.1 p.2 p.1.2.2.1.2)
        (encPair encWP (encList encRat)) encPr :=
      scoreProblemL_polyTime' (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
        (by polytime) (by polytime) (by polytime)
    have hin : ComputableInPolyTime (fun p : WP × List ℚ ↦ (p.1.1.1,
        (scoreProblemL p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2.1 p.1.2.1.2.2 p.1.2.2.1.1 p.2 p.1.2.2.1.2,
          p.1.2.2.2.1.1, p.1.2.2.2.1.2.1))) (encPair encWP (encList encRat)) encIn' :=
      (by polytime : ComputableInPolyTime (fun p : WP × List ℚ ↦ p.1.1.1) _ encUnary).prod
        (hP.prod (by polytime))
    exact hsv.comp hin
  · polytime

@[fun_prop]
theorem enclW_polyTime' {α : Type} {input : α ↪ List Bool} {w : α → WP} {u : α → List ℚ}
    (hw : ComputableInPolyTime w input encWP) (hu : ComputableInPolyTime u input (encList encRat)) :
    ComputableInPolyTime (fun a ↦ enclW sv (w a) (u a)) input (encPair encRat encRat) :=
  (enclW_polyTime hsv).comp (hw.prod hu)

end

/-! ### Grid helpers -/

/-- A coordinate moved up, within the grid. -/
def upE (M x : ℕ) : ℕ := if x + 1 < M + 1 then x + 1 else x

/-- A coordinate moved down, within the grid. -/
def downE (x : ℕ) : ℕ := if 0 < x then x - 1 else x

def moveE (M i x : ℕ) : ℕ := if i % 2 = 1 then upE M x else downE x

theorem upE_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ upE p.1 p.2) (encPair encUnary encUnary)
    encUnary := by
  unfold upE; polytime

@[fun_prop]
theorem upE_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ upE (f a) (g a)) input encUnary := upE_polyTime.comp (hf.prod hg)

theorem downE_polyTime : ComputableInPolyTime downE encUnary encUnary := by
  unfold downE; polytime

@[fun_prop]
theorem downE_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ downE (f a)) input encUnary := downE_polyTime.comp hf

theorem moveE_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ moveE p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  unfold moveE; polytime

@[fun_prop]
theorem moveE_polyTime' {α : Type} {input : α ↪ List Bool} {f g h : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ moveE (f a) (g a) (h a)) input encUnary :=
  moveE_polyTime.comp (hf.prod (hg.prod hh))

theorem nextL_eq' (k M : ℕ) (vL : List ℕ) (i : ℕ) :
    nextL k M vL i = (List.range k).map fun l ↦
      if l = i / 2 then moveE M i (vL.getD l 0) else vL.getD l 0 := rfl

theorem nextL_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ × ℕ ↦ nextL p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encUnary encUnary) (encPair (encList encUnary) encUnary)) (encList encUnary) := by
  simp only [nextL_eq']
  polytime

@[fun_prop]
theorem nextL_polyTime' {α : Type} {input : α ↪ List Bool} {f g i : α → ℕ} {v : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hv : ComputableInPolyTime v input (encList encUnary)) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ nextL (f a) (g a) (v a) (i a)) input (encList encUnary) :=
  nextL_polyTime.comp ((hf.prod hg).prod (hv.prod hi))

theorem adjNextL_polyTime : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ ↦ adjNextL p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair (encList encUnary) encUnary)) encBool := by
  unfold adjNextL
  polytime

@[fun_prop]
theorem adjNextL_polyTime' {α : Type} {input : α ↪ List Bool} {f i : α → ℕ} {v : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hv : ComputableInPolyTime v input (encList encUnary))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ adjNextL (f a) (v a) (i a)) input encBool :=
  adjNextL_polyTime.comp (hf.prod (hv.prod hi))

theorem bcL_polyTime : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ bcL p.1 p.2)
    (encPair encUnary (encList encUnary)) encUnary := by
  unfold bcL
  polytime

@[fun_prop]
theorem bcL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {v : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hv : ComputableInPolyTime v input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ bcL (f a) (v a)) input encUnary :=
  bcL_polyTime.comp (hf.prod hv)

theorem pointQL_polyTime : ComputableInPolyTime (fun p : (ℚ × ℕ) × List ℕ ↦ pointQL p.1.1 p.1.2 p.2)
    (encPair (encPair encRat encUnary) (encList encUnary)) (encList encRat) := by
  unfold pointQL
  polytime

@[fun_prop]
theorem pointQL_polyTime' {α : Type} {input : α ↪ List Bool} {R : α → ℚ} {f : α → ℕ} {v : α → List ℕ}
    (hR : ComputableInPolyTime R input encRat) (hf : ComputableInPolyTime f input encUnary)
    (hv : ComputableInPolyTime v input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ pointQL (R a) (f a) (v a)) input (encList encRat) :=
  pointQL_polyTime.comp ((hR.prod hf).prod hv)

/-! ### Rational helpers -/

theorem expSum_eq (N : ℕ) (x : ℚ) :
    expSum N x = ((List.range N).map fun m ↦ x ^ m / (m.factorial : ℚ)).sum := by
  rw [expSum, list_sum_map_range']

/-- `m!` as a rational. -/
def factQ (m : ℕ) : ℚ := (m.factorial : ℚ)

theorem factQ_polyTime : ComputableInPolyTime factQ encUnary encRat :=
  ComputableInPolyTime.rat_natCast.comp ComputableInPolyTime.binary_factorial

@[fun_prop]
theorem factQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ factQ (f a)) input encRat := factQ_polyTime.comp hf

theorem expLo_eq (N : ℕ) (x : ℚ) : expLo N x =
    ((List.range N).map fun m ↦ x ^ m / factQ m).sum - (N + 1) / (factQ N * N) := by
  rw [expLo, expErr, expSum_eq]
  rfl

theorem expLo_polyTime : ComputableInPolyTime (fun p : ℕ × ℚ ↦ expLo p.1 p.2) (encPair encUnary encRat)
    encRat := by
  simp only [expLo_eq]
  polytime

@[fun_prop]
theorem expLo_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {x : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hx : ComputableInPolyTime x input encRat) :
    ComputableInPolyTime (fun a ↦ expLo (f a) (x a)) input encRat :=
  expLo_polyTime.comp (hf.prod hx)

theorem max_eq_ite (a b : ℚ) : max a b = if a ≤ b then b else a := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, if_pos h]
  · by_cases h' : a ≤ b
    · rw [if_pos h', le_antisymm h h', max_self]
    · rw [if_neg h', max_eq_left h]

theorem min_eq_ite (a b : ℚ) : min a b = if a ≤ b then a else b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, if_pos h]
  · by_cases h' : a ≤ b
    · rw [if_pos h', le_antisymm h h', min_self]
    · rw [if_neg h', min_eq_right h]

theorem maxQ_polyTime : ComputableInPolyTime (fun p : ℚ × ℚ ↦ max p.1 p.2) (encPair encRat encRat) encRat := by
  simp only [max_eq_ite]
  polytime

@[fun_prop]
theorem maxQ_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a ↦ max (f a) (g a)) input encRat :=
  maxQ_polyTime.comp (hf.prod hg)

theorem minQ_polyTime : ComputableInPolyTime (fun p : ℚ × ℚ ↦ min p.1 p.2) (encPair encRat encRat) encRat := by
  simp only [min_eq_ite]
  polytime

@[fun_prop]
theorem minQ_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a ↦ min (f a) (g a)) input encRat :=
  minQ_polyTime.comp (hf.prod hg)

theorem clamp1_polyTime : ComputableInPolyTime clamp1 encRat encRat := by
  unfold clamp1
  polytime

@[fun_prop]
theorem clamp1_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) : ComputableInPolyTime (fun a ↦ clamp1 (f a)) input encRat :=
  clamp1_polyTime.comp hf

/-! ### The table, one step, and the run -/

section

variable {sv : ℕ × Input → Output} (hsv : ComputableInPolyTime sv encIn' encOut')
include hsv

theorem walkLowerW_polyTime :
    ComputableInPolyTime (fun p : WP × List ℕ ↦ walkLowerW sv p.1 p.2) (encPair encWP (encList encUnary))
      (encList encRat) := by
  unfold walkLowerW
  polytime

@[fun_prop]
theorem walkLowerW_polyTime' {α : Type} {input : α ↪ List Bool} {w : α → WP} {v : α → List ℕ}
    (hw : ComputableInPolyTime w input encWP) (hv : ComputableInPolyTime v input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ walkLowerW sv (w a) (v a)) input (encList encRat) :=
  (walkLowerW_polyTime hsv).comp (hw.prod hv)

theorem walkStepW_polyTime :
    ComputableInPolyTime (fun p : (WP × ℕ) × List ℕ × List Bool ↦ walkStepW sv p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encWP encUnary) (encPair (encList encUnary) encBits)) (encList encUnary) := by
  unfold walkStepW
  polytime

@[fun_prop]
theorem walkStepW_polyTime' {α : Type} {input : α ↪ List Bool} {w : α → WP} {q : α → ℕ}
    {v : α → List ℕ} {l : α → List Bool}
    (hw : ComputableInPolyTime w input encWP) (hq : ComputableInPolyTime q input encUnary)
    (hv : ComputableInPolyTime v input (encList encUnary)) (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ walkStepW sv (w a) (q a) (v a) (l a)) input (encList encUnary) :=
  (walkStepW_polyTime hsv).comp ((hw.prod hq).prod (hv.prod hl))

end

/-! ### Invariant of the run -/

/-- `k` coordinates, each at most `M`. -/
def VInv (k M : ℕ) (vL : List ℕ) : Prop := vL.length = k ∧ ∀ y ∈ vL, y ≤ M

theorem vInv_nextL {k M : ℕ} {vL : List ℕ} (h : VInv k M vL) (i : ℕ) : VInv k M (nextL k M vL i) := by
  refine ⟨by simp [nextL], fun y hy ↦ ?_⟩
  rw [nextL_eq'] at hy
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
  have hl' : l < vL.length := by rw [h.1]; exact List.mem_range.1 hl
  have hle : vL.getD l 0 ≤ M := by
    rw [List.getD_eq_getElem _ _ hl']; exact h.2 _ (List.getElem_mem _)
  split_ifs
  · unfold moveE upE downE; split_ifs <;> omega
  · exact hle

theorem vInv_walkStepW (sv : ℕ × Input → Output) (w : WP) (q : ℕ) {vL : List ℕ}
    (h : VInv w.1.2.2 w.2.2.2.2.2.1 vL) (l : List Bool) :
    VInv w.1.2.2 w.2.2.2.2.2.1 (walkStepW sv w q vL l) := by
  unfold walkStepW
  split_ifs
  · exact vInv_nextL h _
  · exact h

theorem length_encList_unary_le {k M : ℕ} {vL : List ℕ} (h : VInv k M vL) :
    (encList encUnary vL).length ≤ k * (2 * M + 1) := by
  rw [Turing.MultiTapeTM.length_encList, ← h.1]
  have : ∀ y ∈ vL.map fun a ↦ 2 * (encUnary a).length + 1, y ≤ 2 * M + 1 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    have := h.2 a ha
    simp only [encUnary_apply, List.length_replicate]
    omega
  have h2 := List.sum_le_card_nsmul _ _ this
  simpa [smul_eq_mul] using h2

section

variable {sv : ℕ × Input → Output} (hsv : ComputableInPolyTime sv encIn' encOut')
include hsv

theorem walkW_polyTime :
    ComputableInPolyTime (fun p : (WP × ℕ) × ℕ × List Bool ↦ walkW sv p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encWP encUnary) (encPair encUnary encBits)) (encList encUnary) := by
  unfold walkW
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encP := encPair (encPair encWP encUnary) (encPair encUnary encBits))
    (par := fun p ↦ p) (step := fun p vL i ↦ walkStepW sv p.1.1 p.1.2 vL (p.2.2.drop (p.1.2 * i)))
    (B := fun p ↦ p.1.1.1.2.2 * (2 * p.1.1.2.2.2.2.2.1 + 1))
    ComputableInPolyTime.id' (by polytime) (by polytime) (by polytime) ?_ ?_
  · refine PolyBounded.of_forall_le 3 2 fun p ↦ ?_
    set L := (encPair (encPair encWP encUnary) (encPair encUnary encBits) p).length
    have hk : p.1.1.1.2.2 ≤ L := by
      simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hM : p.1.1.2.2.2.2.2.1 ≤ L := by
      simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
    have : p.1.1.1.2.2 * (2 * p.1.1.2.2.2.2.2.1 + 1) ≤ L * (2 * L + 1) :=
      Nat.mul_le_mul hk (by omega)
    nlinarith
  · intro p i _
    have hinv : ∀ (L : List ℕ), VInv p.1.1.1.2.2 p.1.1.2.2.2.2.2.1
        (L.foldl (fun vL i ↦ walkStepW sv p.1.1 p.1.2 vL (p.2.2.drop (p.1.2 * i)))
          (List.replicate p.1.1.1.2.2 0)) := by
      intro L
      suffices hgen : ∀ v0, VInv p.1.1.1.2.2 p.1.1.2.2.2.2.2.1 v0 → VInv p.1.1.1.2.2 p.1.1.2.2.2.2.2.1
          (L.foldl (fun vL i ↦ walkStepW sv p.1.1 p.1.2 vL (p.2.2.drop (p.1.2 * i))) v0) from
        hgen _ ⟨by simp, fun y hy ↦ by rw [(List.mem_replicate.1 hy).2]; exact Nat.zero_le _⟩
      induction L with
      | nil => exact fun v0 h ↦ h
      | cons a L ih => exact fun v0 h ↦ ih _ (vInv_walkStepW sv p.1.1 p.1.2 h _)
    exact length_encList_unary_le (hinv _)

end

end MaxCut.TM
