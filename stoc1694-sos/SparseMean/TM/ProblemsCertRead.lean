import SparseMean.TM.ProblemsCert
import SparseMean.TM.HKMNInstance

/-!
# Reading the solver's outputs in polynomial time

`readAns` (`TM/Problem.lean`) is noncomputable: it chooses a real pseudoexpectation with the
output's moments, and is used only in proofs. The algorithm reads the output through the
computable functions of `TM/HKMNInstance.lean`: the first moments `momQ`, the center `centerQ`,
the deficit test `testQ` and the low-ball center `centerList`. Their list versions and
certificates:

* `momQ_eq'` (the test over `Fin N` as a scan of `List.range N`), `momQ_polyTime'`;
* `centerQL` with `centerQ_eq`, `centerQL_polyTime'`;
* `testQL` with `testQ_eq'`, `testQL_polyTime'`;
* `centerListL` with `centerList_eq`, `centerListL_polyTime'`.

`decodeOut` is in `TM/ProblemsCert.lean` (`decodeOutL_polyTime'`).
-/

open Turing.MultiTapeTM SoS.Solver

namespace SparseMean.TM

variable {α : Type} {input : α ↪ List Bool}

/-! ### First moments -/

theorem momQ_test_eq (N v : ℕ) (t : List ℕ × ℚ) :
    decide (∀ i : Fin N, t.1.getD i 0 = if (i : ℕ) = v then 1 else 0) =
      (List.range N).all fun i => MaxCut.TM.natEqB (t.1.getD i 0) (if i = v then 1 else 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro h i hi
    have := h ⟨i, List.mem_range.1 hi⟩
    simp only [MaxCut.TM.natEqB, decide_eq_true_eq]
    exact this
  · intro h i
    have := h i (List.mem_range.2 i.isLt)
    simp only [MaxCut.TM.natEqB, decide_eq_true_eq] at this
    exact this

theorem momQ_eq' (N v : ℕ) (o : RawPoly) : momQ N v o =
    ((o.filter fun t => (List.range N).all fun i =>
      MaxCut.TM.natEqB (t.1.getD i 0) (if i = v then 1 else 0)).map Prod.snd).sum := by
  unfold momQ
  congr 3
  funext t
  exact momQ_test_eq N v t

@[fun_prop]
theorem momQ_polyTime' {N v : α → ℕ} {o : α → RawPoly} (hN : ComputableInPolyTime N input encUnary)
    (hv : ComputableInPolyTime v input encUnary) (ho : ComputableInPolyTime o input MaxCut.TM.encRP) :
    ComputableInPolyTime (fun a ↦ momQ (N a) (v a) (o a)) input encRat := by
  simp only [momQ_eq']
  polytime

/-! ### The center and the tests -/

/-- `centerQ` on lists. -/
def centerQL (n d : ℕ) (AL : List (List ℚ)) (o : RawPoly) (i : ℕ) : ℚ :=
  ((List.range d).map fun j => matQ AL i j * momQ (numVars n d) (cPos n d 0 j) o).sum

theorem centerQ_eq (n d : ℕ) {m : ℕ} {A : Fin m → Fin d → ℚ} {AL : List (List ℚ)}
    (hA : ∀ i j, A i j = matQ AL i j) (o : RawPoly) (i : Fin m) :
    centerQ n d A o i = centerQL n d AL o i := by
  unfold centerQ centerQL
  rw [← MaxCut.TM.sum_fin_eq_list d (fun j => matQ AL i j * momQ (numVars n d) (cPos n d 0 j) o)]
  exact Finset.sum_congr rfl fun j _ => by rw [hA]

@[fun_prop]
theorem centerQL_polyTime' {n d i : α → ℕ} {A : α → List (List ℚ)} {o : α → RawPoly}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (ho : ComputableInPolyTime o input MaxCut.TM.encRP) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ centerQL (n a) (d a) (A a) (o a) (i a)) input encRat := by
  unfold centerQL
  polytime

/-- `testQ` on lists. -/
def testQL (n d m : ℕ) (AL : List (List ℚ)) (r nur : ℚ) (θL : List ℚ) (γs : ℚ) (out : Output)
    (T : ℚ) : Bool :=
  out.elim false fun o =>
    decide (((List.range m).map fun i => (centerQL n d AL o i - θL.getD i 0) ^ 2).sum ≤
      (r + nur * T) ^ 2 + γs)

theorem testQ_eq' (n d : ℕ) {m : ℕ} (Q : QPar d m) {AL : List (List ℚ)}
    (hA : ∀ i j, Q.A i j = matQ AL i j) {θ : Fin m → ℚ} {θL : List ℚ}
    (hθ : ∀ i, θ i = θL.getD i 0) (γs : ℚ) (out : Output) (T : ℚ) :
    testQ n d Q θ γs out T = testQL n d m AL Q.r Q.nur θL γs out T := by
  cases out with
  | none => rfl
  | some o =>
    simp only [testQ, testQL, Option.elim_some]
    rw [← MaxCut.TM.sum_fin_eq_list m (fun i => (centerQL n d AL o i - θL.getD i 0) ^ 2)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [centerQ_eq n d hA, hθ]

@[fun_prop]
theorem testQL_polyTime' {n d m : α → ℕ} {A : α → List (List ℚ)} {r nur γs T : α → ℚ}
    {θ : α → List ℚ} {out : α → Output}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hr : ComputableInPolyTime r input encRat) (hnur : ComputableInPolyTime nur input encRat)
    (hθ : ComputableInPolyTime θ input (encList encRat)) (hγ : ComputableInPolyTime γs input encRat)
    (hout : ComputableInPolyTime out input (encOption MaxCut.TM.encRP))
    (hT : ComputableInPolyTime T input encRat) :
    ComputableInPolyTime (fun a ↦ testQL (n a) (d a) (m a) (A a) (r a) (nur a) (θ a) (γs a) (out a)
      (T a)) input encBool := by
  unfold testQL
  polytime

/-- `centerList` on lists. -/
def centerListL (n d m : ℕ) (AL : List (List ℚ)) (out : Output) : List ℚ :=
  out.elim (List.replicate m 0) fun o => (List.range m).map (centerQL n d AL o)

theorem centerList_eq (n d : ℕ) {m : ℕ} {A : Fin m → Fin d → ℚ} {AL : List (List ℚ)}
    (hA : ∀ i j, A i j = matQ AL i j) (out : Output) :
    centerList n d A out = centerListL n d m AL out := by
  cases out with
  | none => rfl
  | some o =>
    simp only [centerList, centerListL, Option.elim_some]
    rw [List.ofFn_eq_map]
    exact map_finRange_of fun i => centerQ_eq n d hA o i

@[fun_prop]
theorem centerListL_polyTime' {n d m : α → ℕ} {A : α → List (List ℚ)} {out : α → Output}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hout : ComputableInPolyTime out input (encOption MaxCut.TM.encRP)) :
    ComputableInPolyTime (fun a ↦ centerListL (n a) (d a) (m a) (A a) (out a)) input
      (encList encRat) := by
  unfold centerListL
  polytime

end SparseMean.TM
