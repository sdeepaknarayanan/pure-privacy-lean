module

public import MaxCut.TM.ProblemsCert

@[expose] public section

/-!
# Stage 3 on lists: the certified grid walk

A vertex `v : Vertex k M` is the list `vtxL v` of its coordinates. The data of the walk are a tuple
`w : WP` (pad, sizes, graph, sketch data, solver accuracies, grid). `enclW`, `walkLowerW`,
`walkStepW` and `walkW` are the list versions of `encl`, `walkLower`, one step, and the run
(`walkLower_eq`, `walkStep_eq`, `walk_eq`).
-/

set_option autoImplicit false

open Turing.MultiTapeTM SBM1694FiniteWalk PurePrivacy1694.SBM PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid SoS.Solver

namespace MaxCut.TM

open Classical

/-! ### Vertices -/

variable {k M : ℕ}

/-- The coordinates of a vertex. -/
def vtxL (v : Vertex k M) : List ℕ := List.ofFn fun l ↦ (v l : ℕ)

theorem getD_vtxL (v : Vertex k M) (l : Fin k) : (vtxL v).getD l 0 = v l := by
  simp [vtxL]

/-- The neighbour in direction `i`. -/
def nextL (k M : ℕ) (vL : List ℕ) (i : ℕ) : List ℕ :=
  (List.range k).map fun l ↦
    if l = i / 2 then
      (if i % 2 = 1 then (if vL.getD l 0 + 1 < M + 1 then vL.getD l 0 + 1 else vL.getD l 0)
        else (if 0 < vL.getD l 0 then vL.getD l 0 - 1 else vL.getD l 0))
    else vL.getD l 0

theorem directionNext_val (v : Vertex k M) (i : Fin (2 * k)) (l : Fin k) :
    ((directionNext v i l : Fin (M + 1)) : ℕ) =
      if (l : ℕ) = i / 2 then
        (if (i : ℕ) % 2 = 1 then (if (v l : ℕ) + 1 < M + 1 then (v l : ℕ) + 1 else (v l : ℕ))
          else (if 0 < (v l : ℕ) then (v l : ℕ) - 1 else (v l : ℕ)))
      else (v l : ℕ) := by
  set c : Fin k := ⟨i / 2, by have := i.isLt; omega⟩ with hcdef
  have hdir : direction i = (c, decide ((i : ℕ) % 2 = 1)) := rfl
  unfold directionNext
  rw [hdir]
  unfold next
  by_cases hl : l = c
  · subst hl
    rw [if_pos rfl]
    by_cases hi : (i : ℕ) % 2 = 1
    · simp only [hi, decide_true, if_true]
      split_ifs with h <;> simp
    · simp only [hi, decide_false, Bool.false_eq_true, if_false]
      split_ifs with h <;> simp
  · have hl' : (l : ℕ) ≠ i / 2 := fun h ↦ hl (Fin.ext h)
    rw [if_neg hl']
    split_ifs <;> simp [Function.update_of_ne hl]

theorem directionNext_eq (v : Vertex k M) (i : Fin (2 * k)) :
    vtxL (directionNext v i) = nextL k M (vtxL v) i := by
  rw [vtxL, nextL, ← ofFn_val]
  congr 1
  funext l
  rw [directionNext_val, getD_vtxL]

/-- Whether the move in direction `i` stays in the grid. -/
def adjNextL (M : ℕ) (vL : List ℕ) (i : ℕ) : Bool :=
  if i % 2 = 1 then decide (vL.getD (i / 2) 0 + 1 < M + 1) else decide (0 < vL.getD (i / 2) 0)

theorem adjacent_directionNext_iff (v : Vertex k M) (i : Fin (2 * k)) :
    Adjacent v (directionNext v i) ↔ adjNextL M (vtxL v) i = true := by
  set c : Fin k := ⟨i / 2, by have := i.isLt; omega⟩
  have hc : (vtxL v).getD (i / 2) 0 = v c := getD_vtxL v c
  have hother : ∀ l, l ≠ c → directionNext v i l = v l := by
    intro l hl
    apply Fin.ext
    rw [directionNext_val, if_neg (fun h ↦ hl (Fin.ext h))]
  unfold adjNextL
  rw [hc]
  by_cases hi : (i : ℕ) % 2 = 1
  · rw [if_pos hi, decide_eq_true_iff]
    constructor
    · intro h
      by_contra hlt
      have : directionNext v i = v := by
        funext l
        apply Fin.ext
        rw [directionNext_val]
        by_cases h1 : (l : ℕ) = i / 2
        · have hl : l = c := Fin.ext h1
          subst hl
          simp [hi, hlt]
        · simp [h1]
      rw [this] at h
      exact adjacent_irrefl v h
    · intro hlt
      refine ⟨c, Or.inl ?_, fun l hl ↦ (hother l hl).symm⟩
      rw [directionNext_val, if_pos rfl, if_pos hi, if_pos hlt]
  · rw [if_neg hi, decide_eq_true_iff]
    constructor
    · intro h
      by_contra hlt
      have : directionNext v i = v := by
        funext l
        apply Fin.ext
        rw [directionNext_val]
        by_cases h1 : (l : ℕ) = i / 2
        · have hl : l = c := Fin.ext h1
          subst hl
          simp [hi, hlt]
        · simp [h1]
      rw [this] at h
      exact adjacent_irrefl v h
    · intro hlt
      refine ⟨c, Or.inr ?_, fun l hl ↦ (hother l hl).symm⟩
      rw [directionNext_val, if_pos rfl, if_neg hi, if_pos hlt]
      omega

/-- The number of coordinates at either end of the mesh. -/
def bcL (M : ℕ) (vL : List ℕ) : ℕ := (vL.filter fun x ↦ decide (x = 0) || decide (x = M)).length

theorem boundaryCount_eq (v : Vertex k M) : boundaryCount v = bcL M (vtxL v) := by
  unfold boundaryCount bcL vtxL
  rw [length_filter_eq_sum, List.map_ofFn, List.sum_ofFn, Finset.card_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

/-- The grid point `-R + vₗ (2R/M)`. -/
def pointQL (R : ℚ) (M : ℕ) (vL : List ℕ) : List ℚ := vL.map fun x : ℕ ↦ -R + (x : ℚ) * (2 * R / M)

theorem pointQ_eq (R : ℚ) (v : Vertex k M) (l : Fin k) :
    pointQ R v l = (pointQL R M (vtxL v)).getD l 0 := by
  have hl : (l : ℕ) < (pointQL R M (vtxL v)).length := by simp [pointQL, vtxL]
  rw [List.getD_eq_getElem _ _ hl]
  simp only [pointQL, vtxL, List.getElem_map, List.getElem_ofFn]
  rfl

/-! ### The data of the walk -/

/-- `((N, n, k), (adj, ZL, bL), (lp, D), (η, γ, θ), (R, M, lam, Nt))`. -/
abbrev WP := (ℕ × ℕ × ℕ) × (List Bool × List ℚ × List ℚ) × (ℚ × ℕ) × (ℚ × ℚ × ℚ) × (ℚ × ℕ × ℚ × ℕ)

abbrev encWP : WP ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encPair encBits (encPair (encList encRat) (encList encRat)))
      (encPair (encPair encRat encUnary)
        (encPair (encPair encRat (encPair encRat encRat))
          (encPair encRat (encPair encUnary (encPair encRat encUnary))))))

/-- The certified endpoints at `uL`. -/
def enclW (sv : ℕ × Input → Output) (w : WP) (uL : List ℚ) : ℚ × ℚ :=
  enclL sv w.1.1 w.1.2.1 w.1.2.2 w.2.1.1 w.2.1.2.1 w.2.1.2.2 w.2.2.1.1 w.2.2.1.2 w.2.2.2.1.1
    w.2.2.2.1.2.1 w.2.2.2.1.2.2 uL

/-- The certified transition table at `vL`. -/
def walkLowerW (sv : ℕ × Input → Output) (w : WP) (vL : List ℕ) : List ℚ :=
  (List.range (2 * w.1.2.2)).map fun i ↦
    if adjNextL w.2.2.2.2.2.1 vL i then
      1 / (4 * (w.1.2.2 : ℚ)) * min 1 (max 0 (expLo w.2.2.2.2.2.2.2 (clamp1 (w.2.2.2.2.2.2.1 *
        ((enclW sv w (pointQL w.2.2.2.2.1 w.2.2.2.2.2.1 (nextL w.1.2.2 w.2.2.2.2.2.1 vL i))).1 -
          (enclW sv w (pointQL w.2.2.2.2.1 w.2.2.2.2.2.1 vL)).2)))) *
        ((2 : ℚ) ^ bcL w.2.2.2.2.2.1 vL / 2 ^ bcL w.2.2.2.2.2.1 (nextL w.1.2.2 w.2.2.2.2.2.1 vL i)))
    else 0

/-- One step of the walk, from a block of `q` coins. -/
def walkStepW (sv : ℕ × Input → Output) (w : WP) (q : ℕ) (vL : List ℕ) (l : List Bool) : List ℕ :=
  if pickIdx q (walkLowerW sv w vL) l < 2 * w.1.2.2 then
    nextL w.1.2.2 w.2.2.2.2.2.1 vL (pickIdx q (walkLowerW sv w vL) l)
  else vL

/-- The walk: `T` steps of `q` coins each, from the corner. -/
def walkW (sv : ℕ × Input → Output) (w : WP) (q T : ℕ) (l : List Bool) : List ℕ :=
  (List.range T).foldl (fun vL i ↦ walkStepW sv w q vL (l.drop (q * i))) (List.replicate w.1.2.2 0)

/-! ### Agreement with the algorithm -/

section Agree

variable {n : ℕ} (solve : Input → Output) (sv : ℕ × Input → Output) (N : ℕ)
  (G : SimpleGraph (Fin n)) {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ} {ZL bL : List ℚ}
  (lp : ℚ) (D : ℕ) (η γ θ R lam : ℚ) (Nt : ℕ)

/-- The walk data, for the given parameters. -/
def wpOf (adj : List Bool) (ZL bL : List ℚ) : WP :=
  ((N, n, k), (adj, ZL, bL), (lp, D), (η, γ, θ), (R, M, lam, Nt))

theorem walkLower_eq (h : DataEq Z b ZL bL)
    (hsv : ∀ v' : Vertex k M, sv (N, (scoreProblem G Z b lp (pointQ R v') D, η, γ)) =
      solve (scoreProblem G Z b lp (pointQ R v') D, η, γ))
    (v : Vertex k M) :
    List.ofFn (walkTab solve G Z b lp D η γ θ R lam Nt v) =
      walkLowerW sv (wpOf (k := k) (M := M) N lp D η γ θ R lam Nt (n := n) (adjTable ⟨n, G⟩) ZL bL) (vtxL v) := by
  rw [walkLowerW, ← ofFn_val]
  congr 1
  funext i
  simp only [walkTab, walkLower]
  dsimp only [wpOf]
  by_cases hadj : Adjacent v (directionNext v i)
  · have h2 := (adjacent_directionNext_iff v i).1 hadj
    rw [if_pos hadj]
    simp only [h2, if_true]
    have e1 : encl solve G Z b lp D η γ θ (pointQ R (directionNext v i)) =
        enclW sv ((N, n, k), (adjTable ⟨n, G⟩, ZL, bL), (lp, D), (η, γ, θ), (R, M, lam, Nt))
          (pointQL R M (nextL k M (vtxL v) i)) := by
      rw [← directionNext_eq]
      exact encl_eq solve sv N G h lp D η γ θ _ _ (pointQ_eq R _) (hsv _)
    have e2 : encl solve G Z b lp D η γ θ (pointQ R v) =
        enclW sv ((N, n, k), (adjTable ⟨n, G⟩, ZL, bL), (lp, D), (η, γ, θ), (R, M, lam, Nt))
          (pointQL R M (vtxL v)) :=
      encl_eq solve sv N G h lp D η γ θ _ _ (pointQ_eq R _) (hsv _)
    rw [e1, e2, boundaryCount_eq, boundaryCount_eq, directionNext_eq]
  · have h2 : adjNextL M (vtxL v) i = false := by
      rw [← Bool.not_eq_true]; exact fun h' ↦ hadj ((adjacent_directionNext_iff v i).2 h')
    rw [if_neg hadj]
    simp only [h2, Bool.false_eq_true, if_false]

theorem walkStep_eq (h : DataEq Z b ZL bL)
    (hsv : ∀ v' : Vertex k M, sv (N, (scoreProblem G Z b lp (pointQ R v') D, η, γ)) =
      solve (scoreProblem G Z b lp (pointQ R v') D, η, γ))
    (q : ℕ) (v : Vertex k M) (l : List Bool) :
    vtxL (roundedNeighborStep (q := q) (walkTab solve G Z b lp D η γ θ R lam Nt) directionNext v
        (blockOf q l)) =
      walkStepW sv (wpOf (k := k) (M := M) N lp D η γ θ R lam Nt (n := n) (adjTable ⟨n, G⟩) ZL bL) q
        (vtxL v) l := by
  have hlow := walkLower_eq solve sv N G lp D η γ θ R lam Nt h hsv v
  have hj : selectTicket (transitionCounts q (walkTab solve G Z b lp D η γ θ R lam Nt v))
      (blockEquivFin q (blockOf q l)).val =
      pickIdx q (walkLowerW sv (wpOf (k := k) (M := M) N lp D η γ θ R lam Nt (n := n)
        (adjTable ⟨n, G⟩) ZL bL) (vtxL v)) l := by
    rw [pickIdx, selectF_eq, bitsVal_eq, countsL_eq, hlow]
  show vtxL (neighborDecode directionNext v (optionIndex (2 * k)
    (selectTicket (transitionCounts q (walkTab solve G Z b lp D η γ θ R lam Nt v))
      (blockEquivFin q (blockOf q l)).val))) = _
  rw [hj]
  unfold walkStepW optionIndex
  dsimp only [wpOf]
  by_cases hlt : pickIdx q (walkLowerW sv ((N, n, k), (adjTable ⟨n, G⟩, ZL, bL), (lp, D), (η, γ, θ),
      R, M, lam, Nt) (vtxL v)) l < 2 * k
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, neighborDecode]
    exact directionNext_eq v _
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, neighborDecode]

end Agree

theorem blockOf_take (q : ℕ) (l : List Bool) : blockOf q (l.take q) = blockOf q l := by
  funext j
  simp only [blockOf, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos j.isLt]

theorem run_eq {q : ℕ} (step : Vertex k M → BitBlock q → Vertex k M)
    (stepL : List ℕ → List Bool → List ℕ)
    (hstep : ∀ v l, vtxL (step v (blockOf q l)) = stepL (vtxL v) l) (T : ℕ) (v : Vertex k M)
    (l : List Bool) :
    vtxL (run step v (toBlocks q T l)) =
      (List.range T).foldl (fun vL i ↦ stepL vL (l.drop (q * i))) (vtxL v) := by
  induction T generalizing v l with
  | zero => rfl
  | succ T ih =>
    rw [toBlocks, run, ih, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, blockOf_take,
      hstep]
    simp only [Nat.mul_zero, List.drop_zero, List.drop_drop]
    congr 1
    funext vL i
    congr 2
    rw [Nat.mul_succ, Nat.add_comm]

theorem vtxL_startV : vtxL (startV k M) = List.replicate k 0 := by
  simp [vtxL, startV, List.ofFn_const]

/-- **The walk on lists.** -/
theorem walk_eq {n : ℕ} (solve : Input → Output) (sv : ℕ × Input → Output) (N : ℕ) (P : Par)
    (G : SimpleGraph (Fin n)) {Z : Fin P.k → Fin n → Fin n → ℚ} {b : Fin n → ℚ} {ZL bL : List ℚ}
    (h : DataEq Z b ZL bL)
    (hsv : ∀ v' : Vertex P.k P.M, sv (N, (scoreProblem G Z b P.lp (pointQ P.R v') P.D, P.η₁, P.γ₁)) =
      solve (scoreProblem G Z b P.lp (pointQ P.R v') P.D, P.η₁, P.γ₁))
    (l : List Bool) :
    vtxL (stage3 solve P G Z b l) =
      walkW sv (wpOf (k := P.k) (M := P.M) N P.lp P.D P.η₁ P.γ₁ P.θ₁ P.R P.lam P.N (n := n)
        (adjTable ⟨n, G⟩) ZL bL) P.walkBits P.walkSteps l := by
  unfold stage3 walkW
  rw [run_eq _ _ (walkStep_eq solve sv N G P.lp P.D P.η₁ P.γ₁ P.θ₁ P.R P.lam P.N h hsv P.walkBits),
    vtxL_startV]
  rfl

end MaxCut.TM
