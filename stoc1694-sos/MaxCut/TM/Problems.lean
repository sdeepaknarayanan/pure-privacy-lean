module

public import MaxCut.TM.Release
public import MaxCut.TM.PadSolve

@[expose] public section

/-!
# The solver's problems on lists, and the reading of its outputs

* `rawQuadL`, `scoreProblemL`, `decProblemL`: the problems, equal to `scoreProblem` and
  `decProblem` term by term (`scoreProblem_eq`, `decProblem_eq`);
* `coeffQL`, `evalQuadOutL`, `objQL`, `pairTabL`, `tabQuadL`, `loQL`: the reading of a solver
  output (`coeffQ_eq`, `objQ_eq`, `loQ_eq`).

Arrays are flattened: `Z l i j` is entry `j + n i + n² l` of `ZL`, `b i` is entry `i` of `bL`, and
`v l` is entry `l` of `vL`.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SBM1694FiniteWalk PurePrivacy1694.SBM SoS.Solver

namespace MaxCut.TM

open Classical

variable {n k : ℕ}

/-! ### Lists over `Fin n` -/

theorem map_finRange {β : Type*} (n : ℕ) (g : ℕ → β) :
    (List.finRange n).map (fun j : Fin n ↦ g j) = (List.range n).map g := by
  rw [← List.ofFn_eq_map, ofFn_val]

theorem flatMap_finRange {β : Type*} (n : ℕ) (g : ℕ → List β) :
    (List.finRange n).flatMap (fun i : Fin n ↦ g i) = (List.range n).flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, map_finRange]

theorem list_sum_map_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q : ℕ) :
    ((List.range q).map f).sum = ∑ i ∈ Finset.range q, f i := by
  induction q with
  | zero => simp
  | succ q ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_fin_eq_list {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i : Fin n, f i = ((List.range n).map f).sum := by
  rw [list_sum_map_range', Fin.sum_univ_eq_sum_range]

/-! ### Monomials -/

def expPairL (n i j : ℕ) : List ℕ :=
  (List.range n).map fun m ↦ (if m = i then 1 else 0) + (if m = j then 1 else 0)

def expSqL (n i : ℕ) : List ℕ := (List.range n).map fun m ↦ if m = i then 2 else 0

def zerosL (n : ℕ) : List ℕ := (List.range n).map fun _ ↦ 0

theorem ofFn_expPair (i j : Fin n) : List.ofFn (expPair i j) = expPairL n i j := by
  rw [expPairL, ← ofFn_val]
  congr 1
  funext m
  simp [expPair, Fin.ext_iff]

theorem ofFn_expSq (i : Fin n) : List.ofFn (expSq i) = expSqL n i := by
  rw [expSqL, ← ofFn_val]
  congr 1
  funext m
  simp [expSq, Fin.ext_iff]

theorem ofFn_zeros : List.ofFn (fun _ : Fin n ↦ (0 : ℕ)) = zerosL n := by
  rw [zerosL, ← ofFn_val]

/-! ### The problems -/

/-- `∑ᵢⱼ aᵢⱼ xᵢ xⱼ + c`. -/
def rawQuadL (n : ℕ) (a : ℕ → ℕ → ℚ) (c : ℚ) : RawPoly :=
  ((List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ (expPairL n i j, a i j)) ++
    [(zerosL n, c)]

theorem rawQuad_eq (a : Fin n → Fin n → ℚ) (a' : ℕ → ℕ → ℚ) (ha : ∀ i j : Fin n, a i j = a' i j)
    (c : ℚ) : rawQuad a c = rawQuadL n a' c := by
  unfold rawQuad rawQuadL rawTerm
  have h : ∀ i : Fin n, ((List.finRange n).map fun j ↦ (List.ofFn (expPair i j), a i j)) =
      (List.range n).map fun j ↦ (expPairL n i j, a' i j) := by
    intro i
    rw [← map_finRange]
    congr 1
    funext j
    rw [ofFn_expPair, ha]
  rw [ofFn_zeros]
  congr 1
  calc (List.finRange n).flatMap (fun i ↦ (List.finRange n).map fun j ↦
          (List.ofFn (expPair i j), a i j))
      = (List.finRange n).flatMap (fun i : Fin n ↦ (fun i' : ℕ ↦
          (List.range n).map fun j ↦ (expPairL n i' j, a' i' j)) i) := by
        congr 1; funext i; exact h i
    _ = _ := flatMap_finRange n (fun i' ↦ (List.range n).map fun j ↦ (expPairL n i' j, a' i' j))

def rawBallL (n : ℕ) : RawPoly := (zerosL n, (n : ℚ)) :: (List.range n).map fun i ↦ (expSqL n i, -1)

def rawCubeL (n i : ℕ) : RawPoly := [(expSqL n i, 1), (zerosL n, -1)]

theorem rawBall_eq : rawBall n = rawBallL n := by
  unfold rawBall rawBallL rawTerm
  rw [ofFn_zeros, ← map_finRange]
  congr 2
  funext i
  rw [ofFn_expSq]

theorem map_rawCube_eq : (List.finRange n).map rawCube = (List.range n).map (rawCubeL n) := by
  rw [← map_finRange]
  congr 1
  funext i
  unfold rawCube rawCubeL rawTerm
  rw [ofFn_expSq, ofFn_zeros]

/-- `(n, ℓ, ([n - ∑ xᵢ²], [xᵢ² - 1]ᵢ), (q₀, qs))`. -/
def cubeProblemL (n ℓ : ℕ) (q₀ : RawPoly) (qs : List RawPoly) : Problem :=
  (n, ℓ, ([rawBallL n], (List.range n).map (rawCubeL n)), (q₀, qs))

theorem cubeProblem_eq (ℓ : ℕ) (q₀ : RawPoly) (qs : List RawPoly) :
    cubeProblem n ℓ q₀ qs = cubeProblemL n ℓ q₀ qs := by
  unfold cubeProblem cubeProblemL
  rw [rawBall_eq, map_rawCube_eq]

/-- The number of edges, from the adjacency table. -/
def numEdgesL (n : ℕ) (adj : List Bool) : ℕ := ((List.range n).map (degL n adj)).sum / 2

theorem numEdges_eq (G : SimpleGraph (Fin n)) : numEdges G = numEdgesL n (adjTable ⟨n, G⟩) := by
  unfold numEdgesL numEdges
  rw [← sum_fin_eq_list]
  simp_rw [← degree_eq]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [Nat.mul_div_cancel_left _ two_pos]

/-- The coefficients of the cut, `Aᵢⱼ/4`. -/
def cutAL (n : ℕ) (adj : List Bool) (i j : ℕ) : ℚ := (if adj.getD (j + n * i) false then 1 else 0) / 4

/-- The coefficients of `lp (pₗ - vₗ)`. -/
def penAL (n : ℕ) (ZL bL : List ℚ) (lp : ℚ) (l i j : ℕ) : ℚ :=
  lp * ZL.getD (j + n * i + n * n * l) 0 * bL.getD i 0 * bL.getD j 0

theorem cutA_eq (G : SimpleGraph (Fin n)) (i j : Fin n) :
    cutA G i j = cutAL n (adjTable ⟨n, G⟩) i j := by
  unfold cutA cutAL adjQ
  rw [adjTable_getD]
  simp

/-- The data agree with their lists. -/
structure DataEq (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (ZL bL : List ℚ) : Prop where
  hZ : ∀ (l : Fin k) (i j : Fin n), Z l i j = ZL.getD (j + n * i + n * n * l) 0
  hb : ∀ i : Fin n, b i = bL.getD i 0

theorem penA_eq {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ} {ZL bL : List ℚ}
    (h : DataEq Z b ZL bL) (lp : ℚ) (l : Fin k) (i j : Fin n) :
    penA Z b lp l i j = penAL n ZL bL lp l i j := by
  unfold penA penAL
  rw [h.hZ, h.hb, h.hb]

/-- The score problem at the point `vL`. -/
def scoreProblemL (n k : ℕ) (adj : List Bool) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (D : ℕ) :
    Problem :=
  cubeProblemL n D (rawQuadL n (cutAL n adj) (-((numEdgesL n adj : ℚ) / 2)))
    ((List.range k).map fun l ↦ rawQuadL n (penAL n ZL bL lp l) (-(lp * vL.getD l 0)))

theorem scoreProblem_eq (G : SimpleGraph (Fin n)) {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ}
    {ZL bL : List ℚ} (h : DataEq Z b ZL bL) (lp : ℚ) (v : Fin k → ℚ) (vL : List ℚ)
    (hv : ∀ l : Fin k, v l = vL.getD l 0) (D : ℕ) :
    scoreProblem G Z b lp v D = scoreProblemL n k (adjTable ⟨n, G⟩) ZL bL lp vL D := by
  unfold scoreProblem scoreProblemL
  rw [cubeProblem_eq, rawQuad_eq (cutA G) _ (cutA_eq G), cutC, numEdges_eq, ← map_finRange]
  congr 2
  funext l
  rw [rawQuad_eq _ _ (penA_eq h lp l), penC, hv]

/-- The decoder problem. -/
def decProblemL (n k : ℕ) (ZL bL : List ℚ) (vL : List ℚ) (D : ℕ) : Problem :=
  cubeProblemL n D [] ((List.range k).map fun l ↦ rawQuadL n (penAL n ZL bL 1 l) (-(1 * vL.getD l 0)))

theorem decProblem_eq {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ}
    {ZL bL : List ℚ} (h : DataEq Z b ZL bL) (v : Fin k → ℚ) (vL : List ℚ)
    (hv : ∀ l : Fin k, v l = vL.getD l 0) (D : ℕ) :
    decProblem Z b v D = decProblemL n k ZL bL vL D := by
  unfold decProblem decProblemL
  rw [cubeProblem_eq, ← map_finRange]
  congr 2
  funext l
  rw [rawQuad_eq _ _ (penA_eq h 1 l), penC, hv]

/-! ### Reading an output -/

/-- The coefficient of the exponent `α` in `out`. -/
def coeffQL (n : ℕ) (out : RawPoly) (α : List ℕ) : ℚ :=
  ((out.filter fun t ↦ (List.range n).all fun i ↦ t.1.getD i 0 == α.getD i 0).map Prod.snd).sum

theorem coeffQ_eq (out : RawPoly) (α : Fin n → ℕ) (αL : List ℕ) (hα : ∀ i : Fin n, α i = αL.getD i 0) :
    coeffQ n out α = coeffQL n out αL := by
  unfold coeffQ coeffQL
  congr 3
  funext t
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro h i hi
    have := h ⟨i, List.mem_range.1 hi⟩
    rw [hα] at this
    simpa using this
  · intro h i
    have := h i (List.mem_range.2 i.isLt)
    rw [hα]
    simpa using this

theorem getD_ofFn_val {β : Type*} (f : Fin n → β) (d : β) (i : Fin n) : (List.ofFn f).getD i d = f i := by
  simp

theorem getD_expPairL (i j m : Fin n) : (expPairL n i j).getD m 0 = expPair i j m := by
  rw [← ofFn_expPair, getD_ofFn_val]

theorem getD_zerosL (m : Fin n) : (zerosL n).getD m 0 = 0 := by
  rw [← ofFn_zeros, getD_ofFn_val]

/-- `∑ᵢⱼ aᵢⱼ out[xᵢxⱼ] + c out[1]`. -/
def evalQuadOutL (n : ℕ) (out : RawPoly) (a : ℕ → ℕ → ℚ) (c : ℚ) : ℚ :=
  ((List.range n).map fun i ↦ ((List.range n).map fun j ↦ a i j * coeffQL n out (expPairL n i j)).sum).sum +
    c * coeffQL n out (zerosL n)

theorem evalQuadOut_eq (out : RawPoly) (a : Fin n → Fin n → ℚ) (a' : ℕ → ℕ → ℚ)
    (ha : ∀ i j : Fin n, a i j = a' i j) (c : ℚ) :
    evalQuadOut n out a c = evalQuadOutL n out a' c := by
  unfold evalQuadOut evalQuadOutL
  rw [coeffQ_eq out _ (zerosL n) fun m ↦ (getD_zerosL m).symm]
  congr 1
  rw [← sum_fin_eq_list n (fun i ↦ ((List.range n).map fun j ↦ a' i j * coeffQL n out (expPairL n i j)).sum)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_fin_eq_list n (fun j ↦ a' i j * coeffQL n out (expPairL n i j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ha, coeffQ_eq out _ (expPairL n i j) fun m ↦ (getD_expPairL i j m).symm]

/-- The solver's objective value. -/
def objQL (n k : ℕ) (adj : List Bool) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (out : RawPoly) : ℚ :=
  evalQuadOutL n out (cutAL n adj) (-((numEdgesL n adj : ℚ) / 2)) +
    ((List.range k).map fun l ↦ evalQuadOutL n out (penAL n ZL bL lp l) (-(lp * vL.getD l 0)) ^ 2).sum

theorem objQ_eq (G : SimpleGraph (Fin n)) {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ}
    {ZL bL : List ℚ} (h : DataEq Z b ZL bL) (lp : ℚ) (v : Fin k → ℚ) (vL : List ℚ)
    (hv : ∀ l : Fin k, v l = vL.getD l 0) (out : RawPoly) :
    objQ G Z b lp v out = objQL n k (adjTable ⟨n, G⟩) ZL bL lp vL out := by
  unfold objQ objQL
  rw [evalQuadOut_eq out _ _ (cutA_eq G), cutC, numEdges_eq, ← sum_fin_eq_list k
    (fun l ↦ evalQuadOutL n out (penAL n ZL bL lp l) (-(lp * vL.getD l 0)) ^ 2)]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [evalQuadOut_eq out _ _ (penA_eq h lp l), penC, hv]

/-- `T(1)` for the repaired table of `out`. -/
def emptyTabL (n : ℕ) (θ : ℚ) (out : RawPoly) : ℚ := (1 - θ) * coeffQL n out (zerosL n) + θ

/-- `T(xᵢxⱼ)` for the repaired table of `out`, in degree `D`. -/
def pairTabL (n D : ℕ) (θ : ℚ) (out : RawPoly) (i j : ℕ) : ℚ :=
  if i = j then emptyTabL n θ out else (1 - θ) * (if 2 ≤ D then coeffQL n out (expPairL n i j) else 0)

theorem repTab_empty_eq (D : ℕ) (θ : ℚ) (out : RawPoly) :
    repTab θ (outTab n D out) ∅ = emptyTabL n θ out := by
  unfold repTab outTab emptyTabL
  rw [coeffQ_eq out _ (zerosL n) fun m ↦ by rw [getD_zerosL]; simp]
  simp

theorem repTab_pair_eq (D : ℕ) (θ : ℚ) (out : RawPoly) (i j : Fin n) :
    repTab θ (outTab n D out) (symmDiff {i} {j}) = pairTabL n D θ out i j := by
  unfold pairTabL
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, symmDiff_self, Finset.bot_eq_empty, repTab_empty_eq]
  · have hv : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    rw [if_neg hv]
    have hS : symmDiff ({i} : Finset (Fin n)) {j} = {i, j} := by
      rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton.2 hij)]
      rfl
    have hne : ({i, j} : Finset (Fin n)) ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨i, by simp⟩
    rw [hS]
    unfold repTab outTab
    rw [Finset.card_pair hij, if_neg hne]
    by_cases hD : 2 ≤ D
    · rw [if_pos hD, if_pos hD, coeffQ_eq out _ (expPairL n i j) fun m ↦ ?_]
      · ring
      · rw [getD_expPairL]
        unfold expPair
        by_cases hm : m = i
        · subst hm; simp [hij]
        · by_cases hm' : m = j
          · subst hm'; simp [hm]
          · simp [hm, hm']
    · rw [if_neg hD, if_neg hD]
      ring

/-- `∑ᵢⱼ aᵢⱼ T(xᵢxⱼ) + c T(1)` for the repaired table of `out`. -/
def tabQuadL (n D : ℕ) (θ : ℚ) (out : RawPoly) (a : ℕ → ℕ → ℚ) (c : ℚ) : ℚ :=
  ((List.range n).map fun i ↦ ((List.range n).map fun j ↦ a i j * pairTabL n D θ out i j).sum).sum +
    c * emptyTabL n θ out

theorem tabQuad_eq (D : ℕ) (θ : ℚ) (out : RawPoly) (a : Fin n → Fin n → ℚ) (a' : ℕ → ℕ → ℚ)
    (ha : ∀ i j : Fin n, a i j = a' i j) (c : ℚ) :
    tabQuad (repTab θ (outTab n D out)) a c = tabQuadL n D θ out a' c := by
  unfold tabQuad tabQuadL
  rw [repTab_empty_eq]
  congr 1
  rw [← sum_fin_eq_list n (fun i ↦ ((List.range n).map fun j ↦ a' i j * pairTabL n D θ out i j).sum)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sum_fin_eq_list n (fun j ↦ a' i j * pairTabL n D θ out i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ha, repTab_pair_eq]

/-- The lower endpoint: the score term of the repaired table. -/
def loQL (n k : ℕ) (adj : List Bool) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (D : ℕ)
    (out : RawPoly) (θ : ℚ) : ℚ :=
  -(tabQuadL n D θ out (cutAL n adj) (-((numEdgesL n adj : ℚ) / 2)) +
    ((List.range k).map fun l ↦ tabQuadL n D θ out (penAL n ZL bL lp l) (-(lp * vL.getD l 0)) ^ 2).sum)

theorem loQ_eq (G : SimpleGraph (Fin n)) {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ}
    {ZL bL : List ℚ} (h : DataEq Z b ZL bL) (lp : ℚ) (v : Fin k → ℚ) (vL : List ℚ)
    (hv : ∀ l : Fin k, v l = vL.getD l 0) (D : ℕ) (out : RawPoly) (θ : ℚ) :
    loQ G Z b lp v D out θ = loQL n k (adjTable ⟨n, G⟩) ZL bL lp vL D out θ := by
  unfold loQ loQL
  rw [tabQuad_eq D θ out _ _ (cutA_eq G), cutC, numEdges_eq, ← sum_fin_eq_list k
    (fun l ↦ tabQuadL n D θ out (penAL n ZL bL lp l) (-(lp * vL.getD l 0)) ^ 2)]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tabQuad_eq D θ out _ _ (penA_eq h lp l), penC, hv]

/-- The certified endpoints at the point `uL`, from one call of `sv` with pad `N`. -/
def enclL (sv : ℕ × Input → Output) (N n k : ℕ) (adj : List Bool) (ZL bL : List ℚ) (lp : ℚ) (D : ℕ)
    (η γ θ : ℚ) (uL : List ℚ) : ℚ × ℚ :=
  match sv (N, (scoreProblemL n k adj ZL bL lp uL D, η, γ)) with
  | some out => (loQL n k adj ZL bL lp uL D out θ, -objQL n k adj ZL bL lp uL out + γ)
  | none => (0, 0)

theorem encl_eq (solve : Input → Output) (sv : ℕ × Input → Output) (N : ℕ)
    (G : SimpleGraph (Fin n)) {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ}
    {ZL bL : List ℚ} (h : DataEq Z b ZL bL) (lp : ℚ) (D : ℕ) (η γ θ : ℚ) (u : Fin k → ℚ)
    (uL : List ℚ) (hu : ∀ l : Fin k, u l = uL.getD l 0)
    (hsv : sv (N, (scoreProblem G Z b lp u D, η, γ)) = solve (scoreProblem G Z b lp u D, η, γ)) :
    encl solve G Z b lp D η γ θ u = enclL sv N n k (adjTable ⟨n, G⟩) ZL bL lp D η γ θ uL := by
  unfold encl enclL
  rw [← hsv, scoreProblem_eq G h lp u uL hu D]
  rcases sv (N, (scoreProblemL n k (adjTable ⟨n, G⟩) ZL bL lp uL D, η, γ)) with _ | out
  · rfl
  · show (loQ G Z b lp u D out θ, hiQ G Z b lp u out γ) = _
    rw [loQ_eq G h lp u uL hu, hiQ, objQ_eq G h lp u uL hu]

end MaxCut.TM
