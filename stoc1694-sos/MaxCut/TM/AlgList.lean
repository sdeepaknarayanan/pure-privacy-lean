module

public import MaxCut.TM.Round
public import MaxCut.CutValue

@[expose] public section

/-!
# The algorithm on lists

`algL sv N P cap T2 n adj l` runs the six stages of `algCore` on lists, calling `sv (N, ·)` for the
solver, with rounding depths capped at `cap` and `T2 = 2^t`. `algL_eq`: it is `algCore` whenever
`sv (N, ·)` agrees with the solver on the problems the algorithm can meet and the cap is at least
`2^t`.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SBM1694FiniteWalk PurePrivacy1694.SBM SoS.Solver PurePrivacy1694.SBMPartial.Grid

namespace MaxCut.TM

open Classical

variable {n : ℕ}

/-! ### Seeds and the attempts' coins -/

/-- `bᵢ² / ∑ bⱼ²`. -/
def seedQL (bL : List ℚ) : List ℚ := bL.map fun x ↦ x ^ 2 / (bL.map fun y ↦ y ^ 2).sum

theorem seedQ_eq (b : Fin n → ℚ) : List.ofFn (seedQ b) = seedQL (List.ofFn b) := by
  rw [seedQL, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The coins of attempt `j`. -/
def blockL (A : ℕ) (l : List Bool) (j : ℕ) : List Bool := (List.range A).map fun i ↦ l.getD (i + A * j) false

theorem ofFn_vblocks (m A : ℕ) (l : List Bool) (j : Fin m) :
    List.ofFn (vblocks m A l j) = blockL A l j := by
  rw [blockL, ← ofFn_val]
  rfl

/-! ### Cut sizes and the selection -/

/-- The number of crossing edges. -/
def cutSizeL (n : ℕ) (adj : List Bool) (xL : List Bool) : ℕ :=
  ((List.range n).map fun i ↦ ((List.range n).map fun j ↦
    if adj.getD (j + n * i) false && (xL.getD i false != xL.getD j false) then 1 else 0).sum).sum / 2

theorem cutSize_eq_list (G : SimpleGraph (Fin n)) (x : Fin n → Bool) :
    cutSize G x = cutSizeL n (adjTable ⟨n, G⟩) (List.ofFn x) := by
  have key := cutSize_eq G x
  have hsum : (((List.range n).map fun i ↦ ((List.range n).map fun j ↦
      if (adjTable ⟨n, G⟩).getD (j + n * i) false && ((List.ofFn x).getD i false != (List.ofFn x).getD j false)
        then 1 else 0).sum).sum : ℕ) = ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then 1 else 0 := by
    rw [← sum_fin_eq_list]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sum_fin_eq_list]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjTable_getD, getD_ofFn_val, getD_ofFn_val]
    by_cases h1 : G.Adj i j <;> by_cases h2 : x i = x j <;> simp [h1, h2]
  have hR : ((∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then 1 else 0 : ℕ) : ℝ) =
      ∑ i, ∑ j, adjM G i j * ((1 - side (x i) * side (x j)) / 2) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    unfold adjM
    by_cases h1 : G.Adj i j <;> cases hxi : x i <;> cases hxj : x j <;> simp [h1, side] <;> norm_num
  have hsplit : ∑ i, ∑ j, adjM G i j * ((1 - side (x i) * side (x j)) / 2) =
      (∑ i, ∑ j, adjM G i j * 1 - ∑ i, ∑ j, adjM G i j * (side (x i) * side (x j))) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [sum_adjM_one] at hsplit
  have h2 : ((∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then 1 else 0 : ℕ) : ℝ) =
      2 * cutSize G x := by
    rw [hR, hsplit, key]; ring
  have h3 : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then 1 else 0 : ℕ) = 2 * cutSize G x := by
    exact_mod_cast h2
  unfold cutSizeL
  rw [hsum, h3]
  omega

/-- The selector's probabilities `β^{cⱼ} / ∑ β^{c}`. -/
def selProbL (β : ℚ) (cs : List ℕ) : List ℚ :=
  cs.map fun c ↦ β ^ c / (cs.map fun c' ↦ β ^ c').sum

theorem selProb_eq {J : ℕ} (β : ℚ) (cuts : Fin J → Fin n → Bool) (G : SimpleGraph (Fin n)) :
    List.ofFn (selProb β cuts G) =
      selProbL β ((List.ofFn fun j ↦ List.ofFn (cuts j)).map (cutSizeL n (adjTable ⟨n, G⟩))) := by
  simp only [selProbL, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  unfold selProb selWt
  congr 1
  funext j
  rw [cutSize_eq_list]
  congr 1
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [cutSize_eq_list]

/-! ### The algorithm -/

/-- The six stages on lists. -/
def algL (sv : ℕ × Input → Output) (N : ℕ) (P : Par) (cap T2 n : ℕ) (adj l : List Bool) : List Bool :=
  let zL := relL n P.qR P.βR adj (l.take (P.c₁ n))
  let bL := weightsL (3 * n ^ 2 * P.w) zL
  let l₂ := l.drop (P.c₁ n)
  let ZL := signsL P.s P.k n (l₂.take (P.c₂ n))
  let l₃ := l₂.drop (P.c₂ n)
  let w : WP := ((N, n, P.k), (adj, ZL, bL), (P.lp, P.D), (P.η₁, P.γ₁, P.θ₁), (P.R, P.M, P.lam, P.N))
  let vL := walkW sv w P.walkBits P.walkSteps (l₃.take P.c₃)
  let l₄ := l₃.drop P.c₃
  let dout := sv (N, (decProblemL n P.k ZL bL (pointQL P.R P.M vL) P.D, P.η₂, P.γ₂))
  let cutsL := (List.range (P.J + 1)).map fun j ↦ attemptL n P.qr P.t T2 cap (seedQL bL) P.D P.θ₂ dout
    (blockL (P.t + (2 * T2 * P.qr + n * P.qr)) (l₄.take (P.c₅ n)) j)
  cutsL.getD (catDrawL (P.J + 1) P.qS (selProbL P.βS (cutsL.map (cutSizeL n adj))) (l₄.drop (P.c₅ n))) []

/-- The solver calls of the algorithm agree with `solve`. -/
def SolverAgrees (solve : Input → Output) (sv : ℕ × Input → Output) (N : ℕ) (P : Par)
    (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (ξ : Fin P.k → Fin n → Fin n → Bool) (z : Fin n → Fin n) (v : Vertex P.k P.M),
    sv (N, (scoreProblem G (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) P.lp (pointQ P.R v) P.D,
      P.η₁, P.γ₁)) =
      solve (scoreProblem G (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) P.lp (pointQ P.R v) P.D,
        P.η₁, P.γ₁) ∧
    sv (N, (decProblem (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) (pointQ P.R v) P.D, P.η₂, P.γ₂)) =
      solve (decProblem (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) (pointQ P.R v) P.D, P.η₂, P.γ₂)

/-- **The algorithm on lists is `algCore`.** -/
theorem algL_eq (solve : Input → Output) (sv : ℕ × Input → Output) (N : ℕ) (P : Par) (hn : 0 < n)
    (G : SimpleGraph (Fin n)) (hsv : SolverAgrees solve sv N P G) (cap : ℕ) (hcap : 2 ^ P.t ≤ cap)
    (l : List Bool) :
    algCore solve P hn G l = algL sv N P cap (2 ^ P.t) n (adjTable ⟨n, G⟩) l := by
  set ξ := signsOf P.k n ((l.drop (P.c₁ n)).take (P.c₂ n))
  set z := relDraw hn P.qR P.βR G (vblocks n P.qR (l.take (P.c₁ n)))
  set b := weightsOf (3 * n ^ 2 * P.w) z
  set Z := signZ P.s ξ
  set l₃ := (l.drop (P.c₁ n)).drop (P.c₂ n)
  set ZL := signsL P.s P.k n ((l.drop (P.c₁ n)).take (P.c₂ n))
  set bL := weightsL (3 * n ^ 2 * P.w) (relL n P.qR P.βR (adjTable ⟨n, G⟩) (l.take (P.c₁ n)))
  have hbL : List.ofFn b = bL := by
    rw [weightsOf_eq, relDraw_eq]
  have hD : DataEq Z b ZL bL :=
    ⟨fun a i j ↦ signZ_eq P.s _ a i j, fun i ↦ by rw [← hbL, getD_ofFn_val]⟩
  set v := stage3 solve P G Z b (l₃.take P.c₃)
  have hv : vtxL v = walkW sv ((N, n, P.k), (adjTable ⟨n, G⟩, ZL, bL), (P.lp, P.D), (P.η₁, P.γ₁, P.θ₁),
      (P.R, P.M, P.lam, P.N)) P.walkBits P.walkSteps (l₃.take P.c₃) :=
    walk_eq solve sv N P G hD (fun v' ↦ (hsv ξ z v').1) _
  set dout := sv (N, (decProblemL n P.k ZL bL (pointQL P.R P.M (vtxL v)) P.D, P.η₂, P.γ₂))
  have hT₀ : decTab solve P Z b v = T0of n P.D P.θ₂ dout := by
    rw [decTab_eq, ← (hsv ξ z v).2, decProblem_eq hD _ _ (pointQ_eq P.R v)]
  set l₄ := l₃.drop P.c₃
  have hcuts : ∀ j : Fin (P.J + 1), List.ofFn (stage5 hn P (decTab solve P Z b v) b (l₄.take (P.c₅ n)) j) =
      attemptL n P.qr P.t (2 ^ P.t) cap (seedQL bL) P.D P.θ₂ dout
        (blockL (P.t + (2 * 2 ^ P.t * P.qr + n * P.qr)) (l₄.take (P.c₅ n)) j) := by
    intro j
    rw [hT₀, stage5, attempt_eq hn _ _ _ _ _ _ _ cap, ← hbL, ← seedQ_eq, ofFn_vblocks]
    · rfl
    · refine le_trans (le_of_lt ?_) hcap
      rw [bitsVal_eq]; exact (blockEquivFin _ _).isLt
  set cuts := stage5 hn P (decTab solve P Z b v) b (l₄.take (P.c₅ n))
  have hcutsL : (List.range (P.J + 1)).map (fun j ↦ attemptL n P.qr P.t (2 ^ P.t) cap (seedQL bL) P.D
      P.θ₂ dout (blockL (P.t + (2 * 2 ^ P.t * P.qr + n * P.qr)) (l₄.take (P.c₅ n)) j)) =
      List.ofFn fun j ↦ List.ofFn (cuts j) := by
    rw [← ofFn_val]
    congr 1
    funext j
    rw [hcuts]
  show stage6 P G cuts (l₄.drop (P.c₅ n)) = _
  unfold algL
  simp only
  rw [← hv, hcutsL, stage6, ← selProb_eq, ← catDraw_eq, getD_ofFn_val]

end MaxCut.TM
