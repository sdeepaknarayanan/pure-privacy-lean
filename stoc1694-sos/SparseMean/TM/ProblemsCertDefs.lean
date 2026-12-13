import SparseMean.TM.ProblemsCertRaw

/-!
# The problem generators on lists

`defProblem`, `profProblem` (`TM/Problem.lean`) and `bpProblem` (`TM/DecodeProblem.lean`) take
their data as functions on `Fin`, and enumerate with `List.finRange`. This file restates them with
`List.range`, the matrices as row lists (`matQ`), and the vectors as lists (`getD`), and proves
that the restatements are equal to the originals:

* `ineqR_eq`, `eqR_eq` (with `dkR_eq`), `sqR_eq`, `mkProblem_eq`, `defProblem_eq`,
  `profProblem_eq`;
* `bpIneqs_eq`, `bpProblem_eq`;
* `decodeOut_eq`: `decodeOut` is `decodeOutL` (a list of `d` rationals) read with `getD`.

The monomial lists `monsL (d + d) t` used by the DKKPP22 encoding are named `monsA`, `mons2`,
`monsQ`, `mons4` (for `t = 4 - deg aₗ`, `2`, `(4 - deg g)/2`, `4`), so that their certificates
can be stated with a fixed `t`.
-/

open SoS.Solver

namespace SparseMean.TM

/-! ### Enumerations -/

theorem map_finRange_of {β : Type} {n : ℕ} {f : Fin n → β} {g : ℕ → β}
    (h : ∀ i : Fin n, f i = g i) : (List.finRange n).map f = (List.range n).map g := by
  rw [← MaxCut.TM.map_finRange]
  congr 1
  funext i
  exact h i

theorem flatMap_finRange_of {β : Type} {n : ℕ} {f : Fin n → List β} {g : ℕ → List β}
    (h : ∀ i : Fin n, f i = g i) : (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [← MaxCut.TM.flatMap_finRange]
  congr 1
  funext i
  exact h i

theorem append_congr {β : Type} {a b c e : List β} (h1 : a = b) (h2 : c = e) : a ++ c = b ++ e := by
  rw [h1, h2]

/-- Entry `(i, j)` of a matrix given by its rows. -/
def matQ (L : List (List ℚ)) (i j : ℕ) : ℚ := (L.getD i []).getD j 0

/-- `monsL (d + d) (4 - deg aₗ)`. -/
def monsA (d : ℕ) : List (List ℕ) := monsL (d + d) (4 - axDeg d)

/-- `monsL (d + d) 2`. -/
def mons2 (d : ℕ) : List (List ℕ) := monsL (d + d) 2

/-- `monsL (d + d) ((4 - deg g)/2)`. -/
def monsQ (d : ℕ) : List (List ℕ) := monsL (d + d) (qd d)

/-- `monsL (d + d) 4`. -/
def mons4 (d : ℕ) : List (List ℕ) := monsL (d + d) 4

theorem monsA_eq (d : ℕ) : monsA d = if d = 0 then monsL (d + d) 4 else monsL (d + d) 2 := by
  unfold monsA axDeg
  split_ifs <;> rfl

theorem monsQ_eq (d : ℕ) : monsQ d = if d = 0 then monsL (d + d) 2 else monsL (d + d) 1 := by
  unfold monsQ qd
  split_ifs <;> rfl

theorem L1_eq (d : ℕ) : L1 d = (monsA d).length := rfl

theorem L2_eq (d : ℕ) : L2 d = (mons2 d).length := rfl

theorem L3_eq (d : ℕ) : L3 d = (monsQ d).length := rfl

/-! ### The inequalities -/

section Ineq

variable (n d : ℕ)

/-- `ballR` on lists. -/
def ballRL (N : ℕ) (B : ℚ) : RawPoly := ([], B) :: (List.range N).map fun v => (expAt v 2, -1)

/-- `cardR` on lists. -/
def cardRL (T : ℚ) : RawPoly := (List.range n).flatMap rX ++ rC (T - n)

/-- `gLR` on lists. -/
def gLRL (L : ℚ) : RawPoly := rsub (rC L) ((List.range d).flatMap fun j => candR n d 1 j)

/-- `normRR` on lists. -/
def normRRL (R : ℚ) : RawPoly :=
  rsub (rC (R ^ 2)) ((List.range d).flatMap fun j => rmul (candR n d 0 j) (candR n d 0 j))

/-- `sketchR` on lists. -/
def sketchRL (AL : List (List ℚ)) (i : ℕ) : RawPoly :=
  (List.range d).flatMap fun j => rsmul (matQ AL i j) (candR n d 0 j)

/-- `normAR` on lists. -/
def normARL (m : ℕ) (R : ℚ) (AL : List (List ℚ)) : RawPoly :=
  rsub (rC (4 * R ^ 2)) ((List.range m).flatMap fun i => rmul (sketchRL n d AL i) (sketchRL n d AL i))

/-- `topKR` on lists. -/
def topKRL (psiB : ℚ) (k : ℕ) : RawPoly :=
  rsub (rsub (rC (psiB ^ 2)) (rsmul k (rX (lamPos n d)))) ((List.range d).flatMap fun j => candR n d 3 j)

/-- `meanR` on lists. -/
def meanRL (a : ℕ) : RawPoly := rsmul (1 / (n : ℚ)) ((List.range n).flatMap fun i => rX (yPos n d i a))

/-- `yyR` on lists. -/
def yyRL (j : ℕ) : RawPoly :=
  rsub (candR n d 2 j) (rmul (rsub (candR n d 0 j) (meanRL n d j)) (rsub (candR n d 0 j) (meanRL n d j)))

/-- **The inequalities of `𝒫^L_T` on lists.** -/
def ineqRL (m kq : ℕ) (R L psiB ball : ℚ) (AL : List (List ℚ)) (T : ℚ) : List RawPoly :=
  [ballRL (numVars n d) ball, cardRL n T, gLRL n d L, normRRL n d R, normARL n d m R AL,
    topKRL n d psiB kq] ++
  (List.range n).map rX ++
  (List.range n).map (fun i => rsub (rC 1) (rX i)) ++
  (List.range d).map (fun j => rsub (candR n d 1 j) (candR n d 0 j)) ++
  (List.range d).map (fun j => candR n d 1 j ++ candR n d 0 j) ++
  (List.range d).map (yyRL n d) ++
  (List.range d).map (candR n d 3) ++
  (List.range d).map (tlR n d)

variable {n d}

theorem ballR_eq (N : ℕ) (B : ℚ) : ballR N B = ballRL N B := by
  unfold ballR ballRL
  congr 1
  exact map_finRange_of fun _ => rfl

theorem cardR_eq (T : ℚ) : cardR n T = cardRL n T := by
  unfold cardR cardRL
  congr 1
  exact flatMap_finRange_of fun _ => rfl

theorem gLR_eq (L : ℚ) : gLR n d L = gLRL n d L := by
  unfold gLR gLRL
  congr 1
  exact flatMap_finRange_of fun _ => rfl

theorem normRR_eq (R : ℚ) : normRR n d R = normRRL n d R := by
  unfold normRR normRRL
  congr 1
  exact flatMap_finRange_of fun _ => rfl

theorem sketchR_eq {m : ℕ} {A : Fin m → Fin d → ℚ} {AL : List (List ℚ)}
    (hA : ∀ i j, A i j = matQ AL i j) (i : Fin m) : sketchR n d A i = sketchRL n d AL i := by
  unfold sketchR sketchRL
  exact flatMap_finRange_of fun j => by rw [hA]

theorem normAR_eq {m : ℕ} {A : Fin m → Fin d → ℚ} {AL : List (List ℚ)}
    (hA : ∀ i j, A i j = matQ AL i j) (R : ℚ) : normAR n d R A = normARL n d m R AL := by
  unfold normAR normARL
  congr 1
  exact flatMap_finRange_of fun i => by rw [sketchR_eq hA]

theorem topKR_eq (psiB : ℚ) (k : ℕ) : topKR n d psiB k = topKRL n d psiB k := by
  unfold topKR topKRL
  congr 1
  exact flatMap_finRange_of fun _ => rfl

theorem meanR_eq (a : ℕ) : meanR n d a = meanRL n d a := by
  unfold meanR meanRL
  congr 1
  exact flatMap_finRange_of fun _ => rfl

theorem yyR_eq (j : ℕ) : yyR n d j = yyRL n d j := by
  unfold yyR yyRL
  rw [meanR_eq]

theorem ineqR_eq {m : ℕ} (Q : QPar d m) (T : ℚ) {AL : List (List ℚ)}
    (hA : ∀ i j, Q.A i j = matQ AL i j) :
    ineqR n d Q T = ineqRL n d m Q.k Q.R Q.L Q.psiB Q.ball AL T := by
  unfold ineqR ineqRL
  rw [ballR_eq, cardR_eq, gLR_eq, normRR_eq, normAR_eq hA, topKR_eq]
  refine append_congr (append_congr (append_congr (append_congr (append_congr (append_congr
    (append_congr rfl ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact map_finRange_of fun _ => rfl
  · exact map_finRange_of fun _ => rfl
  · exact map_finRange_of fun _ => rfl
  · exact map_finRange_of fun _ => rfl
  · exact map_finRange_of fun j => yyR_eq j
  · exact map_finRange_of fun _ => rfl
  · exact map_finRange_of fun _ => rfl

end Ineq

/-! ### The equations -/

section Eq

variable (n d : ℕ)

/-- `dataR` on lists. -/
def dataRL (XL : List (List ℚ)) (i a : ℕ) : RawPoly :=
  rmul (rX i) (rsub (rX (yPos n d i a)) (rC (matQ XL i a)))

/-- `covR` on lists. -/
def covRL (a b : ℕ) : RawPoly :=
  rsmul (1 / (n : ℚ)) ((List.range n).flatMap fun i =>
    rmul (rsub (rX (yPos n d i a)) (meanRL n d a)) (rsub (rX (yPos n d i b)) (meanRL n d b)))

/-- `bR` on lists. -/
def bRL (s : ℚ) : TPoly :=
  tsub (tC (rC s)) ((List.range d).flatMap fun a => (List.range d).flatMap
    fun b => tmul (tC (covRL n d a b)) (tmul (tX a) (tX b)))

/-- The `r`-th equality axiom of `𝒜_k` (`axR` at the axiom of position `r`). -/
def axRN (r : ℕ) : TPoly :=
  if r < d then tsub (tmul (tX (d + r)) (tX (d + r))) (tX (d + r))
  else if r < d + d then tsub (tmul (tX (r - d)) (tX (d + (r - d)))) (tX (r - d))
  else tsub ((List.range d).flatMap fun i => tmul (tX i) (tX i)) (tC (rC 1))

/-- `gR` on lists. -/
def gRL (k : ℕ) : TPoly := tsub (tC (rC k)) ((List.range d).flatMap fun i => tX (d + i))

/-- The multiplier of the axiom of position `r`. -/
def pRN (r : ℕ) : TPoly :=
  (List.range (monsA d).length).map fun r' =>
    ((monsA d).getD r' [], rX (n + (n * d + (r' + (monsA d).length * r))))

/-- `qR` on lists. -/
def qRL (j : ℕ) : TPoly :=
  (List.range (mons2 d).length).map fun r =>
    ((mons2 d).getD r [],
      rX (n + (n * d + ((d + (d + 1)) * (monsA d).length + (r + (mons2 d).length * j)))))

/-- `q'R` on lists. -/
def q'RL (j : ℕ) : TPoly :=
  (List.range (monsQ d).length).map fun r =>
    ((monsQ d).getD r [],
      rX (n + (n * d + ((d + (d + 1)) * (monsA d).length +
        ((mons2 d).length * (mons2 d).length + (r + (monsQ d).length * j))))))

/-- `hR` on lists. -/
def hRL (k : ℕ) : TPoly :=
  (List.range (d + (d + 1))).flatMap (fun r => tmul (axRN d r) (pRN n d r)) ++
    (List.range (mons2 d).length).flatMap (fun j => tmul (qRL n d j) (qRL n d j)) ++
    tmul (gRL d k) ((List.range (monsQ d).length).flatMap fun j => tmul (q'RL n d j) (q'RL n d j))

/-- `resR` on lists. -/
def resRL (k : ℕ) (s : ℚ) : TPoly := tsub (bRL n d s) (hRL n d k)

/-- **The DKKPP22 equations on lists.** -/
def dkRL (k : ℕ) (s : ℚ) : List RawPoly := (mons4 d).map (tcoeff (d + d) (resRL n d k s))

/-- **The equations of `𝒫^L_T` on lists.** -/
def eqRL (k : ℕ) (XL : List (List ℚ)) (s : ℚ) : List RawPoly :=
  (List.range n).map boolR ++
    (List.range n).flatMap (fun i => (List.range d).map fun a => dataRL n d XL i a) ++
    dkRL n d k s

variable {n d}

theorem covR_eq (a b : ℕ) : covR n d a b = covRL n d a b := by
  unfold covR covRL
  congr 1
  exact flatMap_finRange_of fun i => by rw [meanR_eq, meanR_eq]

theorem bR_eq (s : ℚ) : bR n d s = bRL n d s := by
  unfold bR bRL
  congr 1
  exact flatMap_finRange_of fun a => flatMap_finRange_of fun b => by rw [covR_eq]

theorem axR_eq_axRN (l : AxIdx d) : axR d l = axRN d (axRank l) := by
  rcases l with i | i | u
  · simp [axR, axRN, axRank, i.isLt]
  · have h1 : ¬ d + (i : ℕ) < d := by omega
    have h2 : d + (i : ℕ) < d + d := by omega
    simp [axR, axRN, axRank, h1, h2]
  · have h1 : ¬ d + d < d + d := by omega
    have h2 : ¬ d + d < d := by omega
    simp only [axR, axRN, axRank, h1, h2, ite_false]
    congr 1
    exact flatMap_finRange_of fun _ => rfl

theorem pR_eq_pRN (l : AxIdx d) : pR n d l = pRN n d (axRank l) := by
  unfold pR pRN
  exact map_finRange_of fun _ => rfl

theorem axList_flatMap {β : Type} (F : ℕ → List β) :
    (axList d).flatMap (fun l => F (axRank l)) = (List.range (d + (d + 1))).flatMap F := by
  have h1 : (List.finRange d).flatMap (fun a : Fin d => F (axRank (Sum.inl a : AxIdx d))) =
      (List.range d).flatMap F := flatMap_finRange_of fun _ => rfl
  have h2 : (List.finRange d).flatMap (fun a : Fin d => F (axRank (Sum.inr (Sum.inl a) : AxIdx d))) =
      (List.range d).flatMap (fun i => F (d + i)) := flatMap_finRange_of fun _ => rfl
  simp only [axList, List.flatMap_append, List.flatMap_map]
  rw [h1, h2, List.range_add, List.range_succ, List.map_append, List.flatMap_append,
    List.flatMap_append, List.flatMap_map]
  simp [axRank]

theorem qR_eq (j : Fin (L2 d)) : qR n d j = qRL n d j := by
  unfold qR qRL
  exact map_finRange_of fun _ => rfl

theorem q'R_eq (j : Fin (L3 d)) : q'R n d j = q'RL n d j := by
  unfold q'R q'RL
  exact map_finRange_of fun _ => rfl

theorem gR_eq (k : ℕ) : gR d k = gRL d k := by
  unfold gR gRL
  congr 1
  exact flatMap_finRange_of fun _ => rfl

theorem hR_eq (k : ℕ) : hR n d k = hRL n d k := by
  unfold hR hRL
  have h1 : (axList d).flatMap (fun l => tmul (axR d l) (pR n d l)) =
      (List.range (d + (d + 1))).flatMap (fun r => tmul (axRN d r) (pRN n d r)) := by
    rw [← axList_flatMap]
    congr 1
    funext l
    rw [axR_eq_axRN, pR_eq_pRN]
  rw [h1]
  refine append_congr (append_congr rfl ?_) ?_
  · exact flatMap_finRange_of fun j => by rw [qR_eq]
  · rw [gR_eq]
    congr 1
    exact flatMap_finRange_of fun j => by rw [q'R_eq]

theorem dkR_eq (k : ℕ) (s : ℚ) : dkR n d k s = dkRL n d k s := by
  unfold dkR dkRL resR resRL
  rw [bR_eq, hR_eq]
  rfl

theorem eqR_eq (k : ℕ) {Xq : Fin n → Fin d → ℚ} {XL : List (List ℚ)}
    (hX : ∀ i a, Xq i a = matQ XL i a) (s : ℚ) : eqR n d k Xq s = eqRL n d k XL s := by
  unfold eqR eqRL
  rw [dkR_eq]
  refine append_congr (append_congr ?_ ?_) rfl
  · exact map_finRange_of fun _ => rfl
  · exact flatMap_finRange_of fun i => map_finRange_of fun a => by unfold dataR dataRL; rw [hX]

end Eq

/-! ### The problems -/

section Prob

variable (n d k : ℕ)

/-- `sqR` on lists. -/
def sqRL (m : ℕ) (AL : List (List ℚ)) (θL : List ℚ) : List RawPoly :=
  (List.range m).map fun i => sketchRL n d AL i ++ rC (-(θL.getD i 0))

/-- `mkProblem` on lists. -/
def mkProblemL (m kq : ℕ) (R L psiB ball : ℚ) (AL XL : List (List ℚ)) (T sb : ℚ)
    (qs : List RawPoly) : Problem :=
  (numVars n d, 8, (ineqRL n d m kq R L psiB ball AL T, eqRL n d k XL sb), ([], qs))

/-- **The deficit test's problem on lists.** -/
def defProblemL (m kq : ℕ) (R L psiB ball : ℚ) (AL XL : List (List ℚ)) (T sb : ℚ)
    (θL : List ℚ) : Problem :=
  mkProblemL n d k m kq R L psiB ball AL XL T sb (sqRL n d m AL θL)

/-- **The profile test's problem on lists.** -/
def profProblemL (m kq : ℕ) (R L psiB ball : ℚ) (AL XL : List (List ℚ)) (T sb : ℚ) : Problem :=
  mkProblemL n d k m kq R L psiB ball AL XL T sb []

variable {n d k}

theorem sqR_eq {m : ℕ} {A : Fin m → Fin d → ℚ} {AL : List (List ℚ)}
    (hA : ∀ i j, A i j = matQ AL i j) {θ : Fin m → ℚ} {θL : List ℚ} (hθ : ∀ i, θ i = θL.getD i 0) :
    sqR n d A θ = sqRL n d m AL θL := by
  unfold sqR sqRL
  exact map_finRange_of fun i => by rw [sketchR_eq hA, hθ]

theorem mkProblem_eq {m : ℕ} (Q : QPar d m) {Xq : Fin n → Fin d → ℚ} (T sb : ℚ) (qs : List RawPoly)
    {AL XL : List (List ℚ)} (hA : ∀ i j, Q.A i j = matQ AL i j)
    (hX : ∀ i a, Xq i a = matQ XL i a) :
    mkProblem n d k Q Xq T sb qs = mkProblemL n d k m Q.k Q.R Q.L Q.psiB Q.ball AL XL T sb qs := by
  unfold mkProblem mkProblemL
  rw [ineqR_eq Q T hA, eqR_eq k hX]

/-- **The deficit test's problem** is its list version. -/
theorem defProblem_eq {m : ℕ} (Q : QPar d m) {Xq : Fin n → Fin d → ℚ} (T sb : ℚ) {θ : Fin m → ℚ}
    {AL XL : List (List ℚ)} {θL : List ℚ} (hA : ∀ i j, Q.A i j = matQ AL i j)
    (hX : ∀ i a, Xq i a = matQ XL i a) (hθ : ∀ i, θ i = θL.getD i 0) :
    defProblem n d k Q Xq T sb θ = defProblemL n d k m Q.k Q.R Q.L Q.psiB Q.ball AL XL T sb θL := by
  unfold defProblem defProblemL
  rw [mkProblem_eq Q T sb _ hA hX, sqR_eq hA hθ]

/-- **The profile test's problem** is its list version. -/
theorem profProblem_eq {m : ℕ} (Q : QPar d m) {Xq : Fin n → Fin d → ℚ} (T sb : ℚ)
    {AL XL : List (List ℚ)} (hA : ∀ i j, Q.A i j = matQ AL i j)
    (hX : ∀ i a, Xq i a = matQ XL i a) :
    profProblem n d k Q Xq T sb = profProblemL n d k m Q.k Q.R Q.L Q.psiB Q.ball AL XL T sb := by
  unfold profProblem profProblemL
  rw [mkProblem_eq Q T sb _ hA hX]

end Prob

/-! ### Basis pursuit -/

section BP

variable (d m : ℕ)

/-- `bpResR` on lists. -/
def bpResRL (AL : List (List ℚ)) (θL : List ℚ) (i : ℕ) : RawPoly :=
  (List.range d).flatMap (fun j => rsmul (matQ AL i j) (rX j)) ++ rC (-(θL.getD i 0))

/-- `bpFitR` on lists. -/
def bpFitRL (AL : List (List ℚ)) (θL : List ℚ) (E : ℚ) : RawPoly :=
  rsub (rC (E ^ 2)) ((List.range m).flatMap fun i => rmul (bpResRL d AL θL i) (bpResRL d AL θL i))

/-- `bpSumSR` on lists. -/
def bpSumSRL : RawPoly := (List.range d).flatMap fun j => rX (d + j)

/-- `bpIneqs` on lists. -/
def bpIneqsL (AL : List (List ℚ)) (θL : List ℚ) (E Lb B : ℚ) : List RawPoly :=
  [bpFitRL d m AL θL E, rsub (rC Lb) (bpSumSRL d), ballRL (d + d) B] ++
    (List.range d).map (fun j => rsub (rX (d + j)) (rX j)) ++
    (List.range d).map (fun j => rX (d + j) ++ rX j)

/-- **The basis-pursuit problem on lists.** -/
def bpProblemL (AL : List (List ℚ)) (θL : List ℚ) (E Lb B : ℚ) : Problem :=
  (d + d, 2, (bpIneqsL d m AL θL E Lb B, []), (bpSumSRL d, []))

variable {d m}

theorem bpSumSR_eq : bpSumSR d = bpSumSRL d := by
  unfold bpSumSR bpSumSRL
  exact flatMap_finRange_of fun _ => rfl

theorem bpFitR_eq {A : Fin m → Fin d → ℚ} {AL : List (List ℚ)} (hA : ∀ i j, A i j = matQ AL i j)
    {θ : Fin m → ℚ} {θL : List ℚ} (hθ : ∀ i, θ i = θL.getD i 0) (E : ℚ) :
    bpFitR d A θ E = bpFitRL d m AL θL E := by
  have hres : ∀ i : Fin m, bpResR d A θ i = bpResRL d AL θL i := by
    intro i
    unfold bpResR bpResRL
    rw [hθ]
    congr 1
    exact flatMap_finRange_of fun j => by rw [hA]
  unfold bpFitR bpFitRL
  congr 1
  exact flatMap_finRange_of fun i => by rw [hres]

theorem bpIneqs_eq {A : Fin m → Fin d → ℚ} {AL : List (List ℚ)} (hA : ∀ i j, A i j = matQ AL i j)
    {θ : Fin m → ℚ} {θL : List ℚ} (hθ : ∀ i, θ i = θL.getD i 0) (E Lb B : ℚ) :
    bpIneqs d A θ E Lb B = bpIneqsL d m AL θL E Lb B := by
  unfold bpIneqs bpIneqsL bcodes
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    bcodeRaw, bpFitR_eq hA hθ, bpSumSR_eq, ballR_eq]
  refine append_congr (append_congr rfl ?_) ?_
  · exact map_finRange_of fun _ => rfl
  · exact map_finRange_of fun _ => rfl

/-- **The basis-pursuit problem** is its list version. -/
theorem bpProblem_eq {A : Fin m → Fin d → ℚ} {AL : List (List ℚ)} (hA : ∀ i j, A i j = matQ AL i j)
    {θ : Fin m → ℚ} {θL : List ℚ} (hθ : ∀ i, θ i = θL.getD i 0) (E Lb B : ℚ) :
    bpProblem d A θ E Lb B = bpProblemL d m AL θL E Lb B := by
  unfold bpProblem bpProblemL
  rw [bpIneqs_eq hA hθ, bpSumSR_eq]

end BP

/-! ### The decoded point -/

/-- **The decoded point on lists**: the `d` coefficients `ẑⱼ`. -/
def decodeOutL (d : ℕ) (out : Output) : Option (List ℚ) :=
  out.map fun o => (List.range d).map fun j => rcoeff (d + d) o (expAt j 1)

theorem decodeOut_eq (d : ℕ) (out : Output) :
    decodeOut d out = (decodeOutL d out).map fun l (j : Fin d) => l.getD j 0 := by
  cases out with
  | none => rfl
  | some o =>
    simp only [decodeOut, decodeOutL, Option.map_some, Option.some.injEq]
    funext j
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp

end SparseMean.TM
