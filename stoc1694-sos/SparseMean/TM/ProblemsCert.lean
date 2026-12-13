import SparseMean.TM.ProblemsCertDefs

/-!
# Polynomial-time certificates for the problem generators (`TM_PLAN.md`, §2)

The list versions of `TM/ProblemsCertDefs.lean` are computable in polynomial time, with the
dimensions `n, d, k, m` and the top-`k` parameter `kq` in unary, the rationals in `encRat`, the
records and the sketch as row lists (`encList (encList encRat)`), the point `θ` as a list, raw
polynomials in `MaxCut.TM.encRP` and problems in `MaxCut.TM.encPr`:

* the positions `auxCount`, `numVars`, `cBase`, `cPos`, `lamPos`, `yPos` (unary);
* the monomial lists `monsA`, `mons2`, `monsQ`, `mons4`;
* the inequalities `ineqRL_polyTime'`, the equations `eqRL_polyTime'` (with the DKKPP22
  equations `dkRL_polyTime'`), `sqRL_polyTime'`;
* **`defProblemL_polyTime'`, `profProblemL_polyTime'`, `bpProblemL_polyTime'`**, and
  `decodeOutL_polyTime'`.

Every certificate is stated for arbitrary computed arguments (`@[fun_prop]` form), so that
`polytime` composes them.
-/

open Turing.MultiTapeTM SoS.Solver

namespace SparseMean.TM

variable {α : Type} {input : α ↪ List Bool}

/-! ### Monomial lists -/

@[fun_prop]
theorem monsL_polyTime' (t : ℕ) {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ monsL (f a) t) input (encList (encList encNat)) :=
  (monsL_polyTime t).comp hf

theorem monsA_polyTime : ComputableInPolyTime monsA encUnary (encList (encList encNat)) := by
  have e : monsA = fun d => if d = 0 then monsL (d + d) 4 else monsL (d + d) 2 := funext monsA_eq
  rw [e]
  polytime

@[fun_prop]
theorem monsA_polyTime' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ monsA (f a)) input (encList (encList encNat)) :=
  monsA_polyTime.comp hf

theorem mons2_polyTime : ComputableInPolyTime mons2 encUnary (encList (encList encNat)) := by
  unfold mons2
  polytime

@[fun_prop]
theorem mons2_polyTime' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ mons2 (f a)) input (encList (encList encNat)) :=
  mons2_polyTime.comp hf

theorem monsQ_polyTime : ComputableInPolyTime monsQ encUnary (encList (encList encNat)) := by
  have e : monsQ = fun d => if d = 0 then monsL (d + d) 2 else monsL (d + d) 1 := funext monsQ_eq
  rw [e]
  polytime

@[fun_prop]
theorem monsQ_polyTime' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ monsQ (f a)) input (encList (encList encNat)) :=
  monsQ_polyTime.comp hf

theorem mons4_polyTime : ComputableInPolyTime mons4 encUnary (encList (encList encNat)) := by
  unfold mons4
  polytime

@[fun_prop]
theorem mons4_polyTime' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ mons4 (f a)) input (encList (encList encNat)) :=
  mons4_polyTime.comp hf

/-! ### Positions -/

theorem auxCount_eq (d : ℕ) : auxCount d = (d + (d + 1)) * (monsA d).length +
    ((mons2 d).length * (mons2 d).length + (monsQ d).length * (monsQ d).length) := rfl

theorem auxCount_polyTime : ComputableInPolyTime auxCount encUnary encUnary := by
  have e : auxCount = fun d => (d + (d + 1)) * (monsA d).length +
      ((mons2 d).length * (mons2 d).length + (monsQ d).length * (monsQ d).length) :=
    funext auxCount_eq
  rw [e]
  polytime

@[fun_prop]
theorem auxCount_polyTime' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ auxCount (f a)) input encUnary :=
  auxCount_polyTime.comp hf

@[fun_prop]
theorem numVars_polyTime' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ numVars (f a) (g a)) input encUnary := by
  unfold numVars
  polytime

@[fun_prop]
theorem cBase_polyTime' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ cBase (f a) (g a)) input encUnary := by
  unfold cBase
  polytime

@[fun_prop]
theorem cPos_polyTime' {f g q j : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hq : ComputableInPolyTime q input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ cPos (f a) (g a) (q a) (j a)) input encUnary := by
  unfold cPos
  polytime

@[fun_prop]
theorem lamPos_polyTime' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ lamPos (f a) (g a)) input encUnary := by
  unfold lamPos
  polytime

@[fun_prop]
theorem yPos_polyTime' {f g i j : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ yPos (f a) (g a) (i a) (j a)) input encUnary := by
  unfold yPos
  polytime

@[fun_prop]
theorem candR_polyTime' {f g q j : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hq : ComputableInPolyTime q input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ candR (f a) (g a) (q a) (j a)) input MaxCut.TM.encRP := by
  unfold candR
  polytime

@[fun_prop]
theorem matQ_polyTime' {L : α → List (List ℚ)} {i j : α → ℕ}
    (hL : ComputableInPolyTime L input (encList (encList encRat)))
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ matQ (L a) (i a) (j a)) input encRat :=
  ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.listGetDWithInput hL hi []) hj 0

/-! ### The inequalities -/

@[fun_prop]
theorem ballRL_polyTime' {N : α → ℕ} {B : α → ℚ} (hN : ComputableInPolyTime N input encUnary)
    (hB : ComputableInPolyTime B input encRat) :
    ComputableInPolyTime (fun a ↦ ballRL (N a) (B a)) input MaxCut.TM.encRP := by
  unfold ballRL
  polytime

@[fun_prop]
theorem cardRL_polyTime' {n : α → ℕ} {T : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hT : ComputableInPolyTime T input encRat) :
    ComputableInPolyTime (fun a ↦ cardRL (n a) (T a)) input MaxCut.TM.encRP := by
  unfold cardRL
  polytime

@[fun_prop]
theorem gLRL_polyTime' {n d : α → ℕ} {L : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hL : ComputableInPolyTime L input encRat) :
    ComputableInPolyTime (fun a ↦ gLRL (n a) (d a) (L a)) input MaxCut.TM.encRP := by
  unfold gLRL
  polytime

@[fun_prop]
theorem normRRL_polyTime' {n d : α → ℕ} {R : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hR : ComputableInPolyTime R input encRat) :
    ComputableInPolyTime (fun a ↦ normRRL (n a) (d a) (R a)) input MaxCut.TM.encRP := by
  unfold normRRL
  polytime

@[fun_prop]
theorem sketchRL_polyTime' {n d i : α → ℕ} {A : α → List (List ℚ)}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ sketchRL (n a) (d a) (A a) (i a)) input MaxCut.TM.encRP := by
  unfold sketchRL
  polytime

@[fun_prop]
theorem normARL_polyTime' {n d m : α → ℕ} {R : α → ℚ} {A : α → List (List ℚ)}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hm : ComputableInPolyTime m input encUnary) (hR : ComputableInPolyTime R input encRat)
    (hA : ComputableInPolyTime A input (encList (encList encRat))) :
    ComputableInPolyTime (fun a ↦ normARL (n a) (d a) (m a) (R a) (A a)) input MaxCut.TM.encRP := by
  unfold normARL
  polytime

@[fun_prop]
theorem topKRL_polyTime' {n d k : α → ℕ} {psiB : α → ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hpsi : ComputableInPolyTime psiB input encRat) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ topKRL (n a) (d a) (psiB a) (k a)) input MaxCut.TM.encRP := by
  unfold topKRL
  polytime

@[fun_prop]
theorem meanRL_polyTime' {n d j : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ meanRL (n a) (d a) (j a)) input MaxCut.TM.encRP := by
  unfold meanRL
  polytime

@[fun_prop]
theorem yyRL_polyTime' {n d j : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ yyRL (n a) (d a) (j a)) input MaxCut.TM.encRP := by
  unfold yyRL
  polytime

@[fun_prop]
theorem tlR_polyTime' {n d j : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ tlR (n a) (d a) (j a)) input MaxCut.TM.encRP := by
  unfold tlR
  polytime

/-- **The inequalities of `𝒫^L_T`.** -/
@[fun_prop]
theorem ineqRL_polyTime' {n d m kq : α → ℕ} {R L psiB ball T : α → ℚ} {A : α → List (List ℚ)}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hm : ComputableInPolyTime m input encUnary) (hkq : ComputableInPolyTime kq input encUnary)
    (hR : ComputableInPolyTime R input encRat) (hL : ComputableInPolyTime L input encRat)
    (hpsi : ComputableInPolyTime psiB input encRat) (hball : ComputableInPolyTime ball input encRat)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hT : ComputableInPolyTime T input encRat) :
    ComputableInPolyTime (fun a ↦ ineqRL (n a) (d a) (m a) (kq a) (R a) (L a) (psiB a) (ball a)
      (A a) (T a)) input (encList MaxCut.TM.encRP) := by
  unfold ineqRL
  polytime

/-! ### The equations -/

@[fun_prop]
theorem boolR_polyTime' {i : α → ℕ} (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ boolR (i a)) input MaxCut.TM.encRP := by
  unfold boolR
  polytime

@[fun_prop]
theorem dataRL_polyTime' {n d i j : α → ℕ} {X : α → List (List ℚ)}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hX : ComputableInPolyTime X input (encList (encList encRat)))
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ dataRL (n a) (d a) (X a) (i a) (j a)) input MaxCut.TM.encRP := by
  unfold dataRL
  polytime

@[fun_prop]
theorem covRL_polyTime' {n d i j : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ covRL (n a) (d a) (i a) (j a)) input MaxCut.TM.encRP := by
  unfold covRL
  polytime

@[fun_prop]
theorem bRL_polyTime' {n d : α → ℕ} {s : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hs : ComputableInPolyTime s input encRat) :
    ComputableInPolyTime (fun a ↦ bRL (n a) (d a) (s a)) input encTP := by
  unfold bRL
  polytime

@[fun_prop]
theorem axRN_polyTime' {d r : α → ℕ} (hd : ComputableInPolyTime d input encUnary)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun a ↦ axRN (d a) (r a)) input encTP := by
  unfold axRN
  polytime

@[fun_prop]
theorem gRL_polyTime' {d k : α → ℕ} (hd : ComputableInPolyTime d input encUnary)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ gRL (d a) (k a)) input encTP := by
  unfold gRL
  polytime

@[fun_prop]
theorem pRN_polyTime' {n d r : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun a ↦ pRN (n a) (d a) (r a)) input encTP := by
  unfold pRN
  polytime

@[fun_prop]
theorem qRL_polyTime' {n d j : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ qRL (n a) (d a) (j a)) input encTP := by
  unfold qRL
  polytime

@[fun_prop]
theorem q'RL_polyTime' {n d j : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ q'RL (n a) (d a) (j a)) input encTP := by
  unfold q'RL
  polytime

@[fun_prop]
theorem hRL_polyTime' {n d k : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ hRL (n a) (d a) (k a)) input encTP := by
  unfold hRL
  polytime

@[fun_prop]
theorem resRL_polyTime' {n d k : α → ℕ} {s : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hs : ComputableInPolyTime s input encRat) :
    ComputableInPolyTime (fun a ↦ resRL (n a) (d a) (k a) (s a)) input encTP := by
  unfold resRL
  polytime

/-- **The DKKPP22 equations.** -/
@[fun_prop]
theorem dkRL_polyTime' {n d k : α → ℕ} {s : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hs : ComputableInPolyTime s input encRat) :
    ComputableInPolyTime (fun a ↦ dkRL (n a) (d a) (k a) (s a)) input (encList MaxCut.TM.encRP) := by
  unfold dkRL
  polytime

/-- **The equations of `𝒫^L_T`.** -/
@[fun_prop]
theorem eqRL_polyTime' {n d k : α → ℕ} {X : α → List (List ℚ)} {s : α → ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hk : ComputableInPolyTime k input encUnary)
    (hX : ComputableInPolyTime X input (encList (encList encRat)))
    (hs : ComputableInPolyTime s input encRat) :
    ComputableInPolyTime (fun a ↦ eqRL (n a) (d a) (k a) (X a) (s a)) input
      (encList MaxCut.TM.encRP) := by
  unfold eqRL
  polytime

/-! ### The problems -/

@[fun_prop]
theorem sqRL_polyTime' {n d m : α → ℕ} {A : α → List (List ℚ)} {θ : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hθ : ComputableInPolyTime θ input (encList encRat)) :
    ComputableInPolyTime (fun a ↦ sqRL (n a) (d a) (m a) (A a) (θ a)) input
      (encList MaxCut.TM.encRP) := by
  unfold sqRL
  polytime

@[fun_prop]
theorem mkProblemL_polyTime' {n d k m kq : α → ℕ} {R L psiB ball T sb : α → ℚ}
    {A X : α → List (List ℚ)} {qs : α → List RawPoly}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hkq : ComputableInPolyTime kq input encUnary)
    (hR : ComputableInPolyTime R input encRat) (hL : ComputableInPolyTime L input encRat)
    (hpsi : ComputableInPolyTime psiB input encRat) (hball : ComputableInPolyTime ball input encRat)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hX : ComputableInPolyTime X input (encList (encList encRat)))
    (hT : ComputableInPolyTime T input encRat) (hsb : ComputableInPolyTime sb input encRat)
    (hqs : ComputableInPolyTime qs input (encList MaxCut.TM.encRP)) :
    ComputableInPolyTime (fun a ↦ mkProblemL (n a) (d a) (k a) (m a) (kq a) (R a) (L a) (psiB a)
      (ball a) (A a) (X a) (T a) (sb a) (qs a)) input MaxCut.TM.encPr := by
  have hN := ComputableInPolyTime.unary_to_binary.comp (numVars_polyTime' hn hd)
  unfold mkProblemL
  polytime

/-- **The deficit test's problem is computable in polynomial time.** -/
@[fun_prop]
theorem defProblemL_polyTime' {n d k m kq : α → ℕ} {R L psiB ball T sb : α → ℚ}
    {A X : α → List (List ℚ)} {θ : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hkq : ComputableInPolyTime kq input encUnary)
    (hR : ComputableInPolyTime R input encRat) (hL : ComputableInPolyTime L input encRat)
    (hpsi : ComputableInPolyTime psiB input encRat) (hball : ComputableInPolyTime ball input encRat)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hX : ComputableInPolyTime X input (encList (encList encRat)))
    (hT : ComputableInPolyTime T input encRat) (hsb : ComputableInPolyTime sb input encRat)
    (hθ : ComputableInPolyTime θ input (encList encRat)) :
    ComputableInPolyTime (fun a ↦ defProblemL (n a) (d a) (k a) (m a) (kq a) (R a) (L a) (psiB a)
      (ball a) (A a) (X a) (T a) (sb a) (θ a)) input MaxCut.TM.encPr := by
  unfold defProblemL
  polytime

/-- **The profile test's problem is computable in polynomial time.** -/
@[fun_prop]
theorem profProblemL_polyTime' {n d k m kq : α → ℕ} {R L psiB ball T sb : α → ℚ}
    {A X : α → List (List ℚ)}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hkq : ComputableInPolyTime kq input encUnary)
    (hR : ComputableInPolyTime R input encRat) (hL : ComputableInPolyTime L input encRat)
    (hpsi : ComputableInPolyTime psiB input encRat) (hball : ComputableInPolyTime ball input encRat)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hX : ComputableInPolyTime X input (encList (encList encRat)))
    (hT : ComputableInPolyTime T input encRat) (hsb : ComputableInPolyTime sb input encRat) :
    ComputableInPolyTime (fun a ↦ profProblemL (n a) (d a) (k a) (m a) (kq a) (R a) (L a) (psiB a)
      (ball a) (A a) (X a) (T a) (sb a)) input MaxCut.TM.encPr := by
  unfold profProblemL
  polytime

/-! ### Basis pursuit -/

@[fun_prop]
theorem bpResRL_polyTime' {d i : α → ℕ} {A : α → List (List ℚ)} {θ : α → List ℚ}
    (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hθ : ComputableInPolyTime θ input (encList encRat)) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ bpResRL (d a) (A a) (θ a) (i a)) input MaxCut.TM.encRP := by
  unfold bpResRL
  polytime

@[fun_prop]
theorem bpFitRL_polyTime' {d m : α → ℕ} {A : α → List (List ℚ)} {θ : α → List ℚ} {E : α → ℚ}
    (hd : ComputableInPolyTime d input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hθ : ComputableInPolyTime θ input (encList encRat)) (hE : ComputableInPolyTime E input encRat) :
    ComputableInPolyTime (fun a ↦ bpFitRL (d a) (m a) (A a) (θ a) (E a)) input MaxCut.TM.encRP := by
  unfold bpFitRL
  polytime

@[fun_prop]
theorem bpSumSRL_polyTime' {d : α → ℕ} (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun a ↦ bpSumSRL (d a)) input MaxCut.TM.encRP := by
  unfold bpSumSRL
  polytime

/-- **The basis-pursuit problem is computable in polynomial time.** -/
@[fun_prop]
theorem bpProblemL_polyTime' {d m : α → ℕ} {A : α → List (List ℚ)} {θ : α → List ℚ}
    {E Lb B : α → ℚ}
    (hd : ComputableInPolyTime d input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hθ : ComputableInPolyTime θ input (encList encRat)) (hE : ComputableInPolyTime E input encRat)
    (hLb : ComputableInPolyTime Lb input encRat) (hB : ComputableInPolyTime B input encRat) :
    ComputableInPolyTime (fun a ↦ bpProblemL (d a) (m a) (A a) (θ a) (E a) (Lb a) (B a)) input
      MaxCut.TM.encPr := by
  unfold bpProblemL bpIneqsL
  polytime

/-! ### The decoded point -/

theorem sum_map_ite_zero {β : Type} (P : β → Bool) (g : β → ℚ) (p : List β) :
    (p.map fun t => if P t then g t else 0).sum = ((p.filter P).map g).sum := by
  induction p with
  | nil => rfl
  | cons t p ih => cases h : P t <;> simp [h, ih]

theorem rcoeff_eq' (N : ℕ) (o : RawPoly) (e : List ℕ) : rcoeff N o e =
    ((o.filter fun t => (List.range N).all fun i => MaxCut.TM.natEqB (t.1.getD i 0) (e.getD i 0)).map
      fun t => t.2).sum := by
  unfold rcoeff
  rw [sum_map_ite_zero]
  rfl

@[fun_prop]
theorem rcoeff_polyTime' {N : α → ℕ} {o : α → RawPoly} {e : α → List ℕ}
    (hN : ComputableInPolyTime N input encUnary) (ho : ComputableInPolyTime o input MaxCut.TM.encRP)
    (he : ComputableInPolyTime e input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ rcoeff (N a) (o a) (e a)) input encRat := by
  simp only [rcoeff_eq']
  polytime

/-- **The decoded point is computable in polynomial time.** -/
@[fun_prop]
theorem decodeOutL_polyTime' {d : α → ℕ} {out : α → Output}
    (hd : ComputableInPolyTime d input encUnary)
    (hout : ComputableInPolyTime out input (encOption MaxCut.TM.encRP)) :
    ComputableInPolyTime (fun a ↦ decodeOutL (d a) (out a)) input (encOption (encList encRat)) := by
  unfold decodeOutL
  polytime

end SparseMean.TM
