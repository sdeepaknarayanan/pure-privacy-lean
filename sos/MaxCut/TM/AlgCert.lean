module

public import MaxCut.TM.AlgList
public import MaxCut.TM.RoundCert

@[expose] public section

/-!
# Polynomial-time certificates for the attempts, the selection, and the whole algorithm
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver

namespace MaxCut.TM

/-! ### The cut and one attempt -/

theorem cutL_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool × ℚ) × List Bool ↦
    cutL p.1.1 p.1.2 p.2.1 p.2.2) (encPair (encPair encUnary encUnary) (encPair encTab encBits)) encBits := by
  unfold cutL; polytime

/-- One attempt, with the depth capped at `log₂ N`. -/
def attemptN (n q t T2 N : ℕ) (pwL : List ℚ) (D : ℕ) (θ : ℚ) (dout : Output) (la : List Bool) :
    List Bool :=
  cutL n q (roundR (((n, q, N), (bitsVal t la, pwL), (D, θ, dout)), la.drop t)) ((la.drop t).drop (2 * T2 * q))

theorem attemptL_log (n q t T2 N : ℕ) (pwL : List ℚ) (D : ℕ) (θ : ℚ) (dout : Output) (la : List Bool) :
    attemptL n q t T2 (Nat.log 2 N) pwL D θ dout la = attemptN n q t T2 N pwL D θ dout la := rfl

/-- `((n, q, t), (T2, N)), ((pw, D), (θ, out)), coins`. -/
abbrev AIn := ((ℕ × ℕ × ℕ) × ℕ × ℕ) × ((List ℚ × ℕ) × ℚ × Output) × List Bool

abbrev encAIn : AIn ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary))
    (encPair (encPair (encPair (encList encRat) encUnary) (encPair encRat encOut')) encBits)

@[fun_prop]
theorem roundR_polyTime' {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    (hx : ComputableInPolyTime x input encRIn) : ComputableInPolyTime (fun a ↦ roundR (x a)) input encTab :=
  roundR_polyTime.comp hx

@[fun_prop]
theorem cutL_polyTime' {α : Type} {input : α ↪ List Bool} {f q : α → ℕ} {t : α → List (List Bool × ℚ)}
    {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hq : ComputableInPolyTime q input encUnary)
    (ht : ComputableInPolyTime t input encTab) (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ cutL (f a) (q a) (t a) (l a)) input encBits :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ) × List (List Bool × ℚ) × List Bool ↦
    cutL p.1.1 p.1.2 p.2.1 p.2.2) (g := fun a ↦ ((f a, q a), (t a, l a))) cutL_polyTime
    ((hf.prod hq).prod (ht.prod hl))

theorem attemptN_polyTime : ComputableInPolyTime (fun x : AIn ↦
    attemptN x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2.1.1.1 x.2.1.1.2 x.2.1.2.1 x.2.1.2.2 x.2.2)
    encAIn encBits := by
  unfold attemptN
  have hx : ComputableInPolyTime (fun x : AIn ↦ (((x.1.1.1, x.1.1.2.1, x.1.2.2),
      (bitsVal x.1.1.2.2 x.2.2, x.2.1.1.1), (x.2.1.1.2, x.2.1.2.1, x.2.1.2.2)), x.2.2.drop x.1.1.2.2))
      encAIn encRIn := by polytime
  have := roundR_polyTime' hx
  polytime

@[fun_prop]
theorem attemptN_polyTime' {α : Type} {input : α ↪ List Bool} {n q t T2 N D : α → ℕ} {pw : α → List ℚ}
    {θ : α → ℚ} {o : α → Output} {la : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encUnary)
    (ht : ComputableInPolyTime t input encUnary) (hT2 : ComputableInPolyTime T2 input encUnary)
    (hN : ComputableInPolyTime N input encUnary) (hpw : ComputableInPolyTime pw input (encList encRat))
    (hD : ComputableInPolyTime D input encUnary) (hθ : ComputableInPolyTime θ input encRat)
    (ho : ComputableInPolyTime o input encOut') (hla : ComputableInPolyTime la input encBits) :
    ComputableInPolyTime (fun a ↦ attemptN (n a) (q a) (t a) (T2 a) (N a) (pw a) (D a) (θ a) (o a) (la a))
      input encBits :=
  ComputableInPolyTime.comp (f := fun x : AIn ↦
    attemptN x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2.1.1.1 x.2.1.1.2 x.2.1.2.1 x.2.1.2.2 x.2.2)
    (g := fun a ↦ (((n a, q a, t a), T2 a, N a), ((pw a, D a), θ a, o a), la a)) attemptN_polyTime
    (((hn.prod (hq.prod ht)).prod (hT2.prod hN)).prod (((hpw.prod hD).prod (hθ.prod ho)).prod hla))

/-! ### Cut sizes, seeds, blocks and the selection -/

/-- The cut size, as a count. -/
def cutSizeU (n : ℕ) (adj : List Bool) (xL : List Bool) : ℕ :=
  ((List.range n).flatMap fun i ↦ (List.range n).filter fun j ↦
    adj.getD (j + n * i) false && (xL.getD i false != xL.getD j false)).length / 2

theorem cutSizeL_eq_U (n : ℕ) (adj xL : List Bool) : cutSizeL n adj xL = cutSizeU n adj xL := by
  unfold cutSizeL cutSizeU
  congr 1
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [length_filter_eq_sum]

theorem cutSizeU_polyTime : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ cutSizeU p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encBits) encBits) encUnary := by
  unfold cutSizeU
  have h1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦
      (List.range p.1.1).flatMap fun i ↦ (List.range p.1.1).filter fun j ↦
        p.1.2.getD (j + p.1.1 * i) false && (p.2.getD i false != p.2.getD j false))
      (encPair (encPair encUnary encBits) encBits) (encList encUnary) :=
    ComputableInPolyTime.flatMapWith (encA := encUnary) (encP := encPair (encPair encUnary encBits) encBits)
      (f := fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
        (List.range q.1.1.1).filter fun j ↦
          q.1.1.2.getD (j + q.1.1.1 * q.2) false && (q.1.2.getD q.2 false != q.1.2.getD j false))
      (by polytime) ComputableInPolyTime.id' (by polytime)
  have h2 := (ComputableInPolyTime.length encUnary).comp h1
  have hdiv : ComputableInPolyTime (fun m : ℕ ↦ m / 2) encUnary encUnary := by polytime
  exact hdiv.comp h2

@[fun_prop]
theorem cutSizeU_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g h : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encBits)
    (hh : ComputableInPolyTime h input encBits) :
    ComputableInPolyTime (fun a ↦ cutSizeU (f a) (g a) (h a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × List Bool) × List Bool ↦ cutSizeU p.1.1 p.1.2 p.2)
    (g := fun a ↦ ((f a, g a), h a)) cutSizeU_polyTime ((hf.prod hg).prod hh)

theorem selProbL_polyTime : ComputableInPolyTime (fun p : ℚ × List ℕ ↦ selProbL p.1 p.2)
    (encPair encRat (encList encUnary)) (encList encRat) := by
  unfold selProbL; polytime

@[fun_prop]
theorem selProbL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ selProbL (f a) (g a)) input (encList encRat) :=
  ComputableInPolyTime.comp (f := fun p : ℚ × List ℕ ↦ selProbL p.1 p.2) (g := fun a ↦ (f a, g a))
    selProbL_polyTime (hf.prod hg)

theorem seedQL_polyTime : ComputableInPolyTime seedQL (encList encRat) (encList encRat) := by
  unfold seedQL; polytime

@[fun_prop]
theorem seedQL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a ↦ seedQL (f a)) input (encList encRat) := seedQL_polyTime.comp hf

theorem blockL_polyTime : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ ↦ blockL p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encBits) encUnary) encBits := by
  unfold blockL; polytime

@[fun_prop]
theorem blockL_polyTime' {α : Type} {input : α ↪ List Bool} {f h : α → ℕ} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encBits)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ blockL (f a) (g a) (h a)) input encBits :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × List Bool) × ℕ ↦ blockL p.1.1 p.1.2 p.2)
    (g := fun a ↦ ((f a, g a), h a)) blockL_polyTime ((hf.prod hg).prod hh)

@[fun_prop]
theorem relL_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ} {β : α → ℚ}
    {a1 a2 : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hβ : ComputableInPolyTime β input encRat) (h1 : ComputableInPolyTime a1 input encBits)
    (h2 : ComputableInPolyTime a2 input encBits) :
    ComputableInPolyTime (fun a ↦ relL (f a) (g a) (β a) (a1 a) (a2 a)) input (encList encUnary) :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ) × ℚ × List Bool × List Bool ↦
    relL p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) (g := fun a ↦ ((f a, g a), (β a, (a1 a, a2 a))))
    relL_polyTime ((hf.prod hg).prod (hβ.prod (h1.prod h2)))

@[fun_prop]
theorem weightsL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ weightsL (f a) (g a)) input (encList encRat) :=
  ComputableInPolyTime.comp (f := fun p : ℕ × List ℕ ↦ weightsL p.1 p.2) (g := fun a ↦ (f a, g a))
    weightsL_polyTime (hf.prod hg)

@[fun_prop]
theorem signsL_polyTime' {α : Type} {input : α ↪ List Bool} {f g h : α → ℕ} {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ signsL (f a) (g a) (h a) (l a)) input (encList encRat) :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ × ℕ) × List Bool ↦ signsL p.1.1 p.1.2.1 p.1.2.2 p.2)
    (g := fun a ↦ ((f a, g a, h a), l a)) signsL_polyTime ((hf.prod (hg.prod hh)).prod hl)

/-! ### The flat algorithm -/

section

variable {sv : ℕ × Input → Output} (hsv : ComputableInPolyTime sv encIn' encOut')
include hsv

@[fun_prop]
theorem walkW_polyTime' {α : Type} {input : α ↪ List Bool} {w : α → WP} {q T : α → ℕ}
    {l : α → List Bool}
    (hw : ComputableInPolyTime w input encWP) (hq : ComputableInPolyTime q input encUnary)
    (hT : ComputableInPolyTime T input encUnary) (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ walkW sv (w a) (q a) (T a) (l a)) input (encList encUnary) :=
  ComputableInPolyTime.comp (f := fun p : (WP × ℕ) × ℕ × List Bool ↦ walkW sv p.1.1 p.1.2 p.2.1 p.2.2)
    (g := fun a ↦ ((w a, q a), (T a, l a))) (walkW_polyTime hsv) ((hw.prod hq).prod (hT.prod hl))

theorem sv_polyTime' {α : Type} {input : α ↪ List Bool} {N : α → ℕ} {P : α → Problem} {η γ : α → ℚ}
    (hN : ComputableInPolyTime N input encUnary) (hP : ComputableInPolyTime P input encPr)
    (hη : ComputableInPolyTime η input encRat) (hγ : ComputableInPolyTime γ input encRat) :
    ComputableInPolyTime (fun a ↦ sv (N a, (P a, η a, γ a))) input encOut' :=
  ComputableInPolyTime.comp (f := sv) (g := fun a ↦ (N a, (P a, η a, γ a))) hsv
    (hN.prod (hP.prod (hη.prod hγ)))

end

/-- The parameters: `((qR, c₁, βR, w), (s, k, c₂), (c₃, walkBits, walkSteps))`,
`((lp, D), (η₁, γ₁, θ₁), (R, M, lam, N))`, `((η₂, γ₂, θ₂), (t, qr, 2^t, J, c₅), (qS, βS))`. -/
abbrev PT := ((ℕ × ℕ × ℚ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
  ((ℚ × ℕ) × (ℚ × ℚ × ℚ) × (ℚ × ℕ × ℚ × ℕ)) × ((ℚ × ℚ × ℚ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℚ))

abbrev encPT : PT ↪ List Bool :=
  encPair
    (encPair (encPair encUnary (encPair encUnary (encPair encRat encUnary)))
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary (encPair encUnary encUnary))))
    (encPair
      (encPair (encPair encRat encUnary) (encPair (encPair encRat (encPair encRat encRat))
        (encPair encRat (encPair encUnary (encPair encRat encUnary)))))
      (encPair (encPair encRat (encPair encRat encRat))
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
          (encPair encUnary encRat))))

/-- The parameter tuple of `P` for `n` vertices. -/
def ptOf (P : Par) (T2 n : ℕ) : PT :=
  (((P.qR, P.c₁ n, P.βR, P.w), (P.s, P.k, P.c₂ n), (P.c₃, P.walkBits, P.walkSteps)),
    ((P.lp, P.D), (P.η₁, P.γ₁, P.θ₁), (P.R, P.M, P.lam, P.N)),
    ((P.η₂, P.γ₂, P.θ₂), (P.t, P.qr, T2, P.J, P.c₅ n), (P.qS, P.βS)))

/-- The algorithm on a parameter tuple, with rounding depths capped at `log₂ N`. -/
def algF (sv : ℕ × Input → Output) (N : ℕ) (p : PT) (n : ℕ) (adj l : List Bool) : List Bool :=
  let zL := relL n p.1.1.1 p.1.1.2.2.1 adj (l.take p.1.1.2.1)
  let bL := weightsL (3 * n ^ 2 * p.1.1.2.2.2) zL
  let l₂ := l.drop p.1.1.2.1
  let ZL := signsL p.1.2.1.1 p.1.2.1.2.1 n (l₂.take p.1.2.1.2.2)
  let l₃ := l₂.drop p.1.2.1.2.2
  let w : WP := ((N, n, p.1.2.1.2.1), (adj, ZL, bL), p.2.1.1, p.2.1.2.1, p.2.1.2.2)
  let vL := walkW sv w p.1.2.2.2.1 p.1.2.2.2.2 (l₃.take p.1.2.2.1)
  let l₄ := l₃.drop p.1.2.2.1
  let dout := sv (N, (decProblemL n p.1.2.1.2.1 ZL bL (pointQL p.2.1.2.2.1 p.2.1.2.2.2.1 vL) p.2.1.1.2,
    p.2.2.1.1, p.2.2.1.2.1))
  let cutsL := (List.range (p.2.2.2.1.2.2.2.1 + 1)).map fun j ↦
    attemptN n p.2.2.2.1.2.1 p.2.2.2.1.1 p.2.2.2.1.2.2.1 N (seedQL bL) p.2.1.1.2 p.2.2.1.2.2 dout
      (blockL (p.2.2.2.1.1 + (2 * p.2.2.2.1.2.2.1 * p.2.2.2.1.2.1 + n * p.2.2.2.1.2.1))
        (l₄.take p.2.2.2.1.2.2.2.2) j)
  cutsL.getD (catDrawL (p.2.2.2.1.2.2.2.1 + 1) p.2.2.2.2.1 (selProbL p.2.2.2.2.2 (cutsL.map (cutSizeU n adj)))
    (l₄.drop p.2.2.2.1.2.2.2.2)) []

theorem algL_eq_algF (sv : ℕ × Input → Output) (N : ℕ) (P : Par) (T2 n : ℕ) (adj l : List Bool) :
    algL sv N P (Nat.log 2 N) T2 n adj l = algF sv N (ptOf P T2 n) n adj l := by
  have e : cutSizeL n adj = cutSizeU n adj := funext (cutSizeL_eq_U n adj)
  unfold algL algF ptOf
  simp only [attemptL_log, e]

/-! ### Its certificate -/

/-- `((N, p), (n, adj, coins))`. -/
abbrev FIn := (ℕ × PT) × (ℕ × List Bool × List Bool)

abbrev encFIn : FIn ↪ List Bool := encPair (encPair encUnary encPT) (encPair encUnary (encPair encBits encBits))

section

variable (sv : ℕ × Input → Output)

def zF (x : FIn) : List ℕ := relL x.2.1 x.1.2.1.1.1 x.1.2.1.1.2.2.1 x.2.2.1 (x.2.2.2.take x.1.2.1.1.2.1)

def bF (x : FIn) : List ℚ := weightsL (3 * x.2.1 ^ 2 * x.1.2.1.1.2.2.2) (zF x)

def ZF (x : FIn) : List ℚ :=
  signsL x.1.2.1.2.1.1 x.1.2.1.2.1.2.1 x.2.1 ((x.2.2.2.drop x.1.2.1.1.2.1).take x.1.2.1.2.1.2.2)

def wF (x : FIn) : WP :=
  ((x.1.1, x.2.1, x.1.2.1.2.1.2.1), (x.2.2.1, ZF x, bF x), x.1.2.2.1.1, x.1.2.2.1.2.1, x.1.2.2.1.2.2)

def l3F (x : FIn) : List Bool := (x.2.2.2.drop x.1.2.1.1.2.1).drop x.1.2.1.2.1.2.2

def vF (x : FIn) : List ℕ := walkW sv (wF x) x.1.2.1.2.2.2.1 x.1.2.1.2.2.2.2 ((l3F x).take x.1.2.1.2.2.1)

def doutF (x : FIn) : Output :=
  sv (x.1.1, (decProblemL x.2.1 x.1.2.1.2.1.2.1 (ZF x) (bF x)
    (pointQL x.1.2.2.1.2.2.1 x.1.2.2.1.2.2.2.1 (vF sv x)) x.1.2.2.1.1.2, x.1.2.2.2.1.1, x.1.2.2.2.1.2.1))

def cutsF (x : FIn) : List (List Bool) :=
  (List.range (x.1.2.2.2.2.1.2.2.2.1 + 1)).map fun j ↦
    attemptN x.2.1 x.1.2.2.2.2.1.2.1 x.1.2.2.2.2.1.1 x.1.2.2.2.2.1.2.2.1 x.1.1 (seedQL (bF x))
      x.1.2.2.1.1.2 x.1.2.2.2.1.2.2 (doutF sv x)
      (blockL (x.1.2.2.2.2.1.1 + (2 * x.1.2.2.2.2.1.2.2.1 * x.1.2.2.2.2.1.2.1 + x.2.1 * x.1.2.2.2.2.1.2.1))
        (((l3F x).drop x.1.2.1.2.2.1).take x.1.2.2.2.2.1.2.2.2.2) j)

theorem algF_eq (x : FIn) : algF sv x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 =
    (cutsF sv x).getD (catDrawL (x.1.2.2.2.2.1.2.2.2.1 + 1) x.1.2.2.2.2.2.1
      (selProbL x.1.2.2.2.2.2.2 ((cutsF sv x).map (cutSizeU x.2.1 x.2.2.1)))
      (((l3F x).drop x.1.2.1.2.2.1).drop x.1.2.2.2.2.1.2.2.2.2)) [] := rfl

end

section

variable {sv : ℕ × Input → Output} (hsv : ComputableInPolyTime sv encIn' encOut')
include hsv

theorem algF_polyTime :
    ComputableInPolyTime (fun x : FIn ↦ algF sv x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) encFIn encBits := by
  have hz : ComputableInPolyTime zF encFIn (encList encUnary) := by unfold zF; polytime
  have hb : ComputableInPolyTime bF encFIn (encList encRat) := by
    unfold bF
    exact weightsL_polyTime' (by polytime) hz
  have hZ : ComputableInPolyTime ZF encFIn (encList encRat) := by unfold ZF; polytime
  have hl3 : ComputableInPolyTime l3F encFIn encBits := by unfold l3F; polytime
  have hw : ComputableInPolyTime wF encFIn encWP := by
    unfold wF
    exact ((by polytime : ComputableInPolyTime (fun x : FIn ↦ (x.1.1, x.2.1, x.1.2.1.2.1.2.1)) encFIn
      (encPair encUnary (encPair encUnary encUnary))).prod
      (((by polytime : ComputableInPolyTime (fun x : FIn ↦ x.2.2.1) encFIn encBits).prod (hZ.prod hb)).prod
      (by polytime)))
  have hv : ComputableInPolyTime (vF sv) encFIn (encList encUnary) := by
    unfold vF
    exact walkW_polyTime' hsv hw (by polytime) (by polytime)
      (ComputableInPolyTime.bitsTakeWithInput hl3 (by polytime))
  have hd : ComputableInPolyTime (doutF sv) encFIn encOut' := by
    unfold doutF
    refine sv_polyTime' hsv (by polytime) ?_ (by polytime) (by polytime)
    exact decProblemL_polyTime' (by polytime) (by polytime) hZ hb
      (pointQL_polyTime' (by polytime) (by polytime) hv) (by polytime)
  have hc : ComputableInPolyTime (cutsF sv) encFIn (encList encBits) := by
    unfold cutsF
    refine ComputableInPolyTime.mapWith (encA := encUnary) (encP := encPair encFIn
      (encPair (encList encRat) encOut')) (f := fun q : (FIn × List ℚ × Output) × ℕ ↦
        attemptN q.1.1.2.1 q.1.1.1.2.2.2.2.1.2.1 q.1.1.1.2.2.2.2.1.1 q.1.1.1.2.2.2.2.1.2.2.1 q.1.1.1.1
          q.1.2.1 q.1.1.1.2.2.1.1.2 q.1.1.1.2.2.2.1.2.2 q.1.2.2
          (blockL (q.1.1.1.2.2.2.2.1.1 + (2 * q.1.1.1.2.2.2.2.1.2.2.1 * q.1.1.1.2.2.2.2.1.2.1 +
              q.1.1.2.1 * q.1.1.1.2.2.2.2.1.2.1))
            (((l3F q.1.1).drop q.1.1.1.2.1.2.2.1).take q.1.1.1.2.2.2.2.1.2.2.2.2) q.2))
      (par := fun x ↦ (x, seedQL (bF x), doutF sv x)) ?_ ?_ (by polytime)
    · have hl3' : ComputableInPolyTime (fun q : (FIn × List ℚ × Output) × ℕ ↦ l3F q.1.1)
          (encPair (encPair encFIn (encPair (encList encRat) encOut')) encUnary) encBits :=
        ComputableInPolyTime.comp (f := l3F) (g := fun q : (FIn × List ℚ × Output) × ℕ ↦ q.1.1) hl3
          (by polytime)
      exact attemptN_polyTime' (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
        (by polytime) (by polytime) (by polytime) (by polytime)
        (blockL_polyTime' (by polytime) (ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hl3' (by polytime)) (by polytime)) (by polytime))
    · exact ComputableInPolyTime.id'.prod ((seedQL_polyTime' hb).prod hd)
  rw [show (fun x : FIn ↦ algF sv x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) = fun x ↦
      (cutsF sv x).getD (catDrawL (x.1.2.2.2.2.1.2.2.2.1 + 1) x.1.2.2.2.2.2.1
        (selProbL x.1.2.2.2.2.2.2 ((cutsF sv x).map (cutSizeU x.2.1 x.2.2.1)))
        (((l3F x).drop x.1.2.1.2.2.1).drop x.1.2.2.2.2.1.2.2.2.2)) [] from funext (algF_eq sv)]
  have hsel : ComputableInPolyTime (fun x : FIn ↦ (cutsF sv x).map (cutSizeU x.2.1 x.2.2.1)) encFIn
      (encList encUnary) :=
    ComputableInPolyTime.mapWith (f := fun q : (ℕ × List Bool) × List Bool ↦ cutSizeU q.1.1 q.1.2 q.2)
      (par := fun x : FIn ↦ (x.2.1, x.2.2.1)) cutSizeU_polyTime (by polytime) hc
  have hidx : ComputableInPolyTime (fun x : FIn ↦ catDrawL (x.1.2.2.2.2.1.2.2.2.1 + 1) x.1.2.2.2.2.2.1
      (selProbL x.1.2.2.2.2.2.2 ((cutsF sv x).map (cutSizeU x.2.1 x.2.2.1)))
      (((l3F x).drop x.1.2.1.2.2.1).drop x.1.2.2.2.2.1.2.2.2.2)) encFIn encUnary :=
    catDrawL_polyTime' (by polytime) (by polytime) (selProbL_polyTime' (by polytime) hsel)
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.bitsDropWithInput hl3 (by polytime))
        (by polytime))
  exact ComputableInPolyTime.listGetDWithInput hc hidx []

end

end MaxCut.TM
