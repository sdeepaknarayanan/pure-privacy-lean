module

public import MaxCut.TM.Problems
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

@[expose] public section

/-!
# Polynomial-time certificates for the problems and the reading of outputs
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver

namespace MaxCut.TM

/-- Raw polynomials, in cslib-frontier's encodings. -/
abbrev encRP : RawPoly ↪ List Bool := Turing.MultiTapeTM.encList (encPair (encList encNat) encRat)

theorem encRawPoly_eq : encRawPoly = encRP := by ext p; rfl

/-- Problems, in cslib-frontier's encodings. -/
abbrev encPr : Problem ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encPair (encList encRP) (encList encRP))
    (encPair encRP (encList encRP))))

theorem encProblem_eq' : encProblem = encPr := by ext p; rfl

theorem encInput_eq' : encInput = encPair encPr (encPair encRat encRat) := by ext p; rfl

theorem encOutput_eq' : encOutput = encOption encRP := by ext p; rfl

/-! ### Monomials -/

theorem expPairL_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ expPairL p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encUnary)) (encList encNat) := by
  unfold expPairL
  polytime

@[fun_prop]
theorem expPairL_polyTime' {α : Type} {input : α ↪ List Bool} {f g h : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ expPairL (f a) (g a) (h a)) input (encList encNat) :=
  expPairL_polyTime.comp (hf.prod (hg.prod hh))

theorem expSqL_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ expSqL p.1 p.2)
    (encPair encUnary encUnary) (encList encNat) := by
  unfold expSqL
  polytime

@[fun_prop]
theorem expSqL_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expSqL (f a) (g a)) input (encList encNat) :=
  expSqL_polyTime.comp (hf.prod hg)

theorem zerosL_polyTime : ComputableInPolyTime zerosL encUnary (encList encNat) := by
  unfold zerosL
  polytime

@[fun_prop]
theorem zerosL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ zerosL (f a)) input (encList encNat) :=
  zerosL_polyTime.comp hf

/-! ### Coefficients -/

theorem cutAL_polyTime : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ × ℕ ↦ cutAL p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encRat := by
  unfold cutAL
  polytime

@[fun_prop]
theorem cutAL_polyTime' {α : Type} {input : α ↪ List Bool} {f h i : α → ℕ} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encBits)
    (hh : ComputableInPolyTime h input encUnary) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ cutAL (f a) (g a) (h a) (i a)) input encRat :=
  cutAL_polyTime.comp ((hf.prod hg).prod (hh.prod hi))

theorem penAL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℚ × List ℚ × ℚ) × ℕ × ℕ × ℕ ↦
        penAL p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary (encPair (encList encRat) (encPair (encList encRat) encRat)))
        (encPair encUnary (encPair encUnary encUnary))) encRat := by
  unfold penAL
  have h0 : ComputableInPolyTime (fun p : (ℕ × List ℚ × List ℚ × ℚ) × ℕ × ℕ × ℕ ↦ p.1.2.2.2)
      (encPair (encPair encUnary (encPair (encList encRat) (encPair (encList encRat) encRat)))
        (encPair encUnary (encPair encUnary encUnary))) encRat := by polytime
  have h1 : ComputableInPolyTime (fun p : (ℕ × List ℚ × List ℚ × ℚ) × ℕ × ℕ × ℕ ↦
      p.1.2.1.getD (p.2.2.2 + p.1.1 * p.2.2.1 + p.1.1 * p.1.1 * p.2.1) 0)
      (encPair (encPair encUnary (encPair (encList encRat) (encPair (encList encRat) encRat)))
        (encPair encUnary (encPair encUnary encUnary))) encRat := by polytime
  have h2 : ComputableInPolyTime (fun p : (ℕ × List ℚ × List ℚ × ℚ) × ℕ × ℕ × ℕ ↦
      p.1.2.2.1.getD p.2.2.1 0)
      (encPair (encPair encUnary (encPair (encList encRat) (encPair (encList encRat) encRat)))
        (encPair encUnary (encPair encUnary encUnary))) encRat := by polytime
  have h3 : ComputableInPolyTime (fun p : (ℕ × List ℚ × List ℚ × ℚ) × ℕ × ℕ × ℕ ↦
      p.1.2.2.1.getD p.2.2.2 0)
      (encPair (encPair encUnary (encPair (encList encRat) (encPair (encList encRat) encRat)))
        (encPair encUnary (encPair encUnary encUnary))) encRat := by polytime
  exact ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_mul' h0 h1) h2) h3

@[fun_prop]
theorem penAL_polyTime' {α : Type} {input : α ↪ List Bool} {f l i j : α → ℕ} {Z b : α → List ℚ}
    {lp : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hZ : ComputableInPolyTime Z input (encList encRat))
    (hb : ComputableInPolyTime b input (encList encRat)) (hlp : ComputableInPolyTime lp input encRat)
    (hl : ComputableInPolyTime l input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ penAL (f a) (Z a) (b a) (lp a) (l a) (i a) (j a)) input encRat :=
  penAL_polyTime.comp ((hf.prod (hZ.prod (hb.prod hlp))).prod (hl.prod (hi.prod hj)))

theorem numEdgesL_polyTime : ComputableInPolyTime (fun p : ℕ × List Bool ↦ numEdgesL p.1 p.2)
    (encPair encUnary encBits) encNat := by
  unfold numEdgesL
  have hd : ComputableInPolyTime (fun p : ℕ × List Bool ↦ (List.range p.1).map fun i ↦ degL p.1 p.2 i)
      (encPair encUnary encBits) (encList encNat) := by
    have h := ComputableInPolyTime.mapWith (f := fun q : (ℕ × List Bool) × ℕ ↦ degL q.1.1 q.1.2 q.2)
      (ComputableInPolyTime.unary_to_binary.comp degL_polyTime) ComputableInPolyTime.id'
      (by polytime : ComputableInPolyTime (fun p : ℕ × List Bool ↦ List.range p.1)
        (encPair encUnary encBits) (encList encUnary))
    exact h
  have hs := ComputableInPolyTime.binary_sum.comp hd
  exact ComputableInPolyTime.binary_div' hs (ComputableInPolyTime.const 2)

@[fun_prop]
theorem numEdgesL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encBits) :
    ComputableInPolyTime (fun a ↦ numEdgesL (f a) (g a)) input encNat :=
  numEdgesL_polyTime.comp (hf.prod hg)

/-! ### Problems -/

/-- The cut objective. -/
def cutQuadL (n : ℕ) (adj : List Bool) : RawPoly :=
  rawQuadL n (cutAL n adj) (-((numEdgesL n adj : ℚ) / 2))

/-- The `l`-th penalty. -/
def penQuadL (n : ℕ) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (l : ℕ) : RawPoly :=
  rawQuadL n (penAL n ZL bL lp l) (-(lp * vL.getD l 0))

theorem scoreProblemL_eq (n k : ℕ) (adj : List Bool) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (D : ℕ) :
    scoreProblemL n k adj ZL bL lp vL D =
      cubeProblemL n D (cutQuadL n adj) ((List.range k).map fun l ↦ penQuadL n ZL bL lp vL l) := rfl

theorem decProblemL_eq (n k : ℕ) (ZL bL : List ℚ) (vL : List ℚ) (D : ℕ) :
    decProblemL n k ZL bL vL D =
      cubeProblemL n D [] ((List.range k).map fun l ↦ penQuadL n ZL bL 1 vL l) := rfl

theorem cutQuadL_polyTime : ComputableInPolyTime (fun p : ℕ × List Bool ↦ cutQuadL p.1 p.2)
    (encPair encUnary encBits) encRP := by
  unfold cutQuadL rawQuadL
  polytime

@[fun_prop]
theorem cutQuadL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encBits) :
    ComputableInPolyTime (fun a ↦ cutQuadL (f a) (g a)) input encRP :=
  cutQuadL_polyTime.comp (hf.prod hg)

theorem penQuadL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℚ × List ℚ) × (ℚ × List ℚ × ℕ) ↦
        penQuadL p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary (encPair (encList encRat) (encList encRat)))
        (encPair encRat (encPair (encList encRat) encUnary))) encRP := by
  unfold penQuadL rawQuadL
  polytime

@[fun_prop]
theorem penQuadL_polyTime' {α : Type} {input : α ↪ List Bool} {f l : α → ℕ} {Z b v : α → List ℚ}
    {lp : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hZ : ComputableInPolyTime Z input (encList encRat))
    (hb : ComputableInPolyTime b input (encList encRat)) (hlp : ComputableInPolyTime lp input encRat)
    (hv : ComputableInPolyTime v input (encList encRat)) (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun a ↦ penQuadL (f a) (Z a) (b a) (lp a) (v a) (l a)) input encRP :=
  penQuadL_polyTime.comp ((hf.prod (hZ.prod hb)).prod (hlp.prod (hv.prod hl)))

theorem cubeProblemL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × RawPoly × List RawPoly ↦ cubeProblemL p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encRP (encList encRP))) encPr := by
  unfold cubeProblemL rawBallL rawCubeL
  polytime

@[fun_prop]
theorem cubeProblemL_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ} {q : α → RawPoly}
    {qs : α → List RawPoly}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hq : ComputableInPolyTime q input encRP) (hqs : ComputableInPolyTime qs input (encList encRP)) :
    ComputableInPolyTime (fun a ↦ cubeProblemL (f a) (g a) (q a) (qs a)) input encPr :=
  cubeProblemL_polyTime.comp ((hf.prod hg).prod (hq.prod hqs))

theorem scoreProblemL_polyTime' {α : Type} {input : α ↪ List Bool} {fn fk fD : α → ℕ}
    {adj : α → List Bool} {Z b v : α → List ℚ} {lp : α → ℚ}
    (hn : ComputableInPolyTime fn input encUnary) (hk : ComputableInPolyTime fk input encUnary)
    (hadj : ComputableInPolyTime adj input encBits)
    (hZ : ComputableInPolyTime Z input (encList encRat)) (hb : ComputableInPolyTime b input (encList encRat))
    (hlp : ComputableInPolyTime lp input encRat) (hv : ComputableInPolyTime v input (encList encRat))
    (hD : ComputableInPolyTime fD input encUnary) :
    ComputableInPolyTime (fun a ↦ scoreProblemL (fn a) (fk a) (adj a) (Z a) (b a) (lp a) (v a) (fD a))
      input encPr := by
  simp only [scoreProblemL_eq]
  polytime

theorem decProblemL_polyTime' {α : Type} {input : α ↪ List Bool} {fn fk fD : α → ℕ}
    {Z b v : α → List ℚ}
    (hn : ComputableInPolyTime fn input encUnary) (hk : ComputableInPolyTime fk input encUnary)
    (hZ : ComputableInPolyTime Z input (encList encRat)) (hb : ComputableInPolyTime b input (encList encRat))
    (hv : ComputableInPolyTime v input (encList encRat))
    (hD : ComputableInPolyTime fD input encUnary) :
    ComputableInPolyTime (fun a ↦ decProblemL (fn a) (fk a) (Z a) (b a) (v a) (fD a)) input encPr := by
  simp only [decProblemL_eq]
  polytime

/-! ### Reading outputs -/

theorem coeffQL_eq' (n : ℕ) (out : RawPoly) (α : List ℕ) : coeffQL n out α =
    ((out.filter fun t ↦ (List.range n).all fun i ↦ natEqB (t.1.getD i 0) (α.getD i 0)).map Prod.snd).sum := by
  unfold coeffQL natEqB
  congr 3

theorem coeffQL_polyTime : ComputableInPolyTime (fun p : (ℕ × RawPoly) × List ℕ ↦ coeffQL p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encRP) (encList encNat)) encRat := by
  simp only [coeffQL_eq']
  polytime

@[fun_prop]
theorem coeffQL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {o : α → RawPoly}
    {e : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (ho : ComputableInPolyTime o input encRP)
    (he : ComputableInPolyTime e input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ coeffQL (f a) (o a) (e a)) input encRat :=
  coeffQL_polyTime.comp ((hf.prod ho).prod he)

/-- The cut part of the objective. -/
def evalCutL (n : ℕ) (out : RawPoly) (adj : List Bool) : ℚ :=
  evalQuadOutL n out (cutAL n adj) (-((numEdgesL n adj : ℚ) / 2))

/-- The `l`-th penalty of the objective. -/
def evalPenL (n : ℕ) (out : RawPoly) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (l : ℕ) : ℚ :=
  evalQuadOutL n out (penAL n ZL bL lp l) (-(lp * vL.getD l 0))

theorem objQL_eq (n k : ℕ) (adj : List Bool) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (out : RawPoly) :
    objQL n k adj ZL bL lp vL out =
      evalCutL n out adj + ((List.range k).map fun l ↦ evalPenL n out ZL bL lp vL l ^ 2).sum := rfl

theorem evalCutL_polyTime : ComputableInPolyTime (fun p : (ℕ × RawPoly) × List Bool ↦ evalCutL p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encRP) encBits) encRat := by
  unfold evalCutL evalQuadOutL
  polytime

@[fun_prop]
theorem evalCutL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {o : α → RawPoly}
    {g : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (ho : ComputableInPolyTime o input encRP)
    (hg : ComputableInPolyTime g input encBits) :
    ComputableInPolyTime (fun a ↦ evalCutL (f a) (o a) (g a)) input encRat :=
  evalCutL_polyTime.comp ((hf.prod ho).prod hg)

theorem evalPenL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × RawPoly) × (List ℚ × List ℚ) × (ℚ × List ℚ × ℕ) ↦
        evalPenL p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encPair encUnary encRP) (encPair (encPair (encList encRat) (encList encRat))
        (encPair encRat (encPair (encList encRat) encUnary)))) encRat := by
  unfold evalPenL evalQuadOutL
  have h1 : ComputableInPolyTime (fun p : (ℕ × RawPoly) × (List ℚ × List ℚ) × (ℚ × List ℚ × ℕ) ↦
      ((List.range p.1.1).map fun i ↦ ((List.range p.1.1).map fun j ↦
        penAL p.1.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2 i j * coeffQL p.1.1 p.1.2 (expPairL p.1.1 i j)).sum).sum)
      (encPair (encPair encUnary encRP) (encPair (encPair (encList encRat) (encList encRat))
        (encPair encRat (encPair (encList encRat) encUnary)))) encRat := by polytime
  have h2 : ComputableInPolyTime (fun p : (ℕ × RawPoly) × (List ℚ × List ℚ) × (ℚ × List ℚ × ℕ) ↦
      -(p.2.2.1 * p.2.2.2.1.getD p.2.2.2.2 0) * coeffQL p.1.1 p.1.2 (zerosL p.1.1))
      (encPair (encPair encUnary encRP) (encPair (encPair (encList encRat) (encList encRat))
        (encPair encRat (encPair (encList encRat) encUnary)))) encRat := by polytime
  exact ComputableInPolyTime.rat_add' h1 h2

@[fun_prop]
theorem evalPenL_polyTime' {α : Type} {input : α ↪ List Bool} {f l : α → ℕ} {o : α → RawPoly}
    {Z b v : α → List ℚ} {lp : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (ho : ComputableInPolyTime o input encRP)
    (hZ : ComputableInPolyTime Z input (encList encRat)) (hb : ComputableInPolyTime b input (encList encRat))
    (hlp : ComputableInPolyTime lp input encRat) (hv : ComputableInPolyTime v input (encList encRat))
    (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun a ↦ evalPenL (f a) (o a) (Z a) (b a) (lp a) (v a) (l a)) input encRat :=
  evalPenL_polyTime.comp ((hf.prod ho).prod ((hZ.prod hb).prod (hlp.prod (hv.prod hl))))

/-- The cut part of the table's score term. -/
def tabCutL (n D : ℕ) (θ : ℚ) (out : RawPoly) (adj : List Bool) : ℚ :=
  tabQuadL n D θ out (cutAL n adj) (-((numEdgesL n adj : ℚ) / 2))

/-- The `l`-th penalty of the table's score term. -/
def tabPenL (n D : ℕ) (θ : ℚ) (out : RawPoly) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (l : ℕ) : ℚ :=
  tabQuadL n D θ out (penAL n ZL bL lp l) (-(lp * vL.getD l 0))

theorem loQL_eq (n k : ℕ) (adj : List Bool) (ZL bL : List ℚ) (lp : ℚ) (vL : List ℚ) (D : ℕ)
    (out : RawPoly) (θ : ℚ) :
    loQL n k adj ZL bL lp vL D out θ =
      -(tabCutL n D θ out adj + ((List.range k).map fun l ↦ tabPenL n D θ out ZL bL lp vL l ^ 2).sum) :=
  rfl

theorem emptyTabL_polyTime : ComputableInPolyTime (fun p : (ℕ × ℚ) × RawPoly ↦ emptyTabL p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encRat) encRP) encRat := by
  unfold emptyTabL
  polytime

@[fun_prop]
theorem emptyTabL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {θ : α → ℚ}
    {o : α → RawPoly}
    (hf : ComputableInPolyTime f input encUnary) (hθ : ComputableInPolyTime θ input encRat)
    (ho : ComputableInPolyTime o input encRP) :
    ComputableInPolyTime (fun a ↦ emptyTabL (f a) (θ a) (o a)) input encRat :=
  emptyTabL_polyTime.comp ((hf.prod hθ).prod ho)

theorem pairTabL_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℚ × RawPoly) × ℕ × ℕ ↦
        pairTabL p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encRat encRP)) (encPair encUnary encUnary))
      encRat := by
  unfold pairTabL
  polytime

@[fun_prop]
theorem pairTabL_polyTime' {α : Type} {input : α ↪ List Bool} {f D i j : α → ℕ} {θ : α → ℚ}
    {o : α → RawPoly}
    (hf : ComputableInPolyTime f input encUnary) (hD : ComputableInPolyTime D input encUnary)
    (hθ : ComputableInPolyTime θ input encRat) (ho : ComputableInPolyTime o input encRP)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ pairTabL (f a) (D a) (θ a) (o a) (i a) (j a)) input encRat :=
  pairTabL_polyTime.comp (((hf.prod hD).prod (hθ.prod ho)).prod (hi.prod hj))

theorem tabCutL_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℚ × RawPoly) × List Bool ↦
        tabCutL p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encRat encRP)) encBits) encRat := by
  unfold tabCutL tabQuadL
  polytime

@[fun_prop]
theorem tabCutL_polyTime' {α : Type} {input : α ↪ List Bool} {f D : α → ℕ} {θ : α → ℚ}
    {o : α → RawPoly} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hD : ComputableInPolyTime D input encUnary)
    (hθ : ComputableInPolyTime θ input encRat) (ho : ComputableInPolyTime o input encRP)
    (hg : ComputableInPolyTime g input encBits) :
    ComputableInPolyTime (fun a ↦ tabCutL (f a) (D a) (θ a) (o a) (g a)) input encRat :=
  tabCutL_polyTime.comp (((hf.prod hD).prod (hθ.prod ho)).prod hg)

theorem tabPenL_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℚ × RawPoly) × (List ℚ × List ℚ) × (ℚ × List ℚ × ℕ) ↦
        tabPenL p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encRat encRP))
        (encPair (encPair (encList encRat) (encList encRat))
          (encPair encRat (encPair (encList encRat) encUnary)))) encRat := by
  unfold tabPenL tabQuadL
  have h1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℚ × RawPoly) × (List ℚ × List ℚ) × (ℚ × List ℚ × ℕ) ↦
      ((List.range p.1.1.1).map fun i ↦ ((List.range p.1.1.1).map fun j ↦
        penAL p.1.1.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.2 i j *
          pairTabL p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 i j).sum).sum)
      (encPair (encPair (encPair encUnary encUnary) (encPair encRat encRP))
        (encPair (encPair (encList encRat) (encList encRat))
          (encPair encRat (encPair (encList encRat) encUnary)))) encRat := by polytime
  have h2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℚ × RawPoly) × (List ℚ × List ℚ) × (ℚ × List ℚ × ℕ) ↦
      -(p.2.2.1 * p.2.2.2.1.getD p.2.2.2.2 0) * emptyTabL p.1.1.1 p.1.2.1 p.1.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encRat encRP))
        (encPair (encPair (encList encRat) (encList encRat))
          (encPair encRat (encPair (encList encRat) encUnary)))) encRat := by polytime
  exact ComputableInPolyTime.rat_add' h1 h2

@[fun_prop]
theorem tabPenL_polyTime' {α : Type} {input : α ↪ List Bool} {f D l : α → ℕ} {θ lp : α → ℚ}
    {o : α → RawPoly} {Z b v : α → List ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hD : ComputableInPolyTime D input encUnary)
    (hθ : ComputableInPolyTime θ input encRat) (ho : ComputableInPolyTime o input encRP)
    (hZ : ComputableInPolyTime Z input (encList encRat)) (hb : ComputableInPolyTime b input (encList encRat))
    (hlp : ComputableInPolyTime lp input encRat) (hv : ComputableInPolyTime v input (encList encRat))
    (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun a ↦ tabPenL (f a) (D a) (θ a) (o a) (Z a) (b a) (lp a) (v a) (l a))
      input encRat :=
  tabPenL_polyTime.comp (((hf.prod hD).prod (hθ.prod ho)).prod ((hZ.prod hb).prod (hlp.prod (hv.prod hl))))

end MaxCut.TM
