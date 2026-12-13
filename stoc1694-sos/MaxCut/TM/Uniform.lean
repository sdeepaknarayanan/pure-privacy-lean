module

public import MaxCut.TM.Bounds

@[expose] public section

/-!
# The uniform algorithm

`UF sv a N` runs the algorithm on `a = (ct, ((n, adj), r))`: the constants tuple, the encoded
graph and the coins, with the pad `N`. It reads `n` in unary as `min |adj| n`, computes the
parameter tuple with the coin count `|r|` as cap, and runs `algF` on the first `coinsOf` coins.
`UF_polyTime`: it is computable in polynomial time for a polynomial-time `sv`. `UF_eq`: on a graph
with `coinsFn` coins, for `ct = ctOf c`, it is `alg solve c.par` when `sv (N, ·)` agrees with the
solver and `2^t ≤ log₂ N`.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver SBM1694FiniteWalk PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid

namespace MaxCut.TM

/-- `(ct, ((n, adj), r))`. -/
abbrev UIn := CT × ((ℕ × List Bool) × List Bool)

abbrev encU : UIn ↪ List Bool := encPair encCT (encPair (encPair encNat encBits) encBits)

/-- `n` in unary. -/
def nU (a : UIn) : ℕ := min a.2.1.2.length a.2.1.1

/-- The coin count of a parameter tuple. -/
def coinsT (p : PT) : ℕ := p.1.1.2.1 + (p.1.2.1.2.2 + (p.1.2.2.1 + (p.2.2.2.1.2.2.2.2 + p.2.2.2.2.1)))

/-- The parameter tuple of an input. -/
def pU (a : UIn) : PT := parT a.1 (nU a) a.2.2.length

/-- **The uniform algorithm.** -/
def UF (sv : ℕ × Input → Output) (a : UIn) (N : ℕ) : List Bool :=
  if 0 < nU a then algF sv N (pU a) (nU a) a.2.1.2 (a.2.2.take (coinsT (pU a))) else []

theorem nU_polyTime : ComputableInPolyTime nU encU encUnary := by
  unfold nU
  exact ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)

theorem pU_polyTime : ComputableInPolyTime pU encU encPT := by
  unfold pU
  exact ComputableInPolyTime.comp (f := fun x : (CT × ℕ) × ℕ ↦ parT x.1.1 x.1.2 x.2)
    (g := fun a : UIn ↦ ((a.1, nU a), a.2.2.length)) parT_polyTime
    (((by polytime : ComputableInPolyTime (fun a : UIn ↦ a.1) encU encCT).prod nU_polyTime).prod
      (by polytime))

theorem coinsT_polyTime : ComputableInPolyTime coinsT encPT encUnary := by
  unfold coinsT; polytime

section

variable {sv : ℕ × Input → Output} (hsv : ComputableInPolyTime sv encIn' encOut')
include hsv

theorem UF_polyTime : ComputableInPolyTime (fun q : UIn × ℕ ↦ UF sv q.1 q.2) (encPair encU encUnary) encBits := by
  unfold UF
  have hn := nU_polyTime.comp (ComputableInPolyTime.fst encU encUnary)
  have hp := pU_polyTime.comp (ComputableInPolyTime.fst encU encUnary)
  have hin : ComputableInPolyTime (fun q : UIn × ℕ ↦ ((q.2, pU q.1), (nU q.1, q.1.2.1.2,
      q.1.2.2.take (coinsT (pU q.1))))) (encPair encU encUnary) encFIn :=
    ((by polytime : ComputableInPolyTime (fun q : UIn × ℕ ↦ q.2) _ encUnary).prod hp).prod
      (hn.prod ((by polytime : ComputableInPolyTime (fun q : UIn × ℕ ↦ q.1.2.1.2) _ encBits).prod
        (ComputableInPolyTime.bitsTakeWithInput (by polytime) (coinsT_polyTime.comp hp))))
  have halg := (algF_polyTime hsv).comp hin
  have htest : ComputableInPolyTime (fun q : UIn × ℕ ↦ decide (0 < nU q.1)) (encPair encU encUnary) encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hn
  have h := ComputableInPolyTime.ite' htest halg (ComputableInPolyTime.const [])
  have e : (fun q : UIn × ℕ ↦ if 0 < nU q.1 then algF sv q.2 (pU q.1) (nU q.1) q.1.2.1.2
      (List.take (coinsT (pU q.1)) q.1.2.2) else []) = fun x : UIn × ℕ ↦ if decide (0 < nU x.1) = true then
      ((fun x : FIn ↦ algF sv x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) ∘ fun q : UIn × ℕ ↦
        ((q.2, pU q.1), nU q.1, q.1.2.1.2, List.take (coinsT (pU q.1)) q.1.2.2)) x else [] := by
    funext q; simp only [decide_eq_true_eq, Function.comp]
  rw [e]; exact h

end

/-! ### Agreement with the algorithm -/

theorem le_length_encGraph (x : Graph) : x.1 ≤ (encGraph x).length := by
  have h1 : (encGraph x).length = 2 * (encNat x.1).length + 1 + (adjTable x).length := by
    show (encPair encNat encBits (x.1, adjTable x)).length = _
    rw [length_encPair]; rfl
  have h2 : (adjTable x).length = x.1 * x.1 := by simp [adjTable]
  have h3 : x.1 ≤ x.1 * x.1 := Nat.le_mul_self _
  omega

theorem coinsOf_le_coinsFn (Pf : ℕ → Par) (x : Graph) :
    coinsOf (Pf x.1) x.1 ≤ coinsFn Pf (encGraph x).length := by
  unfold coinsFn
  exact Finset.le_sup (f := fun n ↦ coinsOf (Pf n) n)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (le_length_encGraph x)))

theorem nU_eq (ct : CT) (x : Graph) (r : List Bool) : nU (ct, ((x.1, adjTable x), r)) = x.1 := by
  unfold nU
  have h2 : (adjTable x).length = x.1 * x.1 := by simp [adjTable]
  simp only [h2]
  exact min_eq_right (Nat.le_mul_self _)

theorem coinsT_ptOf (P : Par) (T2 n : ℕ) : coinsT (ptOf P T2 n) = coinsOf P n := rfl

/-- **The uniform algorithm is the algorithm** on graphs with `coinsFn` coins. -/
theorem UF_eq (solve : Input → Output) (sv : ℕ × Input → Output) (N : ℕ) (c : Const) (he : 0 < c.e)
    (x : Graph) (r : List Bool) (hr : r.length = coinsFn c.par (encGraph x).length)
    (hsv : SolverAgrees solve sv N (c.par x.1) x.2) (hcap : 2 ^ c.t ≤ Nat.log 2 N) :
    UF sv (ctOf c, ((x.1, adjTable x), r)) N = alg solve c.par (x, r) := by
  obtain ⟨n, G⟩ := x
  unfold UF alg
  rw [nU_eq]
  by_cases hn : 0 < n
  · rw [if_pos hn, dif_pos hn]
    have hco : coinsOf (c.par n) n ≤ r.length := hr ▸ coinsOf_le_coinsFn c.par ⟨n, G⟩
    have hnU : nU (ctOf c, ((n, adjTable ⟨n, G⟩), r)) = n := nU_eq (ctOf c) ⟨n, G⟩ r
    have hp : pU (ctOf c, ((n, adjTable ⟨n, G⟩), r)) = ptOf (c.par n) (2 ^ c.t) n := by
      unfold pU
      rw [hnU]
      exact parT_eq c n _ ((M_le_coinsOf c he).trans hco) ((atom_le_coinsOf c he).trans hco)
    rw [hp, coinsT_ptOf, ← algL_eq_algF]
    exact (algL_eq solve sv N (c.par n) hn G hsv _ hcap _).symm
  · rw [if_neg hn, dif_neg hn]

end MaxCut.TM
