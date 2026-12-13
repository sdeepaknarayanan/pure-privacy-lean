module

public import MaxCut.TM.AlgCert
public import MaxCut.Params
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

@[expose] public section

/-!
# Computing the parameters

The constants are given as a tuple `ct = ctOf c`, with the naturals in unary and `2^t` in unary
beside `t`. `parT ct n L` computes the parameter tuple for `n` vertices; the two ceilings that are
not logarithms, `M` and `⌈2 λ W⌉`, are capped at `L` (the number of coins). `parT_eq`: it is
`ptOf (c.par n) (2^t) n` when both are at most `L`.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver SBM1694FiniteWalk PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid

namespace MaxCut.TM

/-! ### Ceilings and logarithms of rationals -/

theorem natCeil_eq (x : ℚ) : ⌈x⌉₊ = (-(Rat.floor (-x))).toNat := by
  rw [← Int.ceil_toNat]
  congr 1

theorem natCeil_polyTime : ComputableInPolyTime (fun x : ℚ ↦ ⌈x⌉₊) encRat encNat := by
  simp only [natCeil_eq]
  exact ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_neg.comp
    (ComputableInPolyTime.rat_floor.comp ComputableInPolyTime.rat_neg))

@[fun_prop]
theorem natCeil_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ ⌈f a⌉₊) input encNat := natCeil_polyTime.comp hf

theorem clogQ_polyTime : ComputableInPolyTime clogQ encRat encUnary :=
  ComputableInPolyTime.binary_clog_two.comp natCeil_polyTime

@[fun_prop]
theorem clogQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ clogQ (f a)) input encUnary := clogQ_polyTime.comp hf

theorem ceilLog₂_polyTime : ComputableInPolyTime ceilLog₂ encRat encUnary := by
  unfold ceilLog₂
  exact ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_sub'
    natCeil_polyTime (ComputableInPolyTime.const 1))

@[fun_prop]
theorem ceilLog₂_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ ceilLog₂ (f a)) input encUnary := ceilLog₂_polyTime.comp hf

/-! ### The constants as a tuple -/

/-- `((e, ηq, βR, βS), (rN, s', t, 2^t, w, lp, Dr, K₀))`. -/
abbrev CT := (ℚ × ℚ × ℚ × ℚ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)

abbrev encCT : CT ↪ List Bool :=
  encPair (encPair encRat (encPair encRat (encPair encRat encRat)))
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair encUnary encUnary)))))))

def ctOf (c : Const) : CT :=
  ((c.e, c.ηq, c.βR, c.βS), (c.rN, c.s', c.t, 2 ^ c.t, c.w, c.lp, c.Dr, c.K₀))

def cOf (ct : CT) : Const where
  e := ct.1.1
  ηq := ct.1.2.1
  rN := ct.2.1
  s' := ct.2.2.1
  t := ct.2.2.2.1
  w := ct.2.2.2.2.2.1
  lp := ct.2.2.2.2.2.2.1
  Dr := ct.2.2.2.2.2.2.2.1
  K₀ := ct.2.2.2.2.2.2.2.2
  βR := ct.1.2.2.1
  βS := ct.1.2.2.2

theorem cOf_ctOf (c : Const) : cOf (ctOf c) = c := rfl

/-! ### Capped walk schedule -/

def atomExpC (L k M : ℕ) (osc : ℚ) : ℕ := min L ⌈2 * osc⌉₊ + k + k * M.size + 2

def walkErrorC (L k M : ℕ) (lam W : ℚ) : ℚ :=
  logError lam * (1 / (2 : ℚ) ^ atomExpC L k M (lam * W)) / 16

def stepsC (L k M : ℕ) (lam W : ℚ) : ℕ :=
  walkSteps k M (atomExpC L k M (lam * W)) (ceilLog₂ (1 / walkErrorC L k M lam W))

def rowWidthC (L k M : ℕ) (lam W : ℚ) : ℚ := walkErrorC L k M lam W / (8 * (k : ℚ) * (stepsC L k M lam W : ℚ))

def rowBitsC (L k M : ℕ) (lam W : ℚ) : ℕ := ceilLog₂ (1 / rowWidthC L k M lam W)

section Capped

variable {L k M : ℕ} {lam W : ℚ} (h : ⌈2 * (lam * W)⌉₊ ≤ L)
include h

theorem atomExpC_eq : atomExpC L k M (lam * W) = atomExponent k M (lam * W) := by
  unfold atomExpC atomExponent; rw [min_eq_right h]

theorem walkErrorC_eq : walkErrorC L k M lam W = walkError k M lam W := by
  unfold walkErrorC walkError; rw [atomExpC_eq h]

theorem stepsC_eq : stepsC L k M lam W = steps k M lam W := by
  unfold stepsC steps; rw [atomExpC_eq h, walkErrorC_eq h]

theorem rowWidthC_eq : rowWidthC L k M lam W = rowWidth k M lam W := by
  unfold rowWidthC rowWidth; rw [walkErrorC_eq h, stepsC_eq h]

theorem rowBitsC_eq : rowBitsC L k M lam W = rowBits k M lam W := by
  unfold rowBitsC rowBits; rw [rowWidthC_eq h]

end Capped

/-! ### The `D`-dependent constants, with `D` given -/

def BqT (n D : ℕ) : ℚ := (1 + 3 * (n : ℚ)) ^ (D / 2)

def KδT (n D : ℕ) (Q : ℚ) : ℚ := 4 * Q + 2 * D * 2 ^ n * (Q + Q * BqT n D)

def K₁T (c : Const) (n D : ℕ) : ℚ := 1 + KδT n D (c.Q₁ n) * (1 + c.k n * (1 + 2 * c.Q₁ n * BqT n D))

/-! ### The parameter tuple -/

/-- The parameter tuple for `n` vertices, with the coin count `L` as cap. -/
def parT (ct : CT) (n L : ℕ) : PT :=
  (((Const.qR (cOf ct) n, n * Const.qR (cOf ct) n, (cOf ct).βR, (cOf ct).w),
      (Const.s (cOf ct) n, Const.k (cOf ct) n, Const.k (cOf ct) n * (n * n)),
      (stepsC L (Const.k (cOf ct) n) (min L (Const.M (cOf ct) n)) (cOf ct).lam (Const.Wq (cOf ct) n) *
          rowBitsC L (Const.k (cOf ct) n) (min L (Const.M (cOf ct) n)) (cOf ct).lam (Const.Wq (cOf ct) n),
        rowBitsC L (Const.k (cOf ct) n) (min L (Const.M (cOf ct) n)) (cOf ct).lam (Const.Wq (cOf ct) n),
        stepsC L (Const.k (cOf ct) n) (min L (Const.M (cOf ct) n)) (cOf ct).lam (Const.Wq (cOf ct) n))),
    (((cOf ct).lp, 6 + 2 * ct.2.2.2.2.1),
      (1 / 2 ^ clogQ (K₁T (cOf ct) n (6 + 2 * ct.2.2.2.2.1) * (1 + 3 * 2 ^ Const.k (cOf ct) n * (cOf ct).lam /
          (rowWidthC L (Const.k (cOf ct) n) (min L (Const.M (cOf ct) n)) (cOf ct).lam (Const.Wq (cOf ct) n) *
            Const.k (cOf ct) n))),
        1 / 2 ^ clogQ (K₁T (cOf ct) n (6 + 2 * ct.2.2.2.2.1) * (1 + 3 * 2 ^ Const.k (cOf ct) n * (cOf ct).lam /
          (rowWidthC L (Const.k (cOf ct) n) (min L (Const.M (cOf ct) n)) (cOf ct).lam (Const.Wq (cOf ct) n) *
            Const.k (cOf ct) n))),
        2 * (1 / 2 ^ clogQ (K₁T (cOf ct) n (6 + 2 * ct.2.2.2.2.1) * (1 + 3 * 2 ^ Const.k (cOf ct) n *
          (cOf ct).lam / (rowWidthC L (Const.k (cOf ct) n) (min L (Const.M (cOf ct) n)) (cOf ct).lam
            (Const.Wq (cOf ct) n) * Const.k (cOf ct) n)))) * ((6 + 2 * ct.2.2.2.2.1 : ℕ) : ℚ) * 2 ^ n),
      (Const.R (cOf ct) n, min L (Const.M (cOf ct) n), (cOf ct).lam,
        clogQ (4 * 2 ^ Const.k (cOf ct) n / (rowWidthC L (Const.k (cOf ct) n) (min L (Const.M (cOf ct) n))
          (cOf ct).lam (Const.Wq (cOf ct) n) * Const.k (cOf ct) n)) + 1)),
    ((1 / 2 ^ clogQ (1600 * (cOf ct).rN * (1 + Const.s (cOf ct) n * KδT n (6 + 2 * ct.2.2.2.2.1)
          (Const.Q₂ (cOf ct) n)) ^ 2 / (cOf ct).ηq ^ 2),
        1 / 2 ^ clogQ (1600 * (cOf ct).rN * (1 + Const.s (cOf ct) n * KδT n (6 + 2 * ct.2.2.2.2.1)
          (Const.Q₂ (cOf ct) n)) ^ 2 / (cOf ct).ηq ^ 2),
        2 * (1 / 2 ^ clogQ (1600 * (cOf ct).rN * (1 + Const.s (cOf ct) n * KδT n (6 + 2 * ct.2.2.2.2.1)
          (Const.Q₂ (cOf ct) n)) ^ 2 / (cOf ct).ηq ^ 2)) * ((6 + 2 * ct.2.2.2.2.1 : ℕ) : ℚ) * 2 ^ n),
      ((cOf ct).t, clogQ (40 * (2 + (ct.2.2.2.2.1 : ℚ) * (4 + (n : ℚ) * n)) / (cOf ct).ηq),
        ct.2.2.2.2.1, 15,
        (15 + 1) * ((cOf ct).t + (2 * ct.2.2.2.2.1 * clogQ (40 * (2 + (ct.2.2.2.2.1 : ℚ) * (4 + (n : ℚ) * n)) /
          (cOf ct).ηq) + n * clogQ (40 * (2 + (ct.2.2.2.2.1 : ℚ) * (4 + (n : ℚ) * n)) / (cOf ct).ηq)))),
      (Const.qS (cOf ct) n, (cOf ct).βS)))

/-- **The parameter tuple** is that of `c.par n` when the capped ceilings are at most `L`. -/
theorem parT_eq (c : Const) (n L : ℕ) (hM : c.M n ≤ L) (hA : ⌈2 * (c.lam * c.Wq n)⌉₊ ≤ L) :
    parT (ctOf c) n L = ptOf (c.par n) (2 ^ c.t) n := by
  unfold parT ptOf
  simp only [cOf_ctOf]
  rw [min_eq_right hM]
  simp only [ctOf]
  simp only [stepsC_eq (k := c.k n) (M := c.M n) hA, rowBitsC_eq (k := c.k n) (M := c.M n) hA,
    rowWidthC_eq (k := c.k n) (M := c.M n) hA]
  simp only [Const.par, Par.c₁, Par.c₂, Par.c₃, Par.c₅, Par.walkBits, Par.walkSteps, Par.k,
    attemptCoins, Const.D, Const.ι₁, Const.ι₂, Const.K₁, Const.Kδ, Const.Bq, K₁T, KδT, BqT, Const.rw,
    Const.N, Const.qr, Const.k]
  push_cast
  rfl

/-! ### Certificates of the pieces -/

/-- `((ct, n), L)`. -/
abbrev encPI : (CT × ℕ) × ℕ ↪ List Bool := encPair (encPair encCT encUnary) encUnary

theorem sqrt_eq_min (X : ℕ) : Nat.sqrt X = min (X + 1) (Nat.sqrt X) :=
  (min_eq_right ((Nat.sqrt_le_self X).trans (Nat.le_succ X))).symm

theorem cs_polyTime : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ Const.s (cOf x.1.1) x.1.2) encPI encUnary := by
  unfold Const.s Const.X cOf
  simp only
  rw [show (fun x : (CT × ℕ) × ℕ ↦ Nat.sqrt (x.1.1.2.2.2.2.2.2.2.1 * x.1.2 * (4 * x.1.1.2.2.1) +
      x.1.1.2.2.2.2.2.2.2.2) + 1) = fun x ↦ min ((x.1.1.2.2.2.2.2.2.2.1 * x.1.2 * (4 * x.1.1.2.2.1) +
        x.1.1.2.2.2.2.2.2.2.2) + 1) (Nat.sqrt (x.1.1.2.2.2.2.2.2.2.1 * x.1.2 * (4 * x.1.1.2.2.1) +
        x.1.1.2.2.2.2.2.2.2.2)) + 1 from funext fun x ↦ by rw [← sqrt_eq_min]]
  have hX : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ x.1.1.2.2.2.2.2.2.2.1 * x.1.2 * (4 * x.1.1.2.2.1) +
      x.1.1.2.2.2.2.2.2.2.2) encPI encUnary := by polytime
  have hm := ComputableInPolyTime.binary_min_unary'
    ((by polytime : ComputableInPolyTime (fun m : ℕ ↦ m + 1) encUnary encUnary).comp hX)
    (ComputableInPolyTime.binary_sqrt' (ComputableInPolyTime.unary_to_binary.comp hX))
  exact (by polytime : ComputableInPolyTime (fun m : ℕ ↦ m + 1) encUnary encUnary).comp hm

@[fun_prop]
theorem cs_polyTime' {α : Type} {input : α ↪ List Bool} {x : α → (CT × ℕ) × ℕ}
    (hx : ComputableInPolyTime x input encPI) :
    ComputableInPolyTime (fun a ↦ Const.s (cOf (x a).1.1) (x a).1.2) input encUnary :=
  ComputableInPolyTime.comp (f := fun x : (CT × ℕ) × ℕ ↦ Const.s (cOf x.1.1) x.1.2) (g := x) cs_polyTime hx

theorem ck_polyTime : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ Const.k (cOf x.1.1) x.1.2) encPI encUnary := by
  unfold Const.k
  have := cs_polyTime
  polytime

theorem atomExpC_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ ↦ atomExpC p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) encRat) encUnary := by
  unfold atomExpC
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ ↦ min p.1.1 ⌈2 * p.2⌉₊)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encRat) encUnary :=
    ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)
  have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ ↦ Nat.size p.1.2.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encRat) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  polytime

abbrev encSch : (ℕ × ℕ × ℕ) × ℚ × ℚ ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encRat encRat)

@[fun_prop]
theorem atomExpC_polyTime' {α : Type} {input : α ↪ List Bool} {L k M : α → ℕ} {o : α → ℚ}
    (hL : ComputableInPolyTime L input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hM : ComputableInPolyTime M input encUnary) (ho : ComputableInPolyTime o input encRat) :
    ComputableInPolyTime (fun a ↦ atomExpC (L a) (k a) (M a) (o a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ × ℕ) × ℚ ↦ atomExpC p.1.1 p.1.2.1 p.1.2.2 p.2)
    (g := fun a ↦ ((L a, k a, M a), o a)) atomExpC_polyTime ((hL.prod (hk.prod hM)).prod ho)

theorem logError_polyTime : ComputableInPolyTime logError encRat encRat := by
  unfold logError; polytime

@[fun_prop]
theorem logError_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ logError (f a)) input encRat := logError_polyTime.comp hf

theorem walkErrorC_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦
    walkErrorC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) encSch encRat := by
  unfold walkErrorC; polytime

@[fun_prop]
theorem walkErrorC_polyTime' {α : Type} {input : α ↪ List Bool} {L k M : α → ℕ} {lam W : α → ℚ}
    (hL : ComputableInPolyTime L input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hM : ComputableInPolyTime M input encUnary) (hl : ComputableInPolyTime lam input encRat)
    (hW : ComputableInPolyTime W input encRat) :
    ComputableInPolyTime (fun a ↦ walkErrorC (L a) (k a) (M a) (lam a) (W a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦ walkErrorC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (g := fun a ↦ ((L a, k a, M a), (lam a, W a))) walkErrorC_polyTime ((hL.prod (hk.prod hM)).prod (hl.prod hW))

theorem stepsC_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦
    stepsC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) encSch encUnary := by
  unfold stepsC walkSteps; polytime

@[fun_prop]
theorem stepsC_polyTime' {α : Type} {input : α ↪ List Bool} {L k M : α → ℕ} {lam W : α → ℚ}
    (hL : ComputableInPolyTime L input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hM : ComputableInPolyTime M input encUnary) (hl : ComputableInPolyTime lam input encRat)
    (hW : ComputableInPolyTime W input encRat) :
    ComputableInPolyTime (fun a ↦ stepsC (L a) (k a) (M a) (lam a) (W a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦ stepsC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (g := fun a ↦ ((L a, k a, M a), (lam a, W a))) stepsC_polyTime ((hL.prod (hk.prod hM)).prod (hl.prod hW))

theorem rowWidthC_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦
    rowWidthC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) encSch encRat := by
  unfold rowWidthC
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦
      ((stepsC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 : ℕ) : ℚ)) encSch encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp stepsC_polyTime)
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦ ((p.1.2.1 : ℕ) : ℚ)) encSch encRat := by
    polytime
  exact ComputableInPolyTime.rat_div' walkErrorC_polyTime
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 8) hk) hs)

@[fun_prop]
theorem rowWidthC_polyTime' {α : Type} {input : α ↪ List Bool} {L k M : α → ℕ} {lam W : α → ℚ}
    (hL : ComputableInPolyTime L input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hM : ComputableInPolyTime M input encUnary) (hl : ComputableInPolyTime lam input encRat)
    (hW : ComputableInPolyTime W input encRat) :
    ComputableInPolyTime (fun a ↦ rowWidthC (L a) (k a) (M a) (lam a) (W a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦ rowWidthC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (g := fun a ↦ ((L a, k a, M a), (lam a, W a))) rowWidthC_polyTime ((hL.prod (hk.prod hM)).prod (hl.prod hW))

theorem rowBitsC_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦
    rowBitsC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) encSch encUnary := by
  unfold rowBitsC; polytime

@[fun_prop]
theorem rowBitsC_polyTime' {α : Type} {input : α ↪ List Bool} {L k M : α → ℕ} {lam W : α → ℚ}
    (hL : ComputableInPolyTime L input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hM : ComputableInPolyTime M input encUnary) (hl : ComputableInPolyTime lam input encRat)
    (hW : ComputableInPolyTime W input encRat) :
    ComputableInPolyTime (fun a ↦ rowBitsC (L a) (k a) (M a) (lam a) (W a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ ↦ rowBitsC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (g := fun a ↦ ((L a, k a, M a), (lam a, W a))) rowBitsC_polyTime ((hL.prod (hk.prod hM)).prod (hl.prod hW))

/-! ### The constants as functions of the tuple -/

def sT (ct : CT) (n : ℕ) : ℕ := Const.s (cOf ct) n
def kT (ct : CT) (n : ℕ) : ℕ := Const.k (cOf ct) n
def lamT (ct : CT) : ℚ := (cOf ct).lam
def RT (ct : CT) (n : ℕ) : ℚ := Const.R (cOf ct) n
def WqT (ct : CT) (n : ℕ) : ℚ := Const.Wq (cOf ct) n
def MT (ct : CT) (n L : ℕ) : ℕ := min L (Const.M (cOf ct) n)
def qRT (ct : CT) (n : ℕ) : ℕ := Const.qR (cOf ct) n
def qST (ct : CT) (n : ℕ) : ℕ := Const.qS (cOf ct) n
def Q₁T (ct : CT) (n : ℕ) : ℚ := Const.Q₁ (cOf ct) n
def Q₂T (ct : CT) (n : ℕ) : ℚ := Const.Q₂ (cOf ct) n
def K₁TT (ct : CT) (n D : ℕ) : ℚ := K₁T (cOf ct) n D

abbrev encCN : CT × ℕ ↪ List Bool := encPair encCT encUnary

theorem sT_polyTime : ComputableInPolyTime (fun p : CT × ℕ ↦ sT p.1 p.2) encCN encUnary := by
  have h := cs_polyTime.comp (f := fun x : (CT × ℕ) × ℕ ↦ Const.s (cOf x.1.1) x.1.2)
    (g := fun p : CT × ℕ ↦ (p, 0)) (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))
  exact h

theorem kT_polyTime : ComputableInPolyTime (fun p : CT × ℕ ↦ kT p.1 p.2) encCN encUnary := by
  unfold kT Const.k
  exact (by polytime : ComputableInPolyTime (fun m : ℕ ↦ m ^ 2) encUnary encUnary).comp sT_polyTime

theorem lamT_polyTime : ComputableInPolyTime lamT encCT encRat := by
  unfold lamT Const.lam; dsimp only [cOf]; polytime

theorem RT_polyTime : ComputableInPolyTime (fun p : CT × ℕ ↦ RT p.1 p.2) encCN encRat := by
  unfold RT Const.R; polytime

@[fun_prop]
theorem kT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ kT (ct a) (n a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : CT × ℕ ↦ kT p.1 p.2) (g := fun a ↦ (ct a, n a)) kT_polyTime (hc.prod hn)

@[fun_prop]
theorem sT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ sT (ct a) (n a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : CT × ℕ ↦ sT p.1 p.2) (g := fun a ↦ (ct a, n a)) sT_polyTime (hc.prod hn)

@[fun_prop]
theorem lamT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT}
    (hc : ComputableInPolyTime ct input encCT) : ComputableInPolyTime (fun a ↦ lamT (ct a)) input encRat :=
  lamT_polyTime.comp hc

@[fun_prop]
theorem RT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ RT (ct a) (n a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : CT × ℕ ↦ RT p.1 p.2) (g := fun a ↦ (ct a, n a)) RT_polyTime (hc.prod hn)

@[fun_prop]
theorem kT_polyTime_bin' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ kT (ct a) (n a)) input encNat :=
  ComputableInPolyTime.unary_to_binary.comp (kT_polyTime' hc hn)

theorem k_eq_kT (ct : CT) (n : ℕ) : Const.k (cOf ct) n = kT ct n := rfl
theorem s_eq_sT (ct : CT) (n : ℕ) : Const.s (cOf ct) n = sT ct n := rfl
theorem R_eq_RT (ct : CT) (n : ℕ) : Const.R (cOf ct) n = RT ct n := rfl
theorem lam_eq_lamT (ct : CT) : (cOf ct).lam = lamT ct := rfl

theorem WqT_polyTime : ComputableInPolyTime (fun p : CT × ℕ ↦ WqT p.1 p.2) encCN encRat := by
  unfold WqT Const.Wq
  simp only [k_eq_kT, R_eq_RT]
  dsimp only [cOf]
  polytime

@[fun_prop]
theorem WqT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ WqT (ct a) (n a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : CT × ℕ ↦ WqT p.1 p.2) (g := fun a ↦ (ct a, n a)) WqT_polyTime (hc.prod hn)

theorem MT_polyTime : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ MT x.1.1 x.1.2 x.2) encPI encUnary := by
  unfold MT Const.M Const.Lv
  simp only [k_eq_kT, R_eq_RT, lam_eq_lamT]
  refine ComputableInPolyTime.binary_min_unary' (by polytime) ?_
  dsimp only [cOf]
  polytime

@[fun_prop]
theorem MT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n L : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary)
    (hL : ComputableInPolyTime L input encUnary) :
    ComputableInPolyTime (fun a ↦ MT (ct a) (n a) (L a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun x : (CT × ℕ) × ℕ ↦ MT x.1.1 x.1.2 x.2) (g := fun a ↦ ((ct a, n a), L a))
    MT_polyTime ((hc.prod hn).prod hL)

theorem qRT_polyTime : ComputableInPolyTime (fun p : CT × ℕ ↦ qRT p.1 p.2) encCN encUnary := by
  unfold qRT Const.qR Const.aR; dsimp only [cOf]; polytime

theorem qST_polyTime : ComputableInPolyTime (fun p : CT × ℕ ↦ qST p.1 p.2) encCN encUnary := by
  unfold qST Const.qS Const.aS; dsimp only [cOf]; polytime

theorem Q₁T_polyTime : ComputableInPolyTime (fun p : CT × ℕ ↦ Q₁T p.1 p.2) encCN encRat := by
  unfold Q₁T Const.Q₁; simp only [R_eq_RT]; dsimp only [cOf]; polytime

theorem Q₂T_polyTime : ComputableInPolyTime (fun p : CT × ℕ ↦ Q₂T p.1 p.2) encCN encRat := by
  unfold Q₂T Const.Q₂; simp only [R_eq_RT]; polytime

@[fun_prop]
theorem MT_polyTime_bin' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n L : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary)
    (hL : ComputableInPolyTime L input encUnary) :
    ComputableInPolyTime (fun a ↦ MT (ct a) (n a) (L a)) input encNat :=
  ComputableInPolyTime.unary_to_binary.comp (MT_polyTime' hc hn hL)

@[fun_prop]
theorem sT_polyTime_bin' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ sT (ct a) (n a)) input encNat :=
  ComputableInPolyTime.unary_to_binary.comp (sT_polyTime' hc hn)

@[fun_prop]
theorem qRT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ qRT (ct a) (n a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : CT × ℕ ↦ qRT p.1 p.2) (g := fun a ↦ (ct a, n a)) qRT_polyTime (hc.prod hn)

@[fun_prop]
theorem qST_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ qST (ct a) (n a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : CT × ℕ ↦ qST p.1 p.2) (g := fun a ↦ (ct a, n a)) qST_polyTime (hc.prod hn)

@[fun_prop]
theorem Q₁T_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ Q₁T (ct a) (n a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : CT × ℕ ↦ Q₁T p.1 p.2) (g := fun a ↦ (ct a, n a)) Q₁T_polyTime (hc.prod hn)

@[fun_prop]
theorem Q₂T_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ Q₂T (ct a) (n a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : CT × ℕ ↦ Q₂T p.1 p.2) (g := fun a ↦ (ct a, n a)) Q₂T_polyTime (hc.prod hn)

theorem BqT_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ BqT p.1 p.2) (encPair encUnary encUnary) encRat := by
  unfold BqT; polytime

@[fun_prop]
theorem BqT_polyTime' {α : Type} {input : α ↪ List Bool} {n D : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hD : ComputableInPolyTime D input encUnary) :
    ComputableInPolyTime (fun a ↦ BqT (n a) (D a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : ℕ × ℕ ↦ BqT p.1 p.2) (g := fun a ↦ (n a, D a)) BqT_polyTime (hn.prod hD)

theorem KδT_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ ↦ KδT p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encRat) encRat := by
  unfold KδT; polytime

@[fun_prop]
theorem KδT_polyTime' {α : Type} {input : α ↪ List Bool} {n D : α → ℕ} {Q : α → ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hD : ComputableInPolyTime D input encUnary)
    (hQ : ComputableInPolyTime Q input encRat) :
    ComputableInPolyTime (fun a ↦ KδT (n a) (D a) (Q a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ) × ℚ ↦ KδT p.1.1 p.1.2 p.2) (g := fun a ↦ ((n a, D a), Q a))
    KδT_polyTime ((hn.prod hD).prod hQ)

theorem K₁T_eq (ct : CT) (n D : ℕ) :
    K₁T (cOf ct) n D = 1 + KδT n D (Q₁T ct n) * (1 + kT ct n * (1 + 2 * Q₁T ct n * BqT n D)) := rfl

theorem K₁TT_polyTime : ComputableInPolyTime (fun p : (CT × ℕ) × ℕ ↦ K₁T (cOf p.1.1) p.1.2 p.2)
    (encPair encCN encUnary) encRat := by
  simp only [K₁T_eq]; polytime

@[fun_prop]
theorem K₁TT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n D : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary)
    (hD : ComputableInPolyTime D input encUnary) :
    ComputableInPolyTime (fun a ↦ K₁TT (ct a) (n a) (D a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : (CT × ℕ) × ℕ ↦ K₁T (cOf p.1.1) p.1.2 p.2)
    (g := fun a ↦ ((ct a, n a), D a)) K₁TT_polyTime ((hc.prod hn).prod hD)

/-! ### The tuple -/

/-- `1/2^{clog(…)}` of the walk's solver accuracy. -/
def iota1T (ct : CT) (n L : ℕ) : ℚ :=
  1 / 2 ^ clogQ (K₁TT ct n (6 + 2 * ct.2.2.2.2.1) * (1 + 3 * 2 ^ kT ct n * lamT ct /
    (rowWidthC L (kT ct n) (MT ct n L) (lamT ct) (WqT ct n) * kT ct n)))

def iota2T (ct : CT) (n : ℕ) : ℚ :=
  1 / 2 ^ clogQ (1600 * (ct.2.1 : ℚ) * (1 + sT ct n * KδT n (6 + 2 * ct.2.2.2.2.1) (Q₂T ct n)) ^ 2 / ct.1.2.1 ^ 2)

def qrT (ct : CT) (n : ℕ) : ℕ := clogQ (40 * (2 + (ct.2.2.2.2.1 : ℚ) * (4 + (n : ℚ) * n)) / ct.1.2.1)

theorem parT_eq_T (ct : CT) (n L : ℕ) : parT ct n L =
    (((qRT ct n, n * qRT ct n, ct.1.2.2.1, ct.2.2.2.2.2.1),
        (sT ct n, kT ct n, kT ct n * (n * n)),
        (stepsC L (kT ct n) (MT ct n L) (lamT ct) (WqT ct n) * rowBitsC L (kT ct n) (MT ct n L) (lamT ct) (WqT ct n),
          rowBitsC L (kT ct n) (MT ct n L) (lamT ct) (WqT ct n), stepsC L (kT ct n) (MT ct n L) (lamT ct) (WqT ct n))),
      (((ct.2.2.2.2.2.2.1 : ℚ), 6 + 2 * ct.2.2.2.2.1),
        (iota1T ct n L, iota1T ct n L, 2 * iota1T ct n L * ((6 + 2 * ct.2.2.2.2.1 : ℕ) : ℚ) * 2 ^ n),
        (RT ct n, MT ct n L, lamT ct,
          clogQ (4 * 2 ^ kT ct n / (rowWidthC L (kT ct n) (MT ct n L) (lamT ct) (WqT ct n) * kT ct n)) + 1)),
      ((iota2T ct n, iota2T ct n, 2 * iota2T ct n * ((6 + 2 * ct.2.2.2.2.1 : ℕ) : ℚ) * 2 ^ n),
        (ct.2.2.2.1, qrT ct n, ct.2.2.2.2.1, 15, (15 + 1) * (ct.2.2.2.1 + (2 * ct.2.2.2.2.1 * qrT ct n + n * qrT ct n))),
        (qST ct n, ct.1.2.2.2))) := rfl

@[fun_prop]
theorem iota1T_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n L : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary)
    (hL : ComputableInPolyTime L input encUnary) :
    ComputableInPolyTime (fun a ↦ iota1T (ct a) (n a) (L a)) input encRat := by
  unfold iota1T
  have hk := kT_polyTime' hc hn
  have hkb := kT_polyTime_bin' hc hn
  have hM := MT_polyTime' hc hn hL
  have hw := rowWidthC_polyTime' hL hk hM (lamT_polyTime' hc) (WqT_polyTime' hc hn)
  have hK := K₁TT_polyTime' hc hn ((by polytime : ComputableInPolyTime (fun m : ℕ ↦ 6 + 2 * m) encUnary
    encUnary).comp ((by polytime : ComputableInPolyTime (fun c : CT ↦ c.2.2.2.2.1) encCT encUnary).comp hc))
  polytime

@[fun_prop]
theorem iota2T_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ iota2T (ct a) (n a)) input encRat := by
  unfold iota2T
  have hs := sT_polyTime_bin' hc hn
  have hQ := Q₂T_polyTime' hc hn
  have hct := hc
  polytime

@[fun_prop]
theorem qrT_polyTime' {α : Type} {input : α ↪ List Bool} {ct : α → CT} {n : α → ℕ}
    (hc : ComputableInPolyTime ct input encCT) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ qrT (ct a) (n a)) input encUnary := by
  unfold qrT
  have hT2 : ComputableInPolyTime (fun a ↦ (((ct a).2.2.2.2.1 : ℕ) : ℚ)) input encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp
      ((by polytime : ComputableInPolyTime (fun c : CT ↦ c.2.2.2.2.1) encCT encUnary).comp hc))
  have hη : ComputableInPolyTime (fun a ↦ (ct a).1.2.1) input encRat :=
    (by polytime : ComputableInPolyTime (fun c : CT ↦ c.1.2.1) encCT encRat).comp hc
  have hnq : ComputableInPolyTime (fun a ↦ ((n a : ℕ) : ℚ)) input encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)
  exact clogQ_polyTime' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.const 40) (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.rat_mul' hT2 (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.rat_mul' hnq hnq))))) hη)

/-- **The parameter tuple is computable in polynomial time** from the constants, `n` and the cap. -/
theorem parT_polyTime : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ parT x.1.1 x.1.2 x.2) encPI encPT := by
  simp only [parT_eq_T]
  have hc : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ x.1.1) encPI encCT := by polytime
  have hn : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ x.1.2) encPI encUnary := by polytime
  have hL : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ x.2) encPI encUnary := by polytime
  have hk := kT_polyTime' hc hn
  have hM := MT_polyTime' hc hn hL
  have hlam := lamT_polyTime' hc
  have hW := WqT_polyTime' hc hn
  have hst := stepsC_polyTime' hL hk hM hlam hW
  have hrb := rowBitsC_polyTime' hL hk hM hlam hW
  have hrw := rowWidthC_polyTime' hL hk hM hlam hW
  have hqR := qRT_polyTime' hc hn
  have hs := sT_polyTime' hc hn
  have hi1 := iota1T_polyTime' hc hn hL
  have hi2 := iota2T_polyTime' hc hn
  have hqr := qrT_polyTime' hc hn
  have hqS := qST_polyTime' hc hn
  have hR := RT_polyTime' hc hn
  have hD : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ 6 + 2 * x.1.1.2.2.2.2.1) encPI encUnary := by polytime
  have hDq : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ ((6 + 2 * x.1.1.2.2.2.2.1 : ℕ) : ℚ)) encPI encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hD)
  have hlp : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ ((x.1.1.2.2.2.2.2.2.1 : ℕ) : ℚ)) encPI encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have hkq : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦ ((kT x.1.1 x.1.2 : ℕ) : ℚ)) encPI encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hk)
  have hNt : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦
      clogQ (4 * 2 ^ kT x.1.1 x.1.2 / (rowWidthC x.2 (kT x.1.1 x.1.2) (MT x.1.1 x.1.2 x.2) (lamT x.1.1)
        (WqT x.1.1 x.1.2) * kT x.1.1 x.1.2)) + 1) encPI encUnary := by
    have := clogQ_polyTime' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.const 4) (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hk))
      (ComputableInPolyTime.rat_mul' hrw hkq))
    exact (by polytime : ComputableInPolyTime (fun m : ℕ ↦ m + 1) encUnary encUnary).comp this
  have g1 : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦
      ((qRT x.1.1 x.1.2, x.1.2 * qRT x.1.1 x.1.2, x.1.1.1.2.2.1, x.1.1.2.2.2.2.2.1),
        (sT x.1.1 x.1.2, kT x.1.1 x.1.2, kT x.1.1 x.1.2 * (x.1.2 * x.1.2)),
        (stepsC x.2 (kT x.1.1 x.1.2) (MT x.1.1 x.1.2 x.2) (lamT x.1.1) (WqT x.1.1 x.1.2) *
            rowBitsC x.2 (kT x.1.1 x.1.2) (MT x.1.1 x.1.2 x.2) (lamT x.1.1) (WqT x.1.1 x.1.2),
          rowBitsC x.2 (kT x.1.1 x.1.2) (MT x.1.1 x.1.2 x.2) (lamT x.1.1) (WqT x.1.1 x.1.2),
          stepsC x.2 (kT x.1.1 x.1.2) (MT x.1.1 x.1.2 x.2) (lamT x.1.1) (WqT x.1.1 x.1.2))))
      encPI (encPair (encPair encUnary (encPair encUnary (encPair encRat encUnary)))
        (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary (encPair encUnary encUnary)))) := by
    polytime
  have g2 : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦
      ((((x.1.1.2.2.2.2.2.2.1 : ℕ) : ℚ), 6 + 2 * x.1.1.2.2.2.2.1),
        (iota1T x.1.1 x.1.2 x.2, iota1T x.1.1 x.1.2 x.2,
          2 * iota1T x.1.1 x.1.2 x.2 * ((6 + 2 * x.1.1.2.2.2.2.1 : ℕ) : ℚ) * 2 ^ x.1.2),
        (RT x.1.1 x.1.2, MT x.1.1 x.1.2 x.2, lamT x.1.1,
          clogQ (4 * 2 ^ kT x.1.1 x.1.2 / (rowWidthC x.2 (kT x.1.1 x.1.2) (MT x.1.1 x.1.2 x.2) (lamT x.1.1)
            (WqT x.1.1 x.1.2) * kT x.1.1 x.1.2)) + 1)))
      encPI (encPair (encPair encRat encUnary) (encPair (encPair encRat (encPair encRat encRat))
        (encPair encRat (encPair encUnary (encPair encRat encUnary))))) := by
    polytime
  have g3 : ComputableInPolyTime (fun x : (CT × ℕ) × ℕ ↦
      ((iota2T x.1.1 x.1.2, iota2T x.1.1 x.1.2,
          2 * iota2T x.1.1 x.1.2 * ((6 + 2 * x.1.1.2.2.2.2.1 : ℕ) : ℚ) * 2 ^ x.1.2),
        (x.1.1.2.2.2.1, qrT x.1.1 x.1.2, x.1.1.2.2.2.2.1, 15,
          (15 + 1) * (x.1.1.2.2.2.1 + (2 * x.1.1.2.2.2.2.1 * qrT x.1.1 x.1.2 + x.1.2 * qrT x.1.1 x.1.2))),
        (qST x.1.1 x.1.2, x.1.1.1.2.2.2)))
      encPI (encPair (encPair encRat (encPair encRat encRat))
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
          (encPair encUnary encRat))) := by
    polytime
  exact g1.prod (g2.prod g3)

end MaxCut.TM
