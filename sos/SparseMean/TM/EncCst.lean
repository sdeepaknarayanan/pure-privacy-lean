import SparseMean.Assembly.Concrete
import SparseMean.TM.ConstCert
import SparseMean.TM.WeightCert

/-!
# Encodings of the constants and of the sampler's public input

`encCst : Cst ↪ List Bool` and `encSP : SP Cst ↪ List Bool` (`SP Cst = Cst × List (List ℚ) × ℚ`,
the constants, the sketch rows and `L̂`), built from the encodings of `MaxCut/Encoding.lean`
(`Encoding.encPair`, `Encoding.encUnary`, ...) through equivalences with nested tuples
(`dparEquiv`, `cstEquiv`). Records are encoded by `encRec = encList encRat`.

* The naturals that bound work are in **unary**: `n, d, m, k, κ` (in `DPar`) and `ℓ₀`. Every
  machine that `HKMNScore.Hyp` asks for must run within a polynomial of `|encSP p|` on every
  public input `p`, also on inputs the algorithm never produces, and the sizes of the deficit
  programs are polynomial in `n, d, m, k, κ`.
* The index ranges `J_c = ⌈R⌉`, `J_f` are in **binary** (`J_c` can be exponential).
* The rationals are in `encRat`.

The encodings agree by definition with cslib-frontier's (`encCst_eq'`, `encSP_eq'`), so
polynomial-time certificates can be stated for them. Every field of `Cst` and of `DPar` is a
polynomial-time function of its record (`Cst.dp_polyTime'`, `DPar.n_polyTime'`, ...; naturals in
the encoding they are stored in).

**Size of the algorithm's public inputs** (`encSP_mkCst_le`): for `c = mkCst T k d R ε α β ℓ₀ n`,
sketch rows `A` with `m` rows of `d` entries, each entry of encoded length at most `b`, and any
`L̂`, `|encSP (c, A, L̂)| ≤ K (n + d + k + ℓ₀ + |R| + |ε| + |α| + |β| + |L̂| + b + 1)^E` with
`K, E` depending on `T` only. For the sign sketch, `b = O(log m)` (entries `0, ±1, ±1/√m`).
-/

open Turing.MultiTapeTM SparseMean.Assembly

namespace SparseMean.TM

/-! ### Tuples -/

/-- The naturals `(n, d, m, k, κ)` of `DPar`. -/
abbrev DParN := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The rationals `(R, ψ̄, Λ, r, ν_c, ν_ρ, s̄, ε)` of `DPar`. -/
abbrev DParQ := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ

/-- `DPar` as a tuple. -/
abbrev DParT := DParN × DParQ

/-- `DPar` as a tuple. -/
def dparEquiv : DPar ≃ DParT where
  toFun p := ((p.n, p.d, p.m, p.k, p.kappa), (p.R, p.psiB, p.ball, p.r, p.nuc, p.nur, p.sb, p.eps))
  invFun x :=
    { n := x.1.1, d := x.1.2.1, m := x.1.2.2.1, k := x.1.2.2.2.1, kappa := x.1.2.2.2.2,
      R := x.2.1, psiB := x.2.2.1, ball := x.2.2.2.1, r := x.2.2.2.2.1, nuc := x.2.2.2.2.2.1,
      nur := x.2.2.2.2.2.2.1, sb := x.2.2.2.2.2.2.2.1, eps := x.2.2.2.2.2.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rationals `(η̂, δ̄₀, R̄, h, a, τ, ζ, ν₀, E, L_b, B_d)` of `Cst`. -/
abbrev CstQ := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ

/-- `Cst` as a tuple: `(dp, ℓ₀, (J_c, J_f), rationals)`. -/
abbrev CstT := DPar × ℕ × (ℕ × ℕ) × CstQ

/-- `Cst` as a tuple. -/
def cstEquiv : Cst ≃ CstT where
  toFun c := (c.dp, c.l0, (c.Jc, c.Jf),
    (c.eta, c.del0, c.Rb, c.h, c.a, c.tau, c.zeta, c.nu0, c.E, c.Lb, c.Bd))
  invFun x :=
    { dp := x.1, l0 := x.2.1, Jc := x.2.2.1.1, Jf := x.2.2.1.2,
      eta := x.2.2.2.1, del0 := x.2.2.2.2.1, Rb := x.2.2.2.2.2.1, h := x.2.2.2.2.2.2.1,
      a := x.2.2.2.2.2.2.2.1, tau := x.2.2.2.2.2.2.2.2.1, zeta := x.2.2.2.2.2.2.2.2.2.1,
      nu0 := x.2.2.2.2.2.2.2.2.2.2.1, E := x.2.2.2.2.2.2.2.2.2.2.2.1,
      Lb := x.2.2.2.2.2.2.2.2.2.2.2.2.1, Bd := x.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The encodings (`MaxCut/Encoding.lean`) -/

/-- Five naturals in unary. -/
def encDParN : DParN ↪ List Bool :=
  Encoding.encPair Encoding.encUnary (Encoding.encPair Encoding.encUnary
    (Encoding.encPair Encoding.encUnary (Encoding.encPair Encoding.encUnary Encoding.encUnary)))

/-- Eight rationals. -/
def encDParQ : DParQ ↪ List Bool :=
  Encoding.encPair Encoding.encRat (Encoding.encPair Encoding.encRat (Encoding.encPair
    Encoding.encRat (Encoding.encPair Encoding.encRat (Encoding.encPair Encoding.encRat
      (Encoding.encPair Encoding.encRat (Encoding.encPair Encoding.encRat Encoding.encRat))))))

/-- **The deficit's constants**: `n, d, m, k, κ` in unary, the rationals in `encRat`. -/
def encDPar : DPar ↪ List Bool :=
  dparEquiv.toEmbedding.trans (Encoding.encPair encDParN encDParQ)

/-- Eleven rationals. -/
def encCstQ : CstQ ↪ List Bool :=
  Encoding.encPair Encoding.encRat (Encoding.encPair Encoding.encRat (Encoding.encPair
    Encoding.encRat (Encoding.encPair Encoding.encRat (Encoding.encPair Encoding.encRat
      (Encoding.encPair Encoding.encRat (Encoding.encPair Encoding.encRat (Encoding.encPair
        Encoding.encRat (Encoding.encPair Encoding.encRat (Encoding.encPair Encoding.encRat
          Encoding.encRat)))))))))

/-- **The constants**: `dp` by `encDPar`, `ℓ₀` in unary, `J_c, J_f` in binary, the rationals in
`encRat`. -/
def encCst : Cst ↪ List Bool :=
  cstEquiv.toEmbedding.trans (Encoding.encPair encDPar (Encoding.encPair Encoding.encUnary
    (Encoding.encPair (Encoding.encPair Encoding.encNat Encoding.encNat) encCstQ)))

/-- The records: lists of rationals. -/
def encRec : List ℚ ↪ List Bool := Encoding.encList Encoding.encRat

/-- **The sampler's public input** `(c, A, L̂)`: the constants, the sketch rows, `L̂`. -/
def encSP : SP Cst ↪ List Bool :=
  Encoding.encPair encCst (Encoding.encPair (Encoding.encList (Encoding.encList Encoding.encRat))
    Encoding.encRat)

/-! ### Agreement with cslib-frontier's encodings -/

/-- `encDParN`, `encDParQ`, `encCstQ` in cslib-frontier's encodings. -/
abbrev encDParN' : DParN ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

abbrev encDParQ' : DParQ ↪ List Bool :=
  encPair encRat (encPair encRat (encPair encRat (encPair encRat (encPair encRat (encPair encRat
    (encPair encRat encRat))))))

abbrev encCstQ' : CstQ ↪ List Bool :=
  encPair encRat (encPair encRat (encPair encRat (encPair encRat (encPair encRat (encPair encRat
    (encPair encRat (encPair encRat (encPair encRat (encPair encRat encRat)))))))))

abbrev encCstT' : CstT ↪ List Bool :=
  encPair encDPar (encPair encUnary (encPair (encPair encNat encNat) encCstQ'))

abbrev encSP' : SP Cst ↪ List Bool := encPair encCst (encPair (encList (encList encRat)) encRat)

theorem encSP_eq' : encSP = encSP' := by ext p; rfl

theorem encRec_eq' : encRec = encList encRat := by ext p; rfl

theorem dparEquiv_polyTime :
    ComputableInPolyTime dparEquiv encDPar (encPair encDParN' encDParQ') :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem cstEquiv_polyTime : ComputableInPolyTime cstEquiv encCst encCstT' :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem dparEquiv_symm_polyTime :
    ComputableInPolyTime dparEquiv.symm (encPair encDParN' encDParQ') encDPar :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem cstEquiv_symm_polyTime : ComputableInPolyTime cstEquiv.symm encCstT' encCst :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### The fields are polynomial-time functions of the record -/

section Fields

variable {α : Type} {input : α ↪ List Bool}

private theorem dpT {f : α → DPar} (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => dparEquiv (f a)) input (encPair encDParN' encDParQ') :=
  dparEquiv_polyTime.comp hf

private theorem cT {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => cstEquiv (f a)) input encCstT' :=
  cstEquiv_polyTime.comp hf

@[fun_prop] theorem DPar.n_polyTime' {f : α → DPar} (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).n) input encUnary := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).1.1) _ _; polytime
@[fun_prop] theorem DPar.d_polyTime' {f : α → DPar} (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).d) input encUnary := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).1.2.1) _ _; polytime
@[fun_prop] theorem DPar.m_polyTime' {f : α → DPar} (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).m) input encUnary := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).1.2.2.1) _ _; polytime
@[fun_prop] theorem DPar.k_polyTime' {f : α → DPar} (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).k) input encUnary := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).1.2.2.2.1) _ _; polytime
@[fun_prop] theorem DPar.kappa_polyTime' {f : α → DPar}
    (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).kappa) input encUnary := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).1.2.2.2.2) _ _; polytime
@[fun_prop] theorem DPar.R_polyTime' {f : α → DPar} (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).R) input encRat := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).2.1) _ _; polytime
@[fun_prop] theorem DPar.psiB_polyTime' {f : α → DPar}
    (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).psiB) input encRat := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).2.2.1) _ _; polytime
@[fun_prop] theorem DPar.ball_polyTime' {f : α → DPar}
    (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).ball) input encRat := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).2.2.2.1) _ _; polytime
@[fun_prop] theorem DPar.r_polyTime' {f : α → DPar} (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).r) input encRat := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).2.2.2.2.1) _ _; polytime
@[fun_prop] theorem DPar.nuc_polyTime' {f : α → DPar}
    (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).nuc) input encRat := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).2.2.2.2.2.1) _ _
  polytime
@[fun_prop] theorem DPar.nur_polyTime' {f : α → DPar}
    (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).nur) input encRat := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).2.2.2.2.2.2.1) _ _
  polytime
@[fun_prop] theorem DPar.sb_polyTime' {f : α → DPar} (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).sb) input encRat := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).2.2.2.2.2.2.2.1) _ _
  polytime
@[fun_prop] theorem DPar.eps_polyTime' {f : α → DPar}
    (hf : ComputableInPolyTime f input encDPar) :
    ComputableInPolyTime (fun a => (f a).eps) input encRat := by
  have := dpT hf; change ComputableInPolyTime (fun a => (dparEquiv (f a)).2.2.2.2.2.2.2.2) _ _
  polytime

@[fun_prop] theorem Cst.dp_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).dp) input encDPar := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).1) _ _; polytime
@[fun_prop] theorem Cst.l0_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).l0) input encUnary := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.1) _ _; polytime
@[fun_prop] theorem Cst.Jc_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).Jc) input encNat := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.1.1) _ _; polytime
@[fun_prop] theorem Cst.Jf_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).Jf) input encNat := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.1.2) _ _; polytime
@[fun_prop] theorem Cst.eta_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).eta) input encRat := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.1) _ _; polytime
@[fun_prop] theorem Cst.del0_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).del0) input encRat := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.1) _ _; polytime
@[fun_prop] theorem Cst.Rb_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).Rb) input encRat := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.1) _ _
  polytime
@[fun_prop] theorem Cst.h_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).h) input encRat := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.2.1) _ _
  polytime
@[fun_prop] theorem Cst.a_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).a) input encRat := by
  have := cT hf; change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.2.2.1) _ _
  polytime
@[fun_prop] theorem Cst.tau_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).tau) input encRat := by
  have := cT hf
  change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.2.2.2.1) _ _; polytime
@[fun_prop] theorem Cst.zeta_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).zeta) input encRat := by
  have := cT hf
  change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.2.2.2.2.1) _ _; polytime
@[fun_prop] theorem Cst.nu0_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).nu0) input encRat := by
  have := cT hf
  change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.2.2.2.2.2.1) _ _; polytime
@[fun_prop] theorem Cst.E_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).E) input encRat := by
  have := cT hf
  change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.2.2.2.2.2.2.1) _ _; polytime
@[fun_prop] theorem Cst.Lb_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).Lb) input encRat := by
  have := cT hf
  change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.2.2.2.2.2.2.2.1) _ _; polytime
@[fun_prop] theorem Cst.Bd_polyTime' {f : α → Cst} (hf : ComputableInPolyTime f input encCst) :
    ComputableInPolyTime (fun a => (f a).Bd) input encRat := by
  have := cT hf
  change ComputableInPolyTime (fun a => (cstEquiv (f a)).2.2.2.2.2.2.2.2.2.2.2.2.2) _ _; polytime

/-- The constants of the public input. -/
@[fun_prop] theorem SP.cst_polyTime' {f : α → SP Cst} (hf : ComputableInPolyTime f input encSP) :
    ComputableInPolyTime (fun a => (f a).1) input encCst := by
  rw [encSP_eq'] at hf; polytime

/-- The sketch rows of the public input. -/
@[fun_prop] theorem SP.rows_polyTime' {f : α → SP Cst} (hf : ComputableInPolyTime f input encSP) :
    ComputableInPolyTime (fun a => (f a).2.1) input (encList (encList encRat)) := by
  rw [encSP_eq'] at hf; polytime

/-- `L̂` of the public input. -/
@[fun_prop] theorem SP.L_polyTime' {f : α → SP Cst} (hf : ComputableInPolyTime f input encSP) :
    ComputableInPolyTime (fun a => (f a).2.2) input encRat := by
  rw [encSP_eq'] at hf; polytime

end Fields

/-! ### The constants of the algorithm, and the size of its public inputs -/

section MkCst

/-- The arguments `((k, d, ℓ₀, n), (R, ε, α, β))` of `mkCst`, the naturals in unary. -/
abbrev MkIn := (ℕ × ℕ × ℕ × ℕ) × (ℚ × ℚ × ℚ × ℚ)

abbrev encMkIn : MkIn ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair encRat (encPair encRat (encPair encRat encRat)))

/-- `mkCst` on its argument tuple. -/
def mkCstT (T : Tune) (x : MkIn) : Cst :=
  mkCst T x.1.1 x.1.2.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 x.1.2.2.1 x.1.2.2.2

variable {α : Type} {input : α ↪ List Bool}

theorem sbClamp_polyTime' {f : α → ℚ} (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a => sbClamp (f a)) input encRat := by
  unfold sbClamp; polytime

theorem mQ_unary_polyTime' (CA : ℚ) {d k : α → ℕ} {β : α → ℚ}
    (hd : ComputableInPolyTime d input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hβ : ComputableInPolyTime β input encRat) :
    ComputableInPolyTime (fun a => mQ CA (d a) (k a) (β a)) input encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (mQ_polyTime' (ComputableInPolyTime.const CA) (ComputableInPolyTime.unary_to_binary.comp hd)
      (ComputableInPolyTime.unary_to_binary.comp hk) hβ) hd (fun _ => min_le_left _ _)

theorem nu0Q_polyTime' (T : Tune) {n d : α → ℕ} {Rb del0 : α → ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hR : ComputableInPolyTime Rb input encRat) (hδ : ComputableInPolyTime del0 input encRat) :
    ComputableInPolyTime (fun a => nu0Q T (n a) (d a) (Rb a) (del0 a)) input encRat := by
  unfold nu0Q
  have h1 := ComputableInPolyTime.rat_natCast.comp (MaxCut.TM.natCeil_polyTime' hR)
  have h2 := ComputableInPolyTime.rat_natCast.comp (MaxCut.TM.natCeil_polyTime'
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hδ))
  have h3 : ComputableInPolyTime (fun _ : α => T.Enu) input encUnary := ComputableInPolyTime.const _
  polytime

theorem nucQ_polyTime' {n : α → ℕ} {nu0 : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (hν : ComputableInPolyTime nu0 input encRat) :
    ComputableInPolyTime (fun a => nucQ 128 (n a) (nu0 a)) input encRat := by
  unfold nucQ; polytime

theorem ballQ_polyTime' {n d : α → ℕ} {Rinf R : α → ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hRi : ComputableInPolyTime Rinf input encRat) (hR : ComputableInPolyTime R input encRat) :
    ComputableInPolyTime (fun a => ballQ (n a) (d a) (Rinf a) (R a)) input encRat := by
  unfold ballQ; polytime

/-- **`mkCst` is computable in polynomial time**, from `k, d, ℓ₀, n` in unary and the rationals. -/
theorem mkCstT_polyTime (T : Tune) : ComputableInPolyTime (mkCstT T) encMkIn encCst := by
  have e : mkCstT T = fun x => cstEquiv.symm (cstEquiv (mkCstT T x)) := by
    funext x; simp
  rw [e]
  refine cstEquiv_symm_polyTime.comp ?_
  have hk : ComputableInPolyTime (fun x : MkIn => x.1.1) encMkIn encUnary := by polytime
  have hd : ComputableInPolyTime (fun x : MkIn => x.1.2.1) encMkIn encUnary := by polytime
  have hl : ComputableInPolyTime (fun x : MkIn => x.1.2.2.1) encMkIn encUnary := by polytime
  have hn : ComputableInPolyTime (fun x : MkIn => x.1.2.2.2) encMkIn encUnary := by polytime
  have hR : ComputableInPolyTime (fun x : MkIn => x.2.1) encMkIn encRat := by polytime
  have hε : ComputableInPolyTime (fun x : MkIn => x.2.2.1) encMkIn encRat := by polytime
  have hα : ComputableInPolyTime (fun x : MkIn => x.2.2.2.1) encMkIn encRat := by polytime
  have hβ : ComputableInPolyTime (fun x : MkIn => x.2.2.2.2) encMkIn encRat := by polytime
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  have hdb := ComputableInPolyTime.unary_to_binary.comp hd
  have hnb := ComputableInPolyTime.unary_to_binary.comp hn
  have heta : ComputableInPolyTime (fun x : MkIn => etaHat T x.2.2.2.1) encMkIn encRat := by
    unfold etaHat; polytime
  have hdel : ComputableInPolyTime (fun x : MkIn => del0Hat T x.2.2.2.1) encMkIn encRat := by
    unfold del0Hat; polytime
  have hRb : ComputableInPolyTime (fun x : MkIn => RbarQ x.2.1 x.1.2.2.2 x.1.2.1 x.2.2.2.2)
      encMkIn encRat := RbarQ_polyTime' hR hnb hdb hβ
  have hnu0 := nu0Q_polyTime' T hn hd hRb hdel
  have hnuc := nucQ_polyTime' hn hnu0
  have hball := ballQ_polyTime' hn hd hRb hR
  have hm := mQ_unary_polyTime' T.CA hd hk hβ
  have hsb : ComputableInPolyTime (fun x : MkIn => sbClamp (sbarQ (etaHat T x.2.2.2.1))) encMkIn
      encRat := sbClamp_polyTime' (sbarQ_polyTime' heta)
  have hpsi : ComputableInPolyTime (fun x : MkIn => psiQ (etaHat T x.2.2.2.1)) encMkIn encRat :=
    psiQ_polyTime' heta
  have heps : ComputableInPolyTime (fun x : MkIn => epsS T x.2.2.1) encMkIn encRat := by
    unfold epsS; polytime
  have hstep : ComputableInPolyTime (fun x : MkIn => SparseMean.stepQ x.1.1) encMkIn encRat :=
    stepQ_polyTime' hkb
  have hdp : ComputableInPolyTime (fun x : MkIn => (mkCstT T x).dp) encMkIn encDPar := by
    have e2 : (fun x : MkIn => (mkCstT T x).dp) = fun x => dparEquiv.symm
        ((x.1.2.2.2, x.1.2.1, mQ T.CA x.1.2.1 x.1.1 x.2.2.2.2, x.1.1, 128),
          (x.2.1, psiQ (etaHat T x.2.2.2.1), ballQ x.1.2.2.2 x.1.2.1 (RbarQ x.2.1 x.1.2.2.2 x.1.2.1
            x.2.2.2.2) x.2.1, del0Hat T x.2.2.2.1,
            nucQ 128 x.1.2.2.2 (nu0Q T x.1.2.2.2 x.1.2.1 (RbarQ x.2.1 x.1.2.2.2 x.1.2.1 x.2.2.2.2)
              (del0Hat T x.2.2.2.1)),
            nu0Q T x.1.2.2.2 x.1.2.1 (RbarQ x.2.1 x.1.2.2.2 x.1.2.1 x.2.2.2.2) (del0Hat T x.2.2.2.1),
            sbClamp (sbarQ (etaHat T x.2.2.2.1)), epsS T x.2.2.1)) := rfl
    rw [e2]
    refine dparEquiv_symm_polyTime.comp ?_
    have h128 : ComputableInPolyTime (fun _ : MkIn => (128 : ℕ)) encMkIn encUnary :=
      ComputableInPolyTime.const _
    exact (hn.prod (hd.prod (hm.prod (hk.prod h128)))).prod (hR.prod (hpsi.prod (hball.prod
      (hdel.prod (hnuc.prod (hnu0.prod (hsb.prod heps)))))))
  have hJc : ComputableInPolyTime (fun x : MkIn => ⌈x.2.1⌉₊) encMkIn encNat :=
    MaxCut.TM.natCeil_polyTime' hR
  have hJf : ComputableInPolyTime (fun x : MkIn => ⌈2 * (1 + T.C0) / del0Hat T x.2.2.2.1⌉₊ + 1)
      encMkIn encNat :=
    ComputableInPolyTime.binary_add' (MaxCut.TM.natCeil_polyTime' (by polytime))
      (ComputableInPolyTime.const 1)
  have e3 : (fun x : MkIn => cstEquiv (mkCstT T x)) = fun x =>
      ((mkCstT T x).dp, x.1.2.2.1, (⌈x.2.1⌉₊, ⌈2 * (1 + T.C0) / del0Hat T x.2.2.2.1⌉₊ + 1),
        (etaHat T x.2.2.2.1, del0Hat T x.2.2.2.1, RbarQ x.2.1 x.1.2.2.2 x.1.2.1 x.2.2.2.2,
          SparseMean.stepQ x.1.1, x.2.2.1 / 18, x.2.2.1 / 32, x.2.2.1 / 64,
          nu0Q T x.1.2.2.2 x.1.2.1 (RbarQ x.2.1 x.1.2.2.2 x.1.2.1 x.2.2.2.2) (del0Hat T x.2.2.2.1),
          10 * del0Hat T x.2.2.2.1, SparseMean.stepQ x.1.1 * x.2.1 + del0Hat T x.2.2.2.1,
          2 * (SparseMean.stepQ x.1.1 * x.2.1 + del0Hat T x.2.2.2.1) ^ 2 + 1)) := rfl
  rw [e3]
  polytime

theorem length_encMkIn_le (x : MkIn) :
    (encMkIn x).length ≤ 4 * (x.1.1 + x.1.2.1 + x.1.2.2.1 + x.1.2.2.2 + (encRat x.2.1).length +
      (encRat x.2.2.1).length + (encRat x.2.2.2.1).length + (encRat x.2.2.2.2).length) + 10 := by
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

theorem length_rows_le {A : List (List ℚ)} {d b : ℕ}
    (hA : ∀ row ∈ A, row.length = d ∧ ∀ q ∈ row, (encRat q).length ≤ b) :
    (encList (encList encRat) A).length ≤ A.length * (2 * (d * (2 * b + 1)) + 1) := by
  rw [length_encList]
  have hrow : ∀ row ∈ A, 2 * (encList encRat row).length + 1 ≤ 2 * (d * (2 * b + 1)) + 1 := by
    intro row hr
    obtain ⟨hl, hq⟩ := hA row hr
    rw [length_encList]
    have : (row.map fun q => 2 * (encRat q).length + 1).sum ≤ row.length * (2 * b + 1) := by
      have h := List.sum_le_length_nsmul (row.map fun q => 2 * (encRat q).length + 1) (2 * b + 1)
        (fun y hy => by
          obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hy
          have := hq q hq'; omega)
      simpa using h
    rw [hl] at this
    omega
  have h := List.sum_le_length_nsmul (A.map fun row => 2 * (encList encRat row).length + 1)
    (2 * (d * (2 * b + 1)) + 1) (fun y hy => by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.1 hy
      exact hrow row hr)
  simpa using h

/-- **The size of the algorithm's public inputs.** For `c = mkCst T k d R ε α β ℓ₀ n`, sketch rows
`A` with `m` rows of `d` entries of encoded length at most `b`, and any `L̂`, the encoded public
input `(c, A, L̂)` is polynomial in `n + d + k + ℓ₀ + |R| + |ε| + |α| + |β| + |L̂| + b`, with
`K, E` depending on `T` only. -/
theorem encSP_mkCst_le (T : Tune) : ∃ K E : ℕ, ∀ (k d ℓ₀ n : ℕ) (R ε α β L : ℚ)
    (A : List (List ℚ)) (b : ℕ), A.length = (mkCst T k d R ε α β ℓ₀ n).dp.m →
    (∀ row ∈ A, row.length = d ∧ ∀ q ∈ row, (Encoding.encRat q).length ≤ b) →
    (encSP (mkCst T k d R ε α β ℓ₀ n, A, L)).length ≤
      K * (n + d + k + ℓ₀ + (Encoding.encRat R).length + (Encoding.encRat ε).length +
        (Encoding.encRat α).length + (Encoding.encRat β).length + (Encoding.encRat L).length + b +
          1) ^ E := by
  obtain ⟨c₀, e₀, h₀⟩ := (mkCstT_polyTime T).polyBounded_length.exists_le
  refine ⟨2 * c₀ * 11 ^ e₀ + 17, e₀ + 3, fun k d ℓ₀ n R ε α β L A b hA hrows => ?_⟩
  set S := n + d + k + ℓ₀ + (Encoding.encRat R).length + (Encoding.encRat ε).length +
    (Encoding.encRat α).length + (Encoding.encRat β).length + (Encoding.encRat L).length + b + 1
    with hS
  have hS1 : 1 ≤ S := by omega
  have hx := h₀ ((k, d, ℓ₀, n), (R, ε, α, β))
  have hin := length_encMkIn_le ((k, d, ℓ₀, n), (R, ε, α, β))
  have hc : (encCst (mkCst T k d R ε α β ℓ₀ n)).length ≤ c₀ * 11 ^ e₀ * S ^ e₀ := by
    have h1 : (encMkIn ((k, d, ℓ₀, n), (R, ε, α, β))).length + 1 ≤ 11 * S := by
      simp only at hin
      have e1 : (encRat R).length = (Encoding.encRat R).length := rfl
      have e2 : (encRat ε).length = (Encoding.encRat ε).length := rfl
      have e3 : (encRat α).length = (Encoding.encRat α).length := rfl
      have e4 : (encRat β).length = (Encoding.encRat β).length := rfl
      omega
    calc (encCst (mkCst T k d R ε α β ℓ₀ n)).length
        ≤ c₀ * ((encMkIn ((k, d, ℓ₀, n), (R, ε, α, β))).length + 1) ^ e₀ := hx
      _ ≤ c₀ * (11 * S) ^ e₀ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = c₀ * 11 ^ e₀ * S ^ e₀ := by rw [mul_pow]; ring
  have hm : (mkCst T k d R ε α β ℓ₀ n).dp.m ≤ d := min_le_left _ _
  have hrows' : ∀ row ∈ A, row.length = d ∧ ∀ q ∈ row, (encRat q).length ≤ b := hrows
  have hA' := length_rows_le hrows'
  rw [hA] at hA'
  have hd : d ≤ S := by omega
  have hb : b ≤ S := by omega
  have hL : (Encoding.encRat L).length ≤ S := by omega
  have hAS : (encList (encList encRat) A).length ≤ 7 * S ^ 3 := by
    calc (encList (encList encRat) A).length ≤ (mkCst T k d R ε α β ℓ₀ n).dp.m *
          (2 * (d * (2 * b + 1)) + 1) := hA'
      _ ≤ S * (2 * (S * (2 * S + 1)) + 1) := Nat.mul_le_mul (hm.trans hd)
          (by have := Nat.mul_le_mul hd (show 2 * b + 1 ≤ 2 * S + 1 by omega); omega)
      _ ≤ 7 * S ^ 3 := by
          have h2 : S * S ≤ S * S * S := Nat.le_mul_of_pos_right _ hS1
          have h1 : S ≤ S * S := Nat.le_mul_of_pos_right _ hS1
          calc S * (2 * (S * (2 * S + 1)) + 1) = 4 * (S * S * S) + 2 * (S * S) + S := by ring
            _ ≤ 7 * (S * S * S) := by omega
            _ = 7 * S ^ 3 := by ring
  have hlen : (encSP (mkCst T k d R ε α β ℓ₀ n, A, L)).length =
      2 * (encCst (mkCst T k d R ε α β ℓ₀ n)).length + 1 +
        (2 * (encList (encList encRat) A).length + 1 + (Encoding.encRat L).length) := by
    rw [encSP_eq']; simp only [length_encPair]; rfl
  have p1 : S ^ e₀ ≤ S ^ (e₀ + 3) := Nat.pow_le_pow_right hS1 (by omega)
  have p2 : S ^ 3 ≤ S ^ (e₀ + 3) := Nat.pow_le_pow_right hS1 (by omega)
  have p3 : S ≤ S ^ (e₀ + 3) := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ (e₀ + 3) := Nat.pow_le_pow_right hS1 (by omega)
  have p4 : 1 ≤ S ^ (e₀ + 3) := Nat.one_le_pow _ _ hS1
  rw [hlen]
  have q1 : c₀ * 11 ^ e₀ * S ^ e₀ ≤ c₀ * 11 ^ e₀ * S ^ (e₀ + 3) := Nat.mul_le_mul_left _ p1
  calc 2 * (encCst (mkCst T k d R ε α β ℓ₀ n)).length + 1 +
        (2 * (encList (encList encRat) A).length + 1 + (Encoding.encRat L).length)
      ≤ 2 * (c₀ * 11 ^ e₀ * S ^ (e₀ + 3)) + 1 + (2 * (7 * S ^ (e₀ + 3)) + 1 + S ^ (e₀ + 3)) := by
        have := Nat.mul_le_mul_left 7 p2
        omega
    _ ≤ (2 * c₀ * 11 ^ e₀ + 17) * S ^ (e₀ + 3) := by nlinarith

end MkCst

end SparseMean.TM
