module

public import ListDecoding.FiniteScoreResources
public import ListDecoding.GridSize
public import ListDecoding.SpectralFrameSize

/-! Public lengths for the validated grid and the random-sign sketch. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM
open scoped BigOperators

/-- Encoded rational public parameters. The datum-dependent part of the input
encoding is unnecessary for this bound. -/
def recoveryPublicBits (p : Parameters) : ℕ :=
  scoreRatBits p.α + scoreRatBits p.ε + scoreRatBits p.β + scoreRatBits p.R

theorem recoveryPublicBits_le_encInput {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) :
    recoveryPublicBits p ≤ (encInput (mkInput p T X)).length := by
  change recoveryPublicBits p ≤
    (encPair encNat (encPair encBool (encPair encNat (encPair encNat
      (encPair encRat (encPair encRat (encPair encRat (encPair encRat (encList (encList encRat)))))))))
      (mkInput p T X)).length
  simp only [recoveryPublicBits, scoreRatBits, mkInput, length_encPair]
  omega

def recoveryPublicScale (p : Parameters) (n d : ℕ) : ℕ :=
  (n + d ^ p.t + 1) * (recoveryPublicBits p + 1) * (⌈1 / p.β⌉₊ + 1)

/-- Bounds for one validated lattice coordinate via its integer index. -/
theorem levelGridCoordinateBits (p : Cited.HKMNGridParams) {radius : ℚ} (hr : 0 ≤ radius)
    (hm : 0 < p.mesh) (x : QPoint p.dimension) (h : inLevelMixtureGrid p radius x = true)
    (i : Fin p.dimension) : scoreRatBits (x i) ≤ 5 * scoreRatBits p.mesh + 2 * scoreRatBits radius + 6 := by
  have ⟨hball, hint⟩ := of_decide_eq_true h
  have hcoord2 : x i ^ 2 ≤ radius ^ 2 := (Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hball
  have hcoord : |x i| ≤ radius := (sq_le_sq₀ (abs_nonneg _) hr).mp (by rwa [sq_abs])
  let z := (x i / p.mesh).num
  have hz : x i / p.mesh = (z : ℚ) := by
    have he := Rat.num_div_den (x i / p.mesh)
    rw [hint i, Nat.cast_one, div_one] at he
    exact he.symm
  have hx : x i = p.mesh * (z : ℚ) := by
    exact (div_eq_iff hm.ne').mp hz |>.trans (mul_comm _ _)
  have hInt : (((z.natAbs : ℕ) : ℚ)) ≤ radius / p.mesh := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← hz, abs_div, abs_of_pos hm]
    exact div_le_div_of_nonneg_right hcoord hm.le
  have hn : z.natAbs ≤ 2 ^ scoreRatBits (radius / p.mesh) := by
    exact_mod_cast hInt.trans ((MaxCut.le_two_pow_clogQ (radius / p.mesh)).trans
      (pow_le_pow_right₀ (by norm_num) (scoreClogQ_le_ratBits _)))
  have hIntBits : scoreRatBits (z : ℚ) ≤ 2 * scoreRatBits (radius / p.mesh) + 6 := by
    have hh := Nat.size_le_size hn
    rw [Nat.size_pow] at hh
    change (encRat (z : ℚ)).length ≤ _
    rw [length_encRat, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
    omega
  rw [hx]
  refine (length_encRat_mul_le _ _).trans ?_
  have hR : scoreRatBits (radius / p.mesh) ≤ scoreRatBits radius + 2 * scoreRatBits p.mesh :=
    length_encRat_div_le _ _
  change scoreRatBits p.mesh + scoreRatBits (z : ℚ) ≤ _
  omega

/-- All first-stage inputs used for public frame bounds, with no observed records. -/
structure RecoveryGridInput (c : FiniteConstants) where
  p : Parameters
  n : ℕ
  d : ℕ
  valid : p.Valid n d 1
  signs : Fin (finiteSketchSide c.C_RIP c.c_RIP p d ^ 2) → Fin d → Fin d → Bool
  query : QPoint (finiteSketchSide c.C_RIP c.c_RIP p d ^ 2)
  onGrid : let cfg := chooseFiniteParameters c p n d 0 0
    inLevelMixtureGrid cfg.score.grid cfg.score.radius query = true

namespace RecoveryGridInput

variable {c : FiniteConstants}

def scale (x : RecoveryGridInput c) : ℕ := recoveryPublicScale x.p x.n x.d

abbrev side (x : RecoveryGridInput c) : ℕ := finiteSketchSide c.C_RIP c.c_RIP x.p x.d

def score (x : RecoveryGridInput c) : ScoreSamplerParameters := (chooseFiniteParameters c x.p x.n x.d 0 0).score

def Z (x : RecoveryGridInput c) : Fin (x.side ^ 2) → Matrix (Fin x.d) (Fin x.d) ℚ :=
  MaxCut.signZ x.side x.signs

theorem scale_core_le (x : RecoveryGridInput c) : x.n + x.d ^ x.p.t + 1 ≤ x.scale := by
  unfold scale recoveryPublicScale
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem d_le_scale (x : RecoveryGridInput c) : x.d ≤ x.scale := by
  have ht : x.p.t ≠ 0 := by have h := x.valid.2.2.1; omega
  exact (le_self_pow₀ x.valid.2.1 ht).trans ((by omega : x.d ^ x.p.t ≤ x.n + x.d ^ x.p.t + 1).trans x.scale_core_le)

theorem bits_le_scale (x : RecoveryGridInput c) : recoveryPublicBits x.p ≤ x.scale := by
  unfold scale recoveryPublicScale
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem beta_le_scale (x : RecoveryGridInput c) : ⌈1 / x.p.β⌉₊ ≤ x.scale := by
  unfold scale recoveryPublicScale
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem side_polyBounded (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    PolyBounded (scale (c := c)) (side (c := c)) := by
  let size := scale (c := c)
  have hn : PolyBounded size (fun x => x.n) := PolyBounded.self.mono fun x =>
    (by omega : x.n ≤ x.n + x.d ^ x.p.t + 1).trans x.scale_core_le
  have hd : PolyBounded size (fun x => x.d) := PolyBounded.self.mono fun x => x.d_le_scale
  have hβ : PolyBounded size (fun x => ⌈1 / x.p.β⌉₊) := PolyBounded.self.mono fun x => x.beta_le_scale
  apply ((((PolyBounded.const ⌈4 * c.C_RIP⌉₊).mul hd).mul ((PolyBounded.const 784).mul (hn.pow 4))).add
    ((PolyBounded.const ⌈1 / c.c_RIP⌉₊).mul ((PolyBounded.const 16).mul hβ)) |>.add (PolyBounded.const 1)).mono
  intro x
  exact finiteSketchSide_upper c x.valid hc hc'

theorem toleranceBits_polyBounded : PolyBounded (scale (c := c)) (fun x => scoreRatBits (x.score.tolerance)) := by
  let size := scale (c := c)
  have hn : PolyBounded size (fun x => x.n) := PolyBounded.self.mono fun x =>
    (by omega : x.n ≤ x.n + x.d ^ x.p.t + 1).trans x.scale_core_le
  have hbits : PolyBounded size (fun x => recoveryPublicBits x.p) := PolyBounded.self.mono fun x => x.bits_le_scale
  apply ((PolyBounded.const 2).mul ((PolyBounded.const 6).add
    (((PolyBounded.const 6).mul hn).add ((PolyBounded.const 2).mul hbits) |>.mul
      (PolyBounded.const (scoreRatBits 2))))).mono
  intro x
  exact finiteToleranceBits_le x.valid (show scoreRatBits x.p.R ≤ recoveryPublicBits x.p by
    unfold recoveryPublicBits; omega)

end RecoveryGridInput

section Bounds

variable {A : Type*} {size : A → ℕ}

private abbrev Bits (f : A → ℚ) := PolyBounded size (fun a => scoreRatBits (f a))

private theorem rConst (q : ℚ) : Bits (size := size) (fun _ => q) := PolyBounded.const _

private theorem rNat {f : A → ℕ} (h : PolyBounded size f) : Bits (size := size) (fun a => (f a : ℚ)) :=
  ((PolyBounded.const (size := size) 2).mul h |>.add (PolyBounded.const 4)).mono fun _ => scoreRatBits_natCast_le _

private theorem rMul {f g : A → ℚ} (hf : Bits (size := size) f) (hg : Bits (size := size) g) :
    Bits (size := size) (fun a => f a * g a) := (hf.add hg).mono fun _ => length_encRat_mul_le _ _

private theorem rAdd {f g : A → ℚ} (hf : Bits (size := size) f) (hg : Bits (size := size) g) :
    Bits (size := size) (fun a => f a + g a) :=
  ((PolyBounded.const 3).mul (hf.add hg)).mono fun _ => length_encRat_add_le _ _

private theorem rDiv {f g : A → ℚ} (hf : Bits (size := size) f) (hg : Bits (size := size) g) :
    Bits (size := size) (fun a => f a / g a) :=
  (hf.add ((PolyBounded.const 2).mul hg)).mono fun _ => length_encRat_div_le _ _

private theorem rInv {f : A → ℚ} (hf : Bits (size := size) f) : Bits (size := size) (fun a => (f a)⁻¹) :=
  ((PolyBounded.const 2).mul hf).mono fun _ => length_encRat_inv_le _

private theorem rMin {f g : A → ℚ} (hf : Bits (size := size) f) (hg : Bits (size := size) g) :
    Bits (size := size) (fun a => min (f a) (g a)) := (hf.add hg).mono fun a => by
  change scoreRatBits (min (f a) (g a)) ≤ _
  by_cases h : f a ≤ g a
  · rw [min_eq_left h]; exact Nat.le_add_right _ _
  · rw [min_eq_right (le_of_not_ge h)]; exact Nat.le_add_left _ _

private theorem rPow {f : A → ℚ} (hf : Bits (size := size) f) {n : A → ℕ} (hn : PolyBounded size n) :
    Bits (size := size) (fun a => f a ^ n a) :=
  ((PolyBounded.const 6).add (hn.mul hf)).mono fun _ => scoreRatBits_pow_le _ _

private theorem rClog {f : A → ℚ} (hf : Bits (size := size) f) :
    PolyBounded size (fun a => MaxCut.clogQ (f a)) := hf.mono fun _ => scoreClogQ_le_ratBits _

end Bounds

namespace RecoveryGridInput

variable {c : FiniteConstants}

theorem Rbits_polyBounded : PolyBounded (scale (c := c)) (fun x => scoreRatBits x.p.R) :=
  PolyBounded.self.mono fun x => (by unfold recoveryPublicBits; omega : scoreRatBits x.p.R ≤ recoveryPublicBits x.p).trans x.bits_le_scale

theorem radiusBits_polyBounded : PolyBounded (scale (c := c)) (fun x => scoreRatBits x.score.radius) :=
  rAdd (rMul (rConst 2) (rPow Rbits_polyBounded (PolyBounded.const 2))) toleranceBits_polyBounded

theorem meshBits_polyBounded (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    PolyBounded (scale (c := c)) (fun x => scoreRatBits x.score.grid.mesh) := by
  let size := scale (c := c)
  let s := score (c := c)
  have hε : PolyBounded size (fun x => scoreRatBits x.p.ε) := PolyBounded.self.mono fun x =>
    (by unfold recoveryPublicBits; omega : scoreRatBits x.p.ε ≤ recoveryPublicBits x.p).trans x.bits_le_scale
  have hζ : PolyBounded size (fun x => scoreRatBits (s x).zeta) := rDiv (rDiv hε (rConst 2)) (rConst 32)
  have hr : PolyBounded size (fun x => scoreRatBits (s x).grid.innerRadius) :=
    rDiv (rMin toleranceBits_polyBounded (rConst 1)) (rConst 4)
  have hOut : PolyBounded size (fun x => scoreRatBits (s x).grid.outerRadius) :=
    rAdd (rMul (rConst 2) radiusBits_polyBounded) (rConst 2)
  let deg (x : RecoveryGridInput c) := ((s x).dimension : ℚ)
  have hD : PolyBounded size (fun x => scoreRatBits (deg x)) := rNat ((side_polyBounded hc hc').pow 2)
  have hL := rClog (rDiv hOut hr)
  have hJ := rClog (rDiv (rMul (rMul (rConst 2) (rPow hD (PolyBounded.const 100))) (rNat hL)) hζ)
  have hγ : PolyBounded size (fun x => scoreRatBits (s x).grid.meshAccuracy) := rInv (rPow (rConst 2) hJ)
  exact rDiv (rMul hr hγ) (rPow hD (PolyBounded.const 3))

def queryCoordinateBound (x : RecoveryGridInput c) : ℕ :=
  5 * scoreRatBits x.score.grid.mesh + 2 * scoreRatBits x.score.radius + 6

theorem queryCoordinateBound_polyBounded (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    PolyBounded (scale (c := c)) (queryCoordinateBound (c := c)) :=
  (((PolyBounded.const 5).mul (meshBits_polyBounded hc hc')).add
    ((PolyBounded.const 2).mul radiusBits_polyBounded)).add (PolyBounded.const 6)

theorem queryCoordinate_le (x : RecoveryGridInput c) (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP)
    (i : Fin (x.side ^ 2)) : scoreRatBits (x.query i) ≤ x.queryCoordinateBound := by
  let data : ValidScoreInput c := ⟨x.p, x.n, x.d, 0, fun _ _ => 0, x.valid⟩
  have hv := data.config_scoreValid hc hc'
  have hgrid : x.score.grid.Valid := (scoreGridParams_valid hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2).1
  exact levelGridCoordinateBits x.score.grid (zero_le_one.trans hv.2.2.2.1) (hkmnMesh_pos _ hgrid) x.query x.onGrid i

def signCoordinateBound (x : RecoveryGridInput c) : ℕ := scoreRatBits 1 + 2 * (2 * x.side + 4)

theorem signCoordinateBound_polyBounded (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    PolyBounded (scale (c := c)) (signCoordinateBound (c := c)) :=
  (PolyBounded.const (scoreRatBits 1)).add ((PolyBounded.const 2).mul
    (((PolyBounded.const 2).mul (side_polyBounded hc hc')).add (PolyBounded.const 4)))

theorem signCoordinate_le (x : RecoveryGridInput c) (l : Fin (x.side ^ 2)) (i j : Fin x.d) :
    scoreRatBits (x.Z l i j) ≤ x.signCoordinateBound := by
  unfold Z MaxCut.signZ
  split
  · exact (length_encRat_div_le _ _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (scoreRatBits_natCast_le x.side)) _)
  · have h := (length_encRat_div_le (-1) (x.side : ℚ)).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (scoreRatBits_natCast_le x.side)) _)
    rw [length_encRat_neg] at h
    exact h

end RecoveryGridInput

end ListDecoding
