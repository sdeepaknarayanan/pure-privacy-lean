import SparseMean.TM.RunAlgStage

/-!
# The stages are the algorithm's core

`algCore_eq`: for constants `c` with `ε/18 ≤ 8`, `redQ (2τ) ≤ 4` and the fine level count below its
cap, and coins `r` that cover every path (`Parts.need ≤ |r|`), the core `algCore` of the concrete
algorithm `parts T solve S coinsS` is the decoder at the sketch rows `AW w` applied to the guarded
total sampler `sampG` on the stage output `preW T C solve w`, `w = ((c, Y), r)`.
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Assembly SparseMean.Bit

namespace SparseMean.TM

/-- **The guarded total sampler**: the total sampler if the deficit's parameter test passes. -/
def sampG (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (z : ZIn) : List ℚ :=
  if validB z.1.1 = true then sampT S coinsS z else []

theorem validB_eq_valid (p : SP Cst) : validB p = TM.valid Cst.dp p := by
  rw [Bool.eq_iff_iff, validB_iff]
  unfold TM.valid
  simp

/-- Only the first `m d` coins are read by the sketch rows. -/
theorem rowsL_take (m d : ℕ) (r : List Bool) : rowsL m d (r.take (m * d)) = rowsL m d r := by
  unfold rowsL
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  have h := lt_mul_of_lt (List.mem_range.1 hi) (List.mem_range.1 hj)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

theorem capL₁_eq (c : Cst) : capL₁ c = Lc c := by
  unfold capL₁ Lc levelsQ thrc
  have h0 : (0 : ℚ) ≤ (c.dp.n : ℚ) / 32 := by positivity
  rw [abs_of_nonneg h0]
  have h1 : ⌈(c.dp.n : ℚ) / 32⌉₊ ≤ c.dp.n + 1 := by
    rw [Nat.ceil_le]
    push_cast
    have : (0 : ℚ) ≤ c.dp.n := by positivity
    linarith
  omega

/-- The hypotheses on the constants used by `algCore_eq`. -/
structure CoreOK (T : Tune) (c : Cst) : Prop where
  a_le : c.a ≤ 8
  tau_le : redQ (2 * c.tau) ≤ 4
  lf_le : Lf c ≤ KL T * c.dp.n + 8

theorem wU_eq {c : Cst} {L : ℕ} (ha : c.a ≤ 8) :
    wU L c = List.ofFn fun l : Fin (L + 1) => levelWeightApprox c.a c.tau L l :=
  levelWeightsC_eq c.tau (levelK_le_of_le_eight ha L)

theorem qU_eq {c : Cst} {L : ℕ} (ha : c.a ≤ 8) (hτ : redQ (2 * c.tau) ≤ 4) (J : ℕ) :
    qU L J c = levelBitsQ L (p₀Q c.a c.tau L (J + 1)) c.zeta := by
  unfold qU
  rw [p₀QC_eq (J + 1) (levelK_le_of_le_eight ha L) (by omega)]

theorem capL₂_eq {T : Tune} {c : Cst} (h : Lf c ≤ KL T * c.dp.n + 8) : capL₂ T c = Lf c :=
  min_eq_right h

section Core

variable (T : Tune) (C : ℕ) (solve : Input → Output)
  (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)

theorem q₁_eq {c : Cst} (h : CoreOK T c) :
    (parts T solve S coinsS).q₁ c + (parts T solve S coinsS).b₁ c = qb₁ c := by
  show levelBitsQ (Lc c) (p₀Q c.a c.tau (Lc c) (c.Jc + 1)) c.zeta + indexBitsQ (c.Jc + 1) c.zeta = _
  unfold qb₁ bU
  rw [qU_eq h.a_le h.tau_le, capL₁_eq]

theorem q₂_eq {c : Cst} (h : CoreOK T c) :
    (parts T solve S coinsS).q₂ c + (parts T solve S coinsS).b₂ c = qb₂ T c := by
  show levelBitsQ (Lf c) (p₀Q c.a c.tau (Lf c) (c.Jf + 1)) c.zeta + indexBitsQ (c.Jf + 1) c.zeta = _
  unfold qb₂ bU
  rw [qU_eq h.a_le h.tau_le, capL₂_eq h.lf_le]

theorem draw₁_eq' {c : Cst} (h : CoreOK T c) (Y : List (List ℚ)) (r : List Bool) (l : List Bool) :
    (parts T solve S coinsS).draw₁ c (canonSk c (r.take (c.dp.m * c.dp.d))) Y l =
      drawStage (capL₁ c) (wU (capL₁ c) c) (gF₁ C solve (c, AW ((c, Y), r), Y)) (thrc c) c.Jc
        (qU (capL₁ c) c.Jc c) (bU c.Jc c) l := by
  rw [Parts.draw₁_eq]
  have hA : skRows c (canonSk c (r.take (c.dp.m * c.dp.d))) = AW ((c, Y), r) := by
    rw [skRows_canonSk]
    unfold skRows AW
    rw [rowsOf_eq, rowsL_take]
  have hg : (parts T solve S coinsS).prof₁ c (canonSk c (r.take (c.dp.m * c.dp.d))) Y =
      gF₁ C solve (c, AW ((c, Y), r), Y) := by
    funext j
    show profVal solve c (skRows c _) Y _ = _
    rw [hA, profVal_eq C]
    rfl
  rw [hg, capL₁_eq, wU_eq h.a_le, qU_eq h.a_le h.tau_le]
  rfl

theorem draw₂_eq' {c : Cst} (h : CoreOK T c) (Y : List (List ℚ)) (r : List Bool) (j₁ : ℕ)
    (l : List Bool) :
    (parts T solve S coinsS).draw₂ c (canonSk c (r.take (c.dp.m * c.dp.d))) j₁ Y l =
      drawStage (capL₂ T c) (wU (capL₂ T c) c) (gF₂ C solve ((c, AW ((c, Y), r), Y), j₁)) (thrf c)
        c.Jf (qU (capL₂ T c) c.Jf c) (bU c.Jf c) l := by
  rw [Parts.draw₂_eq]
  have hA : skRows c (canonSk c (r.take (c.dp.m * c.dp.d))) = AW ((c, Y), r) := by
    rw [skRows_canonSk]
    unfold skRows AW
    rw [rowsOf_eq, rowsL_take]
  have hg : (parts T solve S coinsS).prof₂ c (canonSk c (r.take (c.dp.m * c.dp.d))) j₁ Y =
      gF₂ C solve ((c, AW ((c, Y), r), Y), j₁) := by
    funext j
    show profVal solve c (skRows c _) Y _ = _
    rw [hA, profVal_eq C]
    rfl
  rw [hg, capL₂_eq h.lf_le, wU_eq h.a_le, qU_eq h.a_le h.tau_le]
  rfl

/-- **The core of the algorithm is the uniform stages**, for constants with `CoreOK` and coins
covering every path. -/
theorem algCore_eq {c : Cst} (h : CoreOK T c) (Y : List (List ℚ)) (r : List Bool)
    (hneed : ∀ sk j₁ j₂, (parts T solve S coinsS).need c c.dp.d Y sk j₁ j₂ ≤ r.length) :
    (parts T solve S coinsS).algCore c c.dp.d Y r =
      decOfL C solve c (AW ((c, Y), r)) (sampG S coinsS (preW T C solve ((c, Y), r))) := by
  set P := parts T solve S coinsS
  set w : WIn := ((c, Y), r)
  set sk := canonSk c (r.take (c.dp.m * c.dp.d))
  have hA : skRows c sk = AW w := by
    show skRows c (canonSk c (r.take (c.dp.m * c.dp.d))) = AW ((c, Y), r)
    rw [skRows_canonSk]
    unfold skRows AW
    rw [rowsOf_eq, rowsL_take]
  have hq₁ := q₁_eq T solve S coinsS h
  have hq₂ := q₂_eq T solve S coinsS h
  have hj₁ : P.draw₁ c sk Y ((r.drop (c.dp.m * c.dp.d)).take (P.q₁ c + P.b₁ c)) = j₁W C solve w := by
    rw [draw₁_eq' T C solve S coinsS h, hq₁]
    rfl
  have hj₂ : P.draw₂ c sk (j₁W C solve w) Y
      (((r.drop (c.dp.m * c.dp.d)).drop (P.q₁ c + P.b₁ c)).take (P.q₂ c + P.b₂ c)) =
        j₂W T C solve w := by
    rw [draw₂_eq' T C solve S coinsS h, hq₂, hq₁]
    rfl
  have hr₃ : ((r.drop (c.dp.m * c.dp.d)).drop (P.q₁ c + P.b₁ c)).drop (P.q₂ c + P.b₂ c) =
      r₃W T w := by
    rw [hq₁, hq₂]; rfl
  have hL : P.Lhat c (j₁W C solve w) (j₂W T C solve w) = LhW T C solve w := rfl
  show P.stage1 c Y sk (r.drop (P.m c * c.dp.d)) = _
  unfold Parts.stage1 Parts.stage2 Parts.stage3
  rw [show P.m c = c.dp.m from rfl, hj₁, hj₂, hr₃, hL]
  show decOf solve c (skRows c sk) (guardS S (((c, skRows c sk, LhW T C solve w), Y),
    (r₃W T w).take (guardC coinsS ((c, skRows c sk, LhW T C solve w), Y)))) = _
  rw [hA, decOf_eq C]
  congr 1
  unfold sampG guardS guardC preW
  simp only
  rw [validB_eq_valid]
  split_ifs with hv
  · symm
    apply sampT_eq
    have hn := hneed sk (j₁W C solve w) (j₂W T C solve w)
    have hc : P.coinsS ((c, sk, P.Lhat c (j₁W C solve w) (j₂W T C solve w)), Y) =
        coinsS ((c, AW w, LhW T C solve w), Y) := by
      show guardC coinsS ((c, skRows c sk, _), Y) = _
      unfold guardC
      rw [hA, hL]; simp [hv]
    unfold Parts.need at hn
    rw [hc, hq₁, hq₂] at hn
    show coinsS ((c, AW w, LhW T C solve w), Y) ≤ (r₃W T w).length
    unfold r₃W r₂W r₁W
    simp only [List.length_drop]
    show coinsS ((c, AW w, LhW T C solve w), Y) ≤ r.length - c.dp.m * c.dp.d - qb₁ c - qb₂ T c
    have : P.m c = c.dp.m := rfl
    rw [this] at hn
    omega
  · rfl

end Core

end SparseMean.TM
