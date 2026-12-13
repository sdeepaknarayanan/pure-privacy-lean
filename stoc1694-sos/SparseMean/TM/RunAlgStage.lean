import SparseMean.TM.RunAlgParts
import SparseMean.TM.StageCert

/-!
# The algorithm's stages after the constants, in polynomial time

On `w = ((c, Y), r)` (the constants, the normalized records, the coins) the algorithm computes the
sketch rows `A = rowsL m d r`, the two radius draws, the selected radius `L̂`, and the sampler's
input `(((c, A, L̂), Y), r₃)` with the remaining coins `r₃` (`preW`). All of it is computable in
polynomial time (`preW_polyTime`), for a solver computed within `timeBound C`, with these caps:

* the numbers of levels are capped in unary: `capL₁ c = min (16 n + 8) (Lc c)` (always equal to
  `Lc c`, `capL₁_eq`) and `capL₂ T c = min (KL T · n + 8) (Lf c)` with `KL T = 8 + 32 ⌈c_T⌉²`
  (equal to `Lf c` on valid parameters, `Assembly` side);
* the level weights and the floor `p₀` use the capped exponents of `WeightCert.lean` with the cap
  `L + 4` (`wU`, `qU`).

The profile values are the families `gF₁`, `gF₂` (`profB` at the coarse and fine grid points),
certified with the index in binary (`gF₁_polyTime`, `gF₂_polyTime`).
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Assembly SparseMean.Bit

namespace SparseMean.TM

/-! ### Inputs -/

/-- `((c, Y), r)`. -/
abbrev WIn := (Cst × List (List ℚ)) × List Bool

abbrev encWIn : WIn ↪ List Bool := encPair (encPair encCst (encList (encList encRat))) encBits

/-- The base `(c, A, Y)` of the profile families. -/
abbrev PB := Cst × List (List ℚ) × List (List ℚ)

abbrev encPB : PB ↪ List Bool :=
  encPair encCst (encPair (encList (encList encRat)) (encList (encList encRat)))

/-- The sampler's inputs with coins. -/
abbrev ZIn := (SP Cst × List (List ℚ)) × List Bool

abbrev encZIn : ZIn ↪ List Bool := encPair encLoIn' encBits

/-! ### The profile families -/

/-- The coarse profile values. -/
def gF₁ (C : ℕ) (solve : Input → Output) (π : PB) (j : ℕ) : ℚ :=
  profB C solve ((π.1, π.2.1, SparseMean.coarseGridQ π.1.h j), π.2.2)

/-- The fine profile values, after the coarse index `π.2`. -/
def gF₂ (C : ℕ) (solve : Input → Output) (π : PB × ℕ) (j : ℕ) : ℚ :=
  profB C solve ((π.1.1, π.1.2.1,
    SparseMean.fineGridQ π.1.1.h π.1.1.del0 (SparseMean.coarseGridQ π.1.1.h π.2) j), π.1.2.2)

/-! ### Caps and the stage data -/

/-- The factor of the fine level cap. -/
def KL (T : Tune) : ℕ := 8 + 32 * ⌈T.c⌉₊ ^ 2

/-- The coarse number of levels, capped. -/
def capL₁ (c : Cst) : ℕ := min (16 * c.dp.n + 8) (Lc c)

/-- The fine number of levels, capped. -/
def capL₂ (T : Tune) (c : Cst) : ℕ := min (KL T * c.dp.n + 8) (Lf c)

/-- The capped level weights. -/
def wU (L : ℕ) (c : Cst) : List ℚ := levelWeightsC (L + 4) c.a c.tau L

/-- The capped level bits. -/
def qU (L J : ℕ) (c : Cst) : ℕ := levelBitsQ L (p₀QC (L + 4) c.a c.tau L (J + 1)) c.zeta

/-- The index bits. -/
def bU (J : ℕ) (c : Cst) : ℕ := indexBitsQ (J + 1) c.zeta

/-- The coarse level and index bits. -/
def qb₁ (c : Cst) : ℕ := qU (capL₁ c) c.Jc c + bU c.Jc c

/-- The fine level and index bits. -/
def qb₂ (T : Tune) (c : Cst) : ℕ := qU (capL₂ T c) c.Jf c + bU c.Jf c

/-! ### The stages -/

/-- The sketch rows. -/
def AW (w : WIn) : List (List ℚ) := rowsL w.1.1.dp.m w.1.1.dp.d w.2

/-- The coins after the sketch. -/
def r₁W (w : WIn) : List Bool := w.2.drop (w.1.1.dp.m * w.1.1.dp.d)

/-- The coarse index. -/
def j₁W (C : ℕ) (solve : Input → Output) (w : WIn) : ℕ :=
  drawStage (capL₁ w.1.1) (wU (capL₁ w.1.1) w.1.1) (gF₁ C solve (w.1.1, AW w, w.1.2))
    (thrc w.1.1) w.1.1.Jc (qU (capL₁ w.1.1) w.1.1.Jc w.1.1) (bU w.1.1.Jc w.1.1)
    ((r₁W w).take (qb₁ w.1.1))

/-- The coins after the coarse stage. -/
def r₂W (w : WIn) : List Bool := (r₁W w).drop (qb₁ w.1.1)

/-- The fine index. -/
def j₂W (T : Tune) (C : ℕ) (solve : Input → Output) (w : WIn) : ℕ :=
  drawStage (capL₂ T w.1.1) (wU (capL₂ T w.1.1) w.1.1)
    (gF₂ C solve ((w.1.1, AW w, w.1.2), j₁W C solve w))
    (thrf w.1.1) w.1.1.Jf (qU (capL₂ T w.1.1) w.1.1.Jf w.1.1) (bU w.1.1.Jf w.1.1)
    ((r₂W w).take (qb₂ T w.1.1))

/-- The coins after the fine stage. -/
def r₃W (T : Tune) (w : WIn) : List Bool := (r₂W w).drop (qb₂ T w.1.1)

/-- The selected radius. -/
def LhW (T : Tune) (C : ℕ) (solve : Input → Output) (w : WIn) : ℚ :=
  lhatQ w.1.1.h w.1.1.del0 (min (j₁W C solve w) w.1.1.Jc) (min (j₂W T C solve w) w.1.1.Jf)

/-- **The sampler's input with its coins.** -/
def preW (T : Tune) (C : ℕ) (solve : Input → Output) (w : WIn) : ZIn :=
  (((w.1.1, AW w, LhW T C solve w), w.1.2), r₃W T w)

/-! ### Certificates -/

theorem binMin_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a => min (f a) (g a)) input encNat := by
  have e : (fun a => min (f a) (g a)) = fun a => if decide (f a ≤ g a) = true then f a else g a := by
    funext a; simp only [min_def, decide_eq_true_eq]
  rw [e]
  exact (ComputableInPolyTime.binary_le' hf hg).ite' hf hg

section CstCert

variable {α : Type} {input : α ↪ List Bool} {c : α → Cst} (hc : ComputableInPolyTime c input encCst)
include hc

theorem thrc_polyTime' : ComputableInPolyTime (fun a => thrc (c a)) input encRat := by
  have hn : ComputableInPolyTime (fun a => (c a).dp.n) input encUnary := by polytime
  have := unaryCastQ_polyTime' hn
  unfold thrc; polytime

theorem thrf_polyTime' : ComputableInPolyTime (fun a => thrf (c a)) input encRat := by
  have hn : ComputableInPolyTime (fun a => (c a).dp.n) input encUnary := by polytime
  have := unaryCastQ_polyTime' hn
  unfold thrf; polytime

theorem levelsQ_polyTime' {thr : α → ℚ} (hthr : ComputableInPolyTime thr input encRat) :
    ComputableInPolyTime (fun a => levelsQ (c a).dp.n (thr a)) input encNat := by
  have hn : ComputableInPolyTime (fun a => (c a).dp.n) input encUnary := by polytime
  have hnb := ComputableInPolyTime.unary_to_binary.comp hn
  have hce := MaxCut.TM.natCeil_polyTime' (rabs_polyTime' hthr)
  unfold levelsQ
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 8) hnb)
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 8) hce)

theorem capL₁_polyTime' : ComputableInPolyTime (fun a => capL₁ (c a)) input encUnary := by
  have hn : ComputableInPolyTime (fun a => (c a).dp.n) input encUnary := by polytime
  have hl := levelsQ_polyTime' hc (thrc_polyTime' hc)
  unfold capL₁ Lc
  exact ComputableInPolyTime.binary_min_unary' (by polytime) hl

theorem capL₂_polyTime' (T : Tune) : ComputableInPolyTime (fun a => capL₂ T (c a)) input encUnary := by
  have hn : ComputableInPolyTime (fun a => (c a).dp.n) input encUnary := by polytime
  have hl := levelsQ_polyTime' hc (thrf_polyTime' hc)
  have hK : ComputableInPolyTime (fun _ : α => KL T) input encUnary := ComputableInPolyTime.const _
  unfold capL₂ Lf
  exact ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hK hn)
      (ComputableInPolyTime.const 8)) hl

theorem wU_polyTime' {L : α → ℕ} (hL : ComputableInPolyTime L input encUnary) :
    ComputableInPolyTime (fun a => wU (L a) (c a)) input (encList encRat) := by
  unfold wU
  exact ComputableInPolyTime.comp (f := fun p : ℕ × ℚ × ℚ × ℕ ↦
      levelWeightsC p.1 p.2.1 p.2.2.1 p.2.2.2) (g := fun a => (L a + 4, (c a).a, (c a).tau, L a))
    levelWeightsC_polyTime
    ((ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 4)).prod
      ((by polytime : ComputableInPolyTime (fun a => (c a).a) input encRat).prod
        ((by polytime : ComputableInPolyTime (fun a => (c a).tau) input encRat).prod hL)))

theorem qU_polyTime' {L J : α → ℕ} (hL : ComputableInPolyTime L input encUnary)
    (hJ : ComputableInPolyTime J input encNat) :
    ComputableInPolyTime (fun a => qU (L a) (J a) (c a)) input encUnary := by
  unfold qU
  have hargs : ComputableInPolyTime
      (fun a => (L a + 4, (c a).a, (c a).tau, L a, J a + 1)) input encWArgs :=
    (ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 4)).prod
      ((by polytime : ComputableInPolyTime (fun a => (c a).a) input encRat).prod
        ((by polytime : ComputableInPolyTime (fun a => (c a).tau) input encRat).prod
          ((ComputableInPolyTime.unary_to_binary.comp hL).prod
            (ComputableInPolyTime.binary_add' hJ (ComputableInPolyTime.const 1)))))
  have hp : ComputableInPolyTime (fun a => p₀QC (L a + 4) (c a).a (c a).tau (L a) (J a + 1)) input
      encRat :=
    ComputableInPolyTime.comp (f := fun p : ℕ × ℚ × ℚ × ℕ × ℕ ↦
      p₀QC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (g := fun a => (L a + 4, (c a).a, (c a).tau, L a, J a + 1)) p₀QC_polyTime hargs
  exact levelBitsQ_polyTime' (ComputableInPolyTime.unary_to_binary.comp hL) hp (by polytime)

theorem bU_polyTime' {J : α → ℕ} (hJ : ComputableInPolyTime J input encNat) :
    ComputableInPolyTime (fun a => bU (J a) (c a)) input encUnary := by
  unfold bU
  exact indexBitsQ_polyTime' (ComputableInPolyTime.binary_add' hJ (ComputableInPolyTime.const 1))
    (by polytime)

theorem qb₁_polyTime' : ComputableInPolyTime (fun a => qb₁ (c a)) input encUnary := by
  unfold qb₁
  exact ComputableInPolyTime.unary_add' (qU_polyTime' hc (capL₁_polyTime' hc) (by polytime))
    (bU_polyTime' hc (by polytime))

theorem qb₂_polyTime' (T : Tune) : ComputableInPolyTime (fun a => qb₂ T (c a)) input encUnary := by
  unfold qb₂
  exact ComputableInPolyTime.unary_add' (qU_polyTime' hc (capL₂_polyTime' hc T) (by polytime))
    (bU_polyTime' hc (by polytime))

end CstCert

/-! ### The stages in polynomial time -/

section StageCert

variable (T : Tune) {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
  (hs : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
    (fun x ↦ timeBound C x + (encInput x).length))
include hC hs

theorem gF₁_polyTime :
    ComputableInPolyTime (fun q : PB × ℕ => gF₁ C solve q.1 q.2) (encPair encPB encNat) encRat := by
  have hsp : ComputableInPolyTime (fun q : PB × ℕ =>
      ((q.1.1, q.1.2.1, SparseMean.coarseGridQ q.1.1.h q.2) : SP Cst)) (encPair encPB encNat)
      encSP := by
    rw [encSP_eq']
    have hc : ComputableInPolyTime (fun q : PB × ℕ => q.1.1) (encPair encPB encNat) encCst := by
      polytime
    have hA : ComputableInPolyTime (fun q : PB × ℕ => q.1.2.1) (encPair encPB encNat)
        (encList (encList encRat)) := by polytime
    have hj : ComputableInPolyTime (fun q : PB × ℕ => q.2) (encPair encPB encNat) encNat := by
      polytime
    exact hc.prod (hA.prod (coarseGridQ_polyTime' (by polytime) hj))
  have hY : ComputableInPolyTime (fun q : PB × ℕ => q.1.2.2) (encPair encPB encNat)
      (encList (encList encRat)) := by polytime
  exact ComputableInPolyTime.comp (f := profB C solve)
    (g := fun q : PB × ℕ => (((q.1.1, q.1.2.1, SparseMean.coarseGridQ q.1.1.h q.2) : SP Cst), q.1.2.2))
    (profB_polyTime hC hs) (hsp.prod hY)

theorem gF₂_polyTime :
    ComputableInPolyTime (fun q : (PB × ℕ) × ℕ => gF₂ C solve q.1 q.2)
      (encPair (encPair encPB encNat) encNat) encRat := by
  have hsp : ComputableInPolyTime (fun q : (PB × ℕ) × ℕ =>
      ((q.1.1.1, q.1.1.2.1, SparseMean.fineGridQ q.1.1.1.h q.1.1.1.del0
        (SparseMean.coarseGridQ q.1.1.1.h q.1.2) q.2) : SP Cst))
      (encPair (encPair encPB encNat) encNat) encSP := by
    rw [encSP_eq']
    have hc : ComputableInPolyTime (fun q : (PB × ℕ) × ℕ => q.1.1.1)
        (encPair (encPair encPB encNat) encNat) encCst := by polytime
    have hA : ComputableInPolyTime (fun q : (PB × ℕ) × ℕ => q.1.1.2.1)
        (encPair (encPair encPB encNat) encNat) (encList (encList encRat)) := by polytime
    have hj₁ : ComputableInPolyTime (fun q : (PB × ℕ) × ℕ => q.1.2)
        (encPair (encPair encPB encNat) encNat) encNat := by polytime
    have hj : ComputableInPolyTime (fun q : (PB × ℕ) × ℕ => q.2)
        (encPair (encPair encPB encNat) encNat) encNat := by polytime
    exact hc.prod (hA.prod (fineGridQ_polyTime' (by polytime) (by polytime)
      (coarseGridQ_polyTime' (by polytime) hj₁) hj))
  have hY : ComputableInPolyTime (fun q : (PB × ℕ) × ℕ => q.1.1.2.2)
      (encPair (encPair encPB encNat) encNat) (encList (encList encRat)) := by polytime
  exact ComputableInPolyTime.comp (f := profB C solve)
    (g := fun q : (PB × ℕ) × ℕ => (((q.1.1.1, q.1.1.2.1, SparseMean.fineGridQ q.1.1.1.h q.1.1.1.del0
        (SparseMean.coarseGridQ q.1.1.1.h q.1.2) q.2) : SP Cst), q.1.1.2.2))
    (profB_polyTime hC hs) (hsp.prod hY)

omit hC hs in
theorem cW_polyTime : ComputableInPolyTime (fun w : WIn => w.1.1) encWIn encCst := by polytime

omit hC hs in
theorem AW_polyTime : ComputableInPolyTime AW encWIn (encList (encList encRat)) := by
  have hc := cW_polyTime
  have hm : ComputableInPolyTime (fun w : WIn => w.1.1.dp.m) encWIn encUnary := by polytime
  have hd : ComputableInPolyTime (fun w : WIn => w.1.1.dp.d) encWIn encUnary := by polytime
  have hr : ComputableInPolyTime (fun w : WIn => w.2) encWIn encBits := by polytime
  exact ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ) × List Bool => rowsL p.1.1 p.1.2 p.2)
    (g := fun w : WIn => ((w.1.1.dp.m, w.1.1.dp.d), w.2)) rowsL_polyTime ((hm.prod hd).prod hr)

omit hC hs in
theorem r₁W_polyTime : ComputableInPolyTime r₁W encWIn encBits := by
  have hm : ComputableInPolyTime (fun w : WIn => w.1.1.dp.m) encWIn encUnary := by polytime
  have hd : ComputableInPolyTime (fun w : WIn => w.1.1.dp.d) encWIn encUnary := by polytime
  have hr : ComputableInPolyTime (fun w : WIn => w.2) encWIn encBits := by polytime
  unfold r₁W
  exact ComputableInPolyTime.bitsDropWithInput hr (ComputableInPolyTime.unary_mul' hm hd)

omit hC hs in
theorem r₂W_polyTime : ComputableInPolyTime r₂W encWIn encBits := by
  unfold r₂W
  exact ComputableInPolyTime.bitsDropWithInput r₁W_polyTime (qb₁_polyTime' cW_polyTime)

omit hC hs in
theorem r₃W_polyTime : ComputableInPolyTime (r₃W T) encWIn encBits := by
  unfold r₃W
  exact ComputableInPolyTime.bitsDropWithInput r₂W_polyTime (qb₂_polyTime' cW_polyTime T)

omit hC hs in
theorem PBW_polyTime : ComputableInPolyTime (fun w : WIn => ((w.1.1, AW w, w.1.2) : PB)) encWIn
    encPB := by
  have hY : ComputableInPolyTime (fun w : WIn => w.1.2) encWIn (encList (encList encRat)) := by
    polytime
  exact cW_polyTime.prod (AW_polyTime.prod hY)

theorem j₁W_polyTime : ComputableInPolyTime (j₁W C solve) encWIn encNat := by
  have hc := cW_polyTime
  have hL := capL₁_polyTime' hc
  have hargs : ComputableInPolyTime (fun w : WIn =>
      (((((w.1.1, AW w, w.1.2) : PB), thrc w.1.1), w.1.1.Jc, capL₁ w.1.1),
        wU (capL₁ w.1.1) w.1.1, qU (capL₁ w.1.1) w.1.1.Jc w.1.1, bU w.1.1.Jc w.1.1,
        (r₁W w).take (qb₁ w.1.1))) encWIn (encStageArgs encPB) :=
    ((PBW_polyTime.prod (thrc_polyTime' hc)).prod
      ((by polytime : ComputableInPolyTime (fun w : WIn => w.1.1.Jc) encWIn encNat).prod hL)).prod
      ((wU_polyTime' hc hL).prod ((qU_polyTime' hc hL (by polytime)).prod
        ((bU_polyTime' hc (by polytime)).prod
          (ComputableInPolyTime.bitsTakeWithInput r₁W_polyTime (qb₁_polyTime' hc)))))
  exact ComputableInPolyTime.comp
    (f := fun x : ((PB × ℚ) × ℕ × ℕ) × List ℚ × ℕ × ℕ × List Bool =>
      drawStage x.1.2.2 x.2.1 (gF₁ C solve x.1.1.1) x.1.1.2 x.1.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun w : WIn =>
      (((((w.1.1, AW w, w.1.2) : PB), thrc w.1.1), w.1.1.Jc, capL₁ w.1.1),
        wU (capL₁ w.1.1) w.1.1, qU (capL₁ w.1.1) w.1.1.Jc w.1.1, bU w.1.1.Jc w.1.1,
        (r₁W w).take (qb₁ w.1.1)))
    (drawStage_polyTime (gF₁_polyTime hC hs)) hargs

theorem j₂W_polyTime : ComputableInPolyTime (j₂W T C solve) encWIn encNat := by
  have hc := cW_polyTime
  have hL := capL₂_polyTime' hc T
  have hargs : ComputableInPolyTime (fun w : WIn =>
      ((((((w.1.1, AW w, w.1.2) : PB), j₁W C solve w), thrf w.1.1), w.1.1.Jf, capL₂ T w.1.1),
        wU (capL₂ T w.1.1) w.1.1, qU (capL₂ T w.1.1) w.1.1.Jf w.1.1, bU w.1.1.Jf w.1.1,
        (r₂W w).take (qb₂ T w.1.1))) encWIn (encStageArgs (encPair encPB encNat)) :=
    (((PBW_polyTime.prod (j₁W_polyTime hC hs)).prod (thrf_polyTime' hc)).prod
      ((by polytime : ComputableInPolyTime (fun w : WIn => w.1.1.Jf) encWIn encNat).prod hL)).prod
      ((wU_polyTime' hc hL).prod ((qU_polyTime' hc hL (by polytime)).prod
        ((bU_polyTime' hc (by polytime)).prod
          (ComputableInPolyTime.bitsTakeWithInput r₂W_polyTime (qb₂_polyTime' hc T)))))
  exact ComputableInPolyTime.comp
    (f := fun x : (((PB × ℕ) × ℚ) × ℕ × ℕ) × List ℚ × ℕ × ℕ × List Bool =>
      drawStage x.1.2.2 x.2.1 (gF₂ C solve x.1.1.1) x.1.1.2 x.1.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun w : WIn =>
      ((((((w.1.1, AW w, w.1.2) : PB), j₁W C solve w), thrf w.1.1), w.1.1.Jf, capL₂ T w.1.1),
        wU (capL₂ T w.1.1) w.1.1, qU (capL₂ T w.1.1) w.1.1.Jf w.1.1, bU w.1.1.Jf w.1.1,
        (r₂W w).take (qb₂ T w.1.1)))
    (drawStage_polyTime (gF₂_polyTime hC hs)) hargs

theorem LhW_polyTime : ComputableInPolyTime (LhW T C solve) encWIn encRat := by
  have hc := cW_polyTime
  have h1 := binMin_polyTime' (j₁W_polyTime hC hs)
    (by polytime : ComputableInPolyTime (fun w : WIn => w.1.1.Jc) encWIn encNat)
  have h2 := binMin_polyTime' (j₂W_polyTime T hC hs)
    (by polytime : ComputableInPolyTime (fun w : WIn => w.1.1.Jf) encWIn encNat)
  exact ComputableInPolyTime.comp (f := fun p : (ℚ × ℚ) × ℕ × ℕ => lhatQ p.1.1 p.1.2 p.2.1 p.2.2)
    (g := fun w : WIn => ((w.1.1.h, w.1.1.del0), min (j₁W C solve w) w.1.1.Jc,
      min (j₂W T C solve w) w.1.1.Jf))
    lhatQ_polyTime (((by polytime : ComputableInPolyTime (fun w : WIn => w.1.1.h) encWIn encRat).prod
      (by polytime : ComputableInPolyTime (fun w : WIn => w.1.1.del0) encWIn encRat)).prod
      (h1.prod h2))

/-- **The sampler's input is computable in polynomial time.** -/
theorem preW_polyTime : ComputableInPolyTime (preW T C solve) encWIn encZIn := by
  have hY : ComputableInPolyTime (fun w : WIn => w.1.2) encWIn (encList (encList encRat)) := by
    polytime
  have hp : ComputableInPolyTime (fun w : WIn => ((w.1.1, AW w, LhW T C solve w) : SP Cst)) encWIn
      encSP := by
    rw [encSP_eq']
    exact cW_polyTime.prod (AW_polyTime.prod (LhW_polyTime T hC hs))
  exact (hp.prod hY).prod (r₃W_polyTime T)

end StageCert

end SparseMean.TM
