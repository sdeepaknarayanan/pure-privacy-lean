import Solutions.KSRunWalk

set_option autoImplicit false

/-! Public parameters and branch composition for the bit implementation of Algorithm A.37. -/

namespace PurePrivacy1694.KST81

open KSA37 PolyComputable PolyRational Polynomial

noncomputable section

variable {d γ ε : ℝ}

/-- The unary header of a graph encoding. -/
def runGraphSize (w : List Bool) : List Bool := unary (leadingOnes w)

private abbrev graphHeaderCodec := Codec.bits.prod unaryCodec

private def graphHeaderStep (s : List Bool × ℕ) : List Bool × ℕ :=
  bif s.1.headD false then (s.1.tail, s.2 + 1) else s

private theorem pc_graphHeaderStep :
    PolyComputable graphHeaderCodec graphHeaderCodec graphHeaderStep :=
  cond ((bits_headD false).comp fst) ((bits_tail.comp fst).pair (pc_unarySucc.comp snd)) id

private theorem graphHeader_finish (w : List Bool) (k : ℕ) :
    graphHeaderStep^[w.length] (w, k) = (w.drop (leadingOnes w), k + leadingOnes w) := by
  induction w generalizing k with
  | nil => simp [leadingOnes]
  | cons b w ih =>
    cases b
    · have fixed : graphHeaderStep (false :: w, k) = (false :: w, k) := rfl
      simp [Function.iterate_fixed fixed, leadingOnes]
    · rw [List.length_cons, Function.iterate_succ_apply]
      change graphHeaderStep^[w.length] (w, k + 1) = _
      rw [ih]
      simp only [leadingOnes, List.drop_succ_cons, Prod.mk.injEq, true_and]
      omega

private theorem graphHeader_length (s : List Bool × ℕ) :
    (graphHeaderCodec.encode (graphHeaderStep s)).length ≤ (graphHeaderCodec.encode s).length := by
  rcases s with ⟨_ | ⟨_ | _, w⟩, k⟩
  · exact le_rfl
  · exact le_rfl
  · simp only [graphHeaderCodec, graphHeaderStep, List.headD_cons, cond_true, List.tail_cons,
      Codec.prod_encode_length, Codec.bits_encode, unaryCodec_length, List.length_cons]
    omega

theorem poly_runGraphSize : PolyBit runGraphSize := by
  have h : PolyComputable graphHeaderCodec graphHeaderCodec
      (fun s => (s.1.drop (leadingOnes s.1), s.2 + leadingOnes s.1)) :=
    pc_graphHeaderStep.iterate_fixed_of_le X graphHeader_length (fun ⟨w, k⟩ => by
      refine ⟨w.length, ?_, graphHeader_finish w k, ?_⟩
      · simp only [eval_X, graphHeaderCodec, Codec.prod_encode_length, Codec.bits_encode, unaryCodec_length]; omega
      · suffices hp : (w.drop (leadingOnes w)).headD false = false by simp only [graphHeaderStep, hp, cond_false]
        clear k
        induction w with
        | nil => rfl
        | cons b w ih =>
          cases b
          · rfl
          · simpa only [leadingOnes, List.drop_succ_cons] using ih)
  have input : PolyComputable Codec.bits graphHeaderCodec (fun w => (w, 0)) := id.pair (const 0)
  obtain ⟨f, hf, he⟩ := snd.comp (h.comp input)
  exact hf.congr (fun w => by simpa [runGraphSize, unaryCodec] using he w)

theorem runGraphSize_encode {n : ℕ} (G : KSMain.Graph n) :
    runGraphSize (KSMain.encodeGraph G) = unary n := by
  unfold runGraphSize KSMain.encodeGraph
  rw [leadingOnes_replicate]

theorem pc_runGraphN : PolyComputable Codec.bits unaryCodec leadingOnes :=
  ⟨runGraphSize, poly_runGraphSize, fun _ => rfl⟩

theorem runGraphN_encode {n : ℕ} (G : KSMain.Graph n) :
    leadingOnes (KSMain.encodeGraph G) = n := by
  unfold KSMain.encodeGraph
  rw [leadingOnes_replicate]

private theorem runNatToRat : PolyComputable Codec.nat citedCodec (fun n => (n : ℚ)) :=
  pc_runNatRat.encode_congr (fun n => n) (fun _ => rfl) (fun _ => rfl)

private theorem runPublicCeil : PolyComputable citedCodec Codec.nat (fun q => ⌈q⌉₊) :=
  pc_runNatCeil.encode_congr (fun q => q) (fun _ => rfl) (fun _ => rfl)

private abbrev PC (f : ℕ → ℚ) := PolyComputable unaryCodec citedCodec f

private theorem qconst (q : ℚ) : PC (fun _ => q) := const q

private theorem qsize : PC (fun w => (w : ℚ)) := runNatToRat.comp pc_unaryToNat

private theorem qadd {f g : ℕ → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => f w + g w) := poly_rat_add.comp (hf.pair hg)

private theorem qmul {f g : ℕ → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => f w * g w) := poly_rat_mul.comp (hf.pair hg)

private theorem qdiv {f g : ℕ → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => f w / g w) := poly_rat_div.comp (hf.pair hg)

private theorem qmin {f g : ℕ → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => min (f w) (g w)) :=
  (cond (poly_rat_le.comp (hf.pair hg)) hf hg).congr fun w => by
    by_cases h : f w ≤ g w <;> simp [h, min_def]

private theorem qmax {f g : ℕ → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => max (f w) (g w)) :=
  (cond (poly_rat_le.comp (hf.pair hg)) hg hf).congr fun w => by
    by_cases h : f w ≤ g w <;> simp [h, max_def]

private theorem qsq {f : ℕ → ℚ} (hf : PC f) :
    PC (fun w => f w ^ 2) := (qmul hf hf).congr fun w => (pow_two (f w)).symm

variable (pub : A37Public d γ ε)

private theorem pc_runLip : PC (fun w => lipQ pub w) :=
  qmul (qconst pub.prm.α)
    (qdiv (qmul qsize (qconst ((pub.prm.R : ℚ) + 2))) (qconst ((pub.prm.σ : ℚ) ^ 2)))

theorem pc_runProposalRadius : PC (fun w => proposalRadius pub w) :=
  qmin (qdiv (qconst 1) (qmul (qconst 2) (qadd (qconst 1) (pc_runLip pub))))
    (qdiv (qconst (pub.prm.R : ℚ)) (qmul (qconst 10) (qmax qsize (qconst 1))))

theorem pc_runMesh : PC (fun w => mesh pub w) :=
  qmin (qdiv (qconst 1) qsize)
    (qdiv (qconst pub.prm.ξ) (qmul (qmul (qconst 64)
      (qadd (qconst 1) (pc_runLip pub))) qsize))

private theorem pc_runWalkFactor : PC (fun w => walkFactor pub w) := by
  have a := qadd (qconst 1) (qdiv (qmul (qconst (pub.prm.R : ℚ)) qsize)
    (pc_runProposalRadius pub))
  have b := qadd (qadd (qmul (qconst (2 * (pub.prm.R : ℚ))) (pc_runLip pub))
    (qmul (qconst 100) qsize)) (qconst 10)
  exact qmul (qsq a) b

theorem pc_runWalkLength :
    PolyComputable unaryCodec Codec.nat (fun w => walkLength pub w) :=
  nat_mul.comp ((const ⌈pub.Cmix⌉₊).pair (runPublicCeil.comp (pc_runWalkFactor pub)))

theorem pc_runGridBound (pub : A37Public d γ ε) :
    PolyComputable unaryCodec Codec.nat (gridBound pub) :=
  runPublicCeil.comp (qdiv (qconst ((pub.prm.R : ℚ) + 1)) (pc_runMesh pub))

theorem pc_runNumPairsNat :
    PolyComputable unaryCodec Codec.nat KSFinite.numPairs :=
  nat_div.comp ((nat_succ.comp pc_unaryToNat).pair (const 2))

private abbrev unaryFuelCodec := unaryCodec.prod (Codec.nat.prod unaryCodec)

private def unaryFuelStep (s : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  (s.1, countStep (· + 1) s.2)

private theorem pc_unaryFuelStep : PolyComputable unaryFuelCodec unaryFuelCodec unaryFuelStep := by
  refine fst.pair ((?_: PolyComputable (Codec.nat.prod unaryCodec) (Codec.nat.prod unaryCodec)
    (countStep (· + 1))).comp snd)
  exact cond (nat_isZero.comp fst) id
    ((nat_sub.comp (fst.pair (const 1))).pair (pc_unarySucc.comp snd))

private theorem unaryFuelStep_iterate (n k a j : ℕ) :
    unaryFuelStep^[j] (n, k, a) = (n, k - j, a + min j k) := by
  have hv : unaryFuelStep^[j] (n, k, a) = (n, (countStep (· + 1))^[j] (k, a)) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  rw [hv, countStep_iterate]
  simp

/-- Convert a binary result to unary when its value is polynomially bounded in the unary input. -/
theorem pc_runBoundedUnary {f : ℕ → ℕ}
    (hf : PolyComputable unaryCodec Codec.nat f) (P : Polynomial ℕ)
    (hP : ∀ n, f n ≤ P.eval n) : PolyComputable unaryCodec unaryCodec f := by
  have h := pc_unaryFuelStep.iterate P (X + P) (fun ⟨n, k, a⟩ j hj => by
    rw [unaryFuelStep_iterate]
    have hbits := Nat.size_le_size (Nat.sub_le k j)
    simp only [unaryFuelCodec, Codec.prod_encode_length, unaryCodec_length, Codec.nat_encode_length,
      eval_add, eval_X] at hj ⊢
    omega)
  have hin : PolyComputable unaryCodec unaryFuelCodec (fun n => (n, f n, 0)) :=
    id.pair (hf.pair (const 0))
  have hlast : PolyComputable unaryFuelCodec unaryCodec (fun s => s.2.2) := snd.comp snd
  apply (hlast.comp (h.comp hin)).congr
  intro n
  rw [unaryFuelStep_iterate]
  have hlen : n ≤ (unaryFuelCodec.encode (n, f n, 0)).length := by
    simp only [unaryFuelCodec, Codec.prod_encode_length, unaryCodec_length]; omega
  simpa only [zero_add] using (min_eq_right ((hP n).trans (polyEval_mono P hlen)))

private abbrev sketchSearchCodec := unaryCodec.prod unaryCodec

private def sketchSearchStep (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 ≤ s.2 ^ 2 then s else (s.1, s.2 + 1)

private theorem pc_sketchSearchStep :
    PolyComputable sketchSearchCodec sketchSearchCodec sketchSearchStep := by
  have square : PolyComputable sketchSearchCodec unaryCodec (fun s => s.2 ^ 2) :=
    (pc_unaryMul.comp (snd.pair snd)).congr (fun s => (pow_two _).symm)
  have compare := nat_le.comp ((pc_unaryToNat.comp fst).pair (pc_unaryToNat.comp square))
  refine (cond compare id (fst.pair (pc_unarySucc.comp snd))).congr ?_
  intro s
  by_cases h : s.1 ≤ s.2 ^ 2 <;> simp [h, sketchSearchStep]

private theorem sketchSearchStep_length (s : ℕ × ℕ) :
    (sketchSearchCodec.encode (sketchSearchStep s)).length ≤
      (sketchSearchCodec.encode s).length + 1 := by
  simp only [sketchSearchStep]
  split
  · omega
  · simp only [sketchSearchCodec, Codec.prod_encode_length, unaryCodec_length]; omega

private theorem sketchSearchStep_iterate (CT n k : ℕ) :
    sketchSearchStep^[k] (CT * n, 0) = (CT * n, min k (KSParams.kT CT n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : k < KSParams.kT CT n
    · rw [min_eq_left h.le, min_eq_left (by omega : k + 1 ≤ KSParams.kT CT n)]
      have hs : ¬ CT * n ≤ k ^ 2 := Nat.find_min (KSParams.exists_sq_ge CT n) h
      simp [sketchSearchStep, hs]
    · have hk : KSParams.kT CT n ≤ k := by omega
      rw [min_eq_right hk, min_eq_right (by omega : KSParams.kT CT n ≤ k + 1)]
      have hs : CT * n ≤ KSParams.kT CT n ^ 2 := KSParams.le_sketchDim CT n
      simp [sketchSearchStep, hs]

private theorem pc_runKT (CT : ℕ) : PolyComputable unaryCodec unaryCodec (KSParams.kT CT) := by
  have h := pc_unaryIter pc_sketchSearchStep X (fun s j => by
    simp only [eval_X]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (sketchSearchStep_length _).trans (by omega))
  have target : PolyComputable unaryCodec unaryCodec (fun n => CT * n) :=
    pc_unaryMul.comp ((const CT).pair id)
  have hin : PolyComputable unaryCodec (unaryCodec.prod sketchSearchCodec)
      (fun n => (CT * n, CT * n, 0)) :=
    target.pair (target.pair (const 0))
  refine (snd.comp (h.comp hin)).congr (fun n => ?_)
  dsimp
  rw [sketchSearchStep_iterate]
  apply min_eq_right
  apply Nat.find_min'
  cases CT * n with
  | zero => simp
  | succ k => rw [pow_two]; nlinarith

theorem pc_runSketchBits (pub : A37Public d γ ε) :
    PolyComputable unaryCodec unaryCodec (sketchBits pub) := by
  have h := pc_runKT pub.prm.CT
  have sq : PolyComputable unaryCodec unaryCodec (fun n => KSParams.sketchDim pub.prm.CT n) :=
    (pc_unaryMul.comp (h.pair h)).congr (fun n => (pow_two _).symm)
  exact pc_unaryMul.comp (sq.pair (pc_unaryMul.comp (id.pair id)))

theorem runSketchBits_bound (pub : A37Public d γ ε) (n : ℕ) :
    sketchBits pub n ≤ (4 * pub.prm.CT) * n ^ 3 := by
  unfold sketchBits
  calc
    _ ≤ (4 * pub.prm.CT * n) * (n * n) :=
      Nat.mul_le_mul_right _ (KSParams.sketchDim_le pub.prm.CT n)
    _ = _ := by ring

private def runLipSlope (pub : A37Public d γ ε) : ℚ :=
  pub.prm.α * (((pub.prm.R : ℚ) + 2) / (pub.prm.σ : ℚ) ^ 2)

private theorem runLipSlope_nonneg (pub : A37Public d γ ε) : 0 ≤ runLipSlope pub := by
  have hα := pub.prm.α_pos
  unfold runLipSlope
  positivity

private theorem runLipSlope_mul (pub : A37Public d γ ε) (n : ℕ) :
    lipQ pub n = runLipSlope pub * (n : ℚ) := by
  simp only [lipQ, runLipSlope, div_eq_mul_inv]
  ring

private theorem runWalkFactor_bound (pub : A37Public d γ ε) (n : ℕ) :
    let R : ℚ := pub.prm.R
    let c := runLipSlope pub
    walkFactor pub n ≤ (1 + R * 2 * (1 + c) + 10) ^ 2 * (2 * R * c + 110) * (n + 1 : ℚ) ^ 5 := by
  dsimp only
  let R : ℚ := pub.prm.R
  let c := runLipSlope pub
  let s : ℚ := (n : ℚ) + 1
  let a : ℚ := 1 + R * 2 * (1 + c) + 10
  let b : ℚ := 2 * R * c + 110
  have hR : 0 < R := by
    change (0 : ℚ) < (pub.prm.R : ℚ)
    have := pub.prm.four_le_R
    exact_mod_cast (by omega : 0 < pub.prm.R)
  have hc : 0 ≤ c := runLipSlope_nonneg pub
  have hn : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hns : (n : ℚ) ≤ s := by simp [s]
  have hL : lipQ pub n = c * (n : ℚ) := runLipSlope_mul pub n
  have hLm : 1 + c * (n : ℚ) ≤ (1 + c) * s := by
    dsimp [s]
    nlinarith
  have hmax : max (n : ℚ) 1 ≤ s := max_le hns hs
  have ha₁ : R * (n : ℚ) * (2 * (1 + c * (n : ℚ))) ≤ (R * 2 * (1 + c)) * s ^ 2 := by
    calc
      _ ≤ R * s * (2 * ((1 + c) * s)) := by gcongr
      _ = _ := by ring
  have ha₂ : 10 * (n : ℚ) * max (n : ℚ) 1 ≤ (10 : ℚ) * s ^ 2 := by
    calc
      _ ≤ 10 * s * s := by gcongr
      _ = _ := by ring
  have hs₂ : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hrad :
      1 + R * (n : ℚ) / proposalRadius pub n ≤ a * s ^ 2 := by
    unfold proposalRadius
    rw [hL, min_def]
    split
    · rw [div_div_eq_mul_div, div_one]
      dsimp [a]
      nlinarith only [ha₁, hs₂, show (0 : ℚ) ≤ 10 * s ^ 2 by positivity]
    · have he : R * (n : ℚ) / (R / (10 * max (n : ℚ) 1)) =
          10 * (n : ℚ) * max (n : ℚ) 1 := by
        rw [div_div_eq_mul_div, div_eq_iff (ne_of_gt hR)]
        ring
      rw [he]
      dsimp [a]
      nlinarith only [ha₂, hs₂, show 0 ≤ (R * 2 * (1 + c)) * s ^ 2 by positivity]
  have hb : 2 * R * lipQ pub n + 100 * (n : ℚ) + 10 ≤ b * s := by
    rw [hL]
    calc
      _ ≤ 2 * R * (c * s) + 100 * s + 10 * s := by gcongr; linarith
      _ = _ := by dsimp [b]; ring
  change (1 + R * (n : ℚ) / proposalRadius pub n) ^ 2 *
    (2 * R * lipQ pub n + 100 * (n : ℚ) + 10) ≤ a ^ 2 * b * s ^ 5
  have hrpos := proposalRadius_pos pub n
  have hLpos := lipQ_nonneg pub n
  calc
    _ ≤ (a * s ^ 2) ^ 2 * (b * s) := by gcongr
    _ = _ := by ring

def runWalkCoeff (pub : A37Public d γ ε) : ℕ :=
  let R : ℚ := pub.prm.R
  let c := runLipSlope pub
  ⌈pub.Cmix⌉₊ * ⌈(1 + R * 2 * (1 + c) + 10) ^ 2 * (2 * R * c + 110)⌉₊

theorem runWalkLength_bound (pub : A37Public d γ ε) (n : ℕ) :
    walkLength pub n ≤ runWalkCoeff pub * (n + 1) ^ 5 := by
  unfold walkLength runWalkCoeff
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.ceil_le.2
  push_cast
  refine (runWalkFactor_bound pub n).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem pc_runWalkLengthUnary (pub : A37Public d γ ε) :
    PolyComputable unaryCodec unaryCodec (walkLength pub) :=
  pc_runBoundedUnary (pc_runWalkLength pub) (C (runWalkCoeff pub) * (X + 1) ^ 5)
    (fun n => by simpa using runWalkLength_bound pub n)

/-- Evaluator precisions in their canonical order. -/
def runPrecisionValues (ev : (n : ℕ) → RatEvaluators n) (n : ℕ) : List ℕ :=
  [(ev n).kW, (ev n).qR, (ev n).qℓ, (ev n).kRef, (ev n).kG, (ev n).qG,
    (ev n).bV, (ev n).bL, (ev n).bR]

theorem pc_runPrecisions {ev : (n : ℕ) → RatEvaluators n} (he : RatEvaluators.Computable ev) :
    PolyComputable unaryCodec (Codec.list unaryCodec) (runPrecisionValues ev) := by
  obtain ⟨f, hf, heq⟩ := he.precisions
  refine ⟨f, hf, fun n => ?_⟩
  rw [listEncode_eq_encList]
  exact heq n

theorem pc_runTapeBits {pub : A37Public d γ ε} {a28 : A28Outputs pub} (ha : a28.Computable) :
    PolyComputable unaryCodec unaryCodec a28.mT := ha.tapeBits

theorem bitsA37_poly_bound (pub : A37Public d γ ε) (a24 : A24Outputs) (a28 : A28Outputs pub)
    (ev : (n : ℕ) → RatEvaluators n) (ha : a28.Computable) (he : RatEvaluators.Computable ev) :
    ∃ P : Polynomial ℕ, ∀ n (G : KSMain.Graph n),
      ((ev n).toFinite (algInputs pub a24 a28 n)).bitsA37 (sketchBits pub n) (a28.mT n) ≤
        P.eval (KSMain.encodeGraph G).length := by
  obtain ⟨fp, hfp, ep⟩ := pc_runPrecisions he
  obtain ⟨ft, hft, et⟩ := pc_runTapeBits ha
  obtain ⟨Pp, hp⟩ := hfp.length_le
  obtain ⟨Pt, ht⟩ := hft.length_le
  let U : Polynomial ℕ :=
    X + Pp + Pt + C (runWalkCoeff pub) * (X + 1) ^ 5 + C (4 * pub.prm.CT) * X ^ 3
  refine ⟨31 * U + U + U + U + U + (U * (16 * U) + 8 * U) +
    U * (1 + (U * (16 * U) + 8 * U) + 8 * U + 2 * U) +
      U * (8 * U) + (12 * U) * (U * (16 * U)) + U * (8 * U), ?_⟩
  intro n G
  have hnG : n ≤ (KSMain.encodeGraph G).length := by rw [KSMain.encodeGraph_length]; omega
  have hprec (k : ℕ) (hk : k ∈ runPrecisionValues ev n) : k ≤ Pp.eval n := by
    have hb := list_encode_mem_le unaryCodec hk
    rw [unaryCodec_length, ← ep n] at hb
    have hw := hp (unaryCodec.encode n)
    rw [unaryCodec_length] at hw
    exact hb.trans hw
  have hT : a28.mT n ≤ Pt.eval n := by
    have hw := ht (unaryCodec.encode n)
    rw [et n, unaryCodec_length, unaryCodec_length] at hw
    exact hw
  have hU : U.eval n =
      n + Pp.eval n + Pt.eval n + runWalkCoeff pub * (n + 1) ^ 5 + (4 * pub.prm.CT) * n ^ 3 := by
    simp [U]
  have hnu : n ≤ U.eval n := by rw [hU]; omega
  have hN : walkLength pub n ≤ U.eval n := (runWalkLength_bound pub n).trans (by rw [hU]; omega)
  have hS : sketchBits pub n ≤ U.eval n := (runSketchBits_bound pub n).trans (by rw [hU]; omega)
  have hTu : a28.mT n ≤ U.eval n := hT.trans (by rw [hU]; omega)
  have hnp : KSFinite.numPairs n ≤ U.eval n := by
    apply le_trans _ hnu
    simp only [KSFinite.numPairs]
    omega
  have hpr (k : ℕ) (hk : k ∈ runPrecisionValues ev n) : k ≤ U.eval n :=
    (hprec k hk).trans (by rw [hU]; omega)
  refine le_trans ?_ (polyEval_mono _ hnG)
  rw [A37Finite.bitsA37_eq]
  simp only [RatEvaluators.toFinite, algInputs, inputsAt, eval_add, eval_mul, eval_ofNat, eval_one]
  gcongr
  all_goals first | exact hnu | exact hN | exact hS | exact hTu | exact hnp | (apply hpr; simp [runPrecisionValues])

/-- Indexed lookup of a precision with a default for indices outside the nine-field record. -/
theorem pc_runPrecisionAt {ev : (n : ℕ) → RatEvaluators n} (he : RatEvaluators.Computable ev)
    (j : ℕ) : PolyComputable unaryCodec unaryCodec (fun n => (runPrecisionValues ev n)[j]?.getD 0) :=
  (list_getD 0).comp ((pc_runPrecisions he).pair (const j))

private abbrev depthArgCodec := unaryCodec.prod (citedCodec.prod citedCodec)

/-- The exact rational depth of the numerical certificates. -/
theorem pc_runNumericalDepth (Δ h : ℚ) :
    PolyComputable depthArgCodec citedCodec
      (fun x => PurePrivacy1694KSCertifiedDepth.numericalDepth x.1 Δ h x.2.1 x.2.2) := by
  have hn : PolyComputable depthArgCodec citedCodec (fun x => (x.1 : ℚ)) :=
    (runNatToRat.comp pc_unaryToNat).comp fst
  have hg := poly_rat_div.comp ((const Δ).pair hn)
  have hdiff : PolyComputable depthArgCodec citedCodec (fun x => x.2.1 - x.2.2) :=
    poly_rat_sub.comp ((fst.comp snd).pair (snd.comp snd))
  have hgap := poly_rat_sub.comp ((poly_rat_sub.comp (hdiff.pair (const h))).pair hg)
  have htest := poly_rat_le.comp (hgap.pair (const 0))
  have hmax : PolyComputable depthArgCodec citedCodec
      (fun x => max (x.2.1 - x.2.2 - h - Δ / (x.1 : ℚ)) 0) :=
    (cond htest (const 0) hgap).congr (fun x => by
      simp only [max_def]; split_ifs with hh <;> simp only [hh, decide_true, decide_false,
        cond_true, cond_false])
  exact poly_rat_div.comp ((poly_rat_mul.comp (hn.pair hmax)).pair (const (4 * Δ)))

theorem pc_runDepthPositive :
    PolyComputable citedCodec Codec.bool (fun q : ℚ => decide (0 < q)) := by
  refine (pc_not (poly_rat_le.comp (id.pair (const 0)))).congr ?_
  intro q
  by_cases h : q ≤ 0
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- Recover depth from the raw output of the abstract A.24 component. -/
theorem poly_runDepth (pub : A37Public d γ ε) (a24 : A24Outputs) (ha : a24.Computable) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (G : KSMain.Graph n),
      f (KSMain.encodeGraph G) =
        Cited.encRat (PurePrivacy1694KSCertifiedDepth.numericalDepth n pub.prm.Δ pub.prm.h
          (a24.lowerV n G) (a24.lowerW n G)) := by
  obtain ⟨g, hg, eg⟩ := ha
  obtain ⟨f, hf, ef⟩ := pc_runNumericalDepth pub.prm.Δ pub.prm.h
  refine ⟨_, hf.comp (poly_runGraphSize.pair
    ((PolyBit.fst.comp hg).pair (PolyBit.fst.comp (PolyBit.snd.comp hg)))), ?_⟩
  intro n G
  rw [runGraphSize_encode, eg, bitFst_bitPair, bitSnd_bitPair, bitFst_bitPair]
  exact ef (n, a24.lowerV n G, a24.lowerW n G)

end

section RunOuter

open KSA37 PolyComputable PurePrivacy1694KSCertifiedDepth

private abbrev branchCodec := Codec.bits.prod Codec.bits

private def runMapBitsStep (f : Bool → Bool) (s : List Bool × List Bool) :
    List Bool × List Bool :=
  bif s.1.isEmpty then s else (s.1.tail, f (s.1.headD false) :: s.2)

private theorem runMapBitsStep_iterate (f : Bool → Bool) (l acc : List Bool) :
    (runMapBitsStep f)^[l.length] (l, acc) = ([], (l.map f).reverse ++ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (runMapBitsStep f)^[l.length] (l, f b :: acc) = _
    rw [ih]
    simp

private theorem pc_runMapBits (f : Bool → Bool) :
    PolyComputable Codec.bits Codec.bits (List.map f) := by
  have hstep : PolyComputable branchCodec branchCodec (runMapBitsStep f) :=
    cond (bits_isEmpty.comp fst) id
      ((bits_tail.comp fst).pair (bits_cons ((bool_fun f).comp ((bits_headD false).comp fst)) snd))
  have hrun : PolyComputable branchCodec branchCodec
      (fun s => ([], (s.1.map f).reverse ++ s.2)) :=
    hstep.iterate_fixed_of_le X
      (fun s => by
        rcases s with ⟨_ | ⟨b, l⟩, acc⟩
        · simp [runMapBitsStep]
        · simp [runMapBitsStep, branchCodec, bitPair_length]; omega)
      (fun s => ⟨s.1.length, by simp [branchCodec, bitPair_length]; omega,
        runMapBitsStep_iterate f s.1 s.2, rfl⟩)
  exact (bits_reverse.comp (snd.comp (hrun.comp (id.pair (const []))))).congr
    (fun w => by simp)

private def runCanonical (l : List Bool) : List Bool := l.tail.map (Bool.xor (l.headD false))

private theorem pc_runCanonical : PolyComputable Codec.bits Codec.bits runCanonical := by
  refine (cond (bits_headD false) ((pc_runMapBits (Bool.xor true)).comp bits_tail)
    ((pc_runMapBits (Bool.xor false)).comp bits_tail)).congr ?_
  intro l
  unfold runCanonical
  cases l.headD false <;> rfl

private theorem runCanonical_ofFn {n : ℕ} (v : Fin n → Bool) :
    runCanonical (List.ofFn v) = List.ofFn (KS.canonicalize n v) := by
  cases n with
  | zero => simp [runCanonical]
  | succ n =>
    rw [List.ofFn_succ]
    simp only [runCanonical, List.tail_cons, List.headD_cons, List.map_ofFn]
    rfl

private def runExpose (n : ℕ) (v : List Bool) : List Bool :=
  bif decide (n = 0) then [] else true :: v.map Bool.not

private theorem pc_runExpose :
    PolyComputable (unaryCodec.prod Codec.bits) Codec.bits (fun s => runExpose s.1 s.2) :=
  cond (pc_unaryIsZero.comp fst) (const [])
    ((bits_consConst true).comp ((pc_runMapBits Bool.not).comp snd))

private theorem runExpose_ofFn {n : ℕ} (v : KS.CanonicalLabel n) :
    runExpose n (List.ofFn v) = List.ofFn (KSGlue.canonicalToLabel n v) := by
  cases n with
  | zero => simp [runExpose]
  | succ n =>
    rw [List.ofFn_succ]
    simp only [runExpose, Nat.succ_ne_zero, decide_false, cond_false, List.map_ofFn]
    rfl

private def runBranchCoin (k num : ℕ) (l : List Bool) : Bool :=
  decide (ofBits (takeList k l) < num)

private theorem pc_runBranchCoin {k num : List Bool → ℕ}
    (hk : PolyComputable Codec.bits unaryCodec k) (hnum : PolyComputable Codec.bits Codec.nat num) :
    PolyComputable branchCodec Codec.bool
      (fun s => runBranchCoin (k s.1) (num s.1) s.2) := by
  have val := pc_blockVal.comp ((hk.comp fst).pair snd)
  have test := nat_le.comp ((hnum.comp fst).pair val)
  refine (pc_not test).congr ?_
  intro s
  unfold runBranchCoin
  by_cases h : num s.1 ≤ ofBits (takeList (k s.1) s.2)
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

private theorem pc_runBranchHead {k : List Bool → ℕ} (hk : PolyComputable Codec.bits unaryCodec k) :
    PolyComputable branchCodec Codec.bits (fun s => takeList (k s.1) s.2) :=
  pc_takeList.comp ((hk.comp fst).pair snd)

private theorem pc_runBranchDrop {k : List Bool → ℕ} (hk : PolyComputable Codec.bits unaryCodec k) :
    PolyComputable branchCodec branchCodec (fun s => (s.1, s.2.drop (k s.1))) :=
  fst.pair (pc_drop.comp ((hk.comp fst).pair snd))

private theorem pc_runBranchUniform : PolyComputable branchCodec Codec.bits
    (fun s => takeList (leadingOnes s.1 - 1) s.2) :=
  pc_runBranchHead (pc_unaryPred.comp pc_runGraphN)

private def runOuterRef (r : List Bool × List Bool → List Bool)
    (b num : List Bool → ℕ) (s : List Bool × List Bool) : List Bool :=
  bif runBranchCoin (b s.1) (num s.1) s.2 then runCanonical (r (s.1, s.2.drop (b s.1)))
  else runCanonical (takeList (leadingOnes s.1) (s.2.drop (b s.1)))

private theorem pc_runOuterRef {r : List Bool × List Bool → List Bool}
    (hr : PolyComputable branchCodec Codec.bits r) {b num : List Bool → ℕ}
    (hb : PolyComputable Codec.bits unaryCodec b) (hnum : PolyComputable Codec.bits Codec.nat num) :
    PolyComputable branchCodec Codec.bits (runOuterRef r b num) :=
  cond (pc_runBranchCoin hb hnum)
    (pc_runCanonical.comp (hr.comp (pc_runBranchDrop hb)))
    (pc_runCanonical.comp ((pc_runBranchHead pc_runGraphN).comp (pc_runBranchDrop hb)))

private def runOuterCert (w : List Bool × List Bool → List Bool)
    (b num : List Bool → ℕ) (s : List Bool × List Bool) : List Bool :=
  bif runBranchCoin (b s.1) (num s.1) s.2 then takeList (leadingOnes s.1 - 1) (s.2.drop (b s.1))
  else runCanonical (w (s.1, s.2.drop (b s.1)))

private theorem pc_runOuterCert {w : List Bool × List Bool → List Bool}
    (hw : PolyComputable branchCodec Codec.bits w) {b num : List Bool → ℕ}
    (hb : PolyComputable Codec.bits unaryCodec b) (hnum : PolyComputable Codec.bits Codec.nat num) :
    PolyComputable branchCodec Codec.bits (runOuterCert w b num) :=
  cond (pc_runBranchCoin hb hnum)
    (pc_runBranchUniform.comp (pc_runBranchDrop hb))
    (pc_runCanonical.comp (hw.comp (pc_runBranchDrop hb)))

private def runOuterPfin (r w : List Bool × List Bool → List Bool) (test : List Bool → Bool)
    (b num : List Bool → ℕ) (s : List Bool × List Bool) : List Bool :=
  bif test s.1 then
    bif runBranchCoin (b s.1) (num s.1) s.2 then w (s.1, s.2.drop (b s.1))
    else r (s.1, s.2.drop (b s.1))
  else r s

private theorem pc_runOuterPfin {r w : List Bool × List Bool → List Bool}
    (hr : PolyComputable branchCodec Codec.bits r) (hw : PolyComputable branchCodec Codec.bits w)
    {test : List Bool → Bool} (ht : PolyComputable Codec.bits Codec.bool test)
    {b num : List Bool → ℕ} (hb : PolyComputable Codec.bits unaryCodec b)
    (hnum : PolyComputable Codec.bits Codec.nat num) :
    PolyComputable branchCodec Codec.bits (runOuterPfin r w test b num) :=
  cond (ht.comp fst)
    (cond (pc_runBranchCoin hb hnum) (hw.comp (pc_runBranchDrop hb)) (hr.comp (pc_runBranchDrop hb))) hr

private def runOuterFinal (cutoff q0 : ℕ) (rest : List Bool × List Bool → List Bool)
    (s : List Bool × List Bool) : List Bool :=
  let n := leadingOnes s.1
  let k := 29 * n
  let rem := s.2.drop k
  bif decide (n = 0 ∨ n < cutoff) then takeList (n - 1) s.2
  else bif runBranchCoin k (2 * q0) s.2 then takeList (n - 1) rem
  else rest (s.1, rem)

private theorem pc_runOuterFinal (cutoff q0 : ℕ) {rest : List Bool × List Bool → List Bool}
    (hrest : PolyComputable branchCodec Codec.bits rest) :
    PolyComputable branchCodec Codec.bits (runOuterFinal cutoff q0 rest) := by
  have zero := pc_unaryIsZero.comp pc_runGraphN
  have lt' := nat_le.comp (((nat_succ.comp pc_unaryToNat).comp pc_runGraphN).pair (const cutoff))
  have small : PolyComputable Codec.bits Codec.bool
      (fun g => decide (leadingOnes g = 0) || decide ((leadingOnes g).succ ≤ cutoff)) :=
    (bool_fun₂ (· || ·)).comp (zero.pair lt')
  have width : PolyComputable Codec.bits unaryCodec (fun g => 29 * leadingOnes g) :=
    pc_unaryMul.comp ((const 29).pair pc_runGraphN)
  have cut : PolyComputable Codec.bits Codec.bool (fun g => decide (leadingOnes g = 0 ∨ leadingOnes g < cutoff)) :=
    small.congr (fun g => by
      by_cases h₀ : leadingOnes g = 0 <;> by_cases h₁ : leadingOnes g < cutoff
      all_goals simp [h₀, h₁, Nat.succ_le_iff])
  exact cond (cut.comp fst) pc_runBranchUniform
    (cond (pc_runBranchCoin width (const (2 * q0))) (pc_runBranchUniform.comp (pc_runBranchDrop width))
      (hrest.comp (pc_runBranchDrop width)))

private theorem runOuterFinal_correct (cutoff q0 : ℕ) {n : ℕ} (G : KSMain.Graph n)
    {rest : List Bool × List Bool → List Bool} (p : BitProg (KS.CanonicalLabel n))
    (hrest : ∀ l, rest (KSMain.encodeGraph G, l) = List.ofFn (p.run l)) (l : List Bool) :
    runOuterFinal cutoff q0 rest (KSMain.encodeGraph G, l) =
      List.ofFn ((finalProg n cutoff q0 p).run l) := by
  simp only [runOuterFinal, runGraphN_encode, finalProg]
  by_cases h : n = 0 ∨ n < cutoff
  · simp [h, readUC_run, takeList]
  · simp only [h, decide_false, cond_false, if_false, bitProg_run_read]
    have hcoin : KS.repairCoin n q0 (takeBlock (29 * n) l) = runBranchCoin (29 * n) (2 * q0) l := by
      unfold KS.repairCoin KS.repairTicket runBranchCoin
      rw [blockEquivFin_val]
      rfl
    rw [hcoin]
    cases runBranchCoin (29 * n) (2 * q0) l <;> simp [hrest, readUC_run, takeList]

private theorem runOuterRef_correct {r : List Bool × List Bool → List Bool}
    {b num : List Bool → ℕ} {n : ℕ} {Sk Tp : Type} {I : A37Inputs n Sk Tp}
    (F : A37Finite I) (G : KSMain.Graph n) (eb : b (KSMain.encodeGraph G) = F.bR)
    (en : num (KSMain.encodeGraph G) = F.numR)
    (er : ∀ l, r (KSMain.encodeGraph G, l) = List.ofFn (F.refProg.run l)) (l : List Bool) :
    runOuterRef r b num (KSMain.encodeGraph G, l) = List.ofFn (F.refBranchProg.run l) := by
  simp only [runOuterRef, eb, en, runBranchCoin, A37Finite.refBranchProg, coinProg_run, runGraphN_encode]
  cases decide (ofBits (takeList F.bR l) < F.numR)
  · simp [bitProg_run_map, takeList, runCanonical_ofFn]
  · simp [bitProg_run_map, er, runCanonical_ofFn]

private theorem runOuterCert_correct {w : List Bool × List Bool → List Bool}
    {b num : List Bool → ℕ} {n mS mT : ℕ} {Sk Tp : Type} [Nonempty Tp] {I : A37Inputs n Sk Tp}
    (F : A37Finite I) (eS : Sk ≃ (Fin mS → Bool)) (eT : Tp ≃ (Fin mT → Bool))
    (G : KSMain.Graph n) (eb : b (KSMain.encodeGraph G) = F.bL)
    (en : num (KSMain.encodeGraph G) = F.numL)
    (ew : ∀ l, w (KSMain.encodeGraph G, l) = List.ofFn ((F.posProg eS eT G).run l)) (l : List Bool) :
    runOuterCert w b num (KSMain.encodeGraph G, l) =
      List.ofFn ((F.certProg eS eT G).run l) := by
  simp only [runOuterCert, eb, en, runBranchCoin, A37Finite.certProg, coinProg_run, runGraphN_encode]
  cases decide (ofBits (takeList F.bL l) < F.numL)
  · simp [bitProg_run_map, ew, runCanonical_ofFn]
  · simp [readUC_run, takeList]

private theorem runOuterPfin_correct {r w : List Bool × List Bool → List Bool}
    {test : List Bool → Bool} {b num : List Bool → ℕ} {n mS mT : ℕ} {Sk Tp : Type} [Nonempty Tp]
    {I : A37Inputs n Sk Tp}
    (F : A37Finite I) (eS : Sk ≃ (Fin mS → Bool)) (eT : Tp ≃ (Fin mT → Bool))
    (G : KSMain.Graph n) (et : test (KSMain.encodeGraph G) =
      certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G))
    (eb : b (KSMain.encodeGraph G) = F.bV) (en : num (KSMain.encodeGraph G) = F.numV (I.depthQ G))
    (er : ∀ l, r (KSMain.encodeGraph G, l) = List.ofFn (F.refBranchProg.run l))
    (ew : ∀ l, w (KSMain.encodeGraph G, l) = List.ofFn ((F.certProg eS eT G).run l)) (l : List Bool) :
    runOuterPfin r w test b num (KSMain.encodeGraph G, l) =
      List.ofFn ((F.pfinProg eS eT G).run l) := by
  simp only [runOuterPfin, et, A37Finite.pfinProg]
  cases certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G)
  · simp [er]
  · simp only [cond_true, if_true, eb, en, runBranchCoin, coinProg_run]
    cases decide (ofBits (takeList F.bV l) < F.numV (I.depthQ G)) <;> simp [er, ew]

/-- Combine the tape-faithful positive and reference samplers into the canonical run contract. -/
theorem contractRun_of_leaves {d γ ε : ℝ} (pub : A37Public d γ ε)
    (hleaves : ∀ (a24 : A24Outputs) (a28 : A28Outputs pub) (ev : (n : ℕ) → RatEvaluators n),
      a24.Computable → a28.Computable → RatEvaluators.Computable ev →
      ∃ w r : List Bool × List Bool → List Bool,
        PolyComputable (Codec.bits.prod Codec.bits) Codec.bits w ∧
        PolyComputable (Codec.bits.prod Codec.bits) Codec.bits r ∧
        ∀ n (G : KSMain.Graph n) (l : List Bool),
          let F := (ev n).toFinite (algInputs pub a24 a28 n)
          w (KSMain.encodeGraph G, l) =
              List.ofFn ((F.posProg (sketchEquiv (KSParams.sketchDim pub.prm.CT n) n)
                (Equiv.refl _) G).run l) ∧
            r (KSMain.encodeGraph G, l) = List.ofFn (F.refProg.run l)) :
    ContractRun pub := by
  intro a24 a28 ev ha24 ha28 hev
  obtain ⟨w, r, hw, hr, heq⟩ := hleaves a24 a28 ev ha24 ha28 hev
  obtain ⟨P, hP⟩ := bitsA37_poly_bound pub a24 a28 ev ha28 hev
  obtain ⟨fD, hD, eD⟩ := poly_runDepth pub a24 ha24
  obtain ⟨fTest, hTest, eTest⟩ := pc_runDepthPositive
  obtain ⟨fV, hV, eV⟩ := hev.numV
  obtain ⟨fC, hC, eC⟩ := hev.constants
  have hV0 : PolyComputable Codec.bits Codec.bits
      (fun g => fV (bitPair (runGraphSize g) (fD g))) :=
    ⟨_, hV.comp (poly_runGraphSize.pair hD), fun _ => rfl⟩
  have hL0 : PolyComputable Codec.bits Codec.bits (fun g => bitFst (bitSnd (fC (runGraphSize g)))) :=
    ⟨_, PolyBit.fst.comp (PolyBit.snd.comp (hC.comp poly_runGraphSize)), fun _ => rfl⟩
  have hR0 : PolyComputable Codec.bits Codec.bits (fun g => bitSnd (bitSnd (fC (runGraphSize g)))) :=
    ⟨_, PolyBit.snd.comp (PolyBit.snd.comp (hC.comp poly_runGraphSize)), fun _ => rfl⟩
  have hT0 : PolyComputable Codec.bits Codec.bits (fun g => fTest (fD g)) :=
    ⟨_, hTest.comp hD, fun _ => rfl⟩
  let bV (g : List Bool) := (runPrecisionValues ev (leadingOnes g))[6]?.getD 0
  let bL (g : List Bool) := (runPrecisionValues ev (leadingOnes g))[7]?.getD 0
  let bR (g : List Bool) := (runPrecisionValues ev (leadingOnes g))[8]?.getD 0
  let numV (g : List Bool) := ofBits (fV (bitPair (runGraphSize g) (fD g)))
  let numL (g : List Bool) := ofBits (bitFst (bitSnd (fC (runGraphSize g))))
  let numR (g : List Bool) := ofBits (bitSnd (bitSnd (fC (runGraphSize g))))
  let test (g : List Bool) := (fTest (fD g)).headD false
  have hnumV : PolyComputable Codec.bits Codec.nat numV := nat_ofBits.comp hV0
  have hnumL : PolyComputable Codec.bits Codec.nat numL := nat_ofBits.comp hL0
  have hnumR : PolyComputable Codec.bits Codec.nat numR := nat_ofBits.comp hR0
  have htest : PolyComputable Codec.bits Codec.bool test := (bits_headD false).comp hT0
  have hbV : PolyComputable Codec.bits unaryCodec bV := (pc_runPrecisionAt hev 6).comp pc_runGraphN
  have hbL : PolyComputable Codec.bits unaryCodec bL := (pc_runPrecisionAt hev 7).comp pc_runGraphN
  have hbR : PolyComputable Codec.bits unaryCodec bR := (pc_runPrecisionAt hev 8).comp pc_runGraphN
  have href := pc_runOuterRef hr hbR hnumR
  have hcert := pc_runOuterCert hw hbL hnumL
  have hpfin := pc_runOuterPfin href hcert htest hbV hnumV
  have hfinal := pc_runOuterFinal pub.prm.n0 pub.prm.q0 hpfin
  have hout := pc_runExpose.comp ((pc_runGraphN.comp (fst :
      PolyComputable branchCodec Codec.bits Prod.fst)).pair hfinal)
  obtain ⟨map, hmap, emap⟩ := hout
  refine ⟨⟨map, P, hmap⟩, fun n G => ⟨hP n G, ?_⟩⟩
  intro tape
  let F := (ev n).toFinite (algInputs pub a24 a28 n)
  let eS := sketchEquiv (KSParams.sketchDim pub.prm.CT n) n
  let eT : (Fin (a28.mT n) → Bool) ≃ _ := Equiv.refl _
  have href_eq := runOuterRef_correct (r := r) (b := bR) (num := numR) F G
    (by
      change (runPrecisionValues ev (leadingOnes (KSMain.encodeGraph G)))[8]?.getD 0 = F.bR
      rw [runGraphN_encode]
      rfl)
    (by simp [numR, runGraphSize_encode, eC, Codec.nat_encode, ofBits_bits, F, RatEvaluators.toFinite])
    (fun l => (heq n G l).2)
  have hcert_eq := runOuterCert_correct (w := w) (b := bL) (num := numL) F eS eT G
    (by
      change (runPrecisionValues ev (leadingOnes (KSMain.encodeGraph G)))[7]?.getD 0 = F.bL
      rw [runGraphN_encode]
      rfl)
    (by simp [numL, runGraphSize_encode, eC, Codec.nat_encode, ofBits_bits, F, RatEvaluators.toFinite])
    (fun l => (heq n G l).1)
  have htest_eq : test (KSMain.encodeGraph G) =
      certifiedTest n (algInputs pub a24 a28 n).Δ (algInputs pub a24 a28 n).h
        ((algInputs pub a24 a28 n).lowerV G) ((algInputs pub a24 a28 n).lowerW G) := by
    change (fTest (fD (KSMain.encodeGraph G))).headD false = _
    rw [eD n G]
    let q := numericalDepth n pub.prm.Δ pub.prm.h (a24.lowerV n G) (a24.lowerW n G)
    change (fTest (citedCodec.encode q)).headD false = _
    rw [eTest q]
    rfl
  have hpfin_eq := runOuterPfin_correct (b := bV) (num := numV) F eS eT G htest_eq
    (by
      change (runPrecisionValues ev (leadingOnes (KSMain.encodeGraph G)))[6]?.getD 0 = F.bV
      rw [runGraphN_encode]
      rfl)
    (by simp [numV, runGraphSize_encode, eD, eV, Codec.nat_encode, ofBits_bits, F,
      RatEvaluators.toFinite, A37Inputs.depthQ, algInputs, inputsAt])
    href_eq hcert_eq
  change map (branchCodec.encode (KSMain.encodeGraph G, List.ofFn tape)) = _
  rw [emap]
  change runExpose (leadingOnes (KSMain.encodeGraph G))
    (runOuterFinal pub.prm.n0 pub.prm.q0
      (runOuterPfin (runOuterRef r bR numR) (runOuterCert w bL numL) test bV numV)
      (KSMain.encodeGraph G, List.ofFn tape)) = _
  rw [runGraphN_encode,
    runOuterFinal_correct pub.prm.n0 pub.prm.q0 G (F.pfinProg eS eT G) hpfin_eq,
    runExpose_ofFn]
  rw [← bitProg_run_map (KSGlue.canonicalToLabel n)
    (finalProg n pub.prm.n0 pub.prm.q0 (F.pfinProg eS eT G)) (List.ofFn tape)]
  change List.ofFn ((F.a37Prog eS eT pub.prm.n0 pub.prm.q0 G).run (List.ofFn tape)) =
    List.ofFn ((F.a37Prog eS eT pub.prm.n0 pub.prm.q0 G).run (List.ofFn (takeBlock _ (List.ofFn tape))))
  exact congrArg List.ofFn (bitProg_run_takeList _ _
      (F.fits_a37Prog eS eT pub.prm.n0 pub.prm.q0 G)).symm

end RunOuter


section RunPositive

open PolyComputable

variable {d γ ε : ℝ} (pub : A37Public d γ ε) (a24 : A24Outputs)
  (a28 : A28Outputs pub) (ev : (n : ℕ) → RatEvaluators n)

private theorem pc_runSketchBlock : PolyComputable (unaryCodec.prod Codec.bits) Codec.bits
    (fun x => takeList (sketchBits pub x.1) x.2) :=
  pc_takeList.comp (((pc_runSketchBits pub).comp fst).pair snd)

private theorem pc_runPrecisionW (he : RatEvaluators.Computable ev) :
    PolyComputable unaryCodec unaryCodec (fun n => (ev n).kW) :=
  (pc_runPrecisionAt he 0).congr (fun n => by simp [runPrecisionValues])

private theorem pc_runPrecisionStart (he : RatEvaluators.Computable ev) :
    PolyComputable unaryCodec unaryCodec (fun n => (ev n).qR) :=
  (pc_runPrecisionAt he 1).congr (fun n => by simp [runPrecisionValues])

private theorem pc_runPrecisionProp (he : RatEvaluators.Computable ev) :
    PolyComputable unaryCodec unaryCodec (fun n => (ev n).qℓ) :=
  (pc_runPrecisionAt he 2).congr (fun n => by simp [runPrecisionValues])

private theorem pc_runPositiveWalkBits (h28 : a28.Computable) (he : RatEvaluators.Computable ev) :
    PolyComputable unaryCodec unaryCodec (fun n =>
      ((ev n).toFinite (algInputs pub a24 a28 n)).walkBits (a28.mT n)) := by
  have hkw := pc_runPrecisionW ev he
  have hqr := pc_runPrecisionStart ev he
  have hql := pc_runPrecisionProp ev he
  have hball := pc_runBallBits.comp (id.pair hqr)
  have hstep := pc_runStepBits.comp ((id.pair hql).pair hkw)
  have hcoin := pc_runCoinBits.comp (id.pair hkw)
  have hm := pc_runTapeBits h28
  have h2m := pc_unaryMul.comp ((const 2).pair hm)
  have hround := pc_unaryAdd.comp (hstep.pair h2m)
  have htotal := pc_unaryMul.comp ((pc_runWalkLengthUnary pub).pair hround)
  exact pc_unaryAdd.comp ((pc_unaryAdd.comp (hball.pair htotal)).pair hcoin)

private noncomputable def runPositiveInit (g a D : List Bool → List Bool)
    (n : ℕ) (x : List Bool × List Bool) : ℕ × RunWalkState :=
  let E := ev n
  let mS := sketchBits pub n
  let mT := a28.mT n
  let w := (E.toFinite (algInputs pub a24 a28 n)).walkBits mT
  let tape := takeList w (x.2.drop mS)
  let e := runWalkMetaCodec.encode (((n, E.qℓ), E.kW), proposalRadius pub n, pub.prm.R,
    mesh pub n, gridBound pub n, pub.prm.α, x.1, takeList mS x.2)
  let y := runBallSource g a D n pub.prm.R (runBallInput n E.qR tape)
  (walkLength pub n, (e, mT, y, [], tape.drop (ballBits n E.qR)))

set_option maxHeartbeats 2000000 in
private theorem pc_runPositiveInit (h28 : a28.Computable) (he : RatEvaluators.Computable ev)
    {g a D : List Bool → List Bool} (hg : PolyBit g) (ha : PolyBit a) (hD : PolyBit D) :
    PolyComputable (Codec.bits.prod Codec.bits) (unaryCodec.prod runWalkCodec)
      (fun x => runPositiveInit pub a24 a28 ev g a D (leadingOnes x.1) x) := by
  let ci := Codec.bits.prod Codec.bits
  have hgraph : PolyComputable ci Codec.bits Prod.fst := fst
  have htape : PolyComputable ci Codec.bits Prod.snd := snd
  have hn' : PolyComputable ci unaryCodec (fun x => leadingOnes x.1) := pc_runGraphN.comp hgraph
  have hsk := (pc_runSketchBlock pub).comp (hn'.pair htape)
  have hs := (pc_runSketchBits pub).comp hn'
  have hw := (pc_runPositiveWalkBits pub a24 a28 ev h28 he).comp hn'
  have ht := pc_takeList.comp (hw.pair (pc_drop.comp (hs.pair htape)))
  have hk := (pc_runPrecisionW ev he).comp hn'
  have hql := (pc_runPrecisionProp ev he).comp hn'
  have hqr := (pc_runPrecisionStart ev he).comp hn'
  have hR : PolyComputable ci ratCodec (fun _ => (pub.prm.R : ℚ)) := const _
  have hα : PolyComputable ci ratCodec (fun _ => pub.prm.α) := const _
  have radius : PolyComputable unaryCodec ratCodec (proposalRadius pub) :=
    (pc_runProposalRadius pub).encode_congr (fun n => n) (fun _ => rfl) (fun _ => rfl)
  have meshSize : PolyComputable unaryCodec ratCodec (mesh pub) :=
    (pc_runMesh pub).encode_congr (fun n => n) (fun _ => rfl) (fun _ => rfl)
  have hℓ := radius.comp hn'
  have hmesh := meshSize.comp hn'
  have hb := (pc_runGridBound pub).comp hn'
  have he' := (pc_runEncode runWalkMetaCodec).comp (((hn'.pair hql).pair hk).pair
    (hℓ.pair (hR.pair (hmesh.pair (hb.pair (hα.pair (hgraph.pair hsk)))))))
  have hstart := pc_runBallInput.comp ((hn'.pair hqr).pair ht)
  have hy := (pc_runBallSource hg ha hD).comp (hn'.pair (hR.pair hstart))
  have hdrop := pc_drop.comp ((pc_runBallBits.comp (hn'.pair hqr)).pair ht)
  exact ((pc_runWalkLengthUnary pub).comp hn').pair
    (he'.pair (((pc_runTapeBits h28).comp hn').pair (hy.pair ((const []).pair hdrop))))

set_option maxHeartbeats 2000000 in
/-- Compile the sketch read, start point, cached walk and rounding as one bit map. -/
theorem exists_pc_runPositive (h28 : a28.Computable) (he : RatEvaluators.Computable ev) :
    ∃ w : List Bool × List Bool → List Bool,
      PolyComputable (Codec.bits.prod Codec.bits) Codec.bits w ∧
      ∀ (n : ℕ) (G : KSMain.Graph n) (l : List Bool),
        w (KSMain.encodeGraph G, l) =
          List.ofFn ((((ev n).toFinite (algInputs pub a24 a28 n)).posProg
            (sketchEquiv (KSParams.sketchDim pub.prm.CT n) n) (Equiv.refl _) G).run l) := by
  obtain ⟨g₀, hg₀, eg₀⟩ := he.approx₀
  obtain ⟨a₀, ha₀, ea₀⟩ := he.ahat₀
  obtain ⟨D₀, hD₀, eD₀⟩ := he.Dn₀
  obtain ⟨g, hg, eg⟩ := he.approx
  obtain ⟨a, ha, ea⟩ := he.ahat
  obtain ⟨D, hD, eD⟩ := he.Dn
  obtain ⟨f, hf, ef⟩ := h28.field
  obtain ⟨c, hc, ec⟩ := he.accEval
  obtain ⟨r, hr, er⟩ := he.rProbW
  obtain ⟨W, hW, eW⟩ := pc_runWalkLoop (pc_runWalkOps hg ha hD hf hc)
  let init (x : List Bool × List Bool) :=
    runPositiveInit pub a24 a28 ev g₀ a₀ D₀ (leadingOnes x.1) x
  have hinit : PolyComputable (Codec.bits.prod Codec.bits) (unaryCodec.prod runWalkCodec) init :=
    pc_runPositiveInit pub a24 a28 ev h28 he hg₀ ha₀ hD₀
  have hw := hW.comp hinit
  have hn := pc_runGraphN.comp (fst (cα := Codec.bits) (cβ := Codec.bits))
  have hk := (pc_runPrecisionW ev he).comp hn
  have hyt := snd.comp (snd.comp hw)
  have hy := fst.comp hyt
  have ht := snd.comp (snd.comp hyt)
  refine ⟨_, (pc_runRound hr).comp ((hn.pair hk).pair (hy.pair ht)), ?_⟩
  intro n G l
  let F := (ev n).toFinite (algInputs pub a24 a28 n)
  let m := a28.mT n
  let eS := sketchEquiv (KSParams.sketchDim pub.prm.CT n) n
  let T := eS.symm (takeBlock (sketchBits pub n) l)
  let tape := takeList (F.walkBits m) (l.drop (sketchBits pub n))
  let b := (ballCodec n (ev n).qR).equiv.symm (takeBlock (ballCodec n (ev n).qR).bits tape)
  let y : Fin n → ℚ := fun i =>
    ((pub.prm.R : ℚ) * (ev n).ahat₀ b.2 / (ev n).Dn₀Q ((ev n).approx₀ b.1)) *
      (ev n).approx₀ b.1 i
  let tail := tape.drop (ballCodec n (ev n).qR).bits
  let env := runWalkMetaCodec.encode (runWalkMetaAt (pub := pub) (ev n) G T)
  let op := runWalkOps g a D f c
  have ho : op.Spec F G T env := runWalkOps_spec a24 a28 ev eg ea eD ef ec G T
  have hin : init (KSMain.encodeGraph G, l) = (walkLength pub n, (env, m, encQVec y, [], tail)) := by
    change runPositiveInit pub a24 a28 ev g₀ a₀ D₀
      (leadingOnes (KSMain.encodeGraph G)) (KSMain.encodeGraph G, l) = _
    rw [runGraphN_encode]
    simp only [runPositiveInit]
    have hs : takeList (sketchBits pub n) l = encSketch T := by
      show List.ofFn _ = List.ofFn (eS T)
      exact congrArg List.ofFn (eS.apply_symm_apply (takeBlock (sketchBits pub n) l)).symm
    rw [hs]
    have hsrc : runBallSource g₀ a₀ D₀ n pub.prm.R (runBallInput n (ev n).qR tape) = encQVec y := by
      rw [runBallInput_eq]
      exact runBallSource_eq (by simpa only [bitFst_bitPair] using eg₀ n b.1)
        (by simpa only [bitSnd_bitPair] using ea₀ n b.2) (eD₀ n ((ev n).approx₀ b.1))
    rw [hsrc]
    have hd : tail = tape.drop (ballBits n (ev n).qR) :=
      congrArg (fun k => tape.drop k) (ballCodec_bits n (ev n).qR)
    rw [hd]
    all_goals rfl
  have hy₀ : ratPoint y = F.startOf b := by
    change ratPoint y = KSFinite.finiteBall n (pub.prm.R : ℝ)
      (ratPoint ((ev n).approx₀ b.1)) ((ev n).ahat₀ b.2 : ℝ)
      ((ev n).Dn₀ (ratPoint ((ev n).approx₀ b.1)))
    rw [(ev n).Dn₀_rat]
    simpa only [Rat.cast_natCast] using
      ratPoint_finiteBall (pub.prm.R : ℚ) ((ev n).ahat₀ b.2)
        ((ev n).Dn₀Q ((ev n).approx₀ b.1)) ((ev n).approx₀ b.1)
  obtain ⟨z, L, rest, ez, ek⟩ := runWalkIter_simulate ho (walkLength pub n) y [] tail F.roundProgW
  obtain ⟨memo, hiter⟩ : ∃ memo : RunMemo,
      (runWalkStep (runWalkOps g a D f c))^[walkLength pub n] (env, m, encQVec y, [], tail) =
        (env, m, encQVec z, memo, rest) := ⟨_, ez⟩
  change runRound r (leadingOnes (KSMain.encodeGraph G)) (ev (leadingOnes (KSMain.encodeGraph G))).kW
    (W (init (KSMain.encodeGraph G, l))).2.2.1 (W (init (KSMain.encodeGraph G, l))).2.2.2.2 = _
  rw [hin, eW ho, hiter, runGraphN_encode]
  have ewalk : (F.walkProg G T).run m _root_.id tape =
      CacheProg.runMemo m _root_.id (F.roundProgW (ratPoint z)) L rest := by
    rw [CacheProg.run, A37Finite.walkProg, runMemo_readU]
    change CacheProg.runMemo m _root_.id (F.stepsProg G T (walkLength pub n) (F.startOf b) F.roundProgW)
      [] tail = _
    rw [← hy₀, ek]
  have epos : (F.posProg eS (Equiv.refl _) G).run l = (F.walkProg G T).run m _root_.id tape := by
    rw [A37Finite.posProg, bitProg_run_readU, bitProg_run_read]
    all_goals rfl
  change _ = List.ofFn ((F.posProg eS (Equiv.refl _) G).run l)
  rw [epos, ewalk, A37Finite.roundProgW, runMemo_readU,
    runRound_eq n (ev n).kW z ((ev n).rProbWQ z) rest (er n z)]
  simp only [CacheProg.runMemo, A37Finite.roundNumW, F, RatEvaluators.toFinite, (ev n).rProbW_rat]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

end RunPositive

section ReferenceExecution

open Polynomial PolyComputable PurePrivacy1694.KSA37

private theorem runZeroVec_iterate (j : ℕ) (xs : List ℚ) :
    (fun ys : List ℚ => 0 :: ys)^[j] xs = List.replicate j 0 ++ xs := by
  induction j with
  | zero => simp
  | succ j ih => simp [Function.iterate_succ_apply', ih, List.replicate_succ]

/-- The length-`n` zero vector from the unary dimension. -/
theorem pc_runZeroVec :
    PolyComputable unaryCodec runVecCodec (fun n => List.replicate n (0 : ℚ)) := by
  let c : ℕ := 2 * (ratCodec.encode 0).length + 2
  have hs : PolyComputable runVecCodec runVecCodec (fun xs => 0 :: xs) :=
    pc_listCons.comp ((const (0 : ℚ)).pair id)
  have hi := pc_unaryIter hs (X + C c * X) (fun xs j => by
    have ha : (runVecCodec.encode (List.replicate j (0 : ℚ) ++ xs)).length + 1 =
        (runVecCodec.encode (List.replicate j (0 : ℚ))).length +
          (runVecCodec.encode xs).length :=
      list_encode_append_length ratCodec (List.replicate j (0 : ℚ)) xs
    have hzero : (runVecCodec.encode (List.replicate j (0 : ℚ))).length = 1 + j * c := by
      rw [list_encode_length_eq]
      simp [List.sum_replicate, c]
    have hlen : (runVecCodec.encode (List.replicate j (0 : ℚ) ++ xs)).length =
        (runVecCodec.encode xs).length + j * c := by omega
    rw [runZeroVec_iterate, hlen]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [Nat.mul_comm c]
    exact Nat.add_le_add (Nat.le_add_right _ _)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  refine (hi.comp (id.pair (const []))).congr ?_
  intro n
  simp [runZeroVec_iterate]

private def runMarkProposal (R : ℚ) (x : List ℚ) : Bool × List ℚ :=
  (runBallTest R x, x)

private def runChosenProposal (R : ℚ) (xs : List (List ℚ)) : Bool × List ℚ :=
  ((xs.map (runMarkProposal R)).find? Prod.fst).getD (false, [])

private theorem pc_runChosenProposal :
    PolyComputable (ratCodec.prod (Codec.list runVecCodec)) (Codec.bool.prod runVecCodec)
      (fun x => runChosenProposal x.1 x.2) := by
  have hm : PolyComputable (ratCodec.prod runVecCodec) (Codec.bool.prod runVecCodec)
      (fun x => runMarkProposal x.1 x.2) :=
    pc_runBallTest.pair snd
  exact (list_chooseTrue ([] : List ℚ)).comp (pc_map (g := runMarkProposal) hm)

/-- Select the first rational proposal in the closed ball, returning zero if they all fail. -/
def runFirstIn (n : ℕ) (R : ℚ) (xs : List (List ℚ)) : List ℚ :=
  let p := runChosenProposal R xs
  bif p.1 then p.2 else List.replicate n 0

theorem pc_runFirstIn :
    PolyComputable (unaryCodec.prod (ratCodec.prod (Codec.list runVecCodec))) runVecCodec
      (fun x => runFirstIn x.1 x.2.1 x.2.2) := by
  have hp := pc_runChosenProposal.comp (snd :
    PolyComputable (unaryCodec.prod (ratCodec.prod (Codec.list runVecCodec)))
      (ratCodec.prod (Codec.list runVecCodec)) Prod.snd)
  exact cond (fst.comp hp) (snd.comp hp) (pc_runZeroVec.comp fst)

/-- The rational coordinates corresponding to the first accepted reference proposal. -/
def runFirstVec {n : ℕ} (R : ℚ) : (K : ℕ) → (Fin K → Fin n → ℚ) → Fin n → ℚ
  | 0, _ => 0
  | K + 1, xs => if runBallTest R (List.ofFn (xs 0)) then xs 0
    else runFirstVec R K (fun j => xs j.succ)

theorem runFirstIn_ofFn {n : ℕ} (R : ℚ) (K : ℕ) (xs : Fin K → Fin n → ℚ) :
    runFirstIn n R (List.ofFn fun j => List.ofFn (xs j)) =
      List.ofFn (runFirstVec R K xs) := by
  induction K with
  | zero =>
    have h : List.ofFn (0 : Fin n → ℚ) = List.replicate n 0 := List.ofFn_const n 0
    simp [runFirstIn, runChosenProposal, runFirstVec, h]
  | succ K ih =>
    cases h : runBallTest R (List.ofFn (xs 0))
    · simpa [runFirstIn, runChosenProposal, runMarkProposal, runFirstVec, List.ofFn_succ, h]
        using ih (fun j => xs j.succ)
    · simp [runFirstIn, runChosenProposal, runMarkProposal, runFirstVec, List.ofFn_succ, h]

theorem ratPoint_runFirstVec {n : ℕ} {R : ℚ} (hR : 0 ≤ R) (K : ℕ)
    (xs : Fin K → Fin n → ℚ) :
    ratPoint (runFirstVec R K xs) =
      KSRefSim.firstIn (R : ℝ) K (fun j => ratPoint (xs j)) := by
  induction K with
  | zero =>
    ext i
    simp [runFirstVec, KSRefSim.firstIn, ratPoint]
  | succ K ih =>
    classical
    cases h : runBallTest R (List.ofFn (xs 0))
    · have hn : ratPoint (xs 0) ∉ Metric.closedBall (0 : Cited.E n) (R : ℝ) := by
        intro hp
        have hh := (runBallTest_ofFn hR (xs 0)).mpr hp
        simp [h] at hh
      simpa [runFirstVec, KSRefSim.firstIn, h, hn] using ih (fun j => xs j.succ)
    · have hp := (runBallTest_ofFn hR (xs 0)).mp h
      simp [runFirstVec, KSRefSim.firstIn, h, hp]

private def runReferenceProposal (approxG : List Bool → List Bool) (n : ℕ) (s : ℚ)
    (w : List Bool) : List ℚ :=
  runVecScale s (runVecCodec.decode (approxG (bitPair (unary n) w)))

private theorem pc_runReferenceProposal {approxG : List Bool → List Bool} (hG : PolyBit approxG) :
    PolyComputable ((unaryCodec.prod ratCodec).prod Codec.bits) runVecCodec
      (fun x => runReferenceProposal approxG x.1.1 x.1.2 x.2) := by
  have hp : PolyComputable ((unaryCodec.prod ratCodec).prod Codec.bits)
      ((unaryCodec.prod Codec.bits)) (fun x => (x.1.1, x.2)) :=
    (fst.comp fst).pair snd
  have hg : PolyComputable (unaryCodec.prod Codec.bits) Codec.bits
      (fun x => approxG (bitPair (unary x.1) x.2)) := ⟨_, hG, fun _ => rfl⟩
  exact pc_runVecScale.comp ((snd.comp fst).pair (pc_runVecDecode.comp (hg.comp hp)))

/-- Tape-processing parameters for the reference point. -/
abbrev runReferenceCodec : Codec (((ℕ × ℕ) × ℕ) × ℚ × ℚ) :=
  ((unaryCodec.prod unaryCodec).prod unaryCodec).prod (ratCodec.prod ratCodec)

/-- Select from tape proposals after rational Box–Muller evaluation and scaling by `s`. -/
def runReferencePoint (approxG : List Bool → List Bool) (n q K : ℕ) (R s : ℚ)
    (l : List Bool) : List ℚ :=
  runFirstIn n R ((runRefPayloads n q K l).map (runReferenceProposal approxG n s))

set_option maxHeartbeats 1200000 in
theorem pc_runReferencePoint {approxG : List Bool → List Bool} (hG : PolyBit approxG) :
    PolyComputable (runReferenceCodec.prod Codec.bits) runVecCodec
      (fun x => runReferencePoint approxG x.1.1.1.1 x.1.1.1.2 x.1.1.2
        x.1.2.1 x.1.2.2 x.2) := by
  let src := runReferenceCodec.prod Codec.bits
  have he : PolyComputable src runReferenceCodec Prod.fst := fst
  have hkey : PolyComputable src ((unaryCodec.prod unaryCodec).prod unaryCodec)
      (fun x => x.1.1) := fst.comp he
  have hn : PolyComputable src unaryCodec (fun x => x.1.1.1.1) :=
    fst.comp (fst.comp hkey)
  have hR : PolyComputable src ratCodec (fun x => x.1.2.1) := fst.comp (snd.comp he)
  have hs : PolyComputable src ratCodec (fun x => x.1.2.2) := snd.comp (snd.comp he)
  have ht : PolyComputable src Codec.bits Prod.snd := snd
  have hdata : PolyComputable src (Codec.list Codec.bits)
      (fun x => runRefPayloads x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2) :=
    pc_runRefPayloads.comp (hkey.pair ht)
  have hmap : PolyComputable ((unaryCodec.prod ratCodec).prod (Codec.list Codec.bits))
      (Codec.list runVecCodec)
      (fun x => x.2.map (runReferenceProposal approxG x.1.1 x.1.2)) :=
    pc_map (g := fun (e : ℕ × ℚ) w => runReferenceProposal approxG e.1 e.2 w) (pc_runReferenceProposal hG)
  have hprops := hmap.comp ((hn.pair hs).pair hdata)
  exact (pc_runFirstIn.comp (hn.pair (hR.pair hprops))).congr (fun _ => rfl)

theorem runReferencePoint_eq {n q K : ℕ} (R s : ℚ)
    (approxG : List Bool → List Bool) (a : GaussTape n q → Fin n → ℚ)
    (ha : ∀ t, approxG (bitPair (unary n) (encNatPairs t)) = encQVec (a t))
    (l : List Bool) :
    let t := (refCodec n q K).equiv.symm (takeBlock (refCodec n q K).bits l)
    runReferencePoint approxG n q K R s l =
      List.ofFn (runFirstVec R K (fun j i => s * a (t j) i)) := by
  simp only [runReferencePoint, runRefPayloads_eq, List.map_ofFn, Function.comp_def,
    runReferenceProposal, ha, ← runVecCodec_ofFn, Codec.decode_encode, runVecScale_ofFn]
  exact runFirstIn_ofFn R K _

/-- Parameters for reference execution, followed by the unary coin precision. -/
abbrev runRefExecutionCodec : Codec ((((ℕ × ℕ) × ℕ) × ℚ × ℚ) × ℕ) :=
  runReferenceCodec.prod unaryCodec

/-- Read the reference sampler tape and output its rounded, uncanonicalized labels. -/
def runRefExecution (approxG rProbRef : List Bool → List Bool) (n q K : ℕ) (R s : ℚ)
    (k : ℕ) (l : List Bool) : List Bool :=
  runRound rProbRef n k (runVecCodec.encode (runReferencePoint approxG n q K R s l))
    (l.drop (refBits n q K))

set_option maxHeartbeats 1200000 in
theorem pc_runRefExecution {approxG rProbRef : List Bool → List Bool}
    (hG : PolyBit approxG) (hR : PolyBit rProbRef) :
    PolyComputable (runRefExecutionCodec.prod Codec.bits) Codec.bits
      (fun x => runRefExecution approxG rProbRef x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2
        x.1.1.2.1 x.1.1.2.2 x.1.2 x.2) := by
  let src := runRefExecutionCodec.prod Codec.bits
  have he : PolyComputable src runRefExecutionCodec Prod.fst := fst
  have hl : PolyComputable src Codec.bits Prod.snd := snd
  have hd : PolyComputable src runReferenceCodec (fun x => x.1.1) := fst.comp he
  have hkey : PolyComputable src ((unaryCodec.prod unaryCodec).prod unaryCodec)
      (fun x => x.1.1.1) := fst.comp hd
  have hn : PolyComputable src unaryCodec (fun x => x.1.1.1.1.1) :=
    fst.comp (fst.comp hkey)
  have hk : PolyComputable src unaryCodec (fun x => x.1.2) := snd.comp he
  have ht : PolyComputable src Codec.bits
      (fun x => x.2.drop (refBits x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2)) :=
    pc_drop.comp ((pc_runRefBits.comp hkey).pair hl)
  have hy := (pc_runEncode runVecCodec).comp ((pc_runReferencePoint hG).comp (hd.pair hl))
  exact ((pc_runRound hR).comp ((hn.pair hk).pair (hy.pair ht))).congr (fun _ => rfl)

theorem runRefExecution_eq {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (E : RatEvaluators n) (R : ℚ) (hR : (R : ℝ) = I.R)
    (approxG rProbRef : List Bool → List Bool)
    (ha : ∀ t, approxG (bitPair (unary n) (encNatPairs t)) = encQVec (E.approxG t))
    (hp : ∀ (y : Fin n → ℚ) (i : Fin n),
      rProbRef (bitPair (unary n) (bitPair (encQVec y) (Codec.nat.encode i))) =
        Cited.encRat (E.rProbRefQ y i))
    (l : List Bool) :
    runRefExecution approxG rProbRef n E.qG I.Kref R E.shat E.kRef l =
      List.ofFn ((E.toFinite I).refProg.run l) := by
  let g := (refCodec n E.qG I.Kref).equiv.symm
    (takeBlock (refCodec n E.qG I.Kref).bits l)
  let y := runFirstVec R I.Kref (fun j i => E.shat * E.approxG (g j) i)
  have hz : 0 ≤ R := by
    have hv : (0 : ℝ) ≤ (R : ℝ) := by rw [hR]; exact I.R_pos.le
    exact_mod_cast hv
  have hy : runReferencePoint approxG n E.qG I.Kref R E.shat l = List.ofFn y :=
    runReferencePoint_eq R E.shat approxG E.approxG ha l
  have hpt : ratPoint y = KSRefSim.firstIn I.R I.Kref
      (fun j => (E.shat : ℝ) • ratPoint (E.approxG (g j))) := by
    dsimp only [y]
    rw [ratPoint_runFirstVec hz, hR]
    congr 1
    funext j
    exact ratPoint_scale E.shat (E.approxG (g j))
  rw [runRefExecution, hy, runVecCodec_ofFn,
    runRound_eq n E.kRef y (E.rProbRefQ y) _ (hp y)]
  rw [A37Finite.refProg, bitProg_run_readU, bitProg_run_readU]
  simp only [BitProg.run, RatEvaluators.toFinite, refCodec_bits]
  have hf (i : Fin n) := E.rProbRef_rat y i
  change List.ofFn _ = List.ofFn fun i => decide (_ <
    ⌊E.rProbRef (KSRefSim.firstIn I.R I.Kref
      (fun j => (E.shat : ℝ) • ratPoint (E.approxG (g j)))) i *
        (KSFinite.gridSize E.kRef : ℝ)⌋₊)
  simp only [← hpt, hf]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

end ReferenceExecution

section ReferenceAtSize

open PolyComputable PurePrivacy1694.KSA37

set_option maxHeartbeats 1200000 in
/-- Build the reference sampler uniformly in the graph dimension from the evaluator contract. -/
theorem exists_pc_runReference {ev : (n : ℕ) → RatEvaluators n} (R : ℚ)
    (he : RatEvaluators.Computable ev) :
    ∃ ref : ℕ × List Bool → List Bool,
      PolyComputable (unaryCodec.prod Codec.bits) Codec.bits ref ∧
      ∀ {Sk Tp : Type} (n : ℕ) (I : A37Inputs n Sk Tp),
        I.Kref = 12 * n → (R : ℝ) = I.R → ∀ l,
          ref (n, l) = List.ofFn (((ev n).toFinite I).refProg.run l) := by
  obtain ⟨fG, hfG, efG⟩ := he.approxG
  obtain ⟨fR, hfR, efR⟩ := he.rProbRef
  obtain ⟨fC, hfC, efC⟩ := he.constants
  have hq : PolyComputable unaryCodec unaryCodec (fun n => (ev n).qG) :=
    (pc_runPrecisionAt he 5).congr (fun n => by simp [runPrecisionValues])
  have hk : PolyComputable unaryCodec unaryCodec (fun n => (ev n).kRef) :=
    (pc_runPrecisionAt he 3).congr (fun n => by simp [runPrecisionValues])
  have hN : PolyComputable unaryCodec unaryCodec (fun n => 12 * n) :=
    pc_unaryMul.comp ((const 12).pair id)
  have hC : PolyComputable unaryCodec Codec.bits (fun n => fC (unary n)) :=
    ⟨_, hfC, fun _ => rfl⟩
  have hFst : PolyComputable Codec.bits Codec.bits bitFst :=
    ⟨_, PolyBit.fst, fun _ => rfl⟩
  have hs := pc_runRatDecode.comp (hFst.comp hC)
  let sampler : ℕ × List Bool → List Bool := fun x =>
    runRefExecution fG fR x.1 (ev x.1).qG (12 * x.1) R
      (ratDecode (bitFst (fC (unary x.1)))) (ev x.1).kRef x.2
  refine ⟨sampler, ?_, ?_⟩
  · have hkey := (id.pair hq).pair hN
    have hR : PolyComputable unaryCodec ratCodec (fun _ => R) := const R
    have hparams := hkey.pair (hR.pair hs)
    have hargs := (hparams.pair hk).comp (fst :
      PolyComputable (unaryCodec.prod Codec.bits) unaryCodec Prod.fst)
    exact ((pc_runRefExecution hfG hfR).comp (hargs.pair snd)).congr (fun _ => rfl)
  · intro Sk Tp n I hK hR l
    have hshat : ratDecode (bitFst (fC (unary n))) = (ev n).shat := by
      simp only [efC n, bitFst_bitPair, ratDecode_encRat]
    simpa only [sampler, hshat, ← hK] using
      (runRefExecution_eq I (ev n) R hR fG fR (efG n) (efR n) l)

end ReferenceAtSize


/-- The exact polynomial-bit implementation of Algorithm A.37. -/
theorem contractRun {d γ ε : ℝ} : ∀ pub : A37Public d γ ε, ContractRun pub := by
  intro pub
  apply contractRun_of_leaves pub
  intro a24 a28 ev ha24 ha28 hev
  obtain ⟨w, hw, ew⟩ := exists_pc_runPositive pub a24 a28 ev ha28 hev
  obtain ⟨r, hr, er⟩ := exists_pc_runReference (pub.prm.R : ℚ) hev
  have hn : PolyComputable (Codec.bits.prod Codec.bits) unaryCodec
      (fun x => leadingOnes x.1) := pc_runGraphN.comp PolyComputable.fst
  refine ⟨w, _, hw, hr.comp (hn.pair PolyComputable.snd), ?_⟩
  intro n G l
  refine ⟨ew n G l, ?_⟩
  change r (leadingOnes (KSMain.encodeGraph G), l) = _
  rw [runGraphN_encode]
  exact er n (algInputs pub a24 a28 n) rfl (by simp [algInputs, inputsAt]) l

end PurePrivacy1694.KST81
