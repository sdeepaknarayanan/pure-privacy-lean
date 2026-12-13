import Solutions.KSA27ScoreRadius
import Solutions.KSA27Optimization

set_option autoImplicit false

/-! The A.27 latent score, approximated by a single cited GLS optimization map. -/

namespace PurePrivacy1694.KST81.A27

open KSA37 Set PolyComputable

private def scoreDim (w : List Bool) : ℕ := A24.dimA (scoreNameCodec.decode w).1 + 1

private noncomputable def namedScoreBody {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε)
    (w : List Bool) : Set (Fin (scoreDim w) → ℝ) :=
  let x := scoreNameCodec.decode w
  let T := decodeSketch pub.prm.CT (x.1 + 1) x.2.1
  let z : Fin (KSParams.sketchDim pub.prm.CT (x.1 + 1)) → ℚ := fun i => getRat x.2.2 i.val
  scoreBody (A24.gamA pub) pub.prm.ν T (ratPoint z)

private theorem namedScoreBody_eq {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε) (m : ℕ)
    (T : SignSketch pub.prm.CT (m + 1))
    (z : Fin (KSParams.sketchDim pub.prm.CT (m + 1)) → ℚ) :
    namedFamily scoreDim (namedScoreBody pub) (A24.dimA m + 1) (scoreRadius m)
      (scoreName m (encSketch T) (List.ofFn z)) =
      scoreBody (A24.gamA pub) pub.prm.ν T (ratPoint z) := by
  let w := scoreName m (encSketch T) (List.ofFn z)
  change namedFamily scoreDim (namedScoreBody pub) (A24.dimA m + 1) (scoreRadius m) w = _
  have hw : scoreNameCodec.decode w = (m, encSketch T, List.ofFn z) :=
    scoreNameCodec.decode_encode _
  unfold namedFamily namedScoreBody scoreDim
  generalize h : scoreNameCodec.decode w = x
  have hx : x = (m, encSketch T, List.ofFn z) := h.symm.trans hw
  clear h hw
  subst x
  simp [decodeSketch_encSketch, getRat_ofFn]

theorem gamma_eq {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε) : A24.gamA pub = pub.prm.Γ := by
  rw [pub.prm.Γ_eq]
  rfl

private def scoreEps (m : ℕ) (c : List ℚ) (τ : ℚ) : ℚ :=
  A24.rBall m * (min τ 1 / (4 * (absSum c + 1) * (scoreRadius m + 1)))

private theorem pc_scoreEps :
    PolyComputable (unaryCodec.prod (vec.prod ratCodec)) ratCodec
      (fun x => scoreEps x.1 x.2.1 x.2.2) := by
  let c := unaryCodec.prod (vec.prod ratCodec)
  have hm : PolyComputable c unaryCodec Prod.fst := fst
  have hv : PolyComputable c vec (fun x => x.2.1) := fst.comp snd
  have ht : PolyComputable c ratCodec (fun x => x.2.2) := snd.comp snd
  have hB := ratArithContract.add.comp ((pc_absSum.comp hv).pair (const 1))
  have hR := ratArithContract.add.comp ((pc_scoreRadius.comp hm).pair (const 1))
  have hD := ratArithContract.mul.comp ((ratArithContract.mul.comp ((const 4).pair hB)).pair hR)
  have hs := ratArithContract.div.comp ((pc_ratMin.comp (ht.pair (const 1))).pair hD)
  exact ratArithContract.mul.comp ((A24.pc_rBall.comp hm).pair hs)

private theorem scoreEps_bounds {N : ℕ} (m : ℕ) (c : Fin N → ℚ) {τ : ℚ} (hτ : 0 < τ)
    (hR : 0 < scoreRadius m) :
    let e := scoreEps m (List.ofFn c) τ
    0 < e ∧ (e : ℝ) ≤ A24.rBall m ∧
    (A24.bOne c : ℝ) * e ≤ τ ∧
    (e : ℝ) + ((e : ℝ) / A24.rBall m) * ((A24.bOne c : ℝ) * (2 * scoreRadius m)) ≤ τ := by
  have he : (0 : ℚ) < A24.rBall m := by unfold A24.rBall; positivity
  have heb : (0 : ℝ) < A24.rBall m := by exact_mod_cast he
  have her : (A24.rBall m : ℝ) ≤ 1 := by
    unfold A24.rBall
    push_cast
    rw [div_le_one (by positivity)]
    have hh : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  let B : ℝ := A24.bOne c
  let R : ℝ := scoreRadius m
  let r : ℝ := A24.rBall m
  let D : ℝ := 4 * (B + 1) * (R + 1)
  let z : ℝ := min (τ : ℝ) 1 / D
  have hB : 0 ≤ B := by
    have h : 0 ≤ A24.bOne c := Finset.sum_nonneg fun i _ => abs_nonneg _
    change (0 : ℝ) ≤ A24.bOne c
    exact_mod_cast h
  have hRp : 0 < R := by
    change (0 : ℝ) < scoreRadius m
    exact_mod_cast hR
  have hτp : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hD : 0 < D := by dsimp [D]; positivity
  have hz : 0 < z := div_pos (lt_min hτp (by norm_num)) hD
  have hBR := mul_nonneg hB hRp.le
  have hD1 : 1 ≤ D := by dsimp [D]; nlinarith
  have hDB : B ≤ D := by dsimp [D]; nlinarith
  have hDloss : 1 + B * (2 * R) ≤ D := by dsimp [D]; nlinarith
  have hz1 : z ≤ 1 := (div_le_one hD).mpr ((min_le_right _ _).trans hD1)
  have hzD : z * D ≤ (τ : ℝ) := by
    unfold z
    rw [div_mul_cancel₀ _ hD.ne']
    exact min_le_left _ _
  have e : (scoreEps m (List.ofFn c) τ : ℝ) = r * z := by
    unfold scoreEps
    rw [absSum_ofFn]
    simp only [r, z, D, B, R, A24.bOne]
    push_cast
    rfl
  have hpos : 0 < r * z := mul_pos heb hz
  have hE : r * z ≤ r := mul_le_of_le_one_right heb.le hz1
  have hE' : r * z ≤ z := mul_le_of_le_one_left hz.le her
  have hr0 : r ≠ 0 := heb.ne'
  have hcancel : r * z / r = z := by
    rw [mul_comm r z, mul_div_cancel_right₀ _ hr0]
  change 0 < scoreEps m (List.ofFn c) τ ∧ _ ∧ _ ∧ _
  rw [e, hcancel]
  refine ⟨by exact_mod_cast (e.symm ▸ hpos), hE, ?_, ?_⟩
  · calc
      B * (r * z) ≤ B * z := mul_le_mul_of_nonneg_left hE' hB
      _ = z * B := mul_comm _ _
      _ ≤ z * D := mul_le_mul_of_nonneg_left hDB hz.le
      _ ≤ τ := hzD
  · calc
      r * z + z * (B * (2 * R)) ≤ z + z * (B * (2 * R)) := add_le_add hE' le_rfl
      _ = z * (1 + B * (2 * R)) := by ring
      _ ≤ z * D := mul_le_mul_of_nonneg_left hDloss hz.le
      _ ≤ τ := hzD

private def scoreCoeffs {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε) (m : ℕ)
    (Q : List (List ℚ)) : List ℚ := A24.objectiveList pub.η m Q ++ [-pub.prm.w]

private theorem pc_scoreCoeffs {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε) :
    PolyComputable (unaryCodec.prod grid) vec (fun x => scoreCoeffs pub x.1 x.2) :=
  pc_appendRat.comp ((A24.pc_objectiveList pub.η).pair (const (-pub.prm.w)))

private def scoreEval {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε) (opt : List Bool → List Bool)
    (x : (ℕ × List Bool × List ℚ) × List (List ℚ) × ℚ) : ℚ :=
  let m := x.1.1
  let c := scoreCoeffs pub m x.2.1
  let e := scoreEps m c x.2.2
  let w := scoreName m x.1.2.1 x.1.2.2
  let a := A24.readCitedOptVec (opt (pointWord (A24.dimA m + 1) (scoreRadius m) w c e))
  getGrid x.2.1 m m + dot c a.2 - pub.prm.a * dot x.1.2.2 x.1.2.2

set_option maxHeartbeats 1500000 in
private theorem pc_scoreEval {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε)
    {opt : List Bool → List Bool} (ho : PolyBit opt) :
    PolyComputable scoreArgs ratCodec (scoreEval pub opt) := by
  have hm : PolyComputable scoreArgs unaryCodec (fun x => x.1.1) := fst.comp fst
  have hQ : PolyComputable scoreArgs grid (fun x => x.2.1) := fst.comp snd
  have hz : PolyComputable scoreArgs vec (fun x => x.1.2.2) := snd.comp (snd.comp fst)
  have hτ : PolyComputable scoreArgs ratCodec (fun x => x.2.2) := snd.comp snd
  have hc := (pc_scoreCoeffs pub).comp (hm.pair hQ)
  have he := pc_scoreEps.comp (hm.pair (hc.pair hτ))
  have hW := (pc_runEncode scoreNameCodec).comp (fst (cβ := grid.prod ratCodec))
  have hN := pc_unarySucc.comp (A24.pc_a24Dim.comp hm)
  have hword := pc_pointWord.comp (hN.pair ((pc_scoreRadius.comp hm).pair (hW.pair (hc.pair he))))
  have ha := snd.comp (A24.pc_readCitedOptVec.comp ((pc_runBits ho).comp hword))
  have hm' := pc_unaryToNat.comp hm
  have hdiag := pc_getGrid.comp (hQ.pair (hm'.pair hm'))
  have hp := pc_dot.comp (hc.pair ha)
  have hf := ratArithContract.mul.comp ((const pub.prm.a).pair (pc_dot.comp (hz.pair hz)))
  exact ratArithContract.sub.comp ((ratArithContract.add.comp (hdiag.pair hp)).pair hf)

/-- A single rational bit map evaluates the latent score within any positive requested
tolerance, given the canonical sketch and the rational certificate. -/
theorem exists_scoreEval_of_sep {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε)
    (hGLS : Cited.GLSWeakOptimization)
    (hsep : ∃ sep : List Bool → List Bool, PolyBit sep ∧ ScoreSepValid pub sep) :
    ∃ F : (ℕ × List Bool × List ℚ) × List (List ℚ) × ℚ → ℚ,
      PolyComputable scoreArgs ratCodec F ∧
      ScoreEvalValid pub F := by
  obtain ⟨sep, hs, es⟩ := hsep
  obtain ⟨opt, ho, eo⟩ := hGLS (namedFamily scoreDim (namedScoreBody pub)) sep hs
  refine ⟨scoreEval pub opt, pc_scoreEval pub ho, ?_⟩
  intro m hm T z hz Q τ hτ
  have hΓ : 2 ≤ A24.gamA pub := by rw [gamma_eq]; exact pub.prm.Γ_ge_two
  have hν := pub.prm.ν_lt_quarter.le
  have hη := pub.prm.η_pos.le
  have hw : 0 ≤ pub.prm.w := zero_le_one.trans pub.prm.one_le_w
  let K := scoreBody (A24.gamA pub) pub.prm.ν T (ratPoint z)
  let c := scoreCoef pub.η pub.prm.w Q
  let w := scoreName m (encSketch T) (List.ofFn z)
  let e := scoreEps m (List.ofFn c) τ
  have hK : Cited.CircumscribedBody K (scoreRadius m) :=
    scoreBody_circumscribed hm hΓ hν T (ratPoint z) hz
  have eK : namedFamily scoreDim (namedScoreBody pub) (A24.dimA m + 1) (scoreRadius m) w = K :=
    namedScoreBody_eq pub m T z
  obtain ⟨he, her, hehi, helo⟩ := scoreEps_bounds m c hτ hK.2.2.2.1
  have hs' : ∀ (y : Fin (A24.dimA m + 1) → ℚ) (δ : ℚ), 0 < δ →
      ∃ a, sep (Cited.pointQuery (A24.dimA m + 1) (scoreRadius m) w y δ) = Cited.encOptVec a ∧
        Cited.WSEPValid K y δ a := es m hm T z hz
  obtain ⟨o, eo', ho'⟩ := eo _ _ w (eK.symm ▸ hK) (eK.symm ▸ hs') c e he
  rw [eK] at ho'
  obtain ⟨p, hp, hmax, hobj⟩ := scoreBody_optimum hm hΓ hν hη hw
    (a := pub.prm.a) Q T (ratPoint z) hz
  obtain ⟨a, ha, happ⟩ := wopt_score_error hK.1 he her
    (fun x hx => scoreBody_ball hm hΓ hν T (ratPoint z) hz hx)
    hK.2.2.2.2 hp c hmax hehi helo o ho'
  subst o
  let Qs := List.ofFn fun i => List.ofFn (Q i)
  have ec : scoreCoeffs pub m Qs = List.ofFn c := by
    change scoreCoeffs pub m (List.ofFn fun i => List.ofFn (Q i)) =
      List.ofFn (scoreCoef pub.η pub.prm.w Q)
    rw [scoreCoeffs, A24.objectiveList_ofFn, scoreCoef, ofFn_snoc_rat]
  have eword : pointWord (A24.dimA m + 1) (scoreRadius m) w (List.ofFn c) e =
      Cited.optQuery (A24.dimA m + 1) (scoreRadius m) w c e := rfl
  have eQ := getGrid_ofFn Q (Fin.last m) (Fin.last m)
  change getGrid Qs m m = _ at eQ
  have eEval : scoreEval pub opt ((m, encSketch T, List.ofFn z), Qs, τ) =
      Q (Fin.last m) (Fin.last m) + dot (List.ofFn c) (List.ofFn a) -
        pub.prm.a * dot (List.ofFn z) (List.ofFn z) := by
    change getGrid Qs m m + dot (scoreCoeffs pub m Qs)
      (A24.readCitedOptVec (opt (pointWord (A24.dimA m + 1) (scoreRadius m) w
        (scoreCoeffs pub m Qs) (scoreEps m (scoreCoeffs pub m Qs) τ)))).2 -
      pub.prm.a * dot (List.ofFn z) (List.ofFn z) = _
    rw [ec, eQ]
    change _ + dot _ (A24.readCitedOptVec (opt (pointWord (A24.dimA m + 1)
      (scoreRadius m) w (List.ofFn c) e))).2 - _ = _
    rw [eword, eo', A24.readCitedOptVec_some]
  have ePair : (dot (List.ofFn c) (List.ofFn a) : ℝ) = Cited.pairing c (Cited.toReal a) := by
    rw [dot_ofFn]
    simp [Cited.pairing, Cited.toReal]
  have eNorm : (dot (List.ofFn z) (List.ofFn z) : ℝ) = ‖ratPoint z‖ ^ 2 := by
    rw [dot_ofFn, EuclideanSpace.real_norm_sq_eq]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by
      change (z i : ℝ) * (z i : ℝ) = (z i : ℝ) ^ 2
      ring
  change |(scoreEval pub opt ((m, encSketch T, List.ofFn z), Qs, τ) : ℝ) - _| ≤ _
  rw [eEval, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, ePair, eNorm, ← gamma_eq pub, ← hobj]
  convert happ using 2
  ring

end PurePrivacy1694.KST81.A27
