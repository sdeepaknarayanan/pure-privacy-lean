import Solutions.KSA28MemCost
import Solutions.KSA27ScoreRadius
import Solutions.KSA28MemAccuracy

set_option autoImplicit false

/-! Correctness of one uniform rational weak-membership map for the A.28 lift. -/

namespace PurePrivacy1694.KST81.A28

open KSA37 KSField KSLogInt A27 PolyComputable Metric
open scoped BigOperators

variable {d γ ε : ℝ} (pub : A37Public d γ ε)

noncomputable def cacheBody {n : ℕ} (B : ℕ) (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ)
    (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) (g : Fin n → ℤ) :
    Set (Fin (KSParams.sketchDim pub.prm.CT n + liftDim pub B n) → ℝ) :=
  normalizedLift pub B (componentOf pub.prm (pub.certificate n) Xbar G T)
    (centerRat pub T (KSLocal.rationalAnchor (Xbar G) pub.prm.r)) (ratPoint (gridPointQ pub g))

theorem cacheBody_geometry {n B : ℕ} (hn : pub.prm.n0 ≤ n)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) (G : KSMain.Graph n) {lV lW : ℚ}
    (hG : CertifiedGraph pub.prm (pub.certificate n G) (Xbar G) lV lW)
    (T : SignSketch pub.prm.CT n) (hT : KSMain.RankTwoRIP (pub.prm.r : ℝ) T)
    (hB : ∀ i j, |pub.certificate n G i j| ≤ (B : ℝ))
    (g : Fin n → ℤ) (hy : ‖ratPoint (gridPointQ pub g)‖ ≤ (pub.prm.R : ℝ) + 1) :
    Convex ℝ (cacheBody pub B Xbar G T g) ∧ IsCompact (cacheBody pub B Xbar G T g) ∧
      Cited.eBall _ 1 ⊆ cacheBody pub B Xbar G T g ∧
      cacheBody pub B Xbar G T g ⊆ Cited.eBall _ (liftRadius pub) := by
  have hn0 : 0 < n := by have h := pub.prm.four_le_n0; omega
  have hD := componentOf_valid pub.prm hn (pub.certificate n) Xbar hG hT
  have hF : ∀ z ∈ closedBall
      (componentOf pub.prm (pub.certificate n) Xbar G T).c
      (componentOf pub.prm (pub.certificate n) Xbar G T).ρ,
      |(componentOf pub.prm (pub.certificate n) Xbar G T).F z| ≤ (a28ScoreBound pub B n : ℝ) := by
    intro z hz
    exact abs_componentOf_F_le pub B hn0 Xbar G T hB z
      (componentOf_anchor_alignment pub.prm hn (pub.certificate n) Xbar hG hT hz).2.2
  exact normalizedLift_geometry pub hD hF _ (centerRat_cast pub T _).symm rfl _ hy

private theorem normSq_cast {n : ℕ} (v : Fin n → ℚ) :
    (dot (List.ofFn v) (List.ofFn v) : ℝ) = ‖ratPoint v‖ ^ 2 := by
  rw [dot_ofFn, EuclideanSpace.real_norm_sq_eq]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    change (v i : ℝ) * (v i : ℝ) = (v i : ℝ) ^ 2
    ring

private theorem sqrtUpper_accuracy {n : ℕ} (δ : ℚ) (hδ : 0 < δ) (v : Fin n → ℚ) :
    |(sqrtUpper (precisionFor δ) (dot (List.ofFn v) (List.ofFn v)) : ℝ) -
      ‖ratPoint v‖| ≤ δ := by
  have hx : 0 ≤ dot (List.ofFn v) (List.ofFn v) := by
    rw [dot_ofFn]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨_, hlo, hhi, hdiff⟩ := PolyEvalRoot.sqrtRat_spec (precisionFor δ) hx
  rw [normSq_cast, Real.sqrt_sq (norm_nonneg _)] at hlo hhi
  change |((PolyEvalRoot.sqrtRat (precisionFor δ) _).2 : ℝ) - ‖ratPoint v‖| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
  have hd : 1 / (2 : ℝ) ^ precisionFor δ ≤ (δ : ℝ) :=
    dyadic_le_rat_of_encRat_length δ hδ
  linarith

private theorem cutoffEq {m j : ℕ} (zbar : Fin m → ℚ) (x : Fin (m + j) → ℚ) :
    runBallTest (pub.prm.r / 2) (vecSub (List.ofFn fun i : Fin m => x (Fin.castAdd j i)) (List.ofFn zbar)) =
      decide (∑ i, (x (Fin.castAdd j i) - zbar i) ^ 2 ≤ pub.prm.r ^ 2 / 4) := by
  rw [vecSub_ofFn]
  have hr : (pub.prm.r / 2) * (pub.prm.r / 2) = pub.prm.r ^ 2 / 4 := by ring
  simp [runBallTest, hr, List.map_ofFn, List.sum_ofFn, Function.comp_def, Pi.sub_apply, pow_two]

private noncomputable def volumeBody (B : ℕ) (cert a24 : List Bool → List Bool) (w : List Bool) :
    Set (Fin (cacheLiftDim pub B w) → ℝ) :=
  let n := cacheOrder w
  let T := decodeSketch pub.prm.CT n (cacheSketch w)
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (getGrid (cacheCertificate cert w) i.val j.val : ℝ)
  let X : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => getGrid (cacheXbar a24 w) i.val j.val
  let y : Fin n → ℚ := fun i => getRat (cacheY pub w) i.val
  let q := KSLocal.rationalAnchor X pub.prm.r
  let G : KSMain.Graph n := fun _ => false
  normalizedLift pub B (componentOf pub.prm (fun _ => Q) (fun _ => X) G T)
    (centerRat pub T q) (ratPoint y)

private theorem cacheCertificate_name {n : ℕ} (cert : List Bool → List Bool)
    (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) (g : Fin n → ℤ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (hQ : cert (KSMain.encodeGraph G) = encQMat Q) :
    cacheCertificate cert (cacheName pub G T g) = List.ofFn (fun i => List.ofFn (Q i)) := by
  simp [cacheCertificate, cacheName, hQ]

private theorem cacheXbar_name {n : ℕ} (a24 : List Bool → List Bool)
    (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) (g : Fin n → ℤ)
    (o : A24Outputs) (e : a24 (KSMain.encodeGraph G) =
      bitPair (Cited.encRat (o.lowerV n G)) (bitPair (Cited.encRat (o.lowerW n G)) (encQMat (o.Xbar n G)))) :
    cacheXbar a24 (cacheName pub G T g) = List.ofFn (fun i => List.ofFn (o.Xbar n G i)) := by
  simp [cacheXbar, cacheName, e]

private theorem volumeBody_name {n : ℕ} (B : ℕ) (cert a24 : List Bool → List Bool)
    (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) (g : Fin n → ℤ)
    (Q : Matrix (Fin n) (Fin n) ℚ) (o : A24Outputs)
    (hQ : ∀ i j, (Q i j : ℝ) = pub.certificate n G i j)
    (eQ : cert (KSMain.encodeGraph G) = encQMat Q)
    (ea : a24 (KSMain.encodeGraph G) =
      bitPair (Cited.encRat (o.lowerV n G)) (bitPair (Cited.encRat (o.lowerW n G)) (encQMat (o.Xbar n G)))) :
    namedFamily (cacheLiftDim pub B) (volumeBody pub B cert a24)
        (KSParams.sketchDim pub.prm.CT n + liftDim pub B n) (liftRadius pub) (cacheName pub G T g) =
      cacheBody pub B (o.Xbar n) G T g := by
  have eC := cacheCertificate_name pub cert G T g Q eQ
  have eA := cacheXbar_name pub a24 G T g o ea
  let w := cacheName pub G T g
  change namedFamily (cacheLiftDim pub B) (volumeBody pub B cert a24)
    (KSParams.sketchDim pub.prm.CT n + liftDim pub B n) (liftRadius pub) w = _
  have en : cacheOrder w = n := cacheOrder_name pub G T g
  unfold namedFamily volumeBody cacheLiftDim cacheBody
  generalize ht : cacheOrder w = k
  have hk : k = n := ht.symm.trans en
  clear ht en
  subst k
  have et : cacheSketch w = encSketch T := cacheSketch_name pub G T g
  have ey : cacheY pub w = List.ofFn (gridPointQ pub g) := cacheY_name pub G T g
  simp only [dite_true, et, decodeSketch_encSketch, ey]
  have eqCert : Matrix.of (fun (i j : Fin n) => (getGrid (cacheCertificate cert w) i.val j.val : ℝ)) =
      pub.certificate n G := by
    ext i j
    change (getGrid (cacheCertificate cert w) i.val j.val : ℝ) = pub.certificate n G i j
    rw [show cacheCertificate cert w = List.ofFn (fun r => List.ofFn (Q r)) from eC]
    exact (congrArg ((↑) : ℚ → ℝ) (getGrid_ofFn Q i j)).trans (hQ i j)
  have eqX : Matrix.of (fun (i j : Fin n) => getGrid (cacheXbar a24 w) i.val j.val) =
      o.Xbar n G := by
    ext i j
    change getGrid (cacheXbar a24 w) i.val j.val = o.Xbar n G i j
    rw [show cacheXbar a24 w = List.ofFn (fun r => List.ofFn (o.Xbar n G r)) from eA]
    exact getGrid_ofFn (o.Xbar n G) i j
  have eqY : (fun i : Fin n => getRat (List.ofFn (gridPointQ pub g)) i.val) = gridPointQ pub g :=
    funext fun i => getRat_ofFn _ i
  rw [eqCert, eqX, eqY] <;> rfl

def VolumeGuarantee (B : ℕ) (o : A24Outputs) (V : RandAlg) : Prop :=
  ∀ (n : ℕ), pub.prm.n0 ≤ n →
      ∀ (G : KSMain.Graph n),
        CertifiedGraph pub.prm (pub.certificate n G) (o.Xbar n G) (o.lowerV n G) (o.lowerW n G) →
      ∀ (T : SignSketch pub.prm.CT n), KSMain.RankTwoRIP (pub.prm.r : ℝ) T →
      ∀ (g : Fin n → ℤ), ‖ratPoint (gridPointQ pub g)‖ ≤ (pub.prm.R : ℝ) + 1 →
        let q := cacheVolumeQuery pub B (cacheName pub G T g)
        let v := (MeasureTheory.volume (cacheBody pub B (o.Xbar n) G T g)).toReal
        1 - (1 / 32 : ℝ) ≤ Cited.probOf (V.law q)
          {out | ∃ a : ℚ, out = Cited.encRat a ∧
            (1 - 1 / (volumeAccuracy pub : ℝ)) * v ≤ a ∧
            (a : ℝ) ≤ (1 + 1 / (volumeAccuracy pub : ℝ)) * v}

private theorem scoreEval_component {n : ℕ} (hn : pub.prm.n0 ≤ n) (o : A24Outputs)
    (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (z : Fin (KSParams.sketchDim pub.prm.CT n) → ℚ) (hz : ‖ratPoint z‖ ≤ (n : ℝ) + 1)
    (Q : Matrix (Fin n) (Fin n) ℚ) (hQ : ∀ i j, (Q i j : ℝ) = pub.certificate n G i j)
    (F : ScoreFn) (eF : ScoreEvalValid pub F) (τ : ℚ) (hτ : 0 < τ) :
    |(F ((n - 1, encSketch T, List.ofFn z), List.ofFn fun i => List.ofFn (Q i), τ) : ℝ) -
      (componentOf pub.prm (pub.certificate n) (o.Xbar n) G T).F (ratPoint z)| ≤ τ := by
  cases n with
  | zero => have ht := pub.prm.four_le_n0; omega
  | succ m =>
    have hm : 3 ≤ m := by have ht := pub.prm.four_le_n0; omega
    have happ := eF m hm T z hz Q τ hτ
    have eM : Q.map (fun q : ℚ => (q : ℝ)) = pub.certificate (m + 1) G :=
      Matrix.ext fun i j => hQ i j
    rw [eM] at happ
    exact happ

set_option maxHeartbeats 4000000 in
private theorem runtimeMember_valid (B n : ℕ) (hn : pub.prm.n0 ≤ n) (o : A24Outputs)
    (G : KSMain.Graph n)
    (hG : CertifiedGraph pub.prm (pub.certificate n G) (o.Xbar n G) (o.lowerV n G) (o.lowerW n G))
    (T : SignSketch pub.prm.CT n) (hT : KSMain.RankTwoRIP (pub.prm.r : ℝ) T)
    (hB : ∀ i j, |pub.certificate n G i j| ≤ (B : ℝ))
    (g : Fin n → ℤ) (hy : ‖ratPoint (gridPointQ pub g)‖ ≤ (pub.prm.R : ℝ) + 1)
    (Q : Matrix (Fin n) (Fin n) ℚ) (hQ : ∀ i j, (Q i j : ℝ) = pub.certificate n G i j)
    (cert a24 : List Bool → List Bool) (anchor : AnchorFn) (F : ScoreFn) (u : ChartFn)
    (eC : cacheCertificate cert (cacheName pub G T g) = List.ofFn (fun i => List.ofFn (Q i)))
    (eA : cacheXbar a24 (cacheName pub G T g) = List.ofFn (fun i => List.ofFn (o.Xbar n G i)))
    (eAnchor : anchor (n, List.ofFn fun i => List.ofFn (o.Xbar n G i)) =
      List.ofFn (KSLocal.rationalAnchor (o.Xbar n G) pub.prm.r))
    (eF : ScoreEvalValid pub F)
    (eu : ∀ (k : ℕ) (T : SignSketch pub.prm.CT n) (q : Fin n → ℚ)
      (z : Fin (KSParams.sketchDim pub.prm.CT n) → ℚ),
      u ((n, k), encSketch T, List.ofFn q, List.ofFn z) =
        List.ofFn (chartApproxRat pub.prm.CT k T q z))
    (x : Fin (KSParams.sketchDim pub.prm.CT n + liftDim pub B n) → ℚ) (δ : ℚ) (hδ : 0 < δ) :
    Cited.WMEMValid (cacheBody pub B (o.Xbar n) G T g) x δ
      (runtimeMember pub B cert a24 anchor F u (cacheName pub G T g, List.ofFn x, δ)) := by
  let b := runtimeMember pub B cert a24 anchor F u (cacheName pub G T g, List.ofFn x, δ)
  change Cited.WMEMValid (cacheBody pub B (o.Xbar n) G T g) x δ b
  let m := KSParams.sketchDim pub.prm.CT n
  let j := liftDim pub B n
  let q := KSLocal.rationalAnchor (o.Xbar n G) pub.prm.r
  let zbar := centerRat pub T q
  let xp : Fin (m + j) → ℚ := liftCenterQ zbar + liftScale pub • x
  let δp := liftScale pub * δ
  let z : Fin m → ℚ := fun i => xp (Fin.castAdd j i)
  let v : Fin j → ℚ := fun i => xp (Fin.natAdd m i)
  let D := componentOf pub.prm (pub.certificate n) (o.Xbar n) G T
  let y := ratPoint (gridPointQ pub g)
  let c := liftConstant pub B n
  let gf := gY pub.prm.β pub.prm.σ n c D.F D.u y
  let fv := F ((n - 1, encSketch T, List.ofFn z), List.ofFn fun i => List.ofFn (Q i),
    memScoreTolerance pub n δp)
  let k := precisionFor (memChartTolerance pub n δp)
  let uv := u ((n, k), encSketch T, List.ofFn q, List.ofFn z)
  let vd := sqrtUpper (precisionFor (δp / 8)) (dot (List.ofFn v) (List.ofFn v))
  let diff := vecSub (List.ofFn (gridPointQ pub g)) uv
  let hh := computeHeight pub B n fv (dot diff diff) vd
  have eb : b = memTest zbar pub.prm.r xp hh δp := by
    unfold b runtimeMember
    dsimp only
    rw [cacheOrder_name, cacheSketch_name, eC, eA, eAnchor, runtimeCenter_ofFn]
    have eZ : liftZList pub m (List.ofFn zbar) (List.ofFn x) = List.ofFn z :=
      liftZList_ofFn pub zbar x
    have eV : liftVList pub m j (List.ofFn x) = List.ofFn v :=
      liftVList_ofFn pub zbar x
    rw [eZ, eV, cacheY_name]
    change (if runBallTest (pub.prm.r / 2) (vecSub (List.ofFn z) (List.ofFn zbar)) then
      decide (hh ≤ 1 + δp / 2) else false) = _
    rw [cutoffEq pub zbar xp, memTest]
    cases decide (∑ i, (xp (Fin.castAdd j i) - zbar i) ^ 2 ≤ pub.prm.r ^ 2 / 4) <;> rfl
  have hn0 : 0 < n := by have h4 := pub.prm.four_le_n0; omega
  have hD := componentOf_valid pub.prm hn (pub.certificate n) (o.Xbar n) hG hT
  have ecent : D.c = zCenter zbar := (centerRat_cast pub T q).symm
  have erad : D.ρ = (pub.prm.r : ℝ) / 2 := rfl
  have hFbound : ∀ z ∈ closedBall D.c D.ρ, |D.F z| ≤ (a28ScoreBound pub B n : ℝ) :=
    fun z hz => abs_componentOf_F_le pub B hn0 (o.Xbar n) G T hB z
      (componentOf_anchor_alignment pub.prm hn (pub.certificate n) (o.Xbar n) hG hT hz).2.2
  have hg := gY_bounds pub hD hFbound y hy
  rw [ecent, erad] at hg
  have hj := liftDim_pos pub B n
  have hδp : 0 < δp := mul_pos (liftScale_pos pub) hδ
  have hgj : ∀ z ∈ closedBall (zCenter zbar) ((pub.prm.r : ℝ) / 2), gf z ≤ j := by
    intro zz hzz
    have hW := (hg zz hzz).2
    have hJ := (liftDim_bounds pub B n).1
    have h0 := (hg zz hzz).1
    change gf zz ≤ (liftDim pub B n : ℝ)
    change 0 ≤ gf zz at h0
    change gf zz ≤ (liftHeight pub B n : ℝ) at hW
    linarith
  have hev : ∀ hz : zBlock (Cited.toReal xp) ∈ closedBall (zCenter zbar) ((pub.prm.r : ℝ) / 2),
      |(hh : ℝ) - (‖vBlock (Cited.toReal xp)‖ + gf (zBlock (Cited.toReal xp)) / j)| ≤
        (δp : ℝ) / 2 := by
    intro hz
    have hzD : ratPoint z ∈ closedBall D.c D.ρ := by rwa [ecent, erad]
    have hzn := (componentOf_anchor_alignment pub.prm hn (pub.certificate n) (o.Xbar n)
      hG hT hzD).2.2
    have hβ : (0 : ℝ) ≤ pub.prm.β := by exact_mod_cast pub.prm.β_pos.le
    have hβq := pub.prm.β_pos.le
    have hRq : (0 : ℚ) ≤ (pub.prm.R : ℚ) + 2 := by linarith [pub.prm.four_le_R]
    have hσ : (0 : ℝ) < pub.prm.σ := by
      exact_mod_cast (zero_lt_one.trans_le pub.prm.one_le_σ)
    have hFδ : 0 < memScoreTolerance pub n δp := by
      unfold memScoreTolerance
      exact div_pos hδp (by positivity)
    have huδ : 0 < memChartTolerance pub n δp := by
      unfold memChartTolerance
      exact div_pos hδp (by positivity)
    have hfapp : |(fv : ℝ) - D.F (ratPoint z)| ≤ memScoreTolerance pub n δp :=
      scoreEval_component pub hn o G T z hzn Q hQ F eF _ hFδ
    let uhat := chartApproxRat pub.prm.CT k T q z
    have euv : uv = List.ofFn uhat := eu k T q z
    have huapp := chartApproxRat_accuracy pub.prm hn (pub.certificate n) (o.Xbar n) hG hT hzD k
    have hprec : (1 / 2 : ℝ) ^ k ≤ (memChartTolerance pub n δp : ℝ) :=
      half_pow_le_rat_of_encRat_length _ huδ
    have hvapp := sqrtUpper_accuracy (δp / 8) (div_pos hδp (by norm_num)) v
    have hunit := chartApproxRat_norm_le pub.prm.CT k T q z
    have ediff : ratPoint (gridPointQ pub g - uhat) = y - ratPoint uhat := by
      ext i
      change ((gridPointQ pub g i - uhat i : ℚ) : ℝ) =
        (gridPointQ pub g i : ℝ) - (uhat i : ℝ)
      push_cast <;> rfl
    have hdiff : (dot diff diff : ℝ) = ‖y - ratPoint uhat‖ ^ 2 := by
      unfold diff
      rw [euv, vecSub_ofFn, normSq_cast, ediff]
    have hhval : (hh : ℝ) = (vd : ℝ) +
        ((c : ℝ) - (n : ℝ) * (pub.prm.β : ℝ) * (fv : ℝ) +
          (n : ℝ) * ‖y - ratPoint uhat‖ ^ 2 / (2 * (pub.prm.σ : ℝ) ^ 2)) / (j : ℝ) := by
      unfold hh computeHeight
      push_cast
      rw [hdiff]
    rw [hhval]
    have hfacc : |(fv : ℝ) - D.F (ratPoint z)| ≤
        (δp : ℝ) / (8 * (1 + (n : ℝ) * pub.prm.β)) := by
      unfold memScoreTolerance at hfapp
      push_cast at hfapp
      exact hfapp
    have huacc : ‖ratPoint uhat - D.u (ratPoint z)‖ ≤
        (δp : ℝ) / (8 * (1 + (n : ℝ) * ((pub.prm.R : ℝ) + 2) / (pub.prm.σ : ℝ) ^ 2)) := by
      have e := huapp.trans hprec
      unfold memChartTolerance at e
      push_cast at e
      exact e
    have hvacc : |(vd : ℝ) - ‖ratPoint v‖| ≤ (δp : ℝ) / 8 := by exact_mod_cast hvapp
    exact memHeight_accuracy hj (by exact_mod_cast hδp) hβ hσ hy
      (hD.unit _ hzD).le hunit hfacc huacc hvacc
  have hM := memTest_valid hj zbar pub.prm.r_pos.le hgj xp hδp hh hev
  have hN := wmem_normBody (liftCenterQ zbar) (liftScale_pos pub) x δ
    (memTest zbar pub.prm.r xp hh δp) hM
  rw [toReal_liftCenterQ] at hN
  rw [eb]
  simpa only [cacheBody, normalizedLift, ← ecent, ← erad] using hN

set_option maxHeartbeats 2000000 in
/-- One LV algorithm works for the whole family of certified instances. -/
theorem exists_cacheVolume_of_score (hLV : Cited.LVVolume)
    (hScore : ∃ F : ScoreFn, PolyComputable scoreArgs ratCodec F ∧ ScoreEvalValid pub F)
    (B : ℕ) (hB : ∀ n (G : KSMain.Graph n) i j, |pub.certificate n G i j| ≤ (B : ℝ))
    (hcert : ContractCertQ pub) (o : A24Outputs) (ho : o.Computable) :
    ∃ V : RandAlg, VolumeGuarantee pub B o V := by
  obtain ⟨cert, hc, ec⟩ := hcert
  obtain ⟨a24, ha, ea⟩ := ho
  obtain ⟨anchor, hAnchor, eAnchor⟩ := A26.poly_rationalAnchor pub.prm.r
  obtain ⟨F, hF, eF⟩ := hScore
  obtain ⟨u, hu, eu⟩ := poly_chartApprox pub.prm.CT
  obtain ⟨mem, hm, em⟩ := (pc_runtimeMember pub B hc ha hAnchor hF hu).comp pc_readMemberQuery
  let K := namedFamily (cacheLiftDim pub B) (volumeBody pub B cert a24)
  obtain ⟨V, eV⟩ := hLV K mem hm
  refine ⟨V, ?_⟩
  intro n hn G hG T hT g hy
  obtain ⟨Q, hQ, eQ⟩ := ec n G
  let w := cacheName pub G T g
  let N := KSParams.sketchDim pub.prm.CT n + liftDim pub B n
  have eK : K N (liftRadius pub) w = cacheBody pub B (o.Xbar n) G T g :=
    volumeBody_name pub B cert a24 G T g Q o hQ eQ (ea n G)
  obtain ⟨hcv, hcp, hin, hout⟩ := cacheBody_geometry pub hn (o.Xbar n) G hG T hT (hB n G) g hy
  have hn' : 1 ≤ n := by have ht := pub.prm.four_le_n0; omega
  have hNp : 1 ≤ N := by
    have hp := liftDim_pos pub B n
    dsimp [N]
    omega
  have hmem : ∀ (x : Fin N → ℚ) (δ : ℚ), 0 < δ →
      ∃ b, mem (Cited.pointQuery N (liftRadius pub) w x δ) = [b] ∧
        Cited.WMEMValid (cacheBody pub B (o.Xbar n) G T g) x δ b := by
    intro x δ hδ
    let b := runtimeMember pub B cert a24 anchor F u (w, List.ofFn x, δ)
    refine ⟨b, ?_, ?_⟩
    · have e := em (Cited.pointQuery N (liftRadius pub) w x δ)
      change mem (Cited.pointQuery N (liftRadius pub) w x δ) =
        [runtimeMember pub B cert a24 anchor F u (readMemberQuery
          (Cited.pointQuery N (liftRadius pub) w x δ))] at e
      rwa [readMemberQuery_eq] at e
    · exact runtimeMember_valid pub B n hn o G hG T hT (hB n G) g hy Q hQ
        cert a24 anchor F u (cacheCertificate_name pub cert G T g Q eQ)
        (cacheXbar_name pub a24 G T g o (ea n G)) (eAnchor n (o.Xbar n G)) eF (eu n) x δ hδ
  have hv := eV N (liftRadius pub) w hNp (one_le_liftRadius pub)
    (eK.symm ▸ hcv) (eK.symm ▸ hcp) (eK.symm ▸ hin) (eK.symm ▸ hout) (eK.symm ▸ hmem)
    (volumeAccuracy pub) (1 / 32) (volumeAccuracy_pos pub) (by norm_num) (by norm_num)
  rw [eK] at hv
  simpa [cacheVolumeQuery, cacheLiftDim, w, N] using hv

end PurePrivacy1694.KST81.A28
