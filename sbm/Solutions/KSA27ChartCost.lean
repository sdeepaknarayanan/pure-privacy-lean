import Solutions.KSA27ChartMath
import Solutions.KSA27VectorCost
import Solutions.KSA26AnchorCost
import Solutions.KSSketchRational

set_option autoImplicit false

/-! Exact rational implementation and bit cost of the shifted chart iteration. -/

namespace PurePrivacy1694.KST81.A27

open A24 PolyComputable
open scoped BigOperators Matrix

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def halfSum (a b : ℚ) : ℚ := (a + b) / 2

private def shiftedEntry (S : ℚ) (diag : Bool) (a b : ℚ) : ℚ :=
  ((bif diag then S else 0) + halfSum a b) / (2 * S)

/-- The exact rational matrix of the shifted symmetric adjoint. -/
def chartMatrix (CT : ℕ) {n : ℕ} (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
    (z : Fin (KSParams.sketchDim CT n) → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => shiftedEntry (chartShift n) (decide (i = j))
    (∑ k, sketchRat CT n T k (i, j) * z k) (∑ k, sketchRat CT n T k (j, i) * z k)

private def normSq {n : ℕ} (v : Fin n → ℚ) : ℚ := ∑ i, v i * v i

private def normalization (N : ℕ) (s : ℚ) : ℚ :=
  bif decide (s ≤ 1) then 1 / (KSLocal.sqrtBisect s N).2 else 0

/-- The rational shifted iterate is normalized by an upper bisection bound on its norm.
Outside the certified range, a squared norm greater than one gives the zero vector. -/
def chartApproxRat (CT k : ℕ) {n : ℕ}
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
    (q : Fin n → ℚ) (z : Fin (KSParams.sketchDim CT n) → ℚ) : Fin n → ℚ :=
  let S := chartShift n
  let y := (chartMatrix CT T z ^ chartIterations S k) *ᵥ q
  fun i => normalization (chartSqrtSteps S k) (normSq y) * y i

private theorem ratVec_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    KSLocal.ratVec (M *ᵥ v) = (M.map ((↑) : ℚ → ℝ)).toEuclideanLin (KSLocal.ratVec v) := by
  ext i
  change ((∑ j, M i j * v j : ℚ) : ℝ) = ∑ j, (M i j : ℝ) * (v j : ℝ)
  simp

private theorem chartMatrix_cast (CT : ℕ) {n : ℕ}
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
    (z : Fin (KSParams.sketchDim CT n) → ℚ) :
    (chartMatrix CT T z).map ((↑) : ℚ → ℝ) =
      (2 * (chartShift n : ℝ))⁻¹ • ((chartShift n : ℝ) • 1 +
        KS1694RIP.symmetricAdjoint (KSGlue.signSketchCLM T) (KSLocal.ratVec z)) := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    KS1694RIP.symmetricAdjoint, signSketchCLM_adjoint_apply CT n T,
    signSketchCLM_adjoint_apply CT n T]
  simp only [chartMatrix, shiftedEntry, halfSum, KSLocal.ratVec, PiLp.toLp_apply,
    Rat.cast_add, Rat.cast_mul, Rat.cast_sum, smul_eq_mul, div_eq_inv_mul]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

private theorem chartMatrix_operator (CT : ℕ) {n : ℕ}
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
    (z : Fin (KSParams.sketchDim CT n) → ℚ) (v : E n) :
    ((chartMatrix CT T z).map ((↑) : ℚ → ℝ)).toEuclideanLin v =
      shiftedOp (chartShift n) (KSEigen.adjointFamily (KSGlue.signSketchCLM T) (KSLocal.ratVec z)) v := by
  rw [chartMatrix_cast, map_smul, map_add, map_smul, shiftedOp_apply,
    KSEigen.adjointFamily_apply_apply]
  have hid : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) = LinearMap.id :=
    Matrix.toLpLin_one 2
  simp only [LinearMap.smul_apply, LinearMap.add_apply, hid, LinearMap.id_apply]

private theorem chartPowerVec_correct (CT : ℕ) {n : ℕ}
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
    (q : Fin n → ℚ) (z : Fin (KSParams.sketchDim CT n) → ℚ) (j : ℕ) :
    KSLocal.ratVec ((chartMatrix CT T z ^ j) *ᵥ q) =
      ((shiftedOp (chartShift n)
        (KSEigen.adjointFamily (KSGlue.signSketchCLM T) (KSLocal.ratVec z)) : E n → E n)^[j])
        (KSLocal.ratVec q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ratVec_mulVec, chartMatrix_operator,
      ih, Function.iterate_succ_apply']

private theorem cast_normSq {n : ℕ} (v : Fin n → ℚ) :
    (normSq v : ℝ) = ‖KSLocal.ratVec v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, normSq]
  simp only [Rat.cast_sum, Rat.cast_mul, KSLocal.ratVec, PiLp.toLp_apply, pow_two]

private theorem ratVec_scale {n : ℕ} (a : ℚ) (v : Fin n → ℚ) :
    KSLocal.ratVec (fun i => a * v i) = (a : ℝ) • KSLocal.ratVec v := by
  ext i
  exact Rat.cast_mul a (v i)

private theorem cast_normalization {N : ℕ} {s : ℚ} (h : s ≤ 1) :
    (normalization N s : ℝ) = ((KSLocal.sqrtBisect s N).2 : ℝ)⁻¹ := by
  simp [normalization, h, one_div]

/-- The rational approximate chart has norm at most one on every rational input. -/
theorem chartApproxRat_norm_le (CT k : ℕ) {n : ℕ}
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
    (q : Fin n → ℚ) (z : Fin (KSParams.sketchDim CT n) → ℚ) :
    ‖KSLocal.ratVec (chartApproxRat CT k T q z)‖ ≤ 1 := by
  let N := chartSqrtSteps (chartShift n) k
  let y := (chartMatrix CT T z ^ chartIterations (chartShift n) k) *ᵥ q
  let s := normSq y
  change ‖KSLocal.ratVec (fun i => normalization N s * y i)‖ ≤ 1
  rw [ratVec_scale]
  by_cases hs : s ≤ 1
  · rw [cast_normalization hs]
    have hs0 : 0 ≤ s := by
      exact_mod_cast (show (0 : ℝ) ≤ (s : ℝ) by rw [cast_normSq]; positivity)
    have hb := (KSLocal.sqrtBisect_upper s hs0 hs N).1
    rw [cast_normSq, Real.sqrt_sq (norm_nonneg _)] at hb
    let D : ℝ := (KSLocal.sqrtBisect s N).2
    change ‖KSLocal.ratVec y‖ ≤ D at hb
    change ‖D⁻¹ • KSLocal.ratVec y‖ ≤ 1
    have hD0 : 0 ≤ D := (norm_nonneg _).trans hb
    rcases eq_or_lt_of_le hD0 with h | h
    · simp [← h]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD0), ← div_eq_inv_mul]
      exact (div_le_one h).2 hb
  · simp [normalization, hs]

/-- The exact rational implementation approximates the component chart on certified RIP inputs. -/
theorem chartApproxRat_accuracy {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ} (hn : P.n0 ≤ n)
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) {G : KSMain.Graph n} {lV lW : ℚ}
    (hG : KSField.CertifiedGraph P (Q G) (Xbar G) lV lW)
    {T : Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool}
    (hT : KSMain.RankTwoRIP (P.r : ℝ) T) {z : Fin (KSParams.sketchDim P.CT n) → ℚ}
    (hz : KSLocal.ratVec z ∈ Metric.closedBall
      (KSField.componentOf P Q Xbar G T).c (KSField.componentOf P Q Xbar G T).ρ)
    (k : ℕ) :
    ‖KSLocal.ratVec (chartApproxRat P.CT k T (KSLocal.rationalAnchor (Xbar G) P.r) z) -
      (KSField.componentOf P Q Xbar G T).u (KSLocal.ratVec z)‖ ≤ (1 / 2) ^ k := by
  let N := chartSqrtSteps (chartShift n) k
  let q := KSLocal.rationalAnchor (Xbar G) P.r
  let y := (chartMatrix P.CT T z ^ chartIterations (chartShift n) k) *ᵥ q
  let s := normSq y
  obtain ⟨hy, hacc⟩ := componentOf_shiftedPower_accuracy P hn Q Xbar hG hT hz k
  have he := chartPowerVec_correct P.CT T q z (chartIterations (chartShift n) k)
  have hy' : ‖KSLocal.ratVec y‖ ≤ 1 := by
    rw [show KSLocal.ratVec y = _ from he]
    exact hy
  have hs : s ≤ 1 := by
    exact_mod_cast (show (s : ℝ) ≤ 1 by rw [cast_normSq]; nlinarith [norm_nonneg (KSLocal.ratVec y)])
  have hsq : (s : ℝ) =
      ‖((shiftedOp (chartShift n)
        (KSEigen.adjointFamily (KSGlue.signSketchCLM T) (KSLocal.ratVec z)) : E n → E n)^[
          chartIterations (chartShift n) k]) (KSLocal.ratVec q)‖ ^ 2 := by
    rw [show (s : ℝ) = ‖KSLocal.ratVec y‖ ^ 2 from cast_normSq y, he]
  change ‖KSLocal.ratVec (fun i => normalization N s * y i) -
    (KSField.componentOf P Q Xbar G T).u (KSLocal.ratVec z)‖ ≤ (1 / 2) ^ k
  rw [ratVec_scale, cast_normalization hs, he]
  exact (hacc s hsq).2.2

private theorem pc_chartShift : PolyComputable unaryCodec unaryCodec chartShift :=
  (pc_unaryMul.comp ((const 2).pair (pc_unarySucc.comp
    (pc_unaryMul.comp (id.pair pc_unarySucc))))).congr (fun _ => rfl)

private theorem pc_chartIterations :
    PolyComputable (unaryCodec.prod unaryCodec) unaryCodec (fun x => chartIterations x.1 x.2) :=
  pc_unaryMul.comp ((pc_unaryMul.comp ((const 4).pair fst)).pair
    (pc_unaryAdd.comp (snd.pair (const 4))))

private theorem pc_chartSqrtSteps :
    PolyComputable (unaryCodec.prod unaryCodec) unaryCodec (fun x => chartSqrtSteps x.1 x.2) :=
  pc_unaryAdd.comp ((pc_unaryAdd.comp
    ((pc_unaryMul.comp ((const 2).pair pc_chartIterations)).pair snd)).pair (const 4))

private def chartGridEntry (x : ℕ × List ℚ) (i j : ℕ) : ℚ :=
  shiftedEntry (chartShift x.1) (decide (i = j))
    (getRat x.2 (i * x.1 + j)) (getRat x.2 (j * x.1 + i))

private def chartGrid (n : ℕ) (v : List ℚ) : List (List ℚ) :=
  rectTabulate n n (chartGridEntry (n, v))

private abbrev shiftedEntryCodec := (ratCodec.prod Codec.bool).prod (ratCodec.prod ratCodec)

private theorem pc_shiftedEntry :
    PolyComputable shiftedEntryCodec ratCodec
      (fun x => shiftedEntry x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hs : PolyComputable shiftedEntryCodec ratCodec (fun x => x.1.1) := fst.comp fst
  have hd : PolyComputable shiftedEntryCodec ratCodec
      (fun x => bif x.1.2 then x.1.1 else 0) := cond (snd.comp fst) hs (const 0)
  have hh : PolyComputable shiftedEntryCodec ratCodec (fun x => halfSum x.2.1 x.2.2) :=
    ratArithContract.div.comp ((ratArithContract.add.comp snd).pair (const 2))
  have hnum : PolyComputable shiftedEntryCodec ratCodec
      (fun x => (bif x.1.2 then x.1.1 else 0) + halfSum x.2.1 x.2.2) :=
    ratArithContract.add.comp (hd.pair hh)
  have hden : PolyComputable shiftedEntryCodec ratCodec (fun x => 2 * x.1.1) :=
    ratArithContract.mul.comp ((const 2).pair hs)
  exact ratArithContract.div.comp (hnum.pair hden)

private abbrev chartEntryCodec := (unaryCodec.prod vec).prod (Codec.nat.prod Codec.nat)

private theorem pc_chartGridEntry :
    PolyComputable chartEntryCodec ratCodec (fun x => chartGridEntry x.1 x.2.1 x.2.2) := by
  have hn' : PolyComputable chartEntryCodec unaryCodec (fun x => x.1.1) := fst.comp fst
  have hn := pc_unaryToNat.comp hn'
  have hi : PolyComputable chartEntryCodec Codec.nat (fun x => x.2.1) := fst.comp snd
  have hj : PolyComputable chartEntryCodec Codec.nat (fun x => x.2.2) := snd.comp snd
  have hv : PolyComputable chartEntryCodec vec (fun x => x.1.2) := snd.comp fst
  have hij : PolyComputable chartEntryCodec Codec.nat (fun x => x.2.1 * x.1.1 + x.2.2) :=
    nat_add.comp ((nat_mul.comp (hi.pair hn)).pair hj)
  have hji : PolyComputable chartEntryCodec Codec.nat (fun x => x.2.2 * x.1.1 + x.2.1) :=
    nat_add.comp ((nat_mul.comp (hj.pair hn)).pair hi)
  have ha : PolyComputable chartEntryCodec ratCodec (fun x => getRat x.1.2 (x.2.1 * x.1.1 + x.2.2)) :=
    pc_getRat.comp (hv.pair hij)
  have hb : PolyComputable chartEntryCodec ratCodec (fun x => getRat x.1.2 (x.2.2 * x.1.1 + x.2.1)) :=
    pc_getRat.comp (hv.pair hji)
  have hs : PolyComputable chartEntryCodec ratCodec (fun x => (chartShift x.1.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp (pc_chartShift.comp hn'))
  have hd : PolyComputable chartEntryCodec Codec.bool (fun x => decide (x.2.1 = x.2.2)) :=
    (pc_eq Codec.nat).comp snd
  exact pc_shiftedEntry.comp ((hs.pair hd).pair (ha.pair hb))

private theorem pc_chartGrid :
    PolyComputable (unaryCodec.prod vec) grid (fun x => chartGrid x.1 x.2) := by
  let src := unaryCodec.prod vec
  let dims := unaryCodec.prod unaryCodec
  have hdim : PolyComputable src unaryCodec Prod.fst := fst
  have hctx : PolyComputable src (src.prod dims) (fun x => (x, x.1, x.1)) :=
    id.pair (hdim.pair hdim)
  have htab : PolyComputable (src.prod dims) grid
      (fun x => rectTabulate x.2.1 x.2.2 (chartGridEntry x.1)) :=
    pc_rectTabulate (c := src) (cb := ratCodec) (f := chartGridEntry) pc_chartGridEntry
  refine (htab.comp hctx).congr ?_
  rintro ⟨n, v⟩
  rfl

private theorem chartGrid_correct (CT : ℕ) {n : ℕ}
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
    (z : Fin (KSParams.sketchDim CT n) → ℚ) :
    chartGrid n (matVec (runtimeSketchRatTranspose CT n (encSketch T)) (List.ofFn z)) =
      List.ofFn fun i => List.ofFn (chartMatrix CT T z i) := by
  rw [runtimeSketchRatTranspose_ofFn,
    matVec_ofFn (fun i j => (sketchFlatRat CT n T).transpose i j) z,
    chartGrid, rectTabulate_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have flat (i j : Fin n) :
      (finProdFinEquiv (i, j) : Fin (n * n)).val = i.val * n + j.val := by
    simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  have lookup (i j : Fin n) :
      getRat (List.ofFn (fun l => ∑ k, (sketchFlatRat CT n T).transpose l k * z k))
        (i.val * n + j.val) = ∑ k, sketchRat CT n T k (i, j) * z k := by
    rw [← flat i j, getRat_ofFn]
    simp [sketchFlatRat, Matrix.transpose_apply]
  unfold chartGridEntry
  rw [lookup, lookup]
  unfold chartMatrix
  rw [show decide (i.val = j.val) = decide (i = j) by simp [Fin.val_inj]]

private theorem pc_normalization :
    PolyComputable (unaryCodec.prod ratCodec) ratCodec
      (fun x => normalization x.1 x.2) := by
  let c := unaryCodec.prod ratCodec
  have hn : PolyComputable c unaryCodec (fun x => x.1) := fst
  have hs : PolyComputable c ratCodec (fun x => x.2) := snd
  have hD := snd.comp (A26.pc_sqrtBisect.comp (hs.pair hn))
  exact cond (ratArithContract.le.comp (hs.pair (const 1)))
    (ratArithContract.div.comp ((const 1).pair hD)) (const 0)

private def normalizeVector (N : ℕ) (ys : List ℚ) : List ℚ :=
  runVecScale (normalization N (dot ys ys)) ys

private theorem pc_normalizeVector :
    PolyComputable (unaryCodec.prod vec) vec (fun x => normalizeVector x.1 x.2) :=
  pc_runVecScale.comp ((pc_normalization.comp (fst.pair (pc_dot.comp (snd.pair snd)))).pair snd)

private theorem normalizeVector_ofFn {n : ℕ} (N : ℕ) (ys : Fin n → ℚ) :
    normalizeVector N (List.ofFn ys) =
      List.ofFn (fun i => normalization N (normSq ys) * ys i) := by
  rw [normalizeVector, dot_ofFn, runVecScale_ofFn]
  rfl

/-- The evaluator input is unary dimension and precision, then sketch, anchor, and query point. -/
abbrev chartCodec := (unaryCodec.prod unaryCodec).prod (Codec.bits.prod (vec.prod vec))

private def powerWord (xs : List (List ℚ)) (j : ℕ) : List Bool :=
  bitPair (grid.encode xs) ((Codec.list Codec.bool).encode (List.replicate j true))

private theorem pc_powerWord :
    PolyComputable (grid.prod unaryCodec) Codec.bits (fun x => powerWord x.1 x.2) :=
  (pc_runEncode (Codec.bits.prod Codec.bits)).comp
    (((pc_runEncode grid).comp fst).pair
      ((pc_runEncode (Codec.list Codec.bool)).comp ((pc_a24Replicate Codec.bool true).comp snd)))

/-- The rational chart uses polynomially many bit operations uniformly in the dimension and precision. -/
theorem poly_chartApprox (CT : ℕ) :
    ∃ f, PolyComputable chartCodec vec f ∧
      ∀ (n k : ℕ) (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
        (q : Fin n → ℚ) (z : Fin (KSParams.sketchDim CT n) → ℚ),
        f ((n, k), (encSketch T, (List.ofFn q, List.ofFn z))) =
          List.ofFn (chartApproxRat CT k T q z) := by
  obtain ⟨pw, hpw, epw⟩ := PolyMatrix.poly_matrix_pow
  have hn : PolyComputable chartCodec unaryCodec (fun x => x.1.1) := fst.comp fst
  have hk : PolyComputable chartCodec unaryCodec (fun x => x.1.2) := snd.comp fst
  have hT : PolyComputable chartCodec Codec.bits (fun x => x.2.1) := fst.comp snd
  have hq : PolyComputable chartCodec vec (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hz : PolyComputable chartCodec vec (fun x => x.2.2.2) := snd.comp (snd.comp snd)
  have hS := pc_chartShift.comp hn
  have hj := pc_chartIterations.comp (hS.pair hk)
  have hN := pc_chartSqrtSteps.comp (hS.pair hk)
  have hA := (pc_runtimeSketchRatTranspose CT).comp (hn.pair hT)
  have hv := pc_matVec.comp (hA.pair hz)
  have hM := pc_chartGrid.comp (hn.pair hv)
  have hp := pc_readGrid.comp ((pc_runBits hpw).comp (pc_powerWord.comp (hM.pair hj)))
  have hy := pc_matVec.comp (hp.pair hq)
  refine ⟨_, pc_normalizeVector.comp (hN.pair hy), ?_⟩
  intro n k T q z
  let j := chartIterations (chartShift n) k
  let N := chartSqrtSteps (chartShift n) k
  let M := chartMatrix CT T z
  change normalizeVector N (matVec (readGrid (pw (powerWord
    (chartGrid n (matVec (runtimeSketchRatTranspose CT n (encSketch T)) (List.ofFn z))) j)))
    (List.ofFn q)) = _
  rw [chartGrid_correct]
  have ew : powerWord (List.ofFn fun i => List.ofFn (M i)) j =
      PolyMatrix.powerInputCodec.encode (PolyMatrix.encodeRect M, List.replicate j true) := by
    simp only [powerWord, PolyMatrix.powerInputCodec, Codec.prod_encode, runGridCodec_ofFn,
      gridCodec_encodeRect_eq_encQMat]
  rw [ew, epw, gridCodec_encodeRect_eq_encQMat, readGrid_encQMat,
    matVec_ofFn (fun i l => (M ^ j) i l) q, normalizeVector_ofFn]
  rfl

end PurePrivacy1694.KST81.A27
