import Solutions.KSA24CoeffCost

set_option autoImplicit false

/-! Exact rational coefficients of the sign sketch and its adjoint. -/

namespace PurePrivacy1694.KST81

open A24 PolyComputable Polynomial PurePrivacy1694.KSA37

private abbrev sketchSearchCodec := unaryCodec.prod unaryCodec

private def sketchSearch (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 ≤ x.2 ^ 2 then x else (x.1, x.2 + 1)

private theorem pc_sketchSearch : PolyComputable sketchSearchCodec sketchSearchCodec sketchSearch := by
  have hs : PolyComputable sketchSearchCodec unaryCodec (fun x => x.2 ^ 2) :=
    (pc_unaryMul.comp (snd.pair snd)).congr (fun x => (pow_two x.2).symm)
  have hc := nat_le.comp ((pc_unaryToNat.comp fst).pair (pc_unaryToNat.comp hs))
  exact (cond hc id (fst.pair (pc_unarySucc.comp snd))).congr (fun x => by
    by_cases h : x.1 ≤ x.2 ^ 2 <;> simp [sketchSearch, h])

private theorem sketchSearch_size (x : ℕ × ℕ) :
    (sketchSearchCodec.encode (sketchSearch x)).length ≤ (sketchSearchCodec.encode x).length + 1 := by
  unfold sketchSearch
  split
  · omega
  · simp only [sketchSearchCodec, Codec.prod_encode_length, unaryCodec_length]
    omega

private theorem sketchSearch_iterate (CT n j : ℕ) :
    sketchSearch^[j] (CT * n, 0) = (CT * n, min j (KSParams.kT CT n)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : j < KSParams.kT CT n
    · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
      have hsmall : ¬ CT * n ≤ j ^ 2 := Nat.find_min (KSParams.exists_sq_ge CT n) h
      simp [sketchSearch, hsmall]
    · have hlarge : KSParams.kT CT n ≤ j := le_of_not_gt h
      rw [min_eq_right hlarge, min_eq_right (hlarge.trans (Nat.le_succ _))]
      have hsq : CT * n ≤ KSParams.kT CT n ^ 2 := KSParams.le_sketchDim CT n
      simp [sketchSearch, hsq]

/-- Find the least square-root upper bound from the unary graph dimension. -/
theorem pc_sketchKT (CT : ℕ) : PolyComputable unaryCodec unaryCodec (KSParams.kT CT) := by
  have hiter := pc_unaryIter pc_sketchSearch X (fun x j => by
    simp only [eval_X]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (sketchSearch_size _).trans (by omega))
  have ht : PolyComputable unaryCodec unaryCodec (fun n => CT * n) :=
    pc_unaryMul.comp ((const CT).pair id)
  have hstart : PolyComputable unaryCodec (unaryCodec.prod sketchSearchCodec)
      (fun n => (CT * n, CT * n, 0)) := ht.pair (ht.pair (const 0))
  refine (snd.comp (hiter.comp hstart)).congr (fun n => ?_)
  dsimp
  rw [sketchSearch_iterate]
  apply min_eq_right
  exact Nat.find_min' (KSParams.exists_sq_ge CT n) (Nat.le_self_pow two_ne_zero _)

theorem pc_sketchDim (CT : ℕ) : PolyComputable unaryCodec unaryCodec (KSParams.sketchDim CT) :=
  (pc_unaryMul.comp ((pc_sketchKT CT).pair (pc_sketchKT CT))).congr
    (fun n => (pow_two (KSParams.kT CT n)).symm)

private def sketchCoefficient (s : ℚ) (b : Bool) : ℚ := bif b then s else -s

/-- The sketch coefficient matrix with the product column indices of `signSketchCLM`. -/
def sketchRat (CT n : ℕ) (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool) :
    Matrix (Fin (KSParams.sketchDim CT n)) (Fin n × Fin n) ℚ :=
  fun k ij => sketchCoefficient (1 / (KSParams.kT CT n : ℚ)) (T k ij.1 ij.2)

/-- The same matrix with its columns in row-major order. -/
def sketchFlatRat (CT n : ℕ) (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool) :
    Matrix (Fin (KSParams.sketchDim CT n)) (Fin (n * n)) ℚ :=
  fun k j => sketchRat CT n T k (finProdFinEquiv.symm j)

theorem sketchRat_cast (CT n : ℕ) (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool) :
    (sketchRat CT n T).map ((↑) : ℚ → ℝ) = KSGlue.signSketchMatrix T := by
  have hroot : Real.sqrt (KSParams.sketchDim CT n : ℝ) = (KSParams.kT CT n : ℝ) := by
    rw [KSParams.sketchDim, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  ext k ij
  simp only [Matrix.map_apply, sketchRat, KSGlue.signSketchMatrix, hroot]
  cases T k ij.1 ij.2 <;>
    simp [sketchCoefficient, KSMain.sign, div_eq_mul_inv]

theorem signSketchCLM_sketchRat (CT n : ℕ)
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool) :
    KSGlue.signSketchCLM T =
      ((sketchRat CT n T).map ((↑) : ℚ → ℝ)).toEuclideanLin.toContinuousLinearMap := by
  rw [sketchRat_cast]
  rfl

theorem signSketchCLM_adjoint_sketchRat (CT n : ℕ)
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool) :
    (KSGlue.signSketchCLM T).adjoint =
      ((sketchRat CT n T).transpose.map ((↑) : ℚ → ℝ)).toEuclideanLin.toContinuousLinearMap := by
  rw [signSketchCLM_sketchRat CT n T, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have he : ((sketchRat CT n T).map ((↑) : ℚ → ℝ)).conjTranspose =
      (sketchRat CT n T).transpose.map ((↑) : ℚ → ℝ) := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply]
  rw [he]

theorem signSketchCLM_adjoint_apply (CT n : ℕ)
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool)
    (z : EuclideanSpace ℝ (Fin (KSParams.sketchDim CT n))) (ij : Fin n × Fin n) :
    (KSGlue.signSketchCLM T).adjoint z ij = ∑ k, (sketchRat CT n T k ij : ℝ) * z k := by
  rw [signSketchCLM_adjoint_sketchRat CT n T]
  rfl

private def readSketchRow (c : ℕ) (s : ℚ) (l : List Bool) : List ℚ :=
  (chunks 1 c l).map (fun b => sketchCoefficient s (b.headD false))

private theorem pc_readSketchRow :
    PolyComputable ((unaryCodec.prod ratCodec).prod Codec.bits) runVecCodec
      (fun x => readSketchRow x.1.1 x.1.2 x.2) := by
  let src := (unaryCodec.prod ratCodec).prod Codec.bits
  have hchunks : PolyComputable src (Codec.list Codec.bits) (fun x => chunks 1 x.1.1 x.2) :=
    pc_chunks.comp ((const 1).pair ((fst.comp fst).pair snd))
  have hc : PolyComputable (ratCodec.prod Codec.bits) ratCodec
      (fun x => sketchCoefficient x.1 (x.2.headD false)) :=
    cond ((bits_headD false).comp snd) fst (pc_runNeg.comp fst)
  exact (pc_map (g := fun s b => sketchCoefficient s (b.headD false)) hc).comp
    ((snd.comp fst).pair hchunks)

/-- Read the canonical sketch tape as a rectangular rational matrix. -/
def runtimeSketchRat (CT n : ℕ) (w : List Bool) : List (List ℚ) :=
  let c := n * n
  let s := 1 / (KSParams.kT CT n : ℚ)
  (chunks c (KSParams.sketchDim CT n) w).map (readSketchRow c s)

theorem pc_runtimeSketchRat (CT : ℕ) :
    PolyComputable (unaryCodec.prod Codec.bits) runGridCodec (fun x => runtimeSketchRat CT x.1 x.2) := by
  let src := unaryCodec.prod Codec.bits
  have hn : PolyComputable src unaryCodec Prod.fst := fst
  have hc := pc_unaryMul.comp (hn.pair hn)
  have hm := (pc_sketchDim CT).comp hn
  have hkt := pc_runNatRat.comp ((pc_unaryToNat.comp (pc_sketchKT CT)).comp hn)
  have hs := ratArithContract.div.comp ((const 1).pair hkt)
  have hchunks := pc_chunks.comp (hc.pair (hm.pair (snd (cα := unaryCodec))))
  exact (pc_map (g := fun p row => readSketchRow p.1 p.2 row) pc_readSketchRow).comp
    ((hc.pair hs).pair hchunks)

private theorem chunks_as_ofFn (c m : ℕ) (w : List Bool) :
    chunks c m w = List.ofFn (fun k : Fin m => takeList c (w.drop (k.val * c))) := by
  apply List.ext_getElem (by simp)
  intro k hk hr
  rw [chunks_getElem c m w k hk, List.getElem_ofFn]

private theorem chunks_product_ofFn {m c : ℕ} (f : Fin (m * c) → Bool) :
    chunks c m (List.ofFn f) =
      List.ofFn (fun k : Fin m => List.ofFn (fun i : Fin c => f (finProdFinEquiv (k, i)))) := by
  rw [chunks_as_ofFn]
  apply congrArg List.ofFn
  funext k
  unfold takeList
  apply congrArg List.ofFn
  funext i
  simp only [takeBlock, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have he : k.val * c + i.val = (finProdFinEquiv (k, i)).val := by
    simp [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
  rw [he]
  exact a24GetD_ofFn f (finProdFinEquiv (k, i)) false

private theorem readSketchRow_ofFn {c : ℕ} (s : ℚ) (f : Fin c → Bool) :
    readSketchRow c s (List.ofFn f) = List.ofFn (fun i => sketchCoefficient s (f i)) := by
  rw [readSketchRow, chunks_as_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have hsingle (w : List Bool) : (takeList 1 w).headD false = w.headD false :=
    congrArg (fun l => l.headD false) (takeList_succ 0 w)
  simp only [Function.comp_apply, Nat.mul_one, hsingle]
  congr 1
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
  exact a24GetD_ofFn f i false

private theorem sketchEquiv_apply_flat {m n : ℕ} (T : Fin m → Fin n → Fin n → Bool)
    (k : Fin m) (j : Fin (n * n)) :
    sketchEquiv m n T (finProdFinEquiv (k, j)) =
      T k (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 := by
  simp [sketchEquiv]

theorem runtimeSketchRat_ofFn (CT n : ℕ) (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool) :
    runtimeSketchRat CT n (encSketch T) =
      List.ofFn (fun k => List.ofFn (sketchFlatRat CT n T k)) := by
  change (chunks (n * n) (KSParams.sketchDim CT n)
      (List.ofFn (sketchEquiv (KSParams.sketchDim CT n) n T))).map
        (readSketchRow (n * n) (1 / (KSParams.kT CT n : ℚ))) = _
  rw [chunks_product_ofFn (sketchEquiv (KSParams.sketchDim CT n) n T), List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  simp only [Function.comp_apply, readSketchRow_ofFn]
  apply congrArg List.ofFn
  funext j
  rw [sketchEquiv_apply_flat]
  rfl

/-- Read the transpose with row-major flattened matrix coordinates as rows. -/
def runtimeSketchRatTranspose (CT n : ℕ) (w : List Bool) : List (List ℚ) :=
  let M := runtimeSketchRat CT n w
  rectTabulate (n * n) (KSParams.sketchDim CT n) (fun i j => runtimeQuadEntry M j i)

theorem pc_runtimeSketchRatTranspose (CT : ℕ) :
    PolyComputable (unaryCodec.prod Codec.bits) runGridCodec
      (fun x => runtimeSketchRatTranspose CT x.1 x.2) := by
  let src := unaryCodec.prod Codec.bits
  have hn : PolyComputable src unaryCodec Prod.fst := fst
  have hc := pc_unaryMul.comp (hn.pair hn)
  have hm := (pc_sketchDim CT).comp hn
  have hentry : PolyComputable (runGridCodec.prod (Codec.nat.prod Codec.nat)) ratCodec
      (fun x => runtimeQuadEntry x.1 x.2.2 x.2.1) :=
    pc_runtimeQuadEntry.comp (fst.pair ((snd.comp snd).pair (fst.comp snd)))
  exact (pc_rectTabulate (f := fun M i j => runtimeQuadEntry M j i) hentry).comp
    ((pc_runtimeSketchRat CT).pair (hc.pair hm))

theorem runtimeSketchRatTranspose_ofFn (CT n : ℕ)
    (T : Fin (KSParams.sketchDim CT n) → Fin n → Fin n → Bool) :
    runtimeSketchRatTranspose CT n (encSketch T) =
      List.ofFn (fun i => List.ofFn ((sketchFlatRat CT n T).transpose i)) := by
  rw [runtimeSketchRatTranspose, runtimeSketchRat_ofFn, rectTabulate_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext k
  unfold runtimeQuadEntry
  rw [a24GetD_ofFn, a24GetD_ofFn]
  rfl

end PurePrivacy1694.KST81
