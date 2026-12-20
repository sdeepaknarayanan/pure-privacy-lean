import Solutions.KSA28LiftGeometry
import Solutions.KSA27MatrixLayout
import Solutions.KSA26AnchorCost
import Solutions.KSRunAssembly
import Solutions.KSSketchRational

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A28

open KSA37 PolyComputable
open scoped BigOperators

variable {d γ ε : ℝ} (pub : A37Public d γ ε)

def cacheName {n : ℕ} (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) (g : Fin n → ℤ) :
    List Bool :=
  bitPair (KSMain.encodeGraph G) (bitPair (encSketch T) (encZVec g))

def cacheOrder (w : List Bool) : ℕ := leadingOnes (bitFst w)

def cacheSketch (w : List Bool) : List Bool := bitFst (bitSnd w)

def cacheKey (w : List Bool) : List ℚ := runVecCodec.decode (bitSnd (bitSnd w))

theorem pc_cacheOrder : PolyComputable Codec.bits unaryCodec cacheOrder :=
  pc_runGraphN.comp (pc_runBits PolyBit.fst)

theorem pc_cacheSketch : PolyComputable Codec.bits Codec.bits cacheSketch :=
  (pc_runBits PolyBit.fst).comp (pc_runBits PolyBit.snd)

theorem pc_cacheKey : PolyComputable Codec.bits runVecCodec cacheKey :=
  pc_runVecDecode.comp ((pc_runBits PolyBit.snd).comp (pc_runBits PolyBit.snd))

@[simp] theorem cacheOrder_name {n : ℕ} (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (g : Fin n → ℤ) : cacheOrder (cacheName pub G T g) = n := by
  simp [cacheOrder, cacheName, runGraphN_encode]

@[simp] theorem cacheSketch_name {n : ℕ} (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (g : Fin n → ℤ) : cacheSketch (cacheName pub G T g) = encSketch T := by
  simp [cacheSketch, cacheName]

@[simp] theorem cacheKey_name {n : ℕ} (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (g : Fin n → ℤ) : cacheKey (cacheName pub G T g) = List.ofFn (fun i => (g i : ℚ)) := by
  simp only [cacheKey, cacheName, bitSnd_bitPair]
  rw [← runVecCodec_ofFn_int, Codec.decode_encode]

def cacheCertificate (f : List Bool → List Bool) (w : List Bool) : List (List ℚ) :=
  A24.readGrid (f (bitFst w))

theorem pc_cacheCertificate {f : List Bool → List Bool} (hf : PolyBit f) :
    PolyComputable Codec.bits A27.grid (cacheCertificate f) :=
  A24.pc_readGrid.comp ((pc_runBits hf).comp (pc_runBits PolyBit.fst))

def cacheXbar (f : List Bool → List Bool) (w : List Bool) : List (List ℚ) :=
  A24.readGrid (bitSnd (bitSnd (f (bitFst w))))

theorem pc_cacheXbar {f : List Bool → List Bool} (hf : PolyBit f) :
    PolyComputable Codec.bits A27.grid (cacheXbar f) :=
  A24.pc_readGrid.comp ((pc_runBits PolyBit.snd).comp ((pc_runBits PolyBit.snd).comp
    ((pc_runBits hf).comp (pc_runBits PolyBit.fst))))

def cacheY (w : List Bool) : List ℚ :=
  runVecScale (mesh pub (cacheOrder w)) (cacheKey w)

theorem pc_cacheY : PolyComputable Codec.bits A27.vec (cacheY pub) :=
  pc_runVecScale.comp (((pc_runMesh pub).comp pc_cacheOrder).pair pc_cacheKey)

abbrev gridPointQ {n : ℕ} (g : Fin n → ℤ) : Fin n → ℚ :=
  fun i => mesh pub n * (g i : ℚ)

@[simp] theorem cacheY_name {n : ℕ} (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (g : Fin n → ℤ) : cacheY pub (cacheName pub G T g) = List.ofFn (gridPointQ pub g) := by
  simp [cacheY]

theorem ratPoint_gridPointQ (a24 : A24Outputs) (a28 : A28Outputs pub) {n : ℕ} (g : Fin n → ℤ) :
    ratPoint (gridPointQ pub g) = (rawInputs pub a24 a28 n).gridPoint g := by
  ext i
  change ((mesh pub n * (g i : ℚ) : ℚ) : ℝ) = (mesh pub n : ℝ) * (g i : ℝ)
  push_cast
  rfl

def cacheKeyOK (w : List Bool) : Bool :=
  runKeyInBox (gridBound pub (cacheOrder w)) (cacheKey w)

theorem pc_cacheKeyOK : PolyComputable Codec.bits Codec.bool (cacheKeyOK pub) :=
  pc_runKeyInBox.comp (((pc_runGridBound pub).comp pc_cacheOrder).pair pc_cacheKey)

theorem cacheKeyOK_name {n : ℕ} (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
    (g : Fin n → ℤ) : cacheKeyOK pub (cacheName pub G T g) = true ↔ g ∈ keyBoxAt pub n := by
  simpa only [cacheKeyOK, cacheOrder_name, cacheKey_name] using runKeyInBox_ofFn pub g

def centerRat {n : ℕ} (T : SignSketch pub.prm.CT n) (q : Fin n → ℚ) :
    Fin (KSParams.sketchDim pub.prm.CT n) → ℚ :=
  fun k => ∑ i : Fin n × Fin n, sketchRat pub.prm.CT n T k i * (q i.1 * q i.2)

theorem centerRat_cast {n : ℕ} (T : SignSketch pub.prm.CT n) (q : Fin n → ℚ) :
    KSLogInt.zCenter (centerRat pub T q) =
      KSGlue.signSketchCLM T (KS1694RIP.flat (KS1694RIP.projector (KSLocal.ratVec q))) := by
  rw [signSketchCLM_sketchRat]
  ext k
  change (centerRat pub T q k : ℝ) =
    ∑ i : Fin n × Fin n, (sketchRat pub.prm.CT n T k i : ℝ) * ((q i.1 : ℝ) * (q i.2 : ℝ))
  simp [centerRat]

def anchorOuter (n : ℕ) (q : List ℚ) : List (List ℚ) :=
  A24.rectTabulate n n (fun i j => A27.getRat q i * A27.getRat q j)

theorem pc_anchorOuter :
    PolyComputable (unaryCodec.prod A27.vec) A27.grid (fun x => anchorOuter x.1 x.2) := by
  have he : PolyComputable (A27.vec.prod (Codec.nat.prod Codec.nat)) ratCodec
      (fun x => A27.getRat x.1 x.2.1 * A27.getRat x.1 x.2.2) :=
    ratArithContract.mul.comp ((A27.pc_getRat.comp (fst.pair (fst.comp snd))).pair
      (A27.pc_getRat.comp (fst.pair (snd.comp snd))))
  exact (A24.pc_rectTabulate (c := A27.vec) (cb := ratCodec)
    (f := fun q i j => A27.getRat q i * A27.getRat q j) he).comp (snd.pair (fst.pair fst))

theorem anchorOuter_ofFn {n : ℕ} (q : Fin n → ℚ) :
    anchorOuter n (List.ofFn q) = List.ofFn (fun i => List.ofFn (fun j => q i * q j)) := by
  simp only [anchorOuter, A24.rectTabulate_ofFn, A27.getRat_ofFn]

def runtimeCenter (n : ℕ) (T : List Bool) (q : List ℚ) : List ℚ :=
  A27.matVec (runtimeSketchRat pub.prm.CT n T) (A27.flattenGrid n (anchorOuter n q))

theorem pc_runtimeCenter :
    PolyComputable (unaryCodec.prod (Codec.bits.prod A27.vec)) A27.vec
      (fun x => runtimeCenter pub x.1 x.2.1 x.2.2) := by
  let c := unaryCodec.prod (Codec.bits.prod A27.vec)
  have hn : PolyComputable c unaryCodec Prod.fst := fst
  have ht : PolyComputable c Codec.bits (fun x => x.2.1) := fst.comp snd
  have hq : PolyComputable c A27.vec (fun x => x.2.2) := snd.comp snd
  exact A27.pc_matVec.comp (((pc_runtimeSketchRat pub.prm.CT).comp (hn.pair ht)).pair
    (A27.pc_flattenGrid.comp (hn.pair (pc_anchorOuter.comp (hn.pair hq)))))

theorem runtimeCenter_ofFn {n : ℕ} (T : SignSketch pub.prm.CT n) (q : Fin n → ℚ) :
    runtimeCenter pub n (encSketch T) (List.ofFn q) = List.ofFn (centerRat pub T q) := by
  let X : Matrix (Fin n) (Fin n) ℚ := fun i j => q i * q j
  rw [runtimeCenter, runtimeSketchRat_ofFn, anchorOuter_ofFn, A27.flattenGrid_ofFn X]
  rw [A27.matVec_ofFn (sketchFlatRat pub.prm.CT n T)]
  apply congrArg List.ofFn
  funext k
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun j => rfl)

def cacheLiftDim (B : ℕ) (w : List Bool) : ℕ :=
  KSParams.sketchDim pub.prm.CT (cacheOrder w) + liftDim pub B (cacheOrder w)

theorem pc_cacheLiftDim (B : ℕ) : PolyComputable Codec.bits unaryCodec (cacheLiftDim pub B) :=
  (pc_unaryAdd.comp ((pc_sketchDim pub.prm.CT).pair (pc_liftDim pub B))).comp pc_cacheOrder

def volumeAccuracy : ℕ := ⌈32 / liftAccuracy pub⌉₊

theorem volumeAccuracy_pos : 1 ≤ volumeAccuracy pub := by
  have h : 0 < (32 : ℚ) / liftAccuracy pub := div_pos (by norm_num) (liftAccuracy_pos pub)
  exact Nat.ceil_pos.mpr h

theorem volumeAccuracy_error :
    1 / (volumeAccuracy pub : ℝ) ≤ (liftAccuracy pub : ℝ) / 32 := by
  have hζ := liftAccuracy_pos pub
  have hV : (0 : ℚ) < volumeAccuracy pub := by exact_mod_cast volumeAccuracy_pos pub
  have h := Nat.le_ceil (32 / liftAccuracy pub)
  rw [div_le_iff₀ hζ] at h
  have e : (1 : ℚ) / (volumeAccuracy pub : ℚ) ≤ liftAccuracy pub / 32 := by
    rw [div_le_div_iff₀ hV (by norm_num)]
    simpa [volumeAccuracy, mul_comm] using h
  have er : ((1 / (volumeAccuracy pub : ℚ) : ℚ) : ℝ) ≤
      ((liftAccuracy pub / 32 : ℚ) : ℝ) := Rat.cast_le.mpr e
  push_cast at er
  exact er

def cacheVolumeQuery (B : ℕ) (w : List Bool) : List Bool :=
  Cited.volQuery (cacheLiftDim pub B w) (liftRadius pub) w (volumeAccuracy pub) (1 / 32)

theorem pc_cacheVolumeQuery (B : ℕ) : PolyComputable Codec.bits Codec.bits (cacheVolumeQuery pub B) := by
  obtain ⟨N, hN, eN⟩ := pc_cacheLiftDim pub B
  let radius := Cited.encRat (liftRadius pub)
  let accuracy := bitPair (unary (volumeAccuracy pub)) (Cited.encRat (1 / 32))
  refine ⟨fun w => bitPair (bitPair (N w) (bitPair radius w)) accuracy,
    PolyBit.pair (PolyBit.pair hN (PolyBit.pair (PolyBit.const radius) PolyBit.id))
      (PolyBit.const accuracy), ?_⟩
  intro w
  have h : N w = unary (cacheLiftDim pub B w) := eN w
  change bitPair (bitPair (N w) (bitPair radius w)) accuracy = cacheVolumeQuery pub B w
  rw [h]
  rfl

end PurePrivacy1694.KST81.A28
