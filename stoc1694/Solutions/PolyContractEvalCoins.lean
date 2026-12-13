import Solutions.KSTheorem81
import Solutions.PolyEvalCoinCost
import Solutions.PolyEvalUnary
import Solutions.PolyListOps

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PurePrivacy1694.PolyEval

open KSA37 KST81 PolyComputable PolyRational Polynomial

/-- A size-dependent precision can be produced in unary from the unary graph size. -/
def UnaryCost (k : ℕ → ℕ) : Prop :=
  ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n, f (unary n) = unary (k n)

theorem poly_unaryCost {k : ℕ → ℕ} (hk : UnaryCost k) :
    PolyComputable Codec.bits Codec.bits (fun w => unary (k w.length)) := by
  obtain ⟨f, hf, he⟩ := hk
  have h : PolyBit (fun w => unary w.length) :=
    (PolyBit.unaryAppend PolyBit.id (PolyBit.const [])).congr fun w => by simp [unary]
  exact ⟨fun w => f (unary w.length), hf.comp h, fun w => he w.length⟩

private abbrev fillCodec := Codec.bits.prod Codec.bits

private def fillStep (s : List Bool × List Bool) : List Bool × List Bool :=
  bif s.1.isEmpty then s else (s.1.tail, false :: s.2)

private theorem poly_fillStep : PolyComputable fillCodec fillCodec fillStep :=
  cond (bits_isEmpty.comp fst) id
    ((bits_tail.comp fst).pair ((bits_consConst false).comp snd))

private theorem fillStep_length (s : List Bool × List Bool) :
    (fillCodec.encode (fillStep s)).length ≤ (fillCodec.encode s).length := by
  rcases s with ⟨_ | ⟨x, xs⟩, w⟩
  · exact le_rfl
  · simp only [fillCodec, fillStep, List.isEmpty_cons, cond_false, List.tail_cons,
      Codec.prod_encode_length, Codec.bits_encode, List.length_cons]
    omega

private theorem fillStep_iterate (w v : List Bool) :
    fillStep^[w.length] (w, v) = ([], List.replicate w.length false ++ v) := by
  induction w generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [fillStep, List.isEmpty_cons, cond_false, List.tail_cons, ih]
    simp [List.replicate_succ', List.append_assoc]

private theorem poly_zeros : PolyComputable Codec.bits Codec.bits
    (fun w => List.replicate w.length false) := by
  have h : PolyComputable fillCodec fillCodec
      (fun s => ([], List.replicate s.1.length false ++ s.2)) :=
    poly_fillStep.iterate_fixed_of_le X fillStep_length (fun s => by
      refine ⟨s.1.length, ?_, fillStep_iterate s.1 s.2, rfl⟩
      simp only [eval_X, fillCodec, Codec.prod_encode_length, Codec.bits_encode]
      omega)
  exact (snd.comp (h.comp (id.pair (const [])))).congr fun w => List.append_nil _

/-- The standard (8k)-bit grid word for the walk and reference rounding coins. -/
def coinGrid (k : ℕ) : List Bool := List.replicate (8 * k) false

private theorem poly_coinGrid {k : ℕ → ℕ} (hk : UnaryCost k) :
    PolyComputable Codec.bits Codec.bits (fun w => coinGrid (k w.length)) :=
  (poly_zeros.comp ((poly_precisionWord 8 0).comp (poly_unaryCost hk))).congr
    fun w => by simp [coinGrid, unary]

/-- Exact rational value of a numerator on a dyadic grid. -/
def dyadicRat (b a : ℕ) : ℚ := (a : ℚ) / (2 : ℚ) ^ b

theorem dyadicRat_cast {b a : ℕ} (ha : a ≤ 2 ^ b) :
    (dyadicRat b a : ℝ) = dyadicProb b a := by
  simp [dyadicRat, dyadicProb, min_eq_left ha]

/-- Compute the exact rational coin value with the dyadic exponent supplied in unary. -/
theorem poly_dyadicRat :
    PolyComputable (Codec.bits.prod Codec.nat) citedCodec
      (fun p : List Bool × ℕ => dyadicRat p.1.length p.2) :=
  poly_rat_div.comp ((poly_natRat.comp snd).pair (poly_twoPowUnary.comp fst))

private theorem poly_dyadicFrom {α : Type*} {c : Codec α} {w : α → List Bool} {a : α → ℕ}
    (hw : PolyComputable c Codec.bits w) (ha : PolyComputable c Codec.nat a) :
    PolyComputable c citedCodec (fun x => dyadicRat (w x).length (a x)) := by
  obtain ⟨W, hW, eW⟩ := hw
  obtain ⟨A, hA, eA⟩ := ha
  obtain ⟨D, hD, eD⟩ := poly_dyadicRat
  refine ⟨fun s => D (bitPair (W s) (A s)), PolyBit.comp hD (PolyBit.pair hW hA), ?_⟩
  intro x
  change D (bitPair (W (c.encode x)) (A (c.encode x))) =
    citedCodec.encode (dyadicRat (w x).length (a x))
  rw [eW, eA]
  exact eD (w x, a x)

/-- The rational restriction of the real walk acceptance evaluator. -/
def acceptanceQ (k : ℕ) (L L' : ℚ) : ℚ :=
  dyadicRat (8 * k) (acceptanceNum (coinGrid k) L L')

/-- The rational rounding evaluator applied to a single encoded coordinate. -/
def roundingCoordQ (k n : ℕ) (M x : ℚ) : ℚ :=
  dyadicRat (8 * k) (roundingNum (coinGrid k) n M x)

/-- The rational restriction of either real rounding evaluator. -/
def roundingQ {n : ℕ} (k : ℕ) (M : ℚ) (y : Fin n → ℚ) (i : Fin n) : ℚ :=
  roundingCoordQ k n M (y i)

private theorem acceptanceNum_le (k : ℕ) (L L' : ℚ) :
    acceptanceNum (coinGrid k) L L' ≤ 2 ^ (8 * k) := by
  unfold acceptanceNum
  simpa only [coinGrid, List.length_replicate] using nearCoinNum_le (coinGrid k)
    (clippedExp ((coinGrid k).length + 1) (L' - L))

private theorem roundingNum_le (k n : ℕ) (M x : ℚ) :
    roundingNum (coinGrid k) n M x ≤ 2 ^ (8 * k) := by
  unfold roundingNum
  simpa only [coinGrid, List.length_replicate] using nearCoinNum_le (coinGrid k)
    (roundingProbability ((coinGrid k).length + 1) n M x)

theorem acceptanceQ_cast (k : ℕ) (L L' : ℚ) :
    acceptanceEval k L L' = (acceptanceQ k L L' : ℝ) := by
  calc
    _ = dyadicProb (8 * k) (acceptanceNum (coinGrid k) L L') := acceptanceEval_cast k L L'
    _ = _ := (dyadicRat_cast (acceptanceNum_le k L L')).symm

theorem roundingQ_cast {n : ℕ} (k : ℕ) (M : ℚ) (y : Fin n → ℚ) (i : Fin n) :
    roundingEval k M (ratPoint y) i = (roundingQ k M y i : ℝ) := by
  calc
    _ = dyadicProb (8 * k) (roundingNum (coinGrid k) n M (y i)) :=
      roundingEval_cast k M (y i) (ratPoint y) i rfl
    _ = _ := (dyadicRat_cast (roundingNum_le k n M (y i))).symm

private theorem dyadic_gridSize {k a : ℕ} (ha : a ≤ KSFinite.gridSize k) :
    dyadicProb (8 * k) a = (a : ℝ) / KSFinite.gridSize k := by
  simp [dyadicProb, KSFinite.gridSize, min_eq_left ha]

/-- The total acceptance extension has the acceptance field of `A37Finite.DyadicData`. -/
theorem acceptanceEval_dyadic (k : ℕ) (L L' : ℝ) :
    ∃ a : ℕ, a ≤ KSFinite.gridSize k ∧
      acceptanceEval k L L' = (a : ℝ) / KSFinite.gridSize k := by
  classical
  have fallback (u v : ℝ) : ∃ a : ℕ, a ≤ KSFinite.gridSize k ∧
      accEvalDyadic k u v = (a : ℝ) / KSFinite.gridSize k :=
    ⟨_, min_le_right _ _, rfl⟩
  by_cases h : ∃ q : ℚ, (q : ℝ) = L
  · obtain ⟨q, rfl⟩ := h
    by_cases h' : ∃ r : ℚ, (r : ℝ) = L'
    · obtain ⟨r, rfl⟩ := h'
      rw [acceptanceEval_cast]
      exact ⟨_, acceptanceNum_le k q r, dyadic_gridSize (acceptanceNum_le k q r)⟩
    · rw [acceptanceEval, accExtension, rationalExtension_cast, rationalExtension, dif_neg h']
      exact fallback q L'
  · simpa only [acceptanceEval, accExtension, rationalExtension, dif_neg h] using fallback L L'

/-- Either total rounding extension has its rounding field of `A37Finite.DyadicData`. -/
theorem roundingEval_dyadic {n : ℕ} (k : ℕ) (M : ℚ) (y : Cited.E n) (i : Fin n) :
    ∃ a : ℕ, a ≤ KSFinite.gridSize k ∧
      roundingEval k M y i = (a : ℝ) / KSFinite.gridSize k := by
  classical
  by_cases h : ∃ q : ℚ, (q : ℝ) = y i
  · obtain ⟨q, hq⟩ := h
    rw [roundingEval_cast k M q y i hq]
    exact ⟨_, roundingNum_le k n M q, dyadic_gridSize (roundingNum_le k n M q)⟩
  · simp only [roundingEval, roundingExtension, rationalExtension, dif_neg h]
    exact ⟨_, min_le_right _ _, rfl⟩

private theorem citedEncode (q : ℚ) : citedCodec.encode q = Cited.encRat q := rfl

private abbrev acceptQCodec := Codec.bits.prod (citedCodec.prod citedCodec)

private theorem poly_acceptanceQ (k : ℕ → ℕ) (hk : UnaryCost k) :
    PolyComputable acceptQCodec citedCodec
      (fun p : List Bool × ℚ × ℚ => acceptanceQ (k p.1.length) p.2.1 p.2.2) := by
  have w : PolyComputable acceptQCodec Codec.bits (fun p => coinGrid (k p.1.length)) :=
    (poly_coinGrid hk).comp fst
  have inputs : PolyComputable acceptQCodec (citedCodec.prod citedCodec) Prod.snd := snd
  have a := poly_acceptanceNum.comp (w.pair inputs)
  exact (poly_dyadicFrom w a).congr fun p => by simp [acceptanceQ, coinGrid]

/-- Acceptance at the exact encoding of `RatEvaluators.Computable.accEval`. -/
theorem poly_acceptanceQ_field (k : ℕ → ℕ) (hk : UnaryCost k) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (L L' : ℚ),
      f (bitPair (unary n) (bitPair (Cited.encRat L) (Cited.encRat L'))) =
        Cited.encRat (acceptanceQ (k n) L L') := by
  obtain ⟨f, hf, he⟩ := poly_acceptanceQ k hk
  exact ⟨f, hf, fun n L L' => by simpa [unary, citedEncode] using he (unary n, L, L')⟩

private abbrev roundingQVecCodec := Codec.list citedCodec
private abbrev roundingQCodec := Codec.bits.prod (roundingQVecCodec.prod Codec.nat)

private theorem poly_roundingQ (k : ℕ → ℕ) (hk : UnaryCost k) (M : ℚ) :
    PolyComputable roundingQCodec citedCodec (fun p : List Bool × List ℚ × ℕ =>
      roundingCoordQ (k p.1.length) p.1.length M (p.2.1[p.2.2]?.getD 0)) := by
  have w : PolyComputable roundingQCodec Codec.bits (fun p => coinGrid (k p.1.length)) :=
    (poly_coinGrid hk).comp fst
  have n : PolyComputable roundingQCodec Codec.nat (fun p => p.1.length) :=
    poly_unaryLength.comp fst
  have x : PolyComputable roundingQCodec citedCodec (fun p => p.2.1[p.2.2]?.getD 0) :=
    (list_getD 0).comp snd
  have a := poly_roundingNum.comp (w.pair (n.pair ((const M).pair x)))
  exact (poly_dyadicFrom w a).congr fun p => by simp [roundingCoordQ, coinGrid]

/-- Rounding at the exact encoding of either rounding field of `RatEvaluators.Computable`. -/
theorem poly_roundingQ_field (k : ℕ → ℕ) (hk : UnaryCost k) (M : ℚ) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (y : Fin n → ℚ) (i : Fin n),
      f (bitPair (unary n) (bitPair (encQVec y) (Codec.nat.encode i))) =
        Cited.encRat (roundingQ (k n) M y i) := by
  obtain ⟨f, hf, he⟩ := poly_roundingQ k hk M
  refine ⟨f, hf, fun n y i => ?_⟩
  have hi : i.val < (List.ofFn y).length := by simpa using i.isLt
  have hget : ((List.ofFn y)[i.val]?).getD 0 = y i := by
    rw [List.getElem?_eq_getElem hi]
    simp [List.getElem_ofFn]
  have hvec : roundingQVecCodec.encode (List.ofFn y) = encQVec y :=
    listEncode_eq_encList citedCodec (List.ofFn y)
  simpa only [roundingQCodec, Codec.prod_encode, Codec.bits_encode, hvec, unary,
    List.length_replicate, roundingQ, hget, citedEncode] using he (unary n, List.ofFn y, i.val)

end PurePrivacy1694.PolyEval
