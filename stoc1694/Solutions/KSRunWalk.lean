import Solutions.KSRunTape
import Solutions.PolyEliminationBackSub
import Solutions.PolyEliminationBounds
import Solutions.PolyListOps
import Solutions.PolyRationalEncoding

set_option autoImplicit false

namespace PurePrivacy1694.KST81

open Polynomial KSA37
noncomputable section

/-- The encoded cache stores one tape block for each previously queried key. -/
abbrev RunMemo := List (List Bool × List Bool)

def runMemoCodec : Codec RunMemo := Codec.list (Codec.bits.prod Codec.bits)

/-- The current point, memo table and unused tape, with immutable input and block size. -/
abbrev RunWalkState := List Bool × ℕ × List Bool × RunMemo × List Bool

def runWalkCodec : Codec RunWalkState :=
  Codec.bits.prod (unaryCodec.prod (Codec.bits.prod (runMemoCodec.prod Codec.bits)))

/-- The one-step operations on encoded values. -/
structure RunWalkOps where
  read : List Bool × List Bool → Bool × List Bool × ℕ × List Bool
  add : List Bool × List Bool → List Bool
  inBall : List Bool × List Bool → Bool
  key : List Bool × List Bool → List Bool
  inBox : List Bool × List Bool → Bool
  field : List Bool × List Bool × List Bool → List Bool
  accept : List Bool × List Bool × List Bool × ℕ → Bool

abbrev RunStepInput := Bool × List Bool × ℕ × List Bool

def runStepInputCodec : Codec RunStepInput :=
  Codec.bool.prod (Codec.bits.prod (Codec.nat.prod Codec.bits))

structure RunWalkOps.Computable (op : RunWalkOps) : Prop where
  read : PolyComputable (Codec.bits.prod Codec.bits) runStepInputCodec op.read
  add : PolyComputable (Codec.bits.prod Codec.bits) Codec.bits op.add
  inBall : PolyComputable (Codec.bits.prod Codec.bits) Codec.bool op.inBall
  key : PolyComputable (Codec.bits.prod Codec.bits) Codec.bits op.key
  inBox : PolyComputable (Codec.bits.prod Codec.bits) Codec.bool op.inBox
  field : PolyComputable (Codec.bits.prod (Codec.bits.prod Codec.bits)) Codec.bits op.field
  accept : PolyComputable (Codec.bits.prod (Codec.bits.prod (Codec.bits.prod Codec.nat)))
    Codec.bool op.accept

/-- Read the scaled field at one point, querying and updating the memo table on the key cube. -/
def runFieldQuery (op : RunWalkOps) (z : List Bool × ℕ × List Bool × RunMemo × List Bool) :
    List Bool × RunMemo × List Bool :=
  let g := op.key (z.1, z.2.2.1)
  bif op.inBox (z.1, g) then
    let q := cacheQuery z.2.1 z.2.2.2.1 g z.2.2.2.2
    (op.field (z.1, g, q.1), q.2)
  else (Cited.encRat 0, z.2.2.2)

theorem pc_runFieldQuery {op : RunWalkOps} (hp : op.Computable) :
    PolyComputable runWalkCodec (Codec.bits.prod (runMemoCodec.prod Codec.bits))
      (runFieldQuery op) := by
  let e := PolyComputable.fst (cα := Codec.bits) (cβ := unaryCodec.prod
    (Codec.bits.prod (runMemoCodec.prod Codec.bits)))
  have hm : PolyComputable runWalkCodec unaryCodec (fun z => z.2.1) :=
    PolyComputable.fst.comp PolyComputable.snd
  have hy : PolyComputable runWalkCodec Codec.bits (fun z => z.2.2.1) :=
    PolyComputable.fst.comp (PolyComputable.snd.comp PolyComputable.snd)
  have ht : PolyComputable runWalkCodec (runMemoCodec.prod Codec.bits) (fun z => z.2.2.2) :=
    PolyComputable.snd.comp (PolyComputable.snd.comp PolyComputable.snd)
  have hg := hp.key.comp (e.pair hy)
  have hq := (pc_cacheQuery (cK := Codec.bits)).comp
    (hm.pair ((PolyComputable.fst.comp ht).pair (hg.pair (PolyComputable.snd.comp ht))))
  exact (PolyComputable.cond (hp.inBox.comp (e.pair hg))
    ((hp.field.comp (e.pair (hg.pair (PolyComputable.fst.comp hq)))).pair
      (PolyComputable.snd.comp hq)) ((PolyComputable.const (Cited.encRat 0)).pair ht)).congr
    (fun _ => rfl)

/-- One cached step. The tape for the step is read before either cache query. -/
def runWalkStep (op : RunWalkOps) (s : RunWalkState) : RunWalkState :=
  let r := op.read (s.1, s.2.2.2.2)
  let y := s.2.2.1
  let z := op.add (y, r.2.1)
  let a : RunWalkState := (s.1, s.2.1, y, s.2.2.2.1, r.2.2.2)
  bif r.1 then a else
    bif op.inBall (s.1, z) then
      let v := runFieldQuery op a
      let w := runFieldQuery op (s.1, s.2.1, z, v.2)
      (s.1, s.2.1, bif op.accept (s.1, v.1, w.1, r.2.2.1) then z else y, w.2)
    else a

theorem pc_runWalkStep {op : RunWalkOps} (hp : op.Computable) :
    PolyComputable runWalkCodec runWalkCodec (runWalkStep op) := by
  have he : PolyComputable runWalkCodec Codec.bits Prod.fst := PolyComputable.fst
  have hm : PolyComputable runWalkCodec unaryCodec (fun s => s.2.1) :=
    PolyComputable.fst.comp PolyComputable.snd
  have hy : PolyComputable runWalkCodec Codec.bits (fun s => s.2.2.1) :=
    PolyComputable.fst.comp (PolyComputable.snd.comp PolyComputable.snd)
  have ht : PolyComputable runWalkCodec (runMemoCodec.prod Codec.bits) (fun s => s.2.2.2) :=
    PolyComputable.snd.comp (PolyComputable.snd.comp PolyComputable.snd)
  have hr := hp.read.comp (he.pair (PolyComputable.snd.comp ht))
  have hr' := PolyComputable.snd.comp hr
  have hr'' := PolyComputable.snd.comp hr'
  have hz := hp.add.comp (hy.pair (PolyComputable.fst.comp hr'))
  have ha := he.pair (hm.pair (hy.pair
    ((PolyComputable.fst.comp ht).pair (PolyComputable.snd.comp hr''))))
  have hv := (pc_runFieldQuery hp).comp ha
  have hw := (pc_runFieldQuery hp).comp
    (he.pair (hm.pair (hz.pair (PolyComputable.snd.comp hv))))
  have hchoose := PolyComputable.cond (hp.accept.comp (he.pair ((PolyComputable.fst.comp hv).pair
    ((PolyComputable.fst.comp hw).pair (PolyComputable.fst.comp hr''))))) hz hy
  exact (PolyComputable.cond (PolyComputable.fst.comp hr) ha
    (PolyComputable.cond (hp.inBall.comp (he.pair hz))
      (he.pair (hm.pair (hchoose.pair (PolyComputable.snd.comp hw)))) ha)).congr (fun _ => rfl)


/-- Passing an encoding on as raw bits costs no computation. -/
theorem pc_runEncode {α : Type} (c : Codec α) : PolyComputable c Codec.bits c.encode :=
  ⟨id, PolyBit.id, fun _ => rfl⟩

/-- A raw bit map viewed through the identity codec. -/
theorem pc_runBits {f : List Bool → List Bool} (hf : PolyBit f) :
    PolyComputable Codec.bits Codec.bits f :=
  ⟨f, hf, fun _ => rfl⟩

private def runBoundedStep (op : RunWalkOps) (s : ℕ × RunWalkState) : ℕ × RunWalkState :=
  let t := runWalkStep op s.2
  (s.1, bif decide ((runWalkCodec.encode t).drop s.1 = []) then t else s.2)

private theorem pc_runBoundedStep {op : RunWalkOps} (hp : op.Computable) :
    PolyComputable (unaryCodec.prod runWalkCodec) (unaryCodec.prod runWalkCodec)
      (runBoundedStep op) := by
  have ht := (pc_runWalkStep hp).comp (PolyComputable.snd (cα := unaryCodec))
  have hl := pc_drop.comp (PolyComputable.fst.pair ((pc_runEncode runWalkCodec).comp ht))
  have hcheck := (pc_eq Codec.bits).comp (hl.pair (PolyComputable.const []))
  refine (PolyComputable.fst.pair (PolyComputable.cond hcheck ht PolyComputable.snd)).congr
    (fun z => ?_)
  simp [runBoundedStep]

private theorem runBoundedStep_size (op : RunWalkOps) (s : ℕ × RunWalkState) :
    (runBoundedStep op s).1 = s.1 ∧
      (runWalkCodec.encode (runBoundedStep op s).2).length ≤
        max (runWalkCodec.encode s.2).length s.1 := by
  constructor
  · rfl
  · by_cases h : (runWalkCodec.encode (runWalkStep op s.2)).length ≤ s.1
    · simp only [runBoundedStep, List.drop_eq_nil_iff, h, decide_true, Bool.cond_true]
      exact h.trans (le_max_right _ _)
    · simp only [runBoundedStep, List.drop_eq_nil_iff, h, decide_false, Bool.cond_false]
      exact le_max_left _ _

private theorem runBoundedStep_iterate_size (op : RunWalkOps) (j : ℕ)
    (s : ℕ × RunWalkState) :
    ((runBoundedStep op)^[j] s).1 = s.1 ∧
      (runWalkCodec.encode ((runBoundedStep op)^[j] s).2).length ≤
        max (runWalkCodec.encode s.2).length s.1 := by
  induction j with
  | zero => exact ⟨rfl, le_max_left _ _⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨e, h⟩ := runBoundedStep_size op ((runBoundedStep op)^[j] s)
    rw [ih.1] at e h
    exact ⟨e, h.trans (max_le ih.2 (le_max_right _ _))⟩

/-- Binary-counter walk iteration for a trajectory within a supplied unary size bound. -/
theorem pc_runWalkIter {op : RunWalkOps} (hp : op.Computable) :
    ∃ F : ℕ × ℕ × RunWalkState → RunWalkState,
      PolyComputable (Codec.nat.prod (unaryCodec.prod runWalkCodec)) runWalkCodec F ∧
      ∀ (k B : ℕ) (s : RunWalkState), k ≤ B →
        (∀ j ≤ k, (runWalkCodec.encode ((runWalkStep op)^[j] s)).length ≤ B) →
        F (k, B, s) = (runWalkStep op)^[k] s := by
  obtain ⟨F, hF, eF⟩ := pc_natIter (pc_runBoundedStep hp) (2 * X) (fun s j => by
    obtain ⟨e, h⟩ := runBoundedStep_iterate_size op j s
    simp only [Codec.prod_encode, bitPair_length, unaryCodec_length, eval_mul, eval_ofNat,
      eval_X, e]
    exact le_trans (Nat.add_le_add_left h _) (by omega))
  refine ⟨_, PolyComputable.snd.comp hF, fun k B s hk hb => ?_⟩
  rw [eF k (B, s) (by simp [bitPair_length]; omega)]
  have ei : ∀ j ≤ k, (runBoundedStep op)^[j] (B, s) = (B, (runWalkStep op)^[j] s) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
      have h := List.drop_eq_nil_of_le (hb (j + 1) hj)
      rw [Function.iterate_succ_apply'] at h ⊢
      simp [runBoundedStep, h]
  rw [ei k le_rfl]

private theorem encZVec_injective (n : ℕ) : Function.Injective (@encZVec n) := by
  intro a b h
  have h' : List.ofFn (fun i => (a i : ℚ)) = List.ofFn (fun i => (b i : ℚ)) :=
    codec_encode_injective (Codec.list ratCodec) (by
      simpa only [encZVec, encQVec, listEncode_eq_encList,
        show ratCodec.encode = Cited.encRat from rfl] using h)
  have e : (fun i => (a i : ℚ)) = (fun i => (b i : ℚ)) := List.ofFn_injective h'
  funext i
  exact_mod_cast congrFun e i

private def encodeMemo {n m : ℕ} (L : List ((Fin n → ℤ) × (Fin m → Bool))) : RunMemo :=
  L.map fun p => (encZVec p.1, List.ofFn p.2)

private theorem lookup_encodeMemo {n m : ℕ} (g : Fin n → ℤ)
    (L : List ((Fin n → ℤ) × (Fin m → Bool))) :
    LazyCache.memoLookup (encodeMemo L) (encZVec g) =
      (LazyCache.memoLookup L g).map List.ofFn := by
  classical
  induction L with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨k, w⟩
    simp only [encodeMemo, List.map_cons, LazyCache.memoLookup] at *
    by_cases h : g = k
    · simp [h]
    · have h' : encZVec g ≠ encZVec k := fun hk => h (encZVec_injective n hk)
      simp [h, h', ih]

private theorem lookup_runMemoList {n m : ℕ} (g : Fin n → ℤ)
    (L : List ((Fin n → ℤ) × (Fin m → Bool))) :
    LazyCache.memoLookup (memoList L) g = (LazyCache.memoLookup L g).map List.ofFn := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨k, w⟩
    simp only [memoList, List.map_cons, LazyCache.memoLookup] at *
    by_cases h : g = k <;> simp [h, ih]

private theorem cacheQuery_encodeMemo {n : ℕ} (m : ℕ) (g : Fin n → ℤ)
    (L : List ((Fin n → ℤ) × (Fin m → Bool))) (l : List Bool) :
    cacheQuery m (encodeMemo L) (encZVec g) l =
      ((cacheQuery m (memoList L) g l).1, encodeMemo (memoAfter m L g l),
        (cacheQuery m (memoList L) g l).2.2) := by
  classical
  cases h : LazyCache.memoLookup L g <;>
    simp only [cacheQuery, memoAfter, lookup_encodeMemo, lookup_runMemoList, h,
      Option.map_none, Option.map_some]
  rfl

section Simulation

variable {n m : ℕ} {Sk : Type} {I : A37Inputs n Sk (Fin m → Bool)}
  {F : A37Finite I} {G : KSMain.Graph n} {T : Sk} {env : List Bool}

/-- Exact interpretations of the encoded walk operations at one graph and sketch. -/
structure RunWalkOps.Spec (op : RunWalkOps) (F : A37Finite I) (G : KSMain.Graph n)
    (T : Sk) (env : List Bool) where
  proposal : BallTape n F.qℓ → Fin n → ℚ
  proposal_eq : ∀ b, ratPoint (proposal b) = F.propOf b
  read_eq : ∀ l, let c := stepCodec n F.qℓ F.kW
    let t := c.equiv.symm (takeBlock c.bits l)
    op.read (env, l) = (t.1, encQVec (proposal t.2.1), (t.2.2 : ℕ), l.drop c.bits)
  add_eq : ∀ x y : Fin n → ℚ, op.add (encQVec x, encQVec y) = encQVec (x + y)
  point_add : ∀ x y : Fin n → ℚ, ratPoint (x + y) = ratPoint x + ratPoint y
  ball_eq : ∀ y : Fin n → ℚ, op.inBall (env, encQVec y) =
    @decide (ratPoint y ∈ Metric.closedBall (0 : Cited.E n) I.R) (Classical.propDecidable _)
  key_eq : ∀ y : Fin n → ℚ,
    op.key (env, encQVec y) = encZVec (KSWalkSim.cacheKey I.hy (ratPoint y))
  box_eq : ∀ g : Fin n → ℤ, op.inBox (env, encZVec g) = decide (g ∈ I.keyBox)
  value : (Fin n → ℤ) → (Fin m → Bool) → ℚ
  value_eq : ∀ g t, (value g t : ℝ) = I.α * I.field G T g t
  field_eq : ∀ g t, g ∈ I.keyBox →
    op.field (env, encZVec g, List.ofFn t) = Cited.encRat (value g t)
  field_zero : ∀ g, g ∉ I.keyBox → ∀ t, I.α * I.field G T g t = 0
  accept_eq : ∀ (a b : ℚ) (u : ℕ),
    op.accept (env, Cited.encRat a, Cited.encRat b, u) =
      decide (u < F.accNum (a : ℝ) (b : ℝ))

private theorem runFieldQuery_simulate {op : RunWalkOps} (ho : op.Spec F G T env)
    {α : Type} (y : Fin n → ℚ) (L : List ((Fin n → ℤ) × (Fin m → Bool))) (l : List Bool) :
    ∃ a : ℚ, ∃ L' : List ((Fin n → ℤ) × (Fin m → Bool)), ∃ l' : List Bool,
      runFieldQuery op (env, m, encQVec y, encodeMemo L, l) = (Cited.encRat a, encodeMemo L', l') ∧
      ∀ c : ℝ → WalkProg n (Fin m → Bool) α,
        CacheProg.runMemo m id (I.cacheVal G T (KSWalkSim.cacheKey I.hy (ratPoint y)) c) L l =
          CacheProg.runMemo m id (c (a : ℝ)) L' l' := by
  classical
  let g := KSWalkSim.cacheKey I.hy (ratPoint y)
  have hkey : op.key (env, encQVec y) = encZVec g := ho.key_eq y
  have hbox := ho.box_eq g
  by_cases hb : g ∈ I.keyBox
  · let q := cacheQuery m (memoList L) g l
    let t := takeBlock m q.1
    have et : List.ofFn t = q.1 := by
      change takeList m q.1 = _
      have hl := lookup_runMemoList g L
      unfold q
      cases h : LazyCache.memoLookup L g
      · have e : takeList m (takeList m l) = takeList m l := by
          unfold takeList
          rw [takeBlock_ofFn]
        simpa only [cacheQuery, hl, h, Option.map_none] using e
      · simp only [cacheQuery, hl, h, Option.map_some]
        unfold takeList
        rw [takeBlock_ofFn]
    refine ⟨ho.value g t, memoAfter m L g l, q.2.2, ?_, ?_⟩
    · simp only [runFieldQuery, hkey, hbox, hb, decide_true, Bool.cond_true,
        cacheQuery_encodeMemo]
      rw [show (cacheQuery m (memoList L) g l).1 = List.ofFn t from et.symm, ho.field_eq g t hb]
    · intro c
      change CacheProg.runMemo m id (I.cacheVal G T g c) L l = _
      rw [A37Inputs.cacheVal, if_pos hb, (runMemo_query_cacheQuery m g _ L l).1, ho.value_eq]
  · refine ⟨0, L, l, ?_, ?_⟩
    · simp [runFieldQuery, hkey, hbox, hb]
    · intro c
      change CacheProg.runMemo m id (I.cacheVal G T g c) L l = _
      rw [A37Inputs.cacheVal, if_neg hb, ho.field_zero g hb, Rat.cast_zero]

/-- One machine step simulates the canonical read, tests, and ordered cache queries. -/
theorem runWalkStep_simulate {op : RunWalkOps} (ho : op.Spec F G T env)
    {α : Type} (y : Fin n → ℚ) (L : List ((Fin n → ℤ) × (Fin m → Bool))) (l : List Bool)
    (k : Cited.E n → WalkProg n (Fin m → Bool) α) :
    ∃ (z : Fin n → ℚ) (L' : List ((Fin n → ℤ) × (Fin m → Bool))) (l' : List Bool),
      runWalkStep op (env, m, encQVec y, encodeMemo L, l) = (env, m, encQVec z, encodeMemo L', l') ∧
      CacheProg.runMemo m id (F.stepProg G T (ratPoint y) k) L l =
        CacheProg.runMemo m id (k (ratPoint z)) L' l' := by
  classical
  let c := stepCodec n F.qℓ F.kW
  let t := c.equiv.symm (takeBlock c.bits l)
  let rest := l.drop c.bits
  let z := y + ho.proposal t.2.1
  have ez : ratPoint z = ratPoint y + F.propOf t.2.1 := by
    rw [show z = y + ho.proposal t.2.1 from rfl, ho.point_add, ho.proposal_eq]
  have er : op.read (env, l) = (t.1, encQVec (ho.proposal t.2.1), (t.2.2 : ℕ), rest) :=
    ho.read_eq l
  have hs : CacheProg.runMemo m id (F.stepProg G T (ratPoint y) k) L l =
      CacheProg.runMemo m id
        (if t.1 = true then k (ratPoint y)
         else if ratPoint z ∈ Metric.closedBall (0 : Cited.E n) I.R then
           I.cacheVal G T (KSWalkSim.cacheKey I.hy (ratPoint y)) fun a =>
             I.cacheVal G T (KSWalkSim.cacheKey I.hy (ratPoint z)) fun b =>
               if (t.2.2 : ℕ) < F.accNum a b then k (ratPoint z) else k (ratPoint y)
         else k (ratPoint y)) L rest := by
    rw [A37Finite.stepProg, runMemo_readU]
    rw [ez]
  by_cases hl : t.1 = true
  · exact ⟨y, L, rest, by simp only [runWalkStep, er, hl, Bool.cond_true],
      by rw [hs, if_pos hl]⟩
  have hl' : t.1 = false := Bool.eq_false_iff.mpr hl
  by_cases hball : ratPoint z ∈ Metric.closedBall (0 : Cited.E n) I.R
  · obtain ⟨a, L₁, l₁, ea, ha⟩ := runFieldQuery_simulate ho (α := α) y L rest
    obtain ⟨b, L₂, l₂, eb, hb⟩ := runFieldQuery_simulate ho (α := α) z L₁ l₁
    let w := if (t.2.2 : ℕ) < F.accNum (a : ℝ) (b : ℝ) then z else y
    refine ⟨w, L₂, l₂, ?_, ?_⟩
    · simp only [runWalkStep, er, hl', Bool.cond_false, ho.add_eq,
        show y + ho.proposal t.2.1 = z from rfl, ho.ball_eq, hball, decide_true,
        Bool.cond_true, ea, eb, ho.accept_eq]
      by_cases h : (t.2.2 : ℕ) < F.accNum (a : ℝ) (b : ℝ) <;> simp [w, h]
    · rw [hs, if_neg hl, if_pos hball, ha, hb]
      by_cases h : (t.2.2 : ℕ) < F.accNum (a : ℝ) (b : ℝ) <;> simp [w, h]
  · exact ⟨y, L, rest,
      by simp only [runWalkStep, er, hl', Bool.cond_false, ho.add_eq,
        show y + ho.proposal t.2.1 = z from rfl, ho.ball_eq, hball, decide_false],
      by rw [hs, if_neg hl, if_neg hball]⟩

/-- The iterated machine simulates the canonical continuation on the rational point and tail. -/
theorem runWalkIter_simulate {op : RunWalkOps} (ho : op.Spec F G T env)
    {α : Type} (j : ℕ) (y : Fin n → ℚ) (L : List ((Fin n → ℤ) × (Fin m → Bool)))
    (l : List Bool) (k : Cited.E n → WalkProg n (Fin m → Bool) α) :
    ∃ (z : Fin n → ℚ) (L' : List ((Fin n → ℤ) × (Fin m → Bool))) (l' : List Bool),
      (runWalkStep op)^[j] (env, m, encQVec y, encodeMemo L, l) =
        (env, m, encQVec z, encodeMemo L', l') ∧
      CacheProg.runMemo m id (F.stepsProg G T j (ratPoint y) k) L l =
        CacheProg.runMemo m id (k (ratPoint z)) L' l' := by
  classical
  let rel : RunWalkState → Cited.E n × List ((Fin n → ℤ) × (Fin m → Bool)) × List Bool → Prop :=
    fun s c => ∃ z : Fin n → ℚ, c.1 = ratPoint z ∧ s = (env, m, encQVec z, encodeMemo c.2.1, c.2.2)
  have hstep : ∀ s c, rel s c → ∀ h : Cited.E n → WalkProg n (Fin m → Bool) α,
      ∃ c', rel (runWalkStep op s) c' ∧
        CacheProg.runMemo m id (F.stepProg G T c.1 h) c.2.1 c.2.2 =
          CacheProg.runMemo m id (h c'.1) c'.2.1 c'.2.2 := by
    intro s c hc h
    obtain ⟨z, ez, rfl⟩ := hc
    obtain ⟨w, L', l', es, ep⟩ := runWalkStep_simulate ho z c.2.1 c.2.2 h
    exact ⟨(ratPoint w, L', l'), ⟨w, rfl, es⟩, by rw [ez]; exact ep⟩
  obtain ⟨c', ⟨z, ez, es⟩, ep⟩ := runMemo_cacheCpsIter m id
    (fun z h => F.stepProg G T z h) (runWalkStep op) rel hstep j
    (env, m, encQVec y, encodeMemo L, l) (ratPoint y, L, l) ⟨y, rfl, rfl⟩ k
  refine ⟨z, c'.2.1, c'.2.2, es, ?_⟩
  rw [stepsProg_eq_cacheCpsIter, ep, ez]

end Simulation


private theorem ratHeight_le_encRat_length (q : ℚ) : Elim.ratHeight q ≤ (Cited.encRat q).length := by
  have h := Elim.ratHeight_le_ratSize q
  rw [show Cited.encRat q = PolyRational.citedCodec.encode q from rfl, PolyRational.citedCodec_length]
  unfold Elim.ratSize at h
  omega

private theorem ratHeight_le_encQVec_length {n : ℕ} (y : Fin n → ℚ) (i : Fin n) :
    Elim.ratHeight (y i) ≤ (encQVec y).length := by
  have h := list_encode_mem_le ratCodec (l := List.ofFn y) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact (ratHeight_le_encRat_length _).trans (by
    simpa [encQVec, listEncode_eq_encList, show ratCodec.encode = Cited.encRat from rfl] using h)

private theorem encQVec_length_bound {n B : ℕ} (y : Fin n → ℚ)
    (h : ∀ i, Elim.ratHeight (y i) ≤ B) :
    (encQVec y).length ≤ 1 + n * (8 * B + 8) := by
  have c := list_encode_length_le ratCodec (List.ofFn y) (4 * B + 3) (by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    rw [show ratCodec.encode (y i) = PolyRational.citedCodec.encode (y i) from rfl,
      PolyRational.citedCodec_length]
    have hi := Elim.ratSize_le_two_ratHeight (y i)
    unfold Elim.ratSize at hi
    specialize h i
    omega)
  rw [show encQVec y = (Codec.list ratCodec).encode (List.ofFn y) from by
    rw [encQVec, listEncode_eq_encList]
    rfl]
  convert c using 1
  rw [List.length_ofFn]
  ring

private theorem runFieldQuery_bounds (op : RunWalkOps) (env y : List Bool) (m K u : ℕ)
    (L : RunMemo) (l : List Bool) (hm : m ≤ u)
    (hk : (op.key (env, y)).length ≤ K)
    (hL : ∀ p ∈ L, p.1.length ≤ K ∧ p.2.length ≤ u) :
    let r := runFieldQuery op (env, m, y, L, l)
    r.2.1.length ≤ L.length + 1 ∧ r.2.2.length ≤ l.length ∧
      ∀ p ∈ r.2.1, p.1.length ≤ K ∧ p.2.length ≤ u := by
  unfold runFieldQuery
  dsimp only
  cases h : op.inBox (env, op.key (env, y))
  · simp only [Bool.cond_false]
    exact ⟨by omega, le_rfl, hL⟩
  · simp only [Bool.cond_true]
    unfold cacheQuery
    split
    · exact ⟨by simp, le_rfl, hL⟩
    · refine ⟨by simp, by simp, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hk, by simpa using hm⟩
      · exact hL p hp

section Size

variable {n m : ℕ} {Sk : Type} {I : A37Inputs n Sk (Fin m → Bool)}
  {F : A37Finite I} {G : KSMain.Graph n} {T : Sk} {env : List Bool}

/-- A polynomial bound uniform over graphs, evaluator outputs, and all walk tapes. -/
theorem runWalk_size_bound {op : RunWalkOps} (hp : op.Computable) :
    ∃ p : Polynomial ℕ, ∀ {n m : ℕ} {Sk : Type} {I : A37Inputs n Sk (Fin m → Bool)}
      {F : A37Finite I} {G : KSMain.Graph n} {T : Sk} {env : List Bool}
      (_ho : op.Spec F G T env) (y : Fin n → ℚ) (l : List Bool) (u : ℕ),
      n ≤ u → m ≤ u → env.length ≤ u → (encQVec y).length ≤ u → l.length ≤ u →
      ∀ j ≤ u,
        (runWalkCodec.encode ((runWalkStep op)^[j] (env, m, encQVec y, [], l))).length ≤ p.eval u := by
  obtain ⟨rd, hrd, erd⟩ := hp.read
  obtain ⟨ky, hky, eky⟩ := hp.key
  obtain ⟨pR, hR⟩ := hrd.length_le
  obtain ⟨pK, hK⟩ := hky.length_le
  let B := pR.comp (3 * X + 1)
  let V : Polynomial ℕ := 1 + X * (8 * (X + X * (B + 1)) + 8)
  let K := pK.comp (2 * X + 1 + V)
  let M : Polynomial ℕ := 1 + 2 * X * (4 * K + 2 * X + 4)
  refine ⟨5 * X + 4 + 2 * V + 2 * M, ?_⟩
  intro n m Sk I F G T env ho y l u hn hm he hy hl j hj
  have hread : ∀ l' : List Bool, l'.length ≤ u →
      ∃ (b : Bool) (r : Fin n → ℚ) (v : ℕ) (l'' : List Bool),
        op.read (env, l') = (b, encQVec r, v, l'') ∧ l''.length ≤ l'.length ∧
          ∀ i, Elim.ratHeight (r i) ≤ B.eval u := by
    intro l' h
    let c := stepCodec n F.qℓ F.kW
    let t := c.equiv.symm (takeBlock c.bits l')
    refine ⟨t.1, ho.proposal t.2.1, t.2.2, l'.drop c.bits, ho.read_eq l', by simp, ?_⟩
    intro i
    have hlen := hR (bitPair env l')
    rw [show rd (bitPair env l') = _ from erd (env, l'), ho.read_eq l'] at hlen
    have e : (bitPair env l').length ≤ (3 * X + 1 : Polynomial ℕ).eval u := by
      simp [bitPair_length]
      omega
    have b : (runStepInputCodec.encode
        (t.1, encQVec (ho.proposal t.2.1), (t.2.2 : ℕ), l'.drop c.bits)).length ≤
        pR.eval ((3 * X + 1 : Polynomial ℕ).eval u) := hlen.trans (polyEval_mono pR e)
    have hcoord : (encQVec (ho.proposal t.2.1)).length ≤ (runStepInputCodec.encode
        (t.1, encQVec (ho.proposal t.2.1), (t.2.2 : ℕ), l'.drop c.bits)).length := by
      simp only [runStepInputCodec, Codec.prod_encode, bitPair_length, Codec.bits_encode]
      omega
    rw [show B.eval u = pR.eval ((3 * X + 1 : Polynomial ℕ).eval u) by simp [B]]
    exact (ratHeight_le_encQVec_length (ho.proposal t.2.1) i).trans (hcoord.trans b)
  have hvec : ∀ z : Fin n → ℚ,
      (∀ i, Elim.ratHeight (z i) ≤ u + u * (B.eval u + 1)) → (encQVec z).length ≤ V.eval u := by
    intro z hz
    exact (encQVec_length_bound z hz).trans (by
      simpa [V] using hn)
  have hkey : ∀ z : Fin n → ℚ, (encQVec z).length ≤ V.eval u →
      (op.key (env, encQVec z)).length ≤ K.eval u := by
    intro z hz
    have h := hK (bitPair env (encQVec z))
    rw [show ky (bitPair env (encQVec z)) = op.key (env, encQVec z) from eky (env, encQVec z)] at h
    simp only [K, eval_comp, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    exact h.trans (polyEval_mono pK (by simp only [bitPair_length]; omega))
  have inv : ∀ j ≤ u, ∃ (z : Fin n → ℚ) (L : RunMemo) (l' : List Bool),
      (runWalkStep op)^[j] (env, m, encQVec y, [], l) = (env, m, encQVec z, L, l') ∧
      (∀ i, Elim.ratHeight (z i) ≤ u + j * (B.eval u + 1)) ∧
      L.length ≤ 2 * j ∧ l'.length ≤ u ∧
      (∀ p ∈ L, p.1.length ≤ K.eval u ∧ p.2.length ≤ u) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨y, [], l, rfl, fun i => ?_, by simp, hl, by simp⟩
      simpa using (ratHeight_le_encQVec_length y i).trans hy
    | succ j ih =>
      obtain ⟨z, L, t, ez, hheight, hcount, ht, hentries⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨b, r, v, t', er, hdrop, hb⟩ := hread t ht
      let w := z + r
      have hgt : ∀ i, Elim.ratHeight (z i) ≤ u + (j + 1) * (B.eval u + 1) :=
        fun i => (hheight i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      have hgw : ∀ i, Elim.ratHeight (w i) ≤ u + (j + 1) * (B.eval u + 1) := by
        intro i
        have h := Elim.ratHeight_add (z i) (r i)
        change Elim.ratHeight (w i) ≤ _ at h
        rw [Nat.add_mul, Nat.one_mul]
        linarith only [h, hheight i, hb i]
      have hzu := hvec z (fun i => (hgt i).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))
      have hwu := hvec w (fun i => (hgw i).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))
      rw [Function.iterate_succ_apply', ez]
      have held : ∃ (z' : Fin n → ℚ) (L' : RunMemo) (t'' : List Bool),
          (env, m, encQVec z, L, t') = (env, m, encQVec z', L', t'') ∧
          (∀ i, Elim.ratHeight (z' i) ≤ u + (j + 1) * (B.eval u + 1)) ∧
          L'.length ≤ 2 * (j + 1) ∧ t''.length ≤ u ∧
          (∀ p ∈ L', p.1.length ≤ K.eval u ∧ p.2.length ≤ u) :=
        ⟨z, L, t', rfl, hgt, by omega, hdrop.trans ht, hentries⟩
      simp only [runWalkStep, er, ho.add_eq, show z + r = w from rfl]
      cases b
      · simp only [Bool.cond_false]
        cases hball : op.inBall (env, encQVec w)
        · simpa only [Bool.cond_false] using held
        · simp only [Bool.cond_true]
          let a := runFieldQuery op (env, m, encQVec z, L, t')
          obtain ⟨hc₁, ht₁, he₁⟩ := runFieldQuery_bounds op env (encQVec z) m (K.eval u) u
            L t' hm (hkey z hzu) hentries
          obtain ⟨hc₂, ht₂, he₂⟩ := runFieldQuery_bounds op env (encQVec w) m (K.eval u) u
            a.2.1 a.2.2 hm (hkey w hwu) he₁
          let b := runFieldQuery op (env, m, encQVec w, a.2)
          have hcount' : b.2.1.length ≤ 2 * (j + 1) := by
            change a.2.1.length ≤ L.length + 1 at hc₁
            change b.2.1.length ≤ a.2.1.length + 1 at hc₂
            omega
          have ht' : b.2.2.length ≤ u := ht₂.trans (ht₁.trans (hdrop.trans ht))
          cases op.accept (env, a.1, b.1, v)
          · simp only [Bool.cond_false]
            exact ⟨z, b.2.1, b.2.2, rfl, hgt, hcount', ht', he₂⟩
          · simp only [Bool.cond_true]
            exact ⟨w, b.2.1, b.2.2, rfl, hgw, hcount', ht', he₂⟩
      · exact held
  obtain ⟨z, L, l', ez, hz, hcount, ht, hentries⟩ := inv j hj
  rw [ez]
  have hZ := hvec z (fun i => (hz i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))
  have hL : (runMemoCodec.encode L).length ≤ M.eval u := by
    have h := list_encode_length_le (Codec.bits.prod Codec.bits) L (2 * K.eval u + 1 + u) (by
      intro p hp
      obtain ⟨h₁, h₂⟩ := hentries p hp
      simp only [Codec.prod_encode, bitPair_length, Codec.bits_encode]
      omega)
    apply h.trans
    simp only [M, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    have hc : L.length ≤ 2 * u := hcount.trans (Nat.mul_le_mul_left _ hj)
    refine Nat.add_le_add_left (Nat.mul_le_mul hc ?_) _
    omega
  simp only [runWalkCodec, Codec.prod_encode, bitPair_length, Codec.bits_encode, unaryCodec_length,
    eval_add, eval_mul, eval_ofNat, eval_X]
  omega

end Size


section WalkArithmetic

open PolyComputable

/-- The exact arithmetic primitives used by the bit implementation of A37. -/
structure RatArithContract : Prop where
  add : PolyComputable (ratCodec.prod ratCodec) ratCodec (fun x => x.1 + x.2)
  sub : PolyComputable (ratCodec.prod ratCodec) ratCodec (fun x => x.1 - x.2)
  mul : PolyComputable (ratCodec.prod ratCodec) ratCodec (fun x => x.1 * x.2)
  div : PolyComputable (ratCodec.prod ratCodec) ratCodec (fun x => x.1 / x.2)
  le : PolyComputable (ratCodec.prod ratCodec) Codec.bool (fun x => decide (x.1 ≤ x.2))
  natDiv : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat (fun x => x.1 / x.2)

/-- The rational arithmetic library supplies the arithmetic primitives in the canonical encoding. -/
theorem ratArithContract : RatArithContract :=
  ⟨PolyRational.poly_rat_add, PolyRational.poly_rat_sub, PolyRational.poly_rat_mul,
    PolyRational.poly_rat_div, PolyRational.poly_rat_le, PolyComputable.nat_div⟩

theorem pc_runNatRat : PolyComputable Codec.nat ratCodec (fun n => (n : ℚ)) := by
  have h : PolyComputable Codec.nat PolyRational.codec (fun n => (false, n, 0)) :=
    (const false).pair (id.pair (const 0))
  exact (PolyRational.poly_value.comp h).congr fun n => by
    change (n : ℚ) / 1 = n
    rw [div_one]

theorem pc_runNeg : PolyComputable ratCodec ratCodec (fun q => -q) :=
  (ratArithContract.sub.comp ((const 0).pair id)).congr fun q => zero_sub q

/-- The natural floor used by the dyadic coin numerators. -/
def runNatFloor (q : ℚ) : ℕ := ⌊q⌋₊

/-- The natural ceiling used by the public precisions and the grid radius. -/
def runNatCeil (q : ℚ) : ℕ := ⌈q⌉₊

theorem pc_runNatFloor : PolyComputable ratCodec Codec.nat runNatFloor := by
  have a : PolyComputable ratCodec Codec.nat (fun q => q.num.natAbs) :=
    (fst.comp snd).comp PolyRational.poly_ofRat
  have b : PolyComputable ratCodec Codec.nat Rat.den := by
    have p : PolyComputable PolyRational.codec Codec.nat
        (fun x : PolyRational.Fraction => x.2.2) := snd.comp snd
    exact (nat_succ.comp (p.comp PolyRational.poly_ofRat)).congr fun q =>
      Nat.succ_pred_eq_of_pos q.den_pos
  have quotient := ratArithContract.natDiv.comp (a.pair b)
  have test := ratArithContract.le.comp
    ((const 0).pair (id : PolyComputable ratCodec ratCodec (fun q => q)))
  refine (cond test quotient (const 0)).congr ?_
  intro q
  by_cases hq : 0 ≤ q
  · have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
    have hdiv : ((q.num.natAbs : ℚ) / (q.den : ℚ)) = q := by
      rw [← Int.cast_natCast, hnum, Rat.num_div_den]
    have hfloor : ⌊q⌋₊ = q.num.natAbs / q.den := by
      calc
        ⌊q⌋₊ = ⌊((q.num.natAbs : ℚ) / (q.den : ℚ))⌋₊ := congrArg Nat.floor hdiv.symm
        _ = _ := Rat.natFloor_natCast_div_natCast _ _
    simp [hq, runNatFloor, hfloor]
  · simp [hq, runNatFloor, Nat.floor_of_nonpos (le_of_not_ge hq)]

theorem pc_runNatCeil : PolyComputable ratCodec Codec.nat runNatCeil := by
  have floorRat := pc_runNatRat.comp pc_runNatFloor
  have test := ratArithContract.le.comp
    ((id : PolyComputable ratCodec ratCodec (fun q => q)).pair floorRat)
  refine (cond test pc_runNatFloor (nat_succ.comp pc_runNatFloor)).congr ?_
  intro q
  by_cases h : q ≤ (⌊q⌋₊ : ℚ)
  · have e : ⌈q⌉₊ = ⌊q⌋₊ := (Nat.ceil_le.2 h).antisymm (Nat.floor_le_ceil q)
    simp [runNatFloor, runNatCeil, h, e]
  · have e : ⌈q⌉₊ = ⌊q⌋₊ + 1 :=
      (Nat.ceil_le_floor_add_one q).antisymm (Nat.lt_ceil.2 (lt_of_not_ge h))
    simp [runNatFloor, runNatCeil, h, e]

/-- Signed floor, encoded as an integer-valued rational. -/
def runFloor (q : ℚ) : ℚ := (⌊q⌋ : ℤ)

/-- Signed ceiling, encoded as an integer-valued rational. -/
def runCeil (q : ℚ) : ℚ := (⌈q⌉ : ℤ)

/-- Round to the nearest integer with the tie convention of `round`. -/
def runRoundQ (q : ℚ) : ℚ := (round q : ℤ)

theorem pc_runFloor : PolyComputable ratCodec ratCodec runFloor := by
  have h := ratArithContract.le.comp
    ((const 0).pair (id : PolyComputable ratCodec ratCodec (fun q => q)))
  have a := pc_runNatRat.comp pc_runNatFloor
  have b := pc_runNeg.comp (pc_runNatRat.comp (pc_runNatCeil.comp pc_runNeg))
  refine (cond h a b).congr ?_
  intro q
  by_cases hq : 0 ≤ q
  · simp [hq, runNatFloor, runFloor, natCast_floor_eq_intCast_floor hq]
  · have hn : 0 ≤ -q := neg_nonneg.mpr (le_of_not_ge hq)
    simp [hq, runNatCeil, runFloor, natCast_ceil_eq_intCast_ceil hn, Int.ceil_neg]

theorem pc_runCeil : PolyComputable ratCodec ratCodec runCeil :=
  (pc_runNeg.comp (pc_runFloor.comp pc_runNeg)).congr fun q => by
    simp [runFloor, runCeil, Int.floor_neg]

theorem pc_runRoundQ : PolyComputable ratCodec ratCodec runRoundQ :=
  (pc_runFloor.comp (ratArithContract.add.comp (id.pair (const (1 / 2))))).congr
    fun q => by rw [runFloor, runRoundQ, round_eq]

/-- Rational vectors and integer-valued keys share the cited list encoding. -/
abbrev runVecCodec : Codec (List ℚ) := Codec.list ratCodec

@[simp] theorem runVecCodec_ofFn {n : ℕ} (q : Fin n → ℚ) :
    runVecCodec.encode (List.ofFn q) = encQVec q :=
  listEncode_eq_encList ratCodec _

@[simp] theorem runVecCodec_ofFn_int {n : ℕ} (q : Fin n → ℤ) :
    runVecCodec.encode (List.ofFn fun i => (q i : ℚ)) = encZVec q :=
  runVecCodec_ofFn _

/-- Add coordinates, using zero for any missing coordinate of the second list. -/
def runVecAdd (xs ys : List ℚ) : List ℚ := xs.mapIdx fun i x => x + ys[i]?.getD 0

theorem pc_runVecAdd : PolyComputable (runVecCodec.prod runVecCodec) runVecCodec
    (fun x => runVecAdd x.1 x.2) := by
  have hx : PolyComputable (runVecCodec.prod (Codec.nat.prod ratCodec)) ratCodec
      (fun x => x.2.2) := snd.comp snd
  have hy : PolyComputable (runVecCodec.prod (Codec.nat.prod ratCodec)) ratCodec
      (fun x => x.1[x.2.1]?.getD 0) :=
    (list_getD (c := ratCodec) 0).comp (fst.pair (fst.comp snd))
  have h := list_mapWithIndex (ratArithContract.add.comp (hx.pair hy))
  exact h.comp (snd.pair fst)

@[simp] theorem runVecAdd_ofFn {n : ℕ} (x y : Fin n → ℚ) :
    runVecAdd (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => x i + y i) := by
  apply List.ext_getElem (by simp [runVecAdd])
  intro i hl hr
  have hy : i < (List.ofFn y).length := by simpa using hr
  simp only [runVecAdd, List.getElem_mapIdx, List.getElem_ofFn, List.getElem?_eq_getElem hy,
    Option.getD_some]

theorem ratPoint_add {n : ℕ} (x y : Fin n → ℚ) :
    ratPoint (fun i => x i + y i) = ratPoint x + ratPoint y := by
  ext i
  change ((x i + y i : ℚ) : ℝ) = (x i : ℝ) + (y i : ℝ)
  push_cast
  rfl

/-- Multiply all coordinates of a rational vector by a scalar. -/
def runVecScale (a : ℚ) (xs : List ℚ) : List ℚ := xs.map (a * ·)

theorem pc_runVecScale : PolyComputable (ratCodec.prod runVecCodec) runVecCodec
    (fun x => runVecScale x.1 x.2) :=
  pc_map ratArithContract.mul

@[simp] theorem runVecScale_ofFn {n : ℕ} (a : ℚ) (x : Fin n → ℚ) :
    runVecScale a (List.ofFn x) = List.ofFn (fun i => a * x i) := by
  simp [runVecScale, List.map_ofFn, Function.comp_def]

theorem ratPoint_scale {n : ℕ} (a : ℚ) (x : Fin n → ℚ) :
    ratPoint (fun i => a * x i) = (a : ℝ) • ratPoint x := by
  ext i
  change ((a * x i : ℚ) : ℝ) = (a : ℝ) * (x i : ℝ)
  push_cast
  rfl

theorem ratPoint_finiteBall {n : ℕ} (r a D : ℚ) (x : Fin n → ℚ) :
    ratPoint (fun i => (r * a / D) * x i) =
      KSFinite.finiteBall n (r : ℝ) (ratPoint x) (a : ℝ) (D : ℝ) := by
  rw [ratPoint_scale]
  push_cast
  by_cases hx : ratPoint x = 0 <;> simp [KSFinite.finiteBall, hx]

/-- Test closed-ball support using the squared radius and the sum of coordinate squares. -/
def runBallTest (R : ℚ) (xs : List ℚ) : Bool := decide ((xs.map fun x => x * x).sum ≤ R * R)

theorem pc_runBallTest : PolyComputable (ratCodec.prod runVecCodec) Codec.bool
    (fun x => runBallTest x.1 x.2) := by
  have hsq : PolyComputable ratCodec ratCodec (fun q => q * q) :=
    ratArithContract.mul.comp (id.pair id)
  have hmap : PolyComputable runVecCodec runVecCodec (fun xs => xs.map fun q => q * q) :=
    (pc_map (g := fun (_ : Bool) q => q * q)
      (hsq.comp (snd : PolyComputable (Codec.bool.prod ratCodec) ratCodec Prod.snd))).comp
      ((const false).pair id)
  have hsum : PolyComputable runVecCodec ratCodec (List.sum : List ℚ → ℚ) :=
    PolyElimination.poly_list_sumRat.encode_congr (fun xs => xs)
      (fun xs => (listEncode_eq_encList PolyRational.citedCodec xs).trans
        (listEncode_eq_encList ratCodec xs).symm) (fun _ => rfl)
  exact ratArithContract.le.comp ((hsum.comp (hmap.comp snd)).pair (hsq.comp fst))

theorem runBallTest_ofFn {n : ℕ} {R : ℚ} (hR : 0 ≤ R) (x : Fin n → ℚ) :
    runBallTest R (List.ofFn x) = true ↔
      ratPoint x ∈ Metric.closedBall (0 : Cited.E n) (R : ℝ) := by
  rw [KSRefSim.mem_closedBall_iff_sq (by exact_mod_cast hR), EuclideanSpace.real_norm_sq_eq]
  simp only [runBallTest, List.map_ofFn, List.sum_ofFn, decide_eq_true_eq,
    ratPoint, PiLp.toLp_apply, Function.comp_apply, pow_two]
  have h := (Rat.cast_le (K := ℝ) (p := ∑ i, x i * x i) (q := R * R)).symm
  simpa only [Rat.cast_sum, Rat.cast_mul] using h

/-- Compute the signed grid key, with each integer encoded as a rational. -/
def runKey (h : ℚ) (xs : List ℚ) : List ℚ := xs.map fun x => runRoundQ (x / h)

theorem pc_runKey : PolyComputable (ratCodec.prod runVecCodec) runVecCodec
    (fun x => runKey x.1 x.2) :=
  pc_map (g := fun h x => runRoundQ (x / h))
    (pc_runRoundQ.comp (ratArithContract.div.comp (snd.pair fst)))

theorem runKey_ofFn {n : ℕ} (h : ℚ) (x : Fin n → ℚ) :
    runKey h (List.ofFn x) =
      List.ofFn (fun i => (KSWalkSim.cacheKey (h : ℝ) (ratPoint x) i : ℚ)) := by
  simp [runKey, runRoundQ, List.map_ofFn, KSWalkSim.cacheKey, ratPoint, ← Rat.cast_div, Function.comp_def]

/-- Check that every entry in a key falls between the signed grid bounds. -/
def runKeyInBox (B : ℕ) (xs : List ℚ) : Bool :=
  xs.all fun x => decide (-(B : ℚ) ≤ x) && decide (x ≤ (B : ℚ))

private theorem runKeyInBox_fold (B : ℕ) (l : List ℚ) (b : Bool) :
    l.foldl (fun acc x => acc && (decide (-(B : ℚ) ≤ x) && decide (x ≤ (B : ℚ)))) b =
      (b && runKeyInBox B l) := by
  induction l generalizing b with
  | nil => simp [runKeyInBox]
  | cons x l ih => simp [runKeyInBox, ih, Bool.and_assoc]

theorem pc_runKeyInBox : PolyComputable (Codec.nat.prod runVecCodec) Codec.bool
    (fun x => runKeyInBox x.1 x.2) := by
  have hB : PolyComputable (Codec.nat.prod (Codec.bool.prod ratCodec)) ratCodec
      (fun x => (x.1 : ℚ)) := pc_runNatRat.comp fst
  have hx : PolyComputable (Codec.nat.prod (Codec.bool.prod ratCodec)) ratCodec
      (fun x => x.2.2) := snd.comp snd
  have lo := ratArithContract.le.comp ((pc_runNeg.comp hB).pair hx)
  have hi := ratArithContract.le.comp (hx.pair hB)
  have hstep := pc_and (fst.comp snd) (pc_and lo hi)
  have h := pc_foldl
    (f := fun (e : ℕ) (b : Bool) (q : ℚ) =>
      b && (decide (-(e : ℚ) ≤ q) && decide (q ≤ (e : ℚ))))
    hstep (Polynomial.C 1) (by simp)
  refine (h.comp (fst.pair config)).congr ?_
  · intro x
    simpa using runKeyInBox_fold x.1 x.2 true
  where
    config : PolyComputable (Codec.nat.prod runVecCodec) (Codec.bool.prod runVecCodec)
        (fun x => (true, x.2)) := (const true).pair snd

theorem runKeyInBox_ofFn {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε) {n : ℕ}
    (g : Fin n → ℤ) :
    runKeyInBox (gridBound pub n) (List.ofFn fun i => (g i : ℚ)) = true ↔
      g ∈ keyBoxAt pub n := by
  simp only [runKeyInBox, keyBoxAt, List.all_eq_true, List.mem_ofFn, Bool.and_eq_true,
    decide_eq_true_eq, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h i
    exact_mod_cast h _ ⟨i, rfl⟩
  · rintro h _ ⟨i, rfl⟩
    exact_mod_cast h i


/-- The canonical rational decoder can recode even an arbitrary bit string. -/
theorem pc_runRatDecode : PolyComputable Codec.bits ratCodec ratDecode := by
  have pf : PolyComputable Codec.bits Codec.bits bitFst := ⟨_, PolyBit.fst, fun _ => rfl⟩
  have ps : PolyComputable Codec.bits Codec.bits bitSnd := ⟨_, PolyBit.snd, fun _ => rfl⟩
  have num := pc_runNatRat.comp (nat_ofBits.comp (pf.comp bits_tail))
  have den := pc_runNatRat.comp (nat_ofBits.comp (pf.comp (ps.comp bits_tail)))
  have sign : PolyComputable Codec.bits ratCodec
      (fun w => bif w.headD false then -1 else 1) :=
    cond (bits_headD false) (const (-1)) (const 1)
  exact ratArithContract.div.comp ((ratArithContract.mul.comp (sign.pair num)).pair den)

theorem pc_runBitsToUnary : PolyComputable Codec.bits unaryCodec List.length := by
  refine ⟨fun w => unary w.length,
    (PolyBit.unaryAppend PolyBit.id (PolyBit.const [])).congr ?_, fun _ => rfl⟩
  intro w
  simp [unary]

section RecodeList

variable {α : Type*} (c : Codec α)

private def runListParseStep (s : List Bool × List α) : List Bool × List α :=
  bif s.1.headD false then
    (bitSnd s.1.tail, c.decode (bitFst s.1.tail) :: s.2)
  else ([], s.2)

private theorem pc_runListParseStep (hd : PolyComputable Codec.bits c c.decode) :
    PolyComputable (Codec.bits.prod (Codec.list c)) (Codec.bits.prod (Codec.list c))
      (runListParseStep c) := by
  have pr : PolyComputable (Codec.bits.prod (Codec.list c)) Codec.bits (fun x => x.1.tail) :=
    bits_tail.comp fst
  have pf : PolyComputable Codec.bits Codec.bits bitFst := ⟨_, PolyBit.fst, fun _ => rfl⟩
  have ps : PolyComputable Codec.bits Codec.bits bitSnd := ⟨_, PolyBit.snd, fun _ => rfl⟩
  exact cond ((bits_headD false).comp fst)
    ((ps.comp pr).pair (pc_listCons.comp ((hd.comp (pf.comp pr)).pair snd)))
    ((const []).pair snd)

private theorem runListParseStep_parts (s : List Bool × List α) :
    (runListParseStep c s).1.length ≤ s.1.length - 1 ∧
    (runListParseStep c s).2.reverse ++ listDecode c (runListParseStep c s).1 =
      s.2.reverse ++ listDecode c s.1 := by
  rcases s with ⟨_ | ⟨b, w⟩, acc⟩
  · simp [runListParseStep, listDecode]
  cases b
  · simp [runListParseStep, listDecode]
  · simpa [runListParseStep, listDecode, List.append_assoc] using bitSnd_length_le w

private theorem runListParse_parts (s : List Bool × List α) (j : ℕ) :
    ((runListParseStep c)^[j] s).1.length ≤ s.1.length - j ∧
    ((runListParseStep c)^[j] s).2.reverse ++ listDecode c ((runListParseStep c)^[j] s).1 =
      s.2.reverse ++ listDecode c s.1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := runListParseStep_parts c ((runListParseStep c)^[j] s)
    exact ⟨by omega, h.2.trans ih.2⟩

private theorem runListParse_outputBound (p : Polynomial ℕ)
    (hp : ∀ w : List Bool, (c.encode (c.decode w)).length ≤ p.eval w.length)
    (s : List Bool × List α) (j : ℕ) :
    ((Codec.list c).encode ((runListParseStep c)^[j] s).2).length ≤
      ((Codec.list c).encode s.2).length + j * (2 * p.eval s.1.length + 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize ht : (runListParseStep c)^[j] s = t
    rw [ht] at ih
    have hrest := (runListParse_parts c s j).1
    rw [ht] at hrest
    rcases t with ⟨_ | ⟨b, w⟩, acc⟩
    · change ((Codec.list c).encode acc).length ≤ _ at ih
      simp only [runListParseStep, List.headD_nil, cond_false, Nat.add_mul, Nat.one_mul]
      omega
    cases b
    · change ((Codec.list c).encode acc).length ≤ _ at ih
      simp only [runListParseStep, List.headD_cons, cond_false, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [runListParseStep, List.headD_cons, cond_true, List.tail_cons,
        Codec.list_encode_cons, List.length_cons, bitPair_length]
      change ((Codec.list c).encode acc).length ≤ _ at ih
      have ht := hp (bitFst w)
      have hlen : (bitFst w).length ≤ s.1.length := by
        have h := bitFst_length_le w
        simp only [List.length_cons] at hrest
        omega
      have hmono := polyEval_mono p hlen
      simp only [Nat.add_mul, Nat.one_mul]
      omega

/-- Parse a self-delimiting list using any polynomial-time decoder for its entries. -/
theorem pc_runListDecode (hd : PolyComputable Codec.bits c c.decode) :
    PolyComputable Codec.bits (Codec.list c) (listDecode c) := by
  obtain ⟨F, hF, eF⟩ := hd
  obtain ⟨p, hp⟩ := hF.length_le
  have hp' : ∀ w : List Bool, (c.encode (c.decode w)).length ≤ p.eval w.length := by
    intro w
    rw [← eF w]
    exact hp w
  let q : Polynomial ℕ := 3 * Polynomial.X + 1 +
    Polynomial.X * (2 * p + 2)
  have hi := pc_unaryIter (pc_runListParseStep c ⟨F, hF, eF⟩) q (by
    intro s j
    have hrest := (runListParse_parts c s j).1
    have hacc := runListParse_outputBound c p hp' s j
    let L := ((Codec.bits.prod (Codec.list c)).encode s).length + j
    have hw : s.1.length ≤ L := by
      simp only [L, Codec.prod_encode_length, Codec.bits_encode]
      omega
    have hj : j ≤ L := by omega
    have hmul := Nat.mul_le_mul hj
      (show 2 * p.eval s.1.length + 2 ≤ 2 * p.eval L + 2 from by
        have h := polyEval_mono p hw
        omega)
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Codec.prod_encode_length, Codec.bits_encode]
    simp only [L, Codec.prod_encode_length, Codec.bits_encode] at hmul
    omega)
  have hseed : PolyComputable Codec.bits
      (unaryCodec.prod (Codec.bits.prod (Codec.list c))) (fun w => (w.length, (w, []))) :=
    pc_runBitsToUnary.pair (id.pair (const []))
  refine (list_reverse.comp (snd.comp (hi.comp hseed))).congr ?_
  intro w
  have h := runListParse_parts c (w, []) w.length
  have hz : ((runListParseStep c)^[w.length] (w, [])).1 = [] := by
    apply List.length_eq_zero_iff.mp
    simpa using h.1
  simpa [hz, listDecode] using h.2

end RecodeList

theorem pc_runVecDecode : PolyComputable Codec.bits runVecCodec runVecCodec.decode :=
  pc_runListDecode ratCodec pc_runRatDecode

@[simp] theorem runVecDecode_encQVec {n : ℕ} (q : Fin n → ℚ) :
    runVecCodec.decode (encQVec q) = List.ofFn q := by
  rw [← runVecCodec_ofFn q, Codec.decode_encode]

@[simp] theorem runVecDecode_encZVec {n : ℕ} (g : Fin n → ℤ) :
    runVecCodec.decode (encZVec g) = List.ofFn (fun i => (g i : ℚ)) :=
  runVecDecode_encQVec _

@[simp] theorem runNatFloor_ratCast (q : ℚ) : ⌊(q : ℝ)⌋₊ = runNatFloor q := by
  rw [← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]
  rfl


end WalkArithmetic

section WalkTapeDecoders

private def pairCountStep (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 - 2, if x.1 < 2 then x.2 else x.2 + 1)

private theorem pairCountStep_iterate (r a j : ℕ) :
    let x := pairCountStep^[j] (r, a)
    x.1 = r - 2 * j ∧ x.2 + x.1 / 2 = a + r / 2 ∧ x.1 + x.2 ≤ r + a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    dsimp [pairCountStep] at ih ⊢
    obtain ⟨hr, hc, hs⟩ := ih
    split <;> omega

/-- Compute the number of Box–Muller pairs from the unary dimension. -/
theorem pc_runNumPairs : PolyComputable unaryCodec unaryCodec KSFinite.numPairs := by
  have hp : PolyComputable (unaryCodec.prod unaryCodec) (unaryCodec.prod unaryCodec)
      pairCountStep := by
    refine (PolyComputable.pair
      ((pc_unaryPred.comp pc_unaryPred).comp PolyComputable.fst)
      (PolyComputable.cond ((pc_unaryIsZero.comp pc_unaryPred).comp PolyComputable.fst)
        PolyComputable.snd (pc_unarySucc.comp PolyComputable.snd))).congr ?_
    intro x
    simp [pairCountStep, show x.1 - 1 = 0 ↔ x.1 < 2 by omega]
    omega
  have hi := pc_unaryIter hp (2 * X) (fun x j => by
    obtain ⟨r, a⟩ := x
    have hs := (pairCountStep_iterate r a j).2.2
    simp only [Codec.prod_encode, bitPair_length, unaryCodec_length, eval_mul, eval_X,
      eval_ofNat]
    omega)
  refine (PolyComputable.snd.comp (hi.comp (PolyComputable.pair pc_unarySucc
    (PolyComputable.pair pc_unarySucc (PolyComputable.const 0))))).congr ?_
  intro n
  obtain ⟨h₁, h₂, _⟩ := pairCountStep_iterate (n + 1) 0 (n + 1)
  simp only [KSFinite.numPairs]
  omega

/-- Multiply a unary natural by a fixed factor. -/
private theorem pc_unaryScale (k : ℕ) :
    PolyComputable unaryCodec unaryCodec (fun n => k * n) :=
  pc_unaryMul.comp (PolyComputable.pair (PolyComputable.const k) PolyComputable.id)

private theorem pc_encodeBits {α : Type} (c : Codec α) :
    PolyComputable c Codec.bits c.encode :=
  ⟨_, PolyBit.id, fun _ => rfl⟩

/-- The Gaussian tape as the successive pairs of binary natural numbers. -/
def runGaussPairs (n q : ℕ) (l : List Bool) : List (ℕ × ℕ) :=
  (chunks (16 * q) (KSFinite.numPairs n) l).map fun s =>
    (ofBits (takeList (8 * q) s), ofBits (takeList (8 * q) (s.drop (8 * q))))

theorem pc_runGaussPairs :
    PolyComputable ((unaryCodec.prod unaryCodec).prod Codec.bits)
      (Codec.list (Codec.nat.prod Codec.nat)) (fun x => runGaussPairs x.1.1 x.1.2 x.2) := by
  have hf : PolyComputable (unaryCodec.prod Codec.bits) (Codec.nat.prod Codec.nat)
      (fun x => (ofBits (takeList x.1 x.2), ofBits (takeList x.1 (x.2.drop x.1)))) :=
    PolyComputable.pair pc_blockVal
      (pc_blockVal.comp (PolyComputable.pair PolyComputable.fst pc_drop))
  have hn : PolyComputable ((unaryCodec.prod unaryCodec).prod Codec.bits) unaryCodec
      (fun x => KSFinite.numPairs x.1.1) :=
    pc_runNumPairs.comp (PolyComputable.fst.comp PolyComputable.fst)
  have hw (k : ℕ) : PolyComputable ((unaryCodec.prod unaryCodec).prod Codec.bits) unaryCodec
      (fun x => k * x.1.2) :=
    (pc_unaryScale k).comp (PolyComputable.snd.comp PolyComputable.fst)
  exact (pc_map (g := fun k s =>
    (ofBits (takeList k s), ofBits (takeList k (s.drop k)))) hf).comp (PolyComputable.pair (hw 8)
    (pc_chunks.comp (PolyComputable.pair (hw 16) (PolyComputable.pair hn PolyComputable.snd))))

private theorem takeList_takeList {k T : ℕ} (h : k ≤ T) (l : List Bool) :
    takeList k (takeList T l) = takeList k l :=
  congrArg List.ofFn (takeBlock_takeList h l)

theorem runGaussPairs_eq (n q : ℕ) (l : List Bool) :
    let g := (gaussCodec n q).equiv.symm (takeBlock (gaussCodec n q).bits l)
    runGaussPairs n q l = List.ofFn fun j => ((g j).1.val, (g j).2.val) := by
  dsimp only
  rw [gaussCodec]
  apply List.ext_getElem (by simp [runGaussPairs])
  intro j h₁ h₂
  simp only [runGaussPairs, List.getElem_map, List.getElem_ofFn]
  rw [chunks_getElem, bitCodec_pi_symm, bitCodec_prod_symm]
  have hbits :
      (BitCodec.prod (BitCodec.pow2 (8 * q)) (BitCodec.pow2 (8 * q))).bits = 16 * q := by
    change 8 * q + 8 * q = 16 * q
    omega
  simp only [hbits, bitCodec_pow2_symm]
  change
    (ofBits (takeList (8 * q) (takeList (16 * q) (l.drop (j * (16 * q))))),
      ofBits (takeList (8 * q) ((takeList (16 * q) (l.drop (j * (16 * q)))).drop (8 * q)))) =
    (ofBits (takeList (8 * q) (l.drop (j * (16 * q)))),
      ofBits (takeList (8 * q) ((l.drop (j * (16 * q))).drop (8 * q))))
  rw [takeList_takeList (by omega), takeList_drop, takeList_takeList (by omega)]

/-- The raw Gaussian payload in the encoding expected by the rational evaluators. -/
def runGaussPayload (n q : ℕ) (l : List Bool) : List Bool :=
  (Codec.list (Codec.nat.prod Codec.nat)).encode (runGaussPairs n q l)

theorem pc_runGaussPayload :
    PolyComputable ((unaryCodec.prod unaryCodec).prod Codec.bits) Codec.bits
      (fun x => runGaussPayload x.1.1 x.1.2 x.2) :=
  (pc_encodeBits _).comp pc_runGaussPairs

theorem runGaussPayload_eq (n q : ℕ) (l : List Bool) :
    runGaussPayload n q l =
      encNatPairs ((gaussCodec n q).equiv.symm (takeBlock (gaussCodec n q).bits l)) := by
  simp only [runGaussPayload, encNatPairs, runGaussPairs_eq]

theorem pc_runGaussBits :
    PolyComputable (unaryCodec.prod unaryCodec) unaryCodec (fun x => gaussBits x.1 x.2) :=
  pc_unaryMul.comp (PolyComputable.pair (pc_runNumPairs.comp PolyComputable.fst)
    ((pc_unaryScale 16).comp PolyComputable.snd))

theorem pc_runBallBits :
    PolyComputable (unaryCodec.prod unaryCodec) unaryCodec (fun x => ballBits x.1 x.2) :=
  pc_unaryAdd.comp (PolyComputable.pair pc_runGaussBits
    ((pc_unaryScale 8).comp PolyComputable.snd))

/-- The evaluator's payload for a padded uniform-ball tape. -/
def runBallInput (n q : ℕ) (l : List Bool) : List Bool :=
  bitPair (runGaussPayload n q l)
    (Codec.nat.encode (ofBits (takeList (8 * q) (l.drop (gaussBits n q)))))

theorem pc_runBallInput :
    PolyComputable ((unaryCodec.prod unaryCodec).prod Codec.bits) Codec.bits
      (fun x => runBallInput x.1.1 x.1.2 x.2) :=
  (pc_encodeBits _).comp (PolyComputable.pair pc_runGaussPayload
    (pc_blockVal.comp (PolyComputable.pair
      ((pc_unaryScale 8).comp (PolyComputable.snd.comp PolyComputable.fst))
      (pc_drop.comp (PolyComputable.pair (pc_runGaussBits.comp PolyComputable.fst)
        PolyComputable.snd)))))

theorem runBallInput_eq (n q : ℕ) (l : List Bool) :
    let b := (ballCodec n q).equiv.symm (takeBlock (ballCodec n q).bits l)
    runBallInput n q l = bitPair (encNatPairs b.1) (Codec.nat.encode b.2.val) := by
  dsimp only
  rw [ballCodec, bitCodec_prod_symm]
  simp only [runBallInput, runGaussPayload_eq, bitCodec_pow2_symm, gaussCodec_bits]

/-- The three data fields read from one padded walk-step tape. -/
def runStepInput (n q c : ℕ) (l : List Bool) : Bool × List Bool × ℕ :=
  (l.headD false, runBallInput n q (l.drop 1),
    ofBits (takeList (8 * c) (l.drop (1 + ballBits n q))))

theorem pc_runStepInput :
    PolyComputable (((unaryCodec.prod unaryCodec).prod unaryCodec).prod Codec.bits)
      (Codec.bool.prod (Codec.bits.prod Codec.nat))
      (fun x => runStepInput x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hn : PolyComputable (((unaryCodec.prod unaryCodec).prod unaryCodec).prod Codec.bits)
      (unaryCodec.prod unaryCodec) (fun x => x.1.1) :=
    PolyComputable.fst.comp PolyComputable.fst
  have hd : PolyComputable (((unaryCodec.prod unaryCodec).prod unaryCodec).prod Codec.bits)
      Codec.bits (fun x => x.2.drop (1 + ballBits x.1.1.1 x.1.1.2)) :=
    pc_drop.comp (PolyComputable.pair
      (pc_unaryAdd.comp (PolyComputable.pair (PolyComputable.const 1) (pc_runBallBits.comp hn)))
      PolyComputable.snd)
  exact PolyComputable.pair ((PolyComputable.bits_headD false).comp PolyComputable.snd)
    (PolyComputable.pair (pc_runBallInput.comp (PolyComputable.pair hn
      (pc_drop.comp (PolyComputable.pair (PolyComputable.const 1) PolyComputable.snd))))
      (pc_blockVal.comp (PolyComputable.pair
        ((pc_unaryScale 8).comp (PolyComputable.snd.comp PolyComputable.fst)) hd)))

theorem runStepInput_eq (n q c : ℕ) (l : List Bool) :
    let s := (stepCodec n q c).equiv.symm (takeBlock (stepCodec n q c).bits l)
    runStepInput n q c l =
      (s.1, bitPair (encNatPairs s.2.1.1) (Codec.nat.encode s.2.1.2.val), s.2.2.val) := by
  dsimp only
  rw [stepCodec, bitCodec_prod_symm, bitCodec_prod_symm]
  simp only [bitCodec_bool_symm, bitCodec_pow2_symm, ballCodec_bits, runStepInput,
    runBallInput_eq, List.drop_drop]
  rfl

/-- Coin values from successive blocks, padding any missing bits by zero. -/
def runCoinVals (n c : ℕ) (l : List Bool) : List ℕ :=
  (chunks (8 * c) n l).map ofBits

theorem pc_runCoinVals :
    PolyComputable ((unaryCodec.prod unaryCodec).prod Codec.bits) (Codec.list Codec.nat)
      (fun x => runCoinVals x.1.1 x.1.2 x.2) :=
  (pc_map (g := fun (_ : Bool) s => ofBits s)
    (PolyComputable.nat_ofBits.comp (PolyComputable.snd :
    PolyComputable (Codec.bool.prod Codec.bits) Codec.bits Prod.snd))).comp
    (PolyComputable.pair (PolyComputable.const false)
      (pc_chunks.comp (PolyComputable.pair
        ((pc_unaryScale 8).comp (PolyComputable.snd.comp PolyComputable.fst))
        (PolyComputable.pair (PolyComputable.fst.comp PolyComputable.fst) PolyComputable.snd))))

theorem runCoinVals_eq (n c : ℕ) (l : List Bool) :
    let t := (coinCodec n c).equiv.symm (takeBlock (coinCodec n c).bits l)
    runCoinVals n c l = List.ofFn fun j => (t j).val := by
  dsimp only
  rw [coinCodec]
  apply List.ext_getElem (by simp [runCoinVals])
  intro j h₁ h₂
  simp only [runCoinVals, List.getElem_map, List.getElem_ofFn]
  rw [chunks_getElem, bitCodec_pi_symm, bitCodec_pow2_symm]
  rfl

/-- Gaussian payloads for all proposals on a padded reference tape. -/
def runRefPayloads (n q K : ℕ) (l : List Bool) : List (List Bool) :=
  (chunks (gaussBits n q) K l).map (runGaussPayload n q)

theorem pc_runRefPayloads :
    PolyComputable (((unaryCodec.prod unaryCodec).prod unaryCodec).prod Codec.bits)
      (Codec.list Codec.bits) (fun x => runRefPayloads x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hn : PolyComputable (((unaryCodec.prod unaryCodec).prod unaryCodec).prod Codec.bits)
      (unaryCodec.prod unaryCodec) (fun x => x.1.1) :=
    PolyComputable.fst.comp PolyComputable.fst
  exact (pc_map (g := fun x s => runGaussPayload x.1 x.2 s) pc_runGaussPayload).comp (PolyComputable.pair hn
    (pc_chunks.comp (PolyComputable.pair (pc_runGaussBits.comp hn)
      (PolyComputable.pair (PolyComputable.snd.comp PolyComputable.fst) PolyComputable.snd))))

theorem runRefPayloads_eq (n q K : ℕ) (l : List Bool) :
    let t := (refCodec n q K).equiv.symm (takeBlock (refCodec n q K).bits l)
    runRefPayloads n q K l = List.ofFn fun j => encNatPairs (t j) := by
  dsimp only
  rw [refCodec]
  apply List.ext_getElem (by simp [runRefPayloads])
  intro j h₁ h₂
  simp only [runRefPayloads, List.getElem_map, List.getElem_ofFn]
  rw [chunks_getElem, bitCodec_pi_symm, runGaussPayload_eq,
    takeBlock_takeList (gaussCodec_bits n q).le]
  have hOffset : j * gaussBits n q = j * (gaussCodec n q).bits := by rw [gaussCodec_bits]
  rw [hOffset]

theorem pc_runStepBits :
    PolyComputable ((unaryCodec.prod unaryCodec).prod unaryCodec) unaryCodec
      (fun x => stepBits x.1.1 x.1.2 x.2) :=
  pc_unaryAdd.comp (PolyComputable.pair
    (pc_unaryAdd.comp (PolyComputable.pair (PolyComputable.const 1)
      (pc_runBallBits.comp PolyComputable.fst)))
    ((pc_unaryScale 8).comp PolyComputable.snd))

theorem pc_runCoinBits :
    PolyComputable (unaryCodec.prod unaryCodec) unaryCodec
      (fun x => coinBits x.1 x.2) :=
  pc_unaryMul.comp (PolyComputable.pair PolyComputable.fst
    ((pc_unaryScale 8).comp PolyComputable.snd))

theorem pc_runRefBits :
    PolyComputable ((unaryCodec.prod unaryCodec).prod unaryCodec) unaryCodec
      (fun x => refBits x.1.1 x.1.2 x.2) :=
  pc_unaryMul.comp (PolyComputable.pair PolyComputable.snd
    (pc_runGaussBits.comp PolyComputable.fst))

end WalkTapeDecoders

section WalkRounding

open PolyComputable

private theorem run_ofBits_unary_succ (k : ℕ) : ofBits (unary k) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [unary, List.replicate_succ, ofBits_cons, Bool.toNat_true, pow_succ] at *
    omega

/-- Compute the binary dyadic denominator from a unary precision. -/
theorem pc_runGridSize : PolyComputable unaryCodec Codec.nat KSFinite.gridSize := by
  have h : PolyComputable unaryCodec Codec.nat (fun k => ofBits (unary k)) :=
    nat_ofBits.encode_congr unary (fun _ => rfl) (fun _ => rfl)
  refine ((nat_succ.comp h).comp (pc_unaryMul.comp ((const 8).pair id))).congr ?_
  intro k
  exact run_ofBits_unary_succ (8 * k)

/-- Compare two binary naturals strictly. -/
theorem pc_runNatLt : PolyComputable (Codec.nat.prod Codec.nat) Codec.bool
    (fun x => decide (x.1 < x.2)) :=
  (pc_not (nat_le.comp (snd.pair fst))).congr
    fun x => by simp only [← decide_not, not_le]

private theorem runBoolFold_eq (l acc : List Bool) :
    l.foldl (fun a b => b :: a) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih => simp [ih, List.append_assoc]

/-- Emit a self-delimiting Boolean list as a raw tape, without separators. -/
theorem pc_runBoolWord : PolyComputable (Codec.list Codec.bool) Codec.bits (fun l => l) := by
  have step : PolyComputable (Codec.bool.prod (Codec.bits.prod Codec.bool)) Codec.bits
      (fun v => v.2.2 :: v.2.1) := bits_cons (snd.comp snd) (fst.comp snd)
  have fold := pc_foldl (f := fun (_ : Bool) a b => b :: a) step Polynomial.X (by
    intro u a l j hj
    have h := Codec.list_encode_length Codec.bool l
    rw [runBoolFold_eq]
    simp only [Codec.bits_encode, List.length_append, List.length_reverse, List.length_take,
      Polynomial.eval_X, Codec.prod_encode_length, Codec.bool_encode, List.length_singleton]
    omega)
  have seed : PolyComputable (Codec.list Codec.bool)
      (Codec.bool.prod (Codec.bits.prod (Codec.list Codec.bool))) (fun l => (false, [], l)) :=
    (const false).pair ((const []).pair id)
  exact (bits_reverse.comp (fold.comp seed)).congr
    (fun l => by simp)

private abbrev roundEnvCodec := unaryCodec.prod (unaryCodec.prod Codec.bits)
private abbrev roundIndexCodec := roundEnvCodec.prod (Codec.nat.prod Codec.nat)
private abbrev roundInputCodec := (unaryCodec.prod unaryCodec).prod (Codec.bits.prod Codec.bits)

private def runRoundAt (f : List Bool → List Bool) (e : ℕ × ℕ × List Bool)
    (i coin : ℕ) : Bool :=
  decide (coin < runNatFloor
    (ratDecode (f (bitPair (unary e.1) (bitPair e.2.2 (Codec.nat.encode i)))) *
      (KSFinite.gridSize e.2.1 : ℚ)))

private theorem pc_runRoundAt {f : List Bool → List Bool} (hf : PolyBit f) :
    PolyComputable roundIndexCodec Codec.bool (fun x => runRoundAt f x.1 x.2.1 x.2.2) := by
  have pn : PolyComputable roundIndexCodec Codec.bits (fun x => unary x.1.1) :=
    (pc_runEncode unaryCodec).comp (fst.comp fst)
  have pk : PolyComputable roundIndexCodec unaryCodec (fun x => x.1.2.1) :=
    fst.comp (snd.comp fst)
  have py : PolyComputable roundIndexCodec Codec.bits (fun x => x.1.2.2) :=
    snd.comp (snd.comp fst)
  have pi : PolyComputable roundIndexCodec Codec.bits (fun x => Codec.nat.encode x.2.1) :=
    (pc_runEncode Codec.nat).comp (fst.comp snd)
  have pu : PolyComputable roundIndexCodec Codec.nat (fun x => x.2.2) := snd.comp snd
  have parg : PolyComputable roundIndexCodec Codec.bits
      (fun x => bitPair (unary x.1.1) (bitPair x.1.2.2 (Codec.nat.encode x.2.1))) :=
    (pc_runEncode (Codec.bits.prod (Codec.bits.prod Codec.bits))).comp (pn.pair (py.pair pi))
  have pprob : PolyComputable roundIndexCodec ratCodec (fun x =>
      ratDecode (f (bitPair (unary x.1.1) (bitPair x.1.2.2 (Codec.nat.encode x.2.1))))) :=
    pc_runRatDecode.comp ((pc_runBits hf).comp parg)
  have pN : PolyComputable roundIndexCodec ratCodec (fun x => (KSFinite.gridSize x.1.2.1 : ℚ)) :=
    pc_runNatRat.comp (pc_runGridSize.comp pk)
  have pfloor := pc_runNatFloor.comp (ratArithContract.mul.comp (pprob.pair pN))
  exact (pc_runNatLt.comp (pu.pair pfloor)).congr (fun _ => rfl)

/-- Coordinatewise dyadic rounding from encoded points and a fresh coin tape. -/
def runRound (f : List Bool → List Bool) (n k : ℕ) (y l : List Bool) : List Bool :=
  (runCoinVals n k l).mapIdx (runRoundAt f (n, k, y))

theorem pc_runRound {f : List Bool → List Bool} (hf : PolyBit f) :
    PolyComputable ((unaryCodec.prod unaryCodec).prod (Codec.bits.prod Codec.bits)) Codec.bits
      (fun x => runRound f x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hEnv : PolyComputable roundInputCodec roundEnvCodec (fun x => (x.1.1, x.1.2, x.2.1)) :=
    (fst.comp fst).pair ((snd.comp fst).pair (fst.comp snd))
  have hCoins : PolyComputable roundInputCodec (Codec.list Codec.nat)
      (fun x => runCoinVals x.1.1 x.1.2 x.2.2) :=
    pc_runCoinVals.comp (fst.pair (snd.comp snd))
  have hMap : PolyComputable (roundEnvCodec.prod (Codec.list Codec.nat)) (Codec.list Codec.bool)
      (fun x => x.2.mapIdx (runRoundAt f x.1)) :=
    list_mapWithIndex (pc_runRoundAt hf)
  exact (pc_runBoolWord.comp (hMap.comp (hEnv.pair hCoins))).congr (fun _ => rfl)

/-- The encoded rounding map agrees with the coordinate comparisons of the coin codec. -/
theorem runRound_eq {f : List Bool → List Bool} (n k : ℕ) (x p : Fin n → ℚ)
    (l : List Bool) (e : ∀ i : Fin n,
      f (bitPair (unary n) (bitPair (encQVec x) (Codec.nat.encode i))) = Cited.encRat (p i)) :
    let t := (KSA37.coinCodec n k).equiv.symm (KSA37.takeBlock (KSA37.coinCodec n k).bits l)
    runRound f n k (encQVec x) l =
      List.ofFn (fun i => decide ((t i : ℕ) < ⌊(p i : ℝ) * (KSFinite.gridSize k : ℝ)⌋₊)) := by
  dsimp only
  rw [runRound, runCoinVals_eq]
  apply List.ext_getElem (by simp)
  intro i hl hr
  simp only [List.getElem_mapIdx, List.getElem_ofFn, runRoundAt]
  have hi : i < n := by simpa using hr
  rw [e ⟨i, hi⟩, ratDecode_encRat, ← runNatFloor_ratCast, Rat.cast_mul, Rat.cast_natCast]

end WalkRounding

/-- Decode a two-field word using polynomial decoders for its fields. -/
theorem pc_runDecodePair {α β : Type} {a : Codec α} {b : Codec β}
    (ha : PolyComputable Codec.bits a a.decode) (hb : PolyComputable Codec.bits b b.decode) :
    PolyComputable Codec.bits (a.prod b) (a.prod b).decode :=
  (ha.comp (pc_runBits PolyBit.fst)).pair (hb.comp (pc_runBits PolyBit.snd))

/-- Decode the Gaussian direction and radial argument and evaluate the rational ball source. -/
def runBallSource (gauss radial norm : List Bool → List Bool)
    (n : ℕ) (radius : ℚ) (word : List Bool) : List Bool :=
  let x := gauss (bitPair (unary n) (bitFst word))
  let D := ratDecode (norm (bitPair (unary n) x))
  let a := ratDecode (radial (bitPair (unary n) (bitSnd word)))
  runVecCodec.encode (runVecScale (radius * a / D) (runVecCodec.decode x))

theorem pc_runBallSource {g a D : List Bool → List Bool}
    (hg : PolyBit g) (ha : PolyBit a) (hD : PolyBit D) :
    PolyComputable (unaryCodec.prod (ratCodec.prod Codec.bits)) Codec.bits
      (fun x => runBallSource g a D x.1 x.2.1 x.2.2) := by
  let src := unaryCodec.prod (ratCodec.prod Codec.bits)
  have hn : PolyComputable src Codec.bits (fun x => unary x.1) :=
    (pc_runEncode unaryCodec).comp PolyComputable.fst
  have hr : PolyComputable src ratCodec (fun x => x.2.1) :=
    PolyComputable.fst.comp PolyComputable.snd
  have hw : PolyComputable src Codec.bits (fun x => x.2.2) :=
    PolyComputable.snd.comp PolyComputable.snd
  let pack := pc_runEncode (Codec.bits.prod Codec.bits)
  have hpacked := fun {f} (hf : PolyComputable src Codec.bits f) => pack.comp (hn.pair hf)
  have hx := (pc_runBits hg).comp (hpacked ((pc_runBits PolyBit.fst).comp hw))
  have hd := pc_runRatDecode.comp ((pc_runBits hD).comp (hpacked hx))
  have ha' := pc_runRatDecode.comp ((pc_runBits ha).comp
    (hpacked ((pc_runBits PolyBit.snd).comp hw)))
  have hscale := ratArithContract.div.comp ((ratArithContract.mul.comp (hr.pair ha')).pair hd)
  exact (pc_runEncode runVecCodec).comp (pc_runVecScale.comp
    (hscale.pair (pc_runVecDecode.comp hx)))

theorem runBallSource_eq {n : ℕ} {g a D : List Bool → List Bool} {w : List Bool}
    {x : Fin n → ℚ} {q s radius : ℚ}
    (hg : g (bitPair (unary n) (bitFst w)) = encQVec x)
    (ha : a (bitPair (unary n) (bitSnd w)) = Cited.encRat q)
    (hD : D (bitPair (unary n) (encQVec x)) = Cited.encRat s) :
    runBallSource g a D n radius w = encQVec (fun i => (radius * q / s) * x i) := by
  simp only [runBallSource, hg, ha, hD, ratDecode_encRat, runVecDecode_encQVec,
    runVecScale_ofFn, runVecCodec_ofFn]

abbrev RunWalkMeta := ((ℕ × ℕ) × ℕ) × (ℚ × ℚ × ℚ × ℕ × ℚ × List Bool × List Bool)

def runWalkMetaCodec : Codec RunWalkMeta :=
  ((unaryCodec.prod unaryCodec).prod unaryCodec).prod
    (ratCodec.prod (ratCodec.prod (ratCodec.prod (Codec.nat.prod (ratCodec.prod
      (Codec.bits.prod Codec.bits))))))

private theorem pc_runWalkMetaDecode :
    PolyComputable Codec.bits runWalkMetaCodec runWalkMetaCodec.decode := by
  exact pc_runDecodePair
    (pc_runDecodePair (pc_runDecodePair pc_runBitsToUnary pc_runBitsToUnary) pc_runBitsToUnary)
    (pc_runDecodePair pc_runRatDecode (pc_runDecodePair pc_runRatDecode
      (pc_runDecodePair pc_runRatDecode (pc_runDecodePair PolyComputable.nat_ofBits
        (pc_runDecodePair pc_runRatDecode (pc_runDecodePair PolyComputable.id PolyComputable.id))))))

/-- Build a walk from the proposal, cache-field and acceptance bit oracles. -/
def runWalkOps (g a D field accept : List Bool → List Bool) : RunWalkOps where
  read := fun x =>
    let e := runWalkMetaCodec.decode x.1
    let t := runStepInput e.1.1.1 e.1.1.2 e.1.2 x.2
    (t.1, runBallSource g a D e.1.1.1 e.2.1 t.2.1, t.2.2,
      x.2.drop (stepBits e.1.1.1 e.1.1.2 e.1.2))
  add := fun x => runVecCodec.encode (runVecAdd (runVecCodec.decode x.1) (runVecCodec.decode x.2))
  inBall := fun x => runBallTest (runWalkMetaCodec.decode x.1).2.2.1 (runVecCodec.decode x.2)
  key := fun x =>
    runVecCodec.encode (runKey (runWalkMetaCodec.decode x.1).2.2.2.1 (runVecCodec.decode x.2))
  inBox := fun x => runKeyInBox (runWalkMetaCodec.decode x.1).2.2.2.2.1 (runVecCodec.decode x.2)
  field := fun x =>
    let e := runWalkMetaCodec.decode x.1
    let r := field (bitPair e.2.2.2.2.2.2.1 (bitPair e.2.2.2.2.2.2.2 (bitPair x.2.1 x.2.2)))
    Cited.encRat (e.2.2.2.2.2.1 * ratDecode r)
  accept := fun x =>
    let e := runWalkMetaCodec.decode x.1
    let r := accept (bitPair (unary e.1.1.1) (bitPair x.2.1 x.2.2.1))
    decide (x.2.2.2 < runNatFloor (ratDecode r * (KSFinite.gridSize e.1.2 : ℚ)))

section WalkCost

open PolyComputable

private theorem pc_runPack {α : Type} {c : Codec α} {f g : α → List Bool}
    (hf : PolyComputable c Codec.bits f) (hg : PolyComputable c Codec.bits g) :
    PolyComputable c Codec.bits (fun x => bitPair (f x) (g x)) :=
  (pc_runEncode (Codec.bits.prod Codec.bits)).comp (hf.pair hg)

private theorem pc_runWithWalkMeta {α β : Type} {cα : Codec α} {cβ : Codec β}
    {f : RunWalkMeta × α → β} (hf : PolyComputable (runWalkMetaCodec.prod cα) cβ f) :
    PolyComputable (Codec.bits.prod cα) cβ (fun x => f (runWalkMetaCodec.decode x.1, x.2)) :=
  hf.comp ((pc_runWalkMetaDecode.comp fst).pair snd)

set_option maxHeartbeats 2000000 in
theorem pc_runWalkOps {g a D field accept : List Bool → List Bool}
    (hg : PolyBit g) (ha : PolyBit a) (hD : PolyBit D) (hf : PolyBit field)
    (hc : PolyBit accept) : (runWalkOps g a D field accept).Computable := by
  let cParams := (unaryCodec.prod unaryCodec).prod unaryCodec
  let cGS := Codec.bits.prod Codec.bits
  let cAlpha := ratCodec.prod cGS
  let cBound := Codec.nat.prod cAlpha
  let cMesh := ratCodec.prod cBound
  let cRadius := ratCodec.prod cMesh
  let cProp := ratCodec.prod cRadius
  have params : PolyComputable runWalkMetaCodec cParams Prod.fst := fst
  have firstTwo : PolyComputable runWalkMetaCodec (unaryCodec.prod unaryCodec) (fun x => x.1.1) :=
    fst.comp params
  have n : PolyComputable runWalkMetaCodec unaryCodec (fun x => x.1.1.1) :=
    fst.comp firstTwo
  have k : PolyComputable runWalkMetaCodec unaryCodec (fun x => x.1.2) :=
    snd.comp params
  have prop : PolyComputable runWalkMetaCodec cProp Prod.snd := snd
  have radius : PolyComputable runWalkMetaCodec cRadius (fun x => x.2.2) := snd.comp prop
  have mesh : PolyComputable runWalkMetaCodec cMesh (fun x => x.2.2.2) := snd.comp radius
  have bound : PolyComputable runWalkMetaCodec cBound (fun x => x.2.2.2.2) := snd.comp mesh
  have alpha : PolyComputable runWalkMetaCodec cAlpha (fun x => x.2.2.2.2.2) := snd.comp bound
  have gs : PolyComputable runWalkMetaCodec cGS (fun x => x.2.2.2.2.2.2) := snd.comp alpha
  have propRadius : PolyComputable runWalkMetaCodec ratCodec (fun x => x.2.1) := fst.comp prop
  have ballRadius : PolyComputable runWalkMetaCodec ratCodec (fun x => x.2.2.1) := fst.comp radius
  have hMesh : PolyComputable runWalkMetaCodec ratCodec (fun x => x.2.2.2.1) := fst.comp mesh
  have hBound : PolyComputable runWalkMetaCodec Codec.nat (fun x => x.2.2.2.2.1) := fst.comp bound
  have hAlpha : PolyComputable runWalkMetaCodec ratCodec (fun x => x.2.2.2.2.2.1) := fst.comp alpha
  have graph : PolyComputable runWalkMetaCodec Codec.bits (fun x => x.2.2.2.2.2.2.1) := fst.comp gs
  have sketch : PolyComputable runWalkMetaCodec Codec.bits (fun x => x.2.2.2.2.2.2.2) := snd.comp gs
  constructor
  · let source := runWalkMetaCodec.prod Codec.bits
    have hmeta : PolyComputable source runWalkMetaCodec Prod.fst := fst
    have tape : PolyComputable source Codec.bits Prod.snd := snd
    have part : PolyComputable source (Codec.bool.prod (Codec.bits.prod Codec.nat))
        (fun x => runStepInput x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2) :=
      pc_runStepInput.comp ((params.comp hmeta).pair tape)
    have payload : PolyComputable source (Codec.bits.prod Codec.nat)
        (fun x => (runStepInput x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2).2) := snd.comp part
    have proposal := (pc_runBallSource hg ha hD).comp ((n.comp hmeta).pair
      ((propRadius.comp hmeta).pair (fst.comp payload)))
    have drop := pc_drop.comp ((pc_runStepBits.comp (params.comp hmeta)).pair tape)
    exact pc_runWithWalkMeta ((fst.comp part).pair (proposal.pair ((snd.comp payload).pair drop)))
  · exact (pc_runEncode runVecCodec).comp (pc_runVecAdd.comp
      ((pc_runVecDecode.comp fst).pair (pc_runVecDecode.comp snd)))
  · exact pc_runWithWalkMeta
      (pc_runBallTest.comp ((ballRadius.comp fst).pair (pc_runVecDecode.comp snd)))
  · exact pc_runWithWalkMeta ((pc_runEncode runVecCodec).comp
      (pc_runKey.comp ((hMesh.comp fst).pair (pc_runVecDecode.comp snd))))
  · exact pc_runWithWalkMeta
      (pc_runKeyInBox.comp ((hBound.comp fst).pair (pc_runVecDecode.comp snd)))
  · let source := runWalkMetaCodec.prod cGS
    have hmeta : PolyComputable source runWalkMetaCodec Prod.fst := fst
    have args : PolyComputable source Codec.bits (fun x => bitPair x.2.1 x.2.2) :=
      (pc_runEncode cGS).comp snd
    have word := pc_runPack (graph.comp hmeta) (pc_runPack (sketch.comp hmeta) args)
    have v := pc_runRatDecode.comp ((pc_runBits hf).comp word)
    exact pc_runWithWalkMeta ((pc_runEncode ratCodec).comp
      (ratArithContract.mul.comp ((hAlpha.comp hmeta).pair v)))
  · let source := runWalkMetaCodec.prod (Codec.bits.prod (Codec.bits.prod Codec.nat))
    have hmeta : PolyComputable source runWalkMetaCodec Prod.fst := fst
    have first : PolyComputable source Codec.bits (fun x => x.2.1) := fst.comp snd
    have second : PolyComputable source Codec.bits (fun x => x.2.2.1) := fst.comp (snd.comp snd)
    have ticket : PolyComputable source Codec.nat (fun x => x.2.2.2) := snd.comp (snd.comp snd)
    have dimension := (pc_runEncode unaryCodec).comp (n.comp hmeta)
    have prob := pc_runRatDecode.comp
      ((pc_runBits hc).comp (pc_runPack dimension (pc_runPack first second)))
    have size := pc_runNatRat.comp (pc_runGridSize.comp (k.comp hmeta))
    have threshold := pc_runNatFloor.comp (ratArithContract.mul.comp (prob.pair size))
    exact pc_runWithWalkMeta (pc_runNatLt.comp (ticket.pair threshold))

end WalkCost

section WalkComponents

variable {d γ ε : ℝ} {pub : A37Public d γ ε}

/-- The walk input encoded in the same layout used by the machine. -/
def runWalkMetaAt {n : ℕ} (E : RatEvaluators n) (G : KSMain.Graph n)
    (T : SignSketch pub.prm.CT n) : RunWalkMeta :=
  (((n, E.qℓ), E.kW), proposalRadius pub n, pub.prm.R, mesh pub n, gridBound pub n,
    pub.prm.α, KSMain.encodeGraph G, encSketch T)

private def runProposal {n : ℕ} (E : RatEvaluators n) (b : BallTape n E.qℓ) : Fin n → ℚ :=
  fun i => (proposalRadius pub n * E.ahat b.2 / E.DnQ (E.approx b.1)) * E.approx b.1 i

set_option maxHeartbeats 2000000 in
def runWalkOps_spec (a24 : A24Outputs) (a28 : A28Outputs pub)
    (ev : (n : ℕ) → RatEvaluators n) {g a D f c : List Bool → List Bool}
    (eg : ∀ n (t : GaussTape n (ev n).qℓ),
      g (bitPair (unary n) (encNatPairs t)) = encQVec ((ev n).approx t))
    (ea : ∀ n (t : Fin (KSFinite.gridSize (ev n).qℓ)),
      a (bitPair (unary n) (Codec.nat.encode t.val)) = Cited.encRat ((ev n).ahat t))
    (eD : ∀ n (y : Fin n → ℚ),
      D (bitPair (unary n) (encQVec y)) = Cited.encRat ((ev n).DnQ y))
    (ef : ∀ n (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) (k : Fin n → ℤ)
      (t : Fin (a28.mT n) → Bool),
      f (bitPair (KSMain.encodeGraph G) (bitPair (encSketch T) (bitPair (encZVec k) (List.ofFn t)))) =
        Cited.encRat (a28.fieldQ n G T k t))
    (ec : ∀ n (L L' : ℚ),
      c (bitPair (unary n) (bitPair (Cited.encRat L) (Cited.encRat L'))) =
        Cited.encRat ((ev n).accEvalQ L L'))
    {n : ℕ} (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) :
    (runWalkOps g a D f c).Spec ((ev n).toFinite (algInputs pub a24 a28 n)) G T
      (runWalkMetaCodec.encode (runWalkMetaAt (pub := pub) (ev n) G T)) := by
  classical
  refine
    { proposal := runProposal (pub := pub) (ev n)
      proposal_eq := ?_
      read_eq := ?_
      add_eq := ?_
      point_add := ratPoint_add
      ball_eq := ?_
      key_eq := ?_
      box_eq := ?_
      value := fun k t => if k ∈ keyBoxAt pub n then pub.prm.α * a28.fieldQ n G T k t else 0
      value_eq := ?_
      field_eq := ?_
      field_zero := ?_
      accept_eq := ?_ }
  · intro b
    change ratPoint (runProposal (pub := pub) (ev n) b) = KSFinite.finiteBall n
      (proposalRadius pub n : ℝ) (ratPoint ((ev n).approx b.1)) ((ev n).ahat b.2 : ℝ)
      ((ev n).Dn (ratPoint ((ev n).approx b.1)))
    rw [(ev n).Dn_rat]
    exact ratPoint_finiteBall _ _ _ _
  · intro l
    change (runWalkOps g a D f c).read
      (runWalkMetaCodec.encode (runWalkMetaAt (pub := pub) (ev n) G T), l) = _
    simp only [runWalkOps, Codec.decode_encode, runWalkMetaAt]
    rw [runStepInput_eq]
    have ed := congrArg (fun k => l.drop k) (stepCodec_bits n (ev n).qℓ (ev n).kW)
    change l.drop (stepCodec n (ev n).qℓ (ev n).kW).bits =
      l.drop (stepBits n (ev n).qℓ (ev n).kW) at ed
    simp only [RatEvaluators.toFinite, ed]
    let t := (stepCodec n (ev n).qℓ (ev n).kW).equiv.symm
      (takeBlock (stepCodec n (ev n).qℓ (ev n).kW).bits l)
    have hsrc : runBallSource g a D n (proposalRadius pub n)
        (bitPair (encNatPairs t.2.1.1) (Codec.nat.encode t.2.1.2.val)) =
        encQVec (runProposal (pub := pub) (ev n) t.2.1) :=
      runBallSource_eq (x := (ev n).approx t.2.1.1)
        (q := (ev n).ahat t.2.1.2) (s := (ev n).DnQ ((ev n).approx t.2.1.1))
        (by simpa only [bitFst_bitPair] using eg n t.2.1.1)
        (by simpa only [bitSnd_bitPair] using ea n t.2.1.2) (eD n _)
    change (t.1, runBallSource g a D n (proposalRadius pub n)
        (bitPair (encNatPairs t.2.1.1) (Codec.nat.encode t.2.1.2.val)),
        (t.2.2 : ℕ), l.drop (stepBits n (ev n).qℓ (ev n).kW)) =
      (t.1, encQVec (runProposal (pub := pub) (ev n) t.2.1), (t.2.2 : ℕ),
        l.drop (stepBits n (ev n).qℓ (ev n).kW))
    rw [hsrc]
  · intro x y
    change runVecCodec.encode (runVecAdd _ _) = _
    rw [runVecDecode_encQVec, runVecDecode_encQVec, runVecAdd_ofFn, runVecCodec_ofFn]
    rfl
  · intro y
    simp only [runWalkOps, Codec.decode_encode, runWalkMetaAt, runVecDecode_encQVec]
    have h : runBallTest (pub.prm.R : ℚ) (List.ofFn y) = true ↔
        ratPoint y ∈ Metric.closedBall (0 : Cited.E n) (algInputs pub a24 a28 n).R := by
      simpa only [algInputs, inputsAt, Rat.cast_natCast] using
        runBallTest_ofFn (by positivity : 0 ≤ (pub.prm.R : ℚ)) y
    exact Bool.eq_iff_iff.mpr (h.trans (Iff.of_eq decide_eq_true_eq).symm)
  · intro y
    simp only [runWalkOps, Codec.decode_encode, runWalkMetaAt, runVecDecode_encQVec,
      runKey_ofFn, runVecCodec_ofFn, encZVec]
    rfl
  · intro k
    simp only [runWalkOps, Codec.decode_encode, runWalkMetaAt, runVecDecode_encZVec]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact runKeyInBox_ofFn pub k
  · intro k t
    by_cases hk : k ∈ keyBoxAt pub n <;>
      simp only [algInputs, inputsAt, clampField, hk, if_true, if_false, Rat.cast_mul, Rat.cast_zero,
        mul_zero]
  · intro k t hk
    have h' : k ∈ keyBoxAt pub n := hk
    simp only [runWalkOps, runWalkMetaAt, Codec.decode_encode, ef, h', if_true, ratDecode_encRat]
  · intro k hk t
    have h' : k ∉ keyBoxAt pub n := hk
    change (pub.prm.α : ℝ) * clampField pub n (a28.fieldQ n) G T k t = _
    simp [clampField, h']
  · intro L L' u
    simp only [runWalkOps, Codec.decode_encode, runWalkMetaAt, ec, ratDecode_encRat,
      A37Finite.accNum, RatEvaluators.toFinite, (ev n).accEval_rat]
    rw [← runNatFloor_ratCast]
    push_cast
    rfl

end WalkComponents

private theorem n_le_encQVec_length {n : ℕ} (y : Fin n → ℚ) : n ≤ (encQVec y).length := by
  have h := Codec.list_encode_length ratCodec (List.ofFn y)
  rw [List.length_ofFn] at h
  have h' : 2 * n + 1 ≤ (encQVec y).length := by
    simpa [encQVec, listEncode_eq_encList, show ratCodec.encode = Cited.encRat from rfl] using h
  omega

/-- Compile the complete loop using the proved polynomial bound on its reachable states. -/
theorem pc_runWalkLoop {op : RunWalkOps} (hp : op.Computable) :
    ∃ W : ℕ × RunWalkState → RunWalkState,
      PolyComputable (unaryCodec.prod runWalkCodec) runWalkCodec W ∧
      ∀ {n m : ℕ} {Sk : Type} {I : A37Inputs n Sk (Fin m → Bool)} {F : A37Finite I}
        {G : KSMain.Graph n} {T : Sk} {env : List Bool}
        (_ho : op.Spec F G T env) (j : ℕ) (y : Fin n → ℚ) (l : List Bool),
        W (j, (env, m, encQVec y, [], l)) = (runWalkStep op)^[j] (env, m, encQVec y, [], l) := by
  obtain ⟨p, ep⟩ := runWalk_size_bound hp
  obtain ⟨W, hW, eW⟩ := pc_runWalkIter hp
  let src := unaryCodec.prod runWalkCodec
  let q := p + X
  have hB : PolyComputable src unaryCodec (fun x => q.eval (src.encode x).length) :=
    ⟨_, PolyBit.unaryPoly q, fun _ => rfl⟩
  refine ⟨_, hW.comp ((pc_unaryToNat.comp PolyComputable.fst).pair
    (hB.pair PolyComputable.snd)), ?_⟩
  intro n m Sk I F G T env ho j y l
  let u := (src.encode (j, (env, m, encQVec y, [], l))).length
  have hh : u = 2 * j + 2 * env.length + 2 * m + 2 * (encQVec y).length +
      2 * (runMemoCodec.encode []).length + 5 + l.length := by
    simp [u, src, runWalkCodec, bitPair_length]
    omega
  have hj : j ≤ u := by omega
  apply eW
  · simp [q]
    omega
  · intro k hk
    have hn := n_le_encQVec_length y
    have h := ep ho y l u (by omega) (by omega) (by omega) (by omega) (by omega) k (hk.trans hj)
    exact h.trans (by change p.eval u ≤ q.eval u; simp only [q, eval_add, eval_X]; omega)

end

end PurePrivacy1694.KST81
