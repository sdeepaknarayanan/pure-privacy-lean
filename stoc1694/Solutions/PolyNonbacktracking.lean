import Solutions.PolyGraphDecode
import Solutions.PolyMatrixMultiply

set_option autoImplicit false

/-!
# Exact nonbacktracking walk counts at a fixed length

For a fixed walk length, enumerate vertex tuples by a fixed depth of list maps
and sums. A tuple contributes one exactly when its endpoints, edges and
no-return-in-two-steps condition match the canonical walk definition.
-/

namespace PurePrivacy1694.PolyCertificate

open scoped BigOperators
open PolyComputable
open PolyRational (citedCodec)
open PolyElimination (Grid gridCodec vecCodec poly_list_sumRat)

private abbrev natListCodec := Codec.list Codec.nat
private abbrev walkEnvCodec := boolGridCodec.prod (Codec.nat.prod Codec.nat)
private abbrev WalkEnv := BoolGrid × ℕ × ℕ
private abbrev pathArgsCodec := walkEnvCodec.prod natListCodec
private abbrev indexedPathCodec := pathArgsCodec.prod Codec.nat

private theorem mapCtx_pc {σ α β : Type*} {cs : Codec σ} {ca : Codec α} {cb : Codec β}
    {f : σ × α → β} (hf : PolyComputable (cs.prod ca) cb f) :
    PolyComputable (cs.prod (Codec.list ca)) (Codec.list cb)
      (fun t : σ × List α => t.2.map (fun a => f (t.1, a))) :=
  (list_mapWithIndex (hf.comp (fst.pair (snd.comp snd)))).congr (fun t => by
    apply List.ext_getElem <;> simp)

private theorem mapOf_pc {σ α β : Type*} {cs : Codec σ} {ca : Codec α} {cb : Codec β}
    {f : σ × α → β} {l : σ → List α}
    (hf : PolyComputable (cs.prod ca) cb f)
    (hl : PolyComputable cs (Codec.list ca) l) :
    PolyComputable cs (Codec.list cb) (fun s => (l s).map (fun a => f (s, a))) :=
  (mapCtx_pc hf).comp (id.pair hl)

private theorem and_pc {σ : Type*} {c : Codec σ} {f g : σ → Bool}
    (hf : PolyComputable c Codec.bool f) (hg : PolyComputable c Codec.bool g) :
    PolyComputable c Codec.bool (fun s => f s && g s) :=
  (bool_fun₂ Bool.and).comp (hf.pair hg)

private theorem eq_pc : PolyComputable (Codec.nat.prod Codec.nat) Codec.bool
    (fun t : ℕ × ℕ => decide (t.1 = t.2)) :=
  (and_pc nat_le (nat_le.comp (snd.pair fst))).congr (fun _ => by simp [le_antisymm_iff])

private theorem allFixed_pc {σ α : Type*} {cs : Codec σ} {ca : Codec α}
    {test : σ × α → Bool} (ht : PolyComputable (cs.prod ca) Codec.bool test) (xs : List α) :
    PolyComputable cs Codec.bool (fun s => xs.all (fun a => test (s, a))) := by
  induction xs with
  | nil => exact const true
  | cons a xs ih => exact and_pc (ht.comp (id.pair (const a))) ih

private def vertices (g : BoolGrid) : List ℕ := List.range g.length

private theorem vertices_pc : PolyComputable boolGridCodec natListCodec vertices :=
  list_range_length

private def vertex (p : List ℕ) (i : ℕ) : ℕ := p[i]?.getD 0

private def edge (g : BoolGrid) (i j : ℕ) : Bool := ((g[i]?.getD [])[j]?).getD false

private theorem vertex_pc : PolyComputable (natListCodec.prod Codec.nat) Codec.nat
    (fun t : List ℕ × ℕ => vertex t.1 t.2) := list_getD 0

private theorem edge_pc : PolyComputable walkEnvCodec Codec.bool
    (fun t : WalkEnv => edge t.1 t.2.1 t.2.2) :=
  (list_getD false).comp (((list_getD []).comp (fst.pair (fst.comp snd))).pair
    (snd.comp snd))

private def edgeAt (t : (WalkEnv × List ℕ) × ℕ) : Bool :=
  edge t.1.1.1 (vertex t.1.2 t.2) (vertex t.1.2 (t.2 + 1))

private def noReturnAt (t : (WalkEnv × List ℕ) × ℕ) : Bool :=
  !decide (vertex t.1.2 t.2 = vertex t.1.2 (t.2 + 2))

private theorem edgeAt_pc : PolyComputable indexedPathCodec Codec.bool edgeAt := by
  have g : PolyComputable indexedPathCodec boolGridCodec (fun t => t.1.1.1) :=
    fst.comp (fst.comp fst)
  have p : PolyComputable indexedPathCodec natListCodec (fun t => t.1.2) :=
    snd.comp fst
  have i : PolyComputable indexedPathCodec Codec.nat (fun t => t.2) := snd
  have u := vertex_pc.comp (p.pair i)
  have v := vertex_pc.comp (p.pair (nat_succ.comp i))
  exact edge_pc.comp (g.pair (u.pair v))

private theorem noReturnAt_pc : PolyComputable indexedPathCodec Codec.bool noReturnAt := by
  have p : PolyComputable indexedPathCodec natListCodec (fun t => t.1.2) :=
    snd.comp fst
  have i : PolyComputable indexedPathCodec Codec.nat (fun t => t.2) := snd
  have u := vertex_pc.comp (p.pair i)
  have v := vertex_pc.comp (p.pair (nat_add.comp (i.pair (const 2))))
  exact (bool_fun Bool.not).comp (eq_pc.comp (u.pair v))

private def legal (l : ℕ) (t : WalkEnv × List ℕ) : Bool :=
  decide (vertex t.2 0 = t.1.2.1) &&
    (decide (vertex t.2 l = t.1.2.2) &&
      ((List.range l).all (fun a => edgeAt (t, a)) &&
        (List.range (l - 1)).all (fun a => noReturnAt (t, a))))

private theorem legal_pc (l : ℕ) : PolyComputable pathArgsCodec Codec.bool (legal l) := by
  have p : PolyComputable pathArgsCodec natListCodec (fun t => t.2) := snd
  have start : PolyComputable pathArgsCodec Codec.nat (fun t => t.1.2.1) :=
    fst.comp (snd.comp fst)
  have dest : PolyComputable pathArgsCodec Codec.nat (fun t => t.1.2.2) :=
    snd.comp (snd.comp fst)
  have atStart := eq_pc.comp ((vertex_pc.comp (p.pair (const 0))).pair start)
  have atDest := eq_pc.comp ((vertex_pc.comp (p.pair (const l))).pair dest)
  exact and_pc atStart (and_pc atDest
    (and_pc (allFixed_pc edgeAt_pc _) (allFixed_pc noReturnAt_pc _)))

private def score (l : ℕ) (t : WalkEnv × List ℕ) : ℚ :=
  bif legal l t then 1 else 0

private theorem score_pc (l : ℕ) : PolyComputable pathArgsCodec citedCodec (score l) :=
  cond (legal_pc l) (const 1) (const 0)

private def tupleSum {σ : Type*} (f : σ × List ℕ → ℚ) :
    ℕ → σ × List ℕ × List ℕ → ℚ
  | 0, t => f (t.1, t.2.2)
  | m + 1, t => (t.2.1.map (fun v => tupleSum f m (t.1, t.2.1, t.2.2 ++ [v]))).sum

set_option maxHeartbeats 1500000 in
private theorem tupleSum_pc {σ : Type*} {cs : Codec σ} {f : σ × List ℕ → ℚ}
    (hf : PolyComputable (cs.prod natListCodec) citedCodec f) (m : ℕ) :
    PolyComputable (cs.prod (natListCodec.prod natListCodec)) citedCodec (tupleSum f m) := by
  induction m with
  | zero => exact hf.comp (fst.pair (snd.comp snd))
  | succ m ih =>
    let c := cs.prod (natListCodec.prod natListCodec)
    let ci := c.prod Codec.nat
    have env : PolyComputable ci cs (fun t => t.1.1) := fst.comp fst
    have candidates : PolyComputable ci natListCodec (fun t => t.1.2.1) :=
      fst.comp (snd.comp fst)
    have pref : PolyComputable ci natListCodec (fun t => t.1.2.2) :=
      snd.comp (snd.comp fst)
    have added : PolyComputable ci natListCodec (fun t => [t.2]) :=
      list_cons.comp (snd.pair (const []))
    have extended := list_append.comp (pref.pair added)
    have go := ih.comp (env.pair (candidates.pair extended))
    have choices : PolyComputable c natListCodec (fun t => t.2.1) := fst.comp snd
    exact poly_list_sumRat.comp (mapOf_pc go choices)

private def countCell (l : ℕ) (t : WalkEnv) : ℚ :=
  tupleSum (score l) (l + 1) (t, vertices t.1, [])

private theorem countCell_pc (l : ℕ) : PolyComputable walkEnvCodec citedCodec (countCell l) :=
  (tupleSum_pc (score_pc l) (l + 1)).comp
    (id.pair ((vertices_pc.comp fst).pair (const [])))

/-- Compute exact counts of length-`l` nonbacktracking walks on a Boolean
adjacency grid. -/
def runtimeWalk (l : ℕ) (g : BoolGrid) : Grid :=
  (vertices g).map (fun i => (vertices g).map (fun j => countCell l (g, i, j)))

set_option maxHeartbeats 1500000 in
/-- For every fixed `l`, the walk counts are computed by one PolyBit map for
all grid dimensions. -/
theorem poly_runtimeWalk (l : ℕ) :
    PolyComputable boolGridCodec gridCodec (runtimeWalk l) := by
  let c := boolGridCodec.prod Codec.nat
  have cell : PolyComputable (c.prod Codec.nat) citedCodec
      (fun t : (BoolGrid × ℕ) × ℕ => countCell l (t.1.1, t.1.2, t.2)) :=
    (countCell_pc l).comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  have row := mapOf_pc cell (vertices_pc.comp fst)
  exact mapOf_pc row vertices_pc

/-! ### Agreement with canonical walks -/

private def encodePath {m n : ℕ} (w : Fin m → Fin n) : List ℕ :=
  List.ofFn (fun a => (w a).val)

private theorem range_ofFn (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem map_range {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [range_ofFn, List.map_ofFn]
  rfl

private theorem tupleSum_encode {σ : Type*} (f : σ × List ℕ → ℚ)
    (n m : ℕ) (e : σ) (pref : List ℕ) :
    tupleSum f m (e, List.range n, pref) =
      ∑ w : Fin m → Fin n, f (e, pref ++ encodePath w) := by
  induction m generalizing pref with
  | zero => simp [tupleSum, encodePath]
  | succ m ih =>
    rw [tupleSum, map_range, List.sum_ofFn]
    simp_rw [ih]
    symm
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin n)).sum_comp
        (fun w => f (e, pref ++ encodePath w)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    change f (e, pref ++ encodePath (Fin.cons i w)) = _
    simp [encodePath, List.ofFn_succ, List.append_assoc]

private theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    ((List.ofFn f)[i.val]?).getD d = f i := by
  rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]

private theorem vertex_encode {m n : ℕ} (w : Fin m → Fin n) (a : Fin m) :
    vertex (encodePath w) a.val = (w a).val :=
  getD_ofFn (fun i => (w i).val) a 0

private theorem edge_encode {n : ℕ} (g : Fin n → Fin n → Bool) (i j : Fin n) :
    edge (encodeBoolGrid g) i.val j.val = g i j := by
  unfold edge encodeBoolGrid
  rw [getD_ofFn, getD_ofFn]

private theorem edges_encode {n l : ℕ} (g : Fin n → Fin n → Bool)
    (w : Fin (l + 1) → Fin n) (i j : ℕ) :
    (List.range l).all (fun a => edgeAt (((encodeBoolGrid g, i, j), encodePath w), a)) = true ↔
      ∀ a b : Fin (l + 1), a.val + 1 = b.val → g (w a) (w b) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h a b hab
    have ha : a.val < l := by have := b.isLt; omega
    have hx := h a.val (List.mem_range.mpr ha)
    change edge (encodeBoolGrid g) (vertex (encodePath w) a.val)
      (vertex (encodePath w) (a.val + 1)) = true at hx
    rwa [hab, vertex_encode, vertex_encode, edge_encode] at hx
  · intro h a ha
    have ha' := List.mem_range.mp ha
    let a' : Fin (l + 1) := ⟨a, by omega⟩
    let b' : Fin (l + 1) := ⟨a + 1, by omega⟩
    change edge (encodeBoolGrid g) (vertex (encodePath w) a'.val)
      (vertex (encodePath w) b'.val) = true
    rw [vertex_encode, vertex_encode, edge_encode]
    exact h a' b' rfl

private theorem returns_encode {n l : ℕ} (g : Fin n → Fin n → Bool)
    (w : Fin (l + 1) → Fin n) (i j : ℕ) :
    (List.range (l - 1)).all
      (fun a => noReturnAt (((encodeBoolGrid g, i, j), encodePath w), a)) = true ↔
      ∀ a b : Fin (l + 1), a.val + 2 = b.val → w a ≠ w b := by
  rw [List.all_eq_true]
  constructor
  · intro h a b hab
    have ha : a.val < l - 1 := by have := b.isLt; omega
    have hx := h a.val (List.mem_range.mpr ha)
    change (!decide (vertex (encodePath w) a.val = vertex (encodePath w) (a.val + 2))) =
      true at hx
    rw [hab, vertex_encode, vertex_encode] at hx
    simpa [Fin.val_inj] using hx
  · intro h a ha
    have ha' := List.mem_range.mp ha
    let a' : Fin (l + 1) := ⟨a, by omega⟩
    let b' : Fin (l + 1) := ⟨a + 2, by omega⟩
    change (!decide (vertex (encodePath w) a'.val = vertex (encodePath w) b'.val)) = true
    rw [vertex_encode, vertex_encode]
    simpa [Fin.val_inj] using h a' b' rfl

private theorem legal_encode {n l : ℕ} (g : Fin n → Fin n → Bool)
    (w : Fin (l + 1) → Fin n) (i j : Fin n) :
    legal l ((encodeBoolGrid g, i.val, j.val), encodePath w) = true ↔
      w 0 = i ∧ w (Fin.last l) = j ∧
      (∀ a b : Fin (l + 1), a.val + 1 = b.val → g (w a) (w b) = true) ∧
      (∀ a b : Fin (l + 1), a.val + 2 = b.val → w a ≠ w b) := by
  have h₀ : vertex (encodePath w) 0 = (w 0).val := by
    simpa using vertex_encode w (0 : Fin (l + 1))
  have hl : vertex (encodePath w) l = (w (Fin.last l)).val :=
    vertex_encode w (Fin.last l)
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, h₀, hl, Fin.val_inj,
    edges_encode, returns_encode]

private theorem countCell_encode {n : ℕ} (B l : ℕ) (G : KSMain.Graph n) (i j : Fin n) :
    countCell l (encodeBoolGrid (KSMain.truncAdj B G), i.val, j.val) =
      (KSMain.nbWalks B l G i j : ℚ) := by
  have hn : vertices (encodeBoolGrid (KSMain.truncAdj B G)) = List.range n := by
    simp [vertices, encodeBoolGrid]
  unfold countCell
  rw [hn, tupleSum_encode]
  unfold KSMain.nbWalks
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [score, Bool.cond_eq_ite]
  exact if_congr (legal_encode (KSMain.truncAdj B G) w i j) rfl rfl

/-- The runtime matrix entries equal the canonical nonbacktracking counts. -/
theorem runtimeWalk_encode {n : ℕ} (B l : ℕ) (G : KSMain.Graph n) :
    runtimeWalk l (encodeBoolGrid (KSMain.truncAdj B G)) =
      PolyMatrix.encodeRect (fun i j => (KSMain.nbWalks B l G i j : ℚ)) := by
  have hn : vertices (encodeBoolGrid (KSMain.truncAdj B G)) = List.range n := by
    simp [vertices, encodeBoolGrid]
  unfold runtimeWalk PolyMatrix.encodeRect
  rw [hn, map_range]
  apply congrArg List.ofFn
  funext i
  rw [map_range]
  apply congrArg List.ofFn
  funext j
  exact countCell_encode B l G i j

end PurePrivacy1694.PolyCertificate
