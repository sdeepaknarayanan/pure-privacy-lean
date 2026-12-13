import Solutions.SBMPartialMechanism
import Solutions.SBMPartialGridTape
import Solutions.SBMPartialGridRowTape

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open KST81 KSA37 KSMain PolyComputable

set_option maxHeartbeats 3000000

namespace Numerics

variable {C₀ : ℕ} {ε₀ : ℚ}

private theorem width_pos (n C₀ : ℕ) (ε₀ : ℚ) (hn : 2 ≤ n) (hC : 0 < C₀) (hε : 0 < ε₀) :
    0 < Grid.scoreWidth (sketchLambda ε₀) (sketchRowTolerance n C₀ ε₀) := by
  have hk : 0 < C₀ * n := by positivity
  have hM := sketchMesh_pos (by omega : 0 < n) hC
  have hl : 0 < sketchLambda ε₀ := by unfold sketchLambda; positivity
  have ha : 0 < Grid.logError (sketchLambda ε₀) := by
    unfold Grid.logError
    exact lt_min (by positivity) (by norm_num)
  have hs : 0 < sketchStepCount n C₀ ε₀ := by
    unfold sketchStepCount Grid.steps walkSteps
    positivity
  unfold Grid.scoreWidth sketchRowTolerance Grid.rowWidth Grid.walkError
  positivity

def rawPoint (n C₀ : ℕ) (v : List ℕ) : List ℚ :=
  Grid.rationalPoint (sketchMesh n C₀) (sketchRadius n) v

@[simp] theorem rawPoint_eq {n C₀ : ℕ} (v : SketchVertex n C₀) :
    rawPoint n C₀ (Grid.encodeVertex v) = List.ofFn (meshPointQ v) :=
  Grid.rationalPoint_eq (sketchRadius n) v

theorem poly_rawPoint (C₀ : ℕ) :
    PolyComputable (unaryCodec.prod Grid.vertexCodec) runVecCodec
      (fun p : ℕ × List ℕ => rawPoint p.1 C₀ p.2) := by
  have n : PolyComputable (unaryCodec.prod Grid.vertexCodec) unaryCodec Prod.fst := fst
  have mesh := (pc_unaryToNat.comp (poly_sketchMesh C₀)).comp n
  have radius := poly_sketchRadius.comp n
  exact (Grid.poly_rationalPoint.comp ((mesh.pair radius).pair snd)).congr fun _ => rfl

private def queryAtVertex (C₀ : ℕ) (score : RawScoreInput → ℚ × ℚ)
    (p : RawContext × ℚ × List ℕ) : ℚ × ℚ :=
  score (p.1, p.2.1, rawPoint p.1.1 C₀ p.2.2)

private theorem poly_queryAtVertex (C₀ : ℕ) {score : RawScoreInput → ℚ × ℚ}
    (h : PolyComputable rawScoreCodec Grid.intervalCodec score) :
    PolyComputable (Grid.scoreInputCodec rawContextCodec) Grid.intervalCodec (queryAtVertex C₀ score) := by
  let c := Grid.scoreInputCodec rawContextCodec
  have e : PolyComputable c rawContextCodec Prod.fst := fst
  have n : PolyComputable c unaryCodec (fun p => p.1.1) := fst.comp e
  have ζ : PolyComputable c ratCodec (fun p => p.2.1) := fst.comp snd
  have v : PolyComputable c Grid.vertexCodec (fun p => p.2.2) := snd.comp snd
  exact (h.comp (e.pair (ζ.pair ((poly_rawPoint C₀).comp (n.pair v))))).congr fun _ => rfl

private theorem chunks_roundtrip (q T : ℕ) (bits : List Bool) :
    (chunks q T bits).map (fun b => List.ofFn (takeBlock q b)) = chunks q T bits := by
  induction T generalizing bits with
  | zero => rfl
  | succ T ih => simp only [chunks, List.map_cons, ih, takeList, takeBlock_ofFn]

theorem poly_gridProgram (N : Numerics C₀ ε₀) (hC : 0 < C₀) (hε : 0 < ε₀)
    (hN : N.Computable) :
    ∃ f : RawContext × List Bool → List ℕ,
      PolyComputable (rawContextCodec.prod Codec.bits) Grid.vertexCodec f ∧
      ∀ {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (l : List Bool), 2 ≤ n →
        f ((n, encodeGraph G, encSketch ξ), l) = Grid.encodeVertex ((N.sketchProgram G ξ).run l) := by
  obtain ⟨score, hp, he⟩ := hN.score
  let I := queryAtVertex C₀ score
  let table := Grid.rawLowerTable I
  obtain ⟨stepRun, hrun, es⟩ := Grid.poly_tapeRun (Grid.poly_rawLowerTable (poly_queryAtVertex C₀ hp))
  let c := rawContextCodec.prod Codec.bits
  have e : PolyComputable c rawContextCodec Prod.fst := fst
  have n : PolyComputable c unaryCodec (fun p => p.1.1) := fst.comp e
  have tape : PolyComputable c Codec.bits Prod.snd := snd
  have k := (pc_unaryMul.comp ((const C₀).pair n))
  have m := pc_unaryToNat.comp ((poly_sketchMesh C₀).comp n)
  have sched := (poly_sketchSchedule C₀ hε).comp n
  have t := fst.comp sched
  have q := fst.comp (snd.comp sched)
  have ζ := snd.comp (snd.comp sched)
  have qword : PolyComputable unaryCodec Codec.bits unary := ⟨id, PolyBit.id, fun _ => rfl⟩
  have blocks := pc_chunks.comp (q.pair (t.pair tape))
  have first := (A24.pc_a24Replicate Codec.nat 0).comp k
  have lam : PolyComputable c ratCodec (fun _ => sketchLambda ε₀) := const _
  have context := k.pair (m.pair (lam.pair (ζ.pair e)))
  have state := m.pair ((qword.comp q).pair (context.pair (first.pair blocks)))
  have output : PolyComputable (Grid.tapeStateCodec (Grid.rowContextCodec rawContextCodec))
      Grid.vertexCodec (fun s => s.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  refine ⟨_, output.comp (hrun.comp ((pc_unaryToNat.comp t).pair state)), ?_⟩
  intro n G ξ l hn
  let q := sketchBlockSize n C₀ ε₀
  let t := sketchStepCount n C₀ ε₀
  let M := sketchMesh n C₀
  let ctx := (C₀ * n, M, sketchLambda ε₀, sketchRowTolerance n C₀ ε₀, n, encodeGraph G, encSketch ξ)
  let b := chunks q t l
  let s := (M, unary q, ctx, List.replicate (C₀ * n) 0, b)
  change (stepRun (t, s)).2.2.2.1 = _
  rw [es t s (by simp [s, b])]
  have htable (v : SketchVertex n C₀) :
      table (ctx, Grid.encodeVertex v) = List.ofFn (N.lower G ξ v) := by
    unfold table ctx
    rw [Grid.rawLowerTable_eq]
    have heq :
        (fun w : SketchVertex n C₀ => I ((n,encodeGraph G,encSketch ξ),
          Grid.scoreWidth (sketchLambda ε₀) (sketchRowTolerance n C₀ ε₀), Grid.encodeVertex w)) =
        (fun w => N.score G ξ (meshPointQ w)
          (Grid.scoreWidth (sketchLambda ε₀) (sketchRowTolerance n C₀ ε₀))) := by
      funext w
      unfold I queryAtVertex
      rw [rawPoint_eq]
      exact he G ξ w _ hn (width_pos n C₀ ε₀ hn hC hε)
    rw [heq]
    rfl
  have hv : List.replicate (C₀ * n) 0 = Grid.encodeVertex (start n C₀) := by
    simp [Grid.encodeVertex, start, List.ofFn_const]
  let blocks := b.map (takeBlock q)
  have hb : blocks.map List.ofFn = b := by simp only [blocks, List.map_map, Function.comp_def, b, chunks_roundtrip]
  have hnum : t = blocks.length := by simp [blocks, b]
  unfold s
  rw [hv, ← hb, hnum, Grid.tapeRun_simulates table ctx (N.lower G ξ) htable]
  rw [sketchProgram, walkProgram_run]

end Numerics
end PurePrivacy1694.SBMPartial
