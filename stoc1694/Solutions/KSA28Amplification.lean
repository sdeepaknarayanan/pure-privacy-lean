import Solutions.KSA28MedianCost
import Solutions.KSA28BlockTape
import Solutions.KSA28VolumeTape
import Solutions.PolyEvalLogPaper

set_option autoImplicit false

/-! Evaluate the amplified log-integral estimate using a flat finite tape. -/

namespace PurePrivacy1694.KST81.A28

open PolyComputable PolyEval

private abbrev paperCostCodec :=
  unaryCodec.prod (unaryCodec.prod ((Codec.list Codec.bool).prod
    (ratCodec.prod (ratCodec.prod ratCodec))))

private theorem pc_paperLogCost :
    PolyComputable paperCostCodec ratCodec
      (fun s => paperLogEstimate s.1 s.2.1 s.2.2.1.length s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2) := by
  refine poly_paperLogEstimate.encode_congr
    (fun s => (unary s.1, unary s.2.1, s.2.2)) (fun _ => rfl) ?_
  intro s
  simp [unary, PolyRational.citedCodec]

variable (V : RandAlg) (σ : ℚ) (k m reps width : ℕ → ℕ) (scale C lo hi : ℕ → ℚ)

private def clampedRun (n : ℕ) (query tape : List Bool) : ℚ :=
  rationalClamp (lo n) (hi n)
    (paperLogEstimate (k n) n (m n) σ (C n) (volumeTapeEstimate V (scale n) query tape))

private abbrev ampEnvCodec := unaryCodec.prod Codec.bits

private theorem pc_clampedRun
    (hk : PolyComputable unaryCodec unaryCodec k) (hm : PolyComputable unaryCodec unaryCodec m)
    (hs : PolyComputable unaryCodec ratCodec scale) (hC : PolyComputable unaryCodec ratCodec C)
    (hlo : PolyComputable unaryCodec ratCodec lo) (hhi : PolyComputable unaryCodec ratCodec hi) :
    PolyComputable (ampEnvCodec.prod Codec.bits) ratCodec
      (fun s => clampedRun V σ k m scale C lo hi s.1.1 s.1.2 s.2) := by
  let c := ampEnvCodec.prod Codec.bits
  have hn : PolyComputable c unaryCodec (fun s => s.1.1) := fst.comp fst
  have hq : PolyComputable c Codec.bits (fun s => s.1.2) := snd.comp fst
  have hv : PolyComputable c ratCodec (fun s => volumeTapeEstimate V (scale s.1.1) s.1.2 s.2) :=
    (pc_volumeTapeEstimate V).comp ((hs.comp hn).pair (hq.pair snd))
  have hdim := (A24.pc_a24Replicate Codec.bool true).comp (hm.comp hn)
  have hp : PolyComputable c paperCostCodec (fun s =>
      (k s.1.1, s.1.1, List.replicate (m s.1.1) true, σ, C s.1.1,
        volumeTapeEstimate V (scale s.1.1) s.1.2 s.2)) :=
    (hk.comp hn).pair (hn.pair (hdim.pair ((const (cβ := ratCodec) σ).pair ((hC.comp hn).pair hv))))
  have hlog : PolyComputable c ratCodec (fun s =>
      paperLogEstimate (k s.1.1) s.1.1 (m s.1.1) σ (C s.1.1)
        (volumeTapeEstimate V (scale s.1.1) s.1.2 s.2)) :=
    (pc_paperLogCost.comp hp).congr (fun s => by simp)
  have hclamp : PolyComputable c (ratCodec.prod (ratCodec.prod ratCodec)) (fun s =>
      (lo s.1.1, hi s.1.1, paperLogEstimate (k s.1.1) s.1.1 (m s.1.1) σ (C s.1.1)
        (volumeTapeEstimate V (scale s.1.1) s.1.2 s.2))) :=
    (hlo.comp hn).pair ((hhi.comp hn).pair hlog)
  exact (pc_rationalClamp.comp hclamp).congr (fun _ => rfl)

/-- Evaluate the log estimate on each block, clamp, and take the rational median. -/
def amplifiedEstimate (n : ℕ) (query tape : List Bool) : ℚ :=
  rationalMedian ((chunks (width n) (2 * reps n + 1) tape).map
    (clampedRun V σ k m scale C lo hi n query))

theorem pc_amplifiedEstimate
    (hk : PolyComputable unaryCodec unaryCodec k) (hm : PolyComputable unaryCodec unaryCodec m)
    (hr : PolyComputable unaryCodec unaryCodec reps)
    (hb : PolyComputable unaryCodec unaryCodec width)
    (hs : PolyComputable unaryCodec ratCodec scale) (hC : PolyComputable unaryCodec ratCodec C)
    (hlo : PolyComputable unaryCodec ratCodec lo) (hhi : PolyComputable unaryCodec ratCodec hi) :
    PolyComputable (unaryCodec.prod (Codec.bits.prod Codec.bits)) ratCodec
      (fun s => amplifiedEstimate V σ k m reps width scale C lo hi s.1 s.2.1 s.2.2) := by
  let c := unaryCodec.prod (Codec.bits.prod Codec.bits)
  have he : PolyComputable c ampEnvCodec (fun s => (s.1, s.2.1)) := fst.pair (fst.comp snd)
  have hr' : PolyComputable unaryCodec unaryCodec (fun n => 2 * reps n + 1) :=
    pc_unarySucc.comp (pc_unaryMul.comp ((const (cβ := unaryCodec) 2).pair hr))
  have ht : PolyComputable c Codec.bits (fun s => s.2.2) := snd.comp snd
  have hn : PolyComputable c unaryCodec Prod.fst := fst
  have hc := pc_chunks.comp ((hb.comp hn).pair ((hr'.comp hn).pair ht))
  have hp := pc_map (g := fun (e : ℕ × List Bool) t =>
    clampedRun V σ k m scale C lo hi e.1 e.2 t) (pc_clampedRun V σ k m scale C lo hi hk hm hs hC hlo hhi)
  exact (pc_rationalMedian.comp (hp.comp (he.pair hc))).congr (fun _ => rfl)

/-- On a flat tape of the declared length, the bit-computable estimate agrees with the real
median of the clamped log evaluations on the corresponding block vector. -/
theorem amplifiedEstimate_ofFn_cast (n : ℕ) (query : List Bool)
    (tape : Fin ((2 * reps n + 1) * width n) → Bool) :
    (amplifiedEstimate V σ k m reps width scale C lo hi n query (List.ofFn tape) : ℝ) =
      KSLogInt.median (fun i => KSLogInt.clamp (lo n : ℝ) (hi n : ℝ)
        (paperLogEstimate (k n) n (m n) σ (C n)
          (volumeTapeEstimate V (scale n) query
            (List.ofFn (blockTapeEquiv (2 * reps n + 1) (width n) tape i))) : ℝ)) := by
  rw [amplifiedEstimate, chunks_ofFn, List.map_ofFn, rationalMedian_ofFn_cast]
  congr 1
  funext i
  exact rationalClamp_cast _ _ _

theorem amplifiedEstimate_ofFn_bounds (n : ℕ) (query : List Bool)
    (tape : Fin ((2 * reps n + 1) * width n) → Bool) (h : lo n ≤ hi n) :
    let out := amplifiedEstimate V σ k m reps width scale C lo hi n query (List.ofFn tape)
    lo n ≤ out ∧ out ≤ hi n := by
  dsimp
  rw [amplifiedEstimate, chunks_ofFn, List.map_ofFn]
  exact rationalMedian_ofFn_bounds _ (fun i => (rationalClamp_bounds h _).1)
    (fun i => (rationalClamp_bounds h _).2)

end PurePrivacy1694.KST81.A28
