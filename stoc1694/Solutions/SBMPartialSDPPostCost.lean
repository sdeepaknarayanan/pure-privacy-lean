import Solutions.SBMPartialSDPRepair
import Solutions.KSA27VectorCost

/-! Polynomial bit repair and value evaluation of an encoded GLS answer. -/

namespace PurePrivacy1694.SBMPartial.A18

open KST81 KST81.A24 KST81.A27 PolyComputable
open scoped BigOperators

private abbrev repairArgsCodec := (ratCodec.prod ratCodec).prod (vec.prod vec)

private def repairVec (r δ : ℚ) (b q : List ℚ) : List ℚ :=
  let θ := δ / (r + δ)
  runVecAdd (runVecScale (1 - θ) q) (runVecScale θ b)

private theorem pc_repairVec : PolyComputable repairArgsCodec vec
    (fun x => repairVec x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hr : PolyComputable repairArgsCodec ratCodec (fun x => x.1.1) := fst.comp fst
  have hd : PolyComputable repairArgsCodec ratCodec (fun x => x.1.2) := snd.comp fst
  have hb : PolyComputable repairArgsCodec vec (fun x => x.2.1) := fst.comp snd
  have hq : PolyComputable repairArgsCodec vec (fun x => x.2.2) := snd.comp snd
  have ht := ratArithContract.div.comp (hd.pair (ratArithContract.add.comp (hr.pair hd)))
  have ht' := ratArithContract.sub.comp ((const 1).pair ht)
  have h1 := pc_runVecScale.comp (ht'.pair hq)
  have h2 := pc_runVecScale.comp (ht.pair hb)
  exact (pc_runVecAdd.comp (h1.pair h2)).congr (fun _ => rfl)

private theorem repairVec_eq {D : ℕ} (r δ : ℚ) (b q : Fin D → ℚ) :
    repairVec r δ (List.ofFn b) (List.ofFn q) = List.ofFn (sdpRepairPoint b r δ q) := by
  simp only [repairVec, sdpRepairPoint, runVecScale_ofFn, runVecAdd_ofFn]
  exact congrArg List.ofFn (funext fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul])

private abbrev PostParams := (ℚ × ℚ) × List ℚ × List ℚ × ℚ
private abbrev paramsCodec := (ratCodec.prod ratCodec).prod (vec.prod (vec.prod ratCodec))
private abbrev quoteCodec := Codec.bits.prod paramsCodec

/-- The repaired point, exact objective value and upper interval endpoint. -/
abbrev repairIntervalCodec : Codec (List ℚ × ℚ × ℚ) := vec.prod (ratCodec.prod ratCodec)

/-- A weak-optimization query together with exact rational postprocessing data. -/
def repairQuote {D : ℕ} (query : List Bool) (b a : Fin D → ℚ) (r δ ε : ℚ) : List Bool :=
  quoteCodec.encode (query, (r, δ), List.ofFn b, List.ofFn a, ε)

private abbrev successCodec := paramsCodec.prod vec

private def repairResult (p : PostParams) (q : List ℚ) : List ℚ × ℚ × ℚ :=
  let z := repairVec p.1.1 p.1.2 p.2.1 q
  let v := dot p.2.2.1 z
  (z, v, v + p.2.2.2)

private theorem pc_repairResult : PolyComputable successCodec repairIntervalCodec
    (fun x => repairResult x.1 x.2) := by
  have hv : PolyComputable successCodec vec
      (fun x => repairVec x.1.1.1 x.1.1.2 x.1.2.1 x.2) :=
    (pc_repairVec.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair snd))).congr
      (fun _ => rfl)
  have ha : PolyComputable successCodec vec (fun x => x.1.2.2.1) :=
    fst.comp (snd.comp (snd.comp fst))
  have hε : PolyComputable successCodec ratCodec (fun x => x.1.2.2.2) :=
    snd.comp (snd.comp (snd.comp fst))
  have hval := pc_dot.comp (ha.pair hv)
  exact (hv.pair (hval.pair (ratArithContract.add.comp (hval.pair hε)))).congr (fun _ => rfl)

private def runRepair (opt : List Bool → List Bool) (x : List Bool × PostParams) :
    List ℚ × ℚ × ℚ :=
  let result := readCitedOptVec (opt x.1)
  if result.1 then repairResult x.2 result.2 else ([], 0, 0)

private theorem pc_runRepair (opt : List Bool → List Bool) (ho : PolyBit opt) :
    PolyComputable quoteCodec repairIntervalCodec (runRepair opt) := by
  have hopt : PolyComputable quoteCodec (Codec.bool.prod vec)
      (fun x => readCitedOptVec (opt x.1)) := (pc_readCitedOptVec.comp (pc_runBits ho)).comp fst
  have hb : PolyComputable quoteCodec Codec.bool (fun x => (readCitedOptVec (opt x.1)).1) :=
    fst.comp hopt
  have hq : PolyComputable quoteCodec vec (fun x => (readCitedOptVec (opt x.1)).2) :=
    snd.comp hopt
  have hrep := pc_repairResult.comp (snd.pair hq)
  exact (cond hb hrep (const ([], 0, 0))).congr (fun _ => by
    simp only [runRepair, Bool.cond_eq_ite])

/-- A polynomial-bit optimizer can be postprocessed into the exact repaired
rational point and the two certified objective endpoints. -/
theorem poly_repairInterval (opt : List Bool → List Bool) (ho : PolyBit opt) :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {D : ℕ} (query : List Bool) (b a q : Fin D → ℚ) (r δ ε : ℚ),
        opt query = Cited.encOptVec (some q) →
        let z := sdpRepairPoint b r δ q
        let v := ∑ k, a k * z k
        f (repairQuote query b a r δ ε) = repairIntervalCodec.encode (List.ofFn z, v, v + ε) := by
  obtain ⟨f, hf, he⟩ := pc_runRepair opt ho
  refine ⟨f, hf, fun {D} query b a q r δ ε h => ?_⟩
  let z := sdpRepairPoint b r δ q
  let v := ∑ k, a k * z k
  have e := he (query, (r, δ), List.ofFn b, List.ofFn a, ε)
  change f (repairQuote query b a r δ ε) =
    repairIntervalCodec.encode (runRepair opt (query, (r, δ), List.ofFn b, List.ofFn a, ε)) at e
  rw [e]
  unfold runRepair
  rw [h, readCitedOptVec_some]
  simp only [if_true, repairResult, repairVec_eq, dot_ofFn]

/-- The same computation exposes the rational interval in the canonical two-number
word used by certified numerical oracles. -/
theorem poly_repairIntervalEndpoints (opt : List Bool → List Bool) (ho : PolyBit opt) :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {D : ℕ} (query : List Bool) (b a q : Fin D → ℚ) (r δ ε : ℚ),
        opt query = Cited.encOptVec (some q) →
        let z := sdpRepairPoint b r δ q
        let v := ∑ k, a k * z k
        f (repairQuote query b a r δ ε) = bitPair (Cited.encRat v) (Cited.encRat (v + ε)) := by
  obtain ⟨g, hg, eg⟩ := poly_repairInterval opt ho
  refine ⟨fun w => bitSnd (g w), PolyBit.comp PolyBit.snd hg, ?_⟩
  intro D query b a q r δ ε h
  dsimp only
  rw [eg query b a q r δ ε h]
  simp only [repairIntervalCodec, Codec.prod_encode, bitSnd_bitPair, ratCodec_encode]

end PurePrivacy1694.SBMPartial.A18
