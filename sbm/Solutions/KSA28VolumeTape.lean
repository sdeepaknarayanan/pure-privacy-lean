import Solutions.KSRunWalk

set_option autoImplicit false

/-! Decode and rescale a cited volume estimate on a fixed-length block of fair bits. -/

namespace PurePrivacy1694.KST81.A28

open Polynomial PolyComputable MeasureTheory KSA37

/-- Use the volume algorithm's prescribed prefix, and rescale its decoded rational answer. -/
def volumeTapeEstimate (V : RandAlg) (scale : ℚ) (input tape : List Bool) : ℚ :=
  scale * ratDecode (V.run input (takeList (V.bits.eval input.length) tape))

theorem pc_volumeTapeEstimate (V : RandAlg) :
    PolyComputable (ratCodec.prod (Codec.bits.prod Codec.bits)) ratCodec
      (fun x => volumeTapeEstimate V x.1 x.2.1 x.2.2) := by
  let c := ratCodec.prod (Codec.bits.prod Codec.bits)
  have hscale : PolyComputable c ratCodec Prod.fst := fst
  have hinput : PolyComputable c Codec.bits (fun x => x.2.1) := fst.comp snd
  have htape : PolyComputable c Codec.bits (fun x => x.2.2) := snd.comp snd
  have hb : PolyComputable Codec.bits unaryCodec (fun w => V.bits.eval w.length) :=
    ⟨_, PolyBit.unaryPoly V.bits, fun _ => rfl⟩
  have hprefix := pc_takeList.comp ((hb.comp hinput).pair htape)
  have h := (pc_runBits V.polyBit).comp ((pc_runEncode (Codec.bits.prod Codec.bits)).comp
    (hinput.pair hprefix))
  exact ratArithContract.mul.comp (hscale.pair (pc_runRatDecode.comp h))

/-- Passing the prescribed prefix of a uniform padded block preserves the cited algorithm's law. -/
theorem volumeTape_law (V : RandAlg) (input : List Bool) {M : ℕ}
    (hM : V.bits.eval input.length ≤ M) :
    (PMF.uniformOfFintype (Fin M → Bool)).map
      (fun t => V.run input (takeList (V.bits.eval input.length) (List.ofFn t))) =
        V.law input := by
  unfold RandAlg.law
  rw [← uniform_map_takeBlock hM, PMF.map_comp]
  all_goals rfl

private theorem eventProb_compl {Y : Type*} (P : PMF Y) (E : Set Y) :
    KSMain.eventProb P Eᶜ = 1 - KSMain.eventProb P E := by
  let _ : MeasurableSpace Y := ⊤
  have hE : MeasurableSet E := MeasurableSpace.measurableSet_top
  unfold KSMain.eventProb
  rw [← P.toMeasure_apply_eq_toOuterMeasure_apply hE.compl,
    ← P.toMeasure_apply_eq_toOuterMeasure_apply hE, ← measureReal_def, ← measureReal_def,
    probReal_compl_eq_one_sub hE]

private theorem eventProb_mono {Y : Type*} (P : PMF Y) {E F : Set Y} (h : E ⊆ F) :
    KSMain.eventProb P E ≤ KSMain.eventProb P F := by
  have h1 : P.toOuterMeasure Set.univ = 1 :=
    (P.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hF : P.toOuterMeasure F ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (Set.subset_univ F)).trans h1.le)
  exact ENNReal.toReal_mono hF (measure_mono h)

/-- The cited relative-error guarantee transfers to the decoded and rescaled volume on a
fixed-size block. The bound includes every tape that fails to decode to a good estimate. -/
theorem volumeTape_failure (V : RandAlg) (input : List Bool) {M : ℕ}
    (hM : V.bits.eval input.length ≤ M) {scale : ℚ} (hs : 0 ≤ scale)
    {vol error δ : ℝ}
    (hLV : 1 - δ ≤ Cited.probOf (V.law input)
      {out | ∃ q : ℚ, out = Cited.encRat q ∧
        (1 - error) * vol ≤ (q : ℝ) ∧ (q : ℝ) ≤ (1 + error) * vol}) :
    KSMain.eventProb (PMF.uniformOfFintype (Fin M → Bool))
      {t | error * ((scale : ℝ) * vol) <
        |(volumeTapeEstimate V scale input (List.ofFn t) : ℝ) - (scale : ℝ) * vol|} ≤ δ := by
  let P := PMF.uniformOfFintype (Fin M → Bool)
  let out := fun t : Fin M → Bool => V.run input (takeList (V.bits.eval input.length) (List.ofFn t))
  let E : Set (List Bool) := {out | ∃ q : ℚ, out = Cited.encRat q ∧
    (1 - error) * vol ≤ (q : ℝ) ∧ (q : ℝ) ≤ (1 + error) * vol}
  let F : Set (Fin M → Bool) := {t | |(volumeTapeEstimate V scale input (List.ofFn t) : ℝ) -
    (scale : ℝ) * vol| ≤ error * ((scale : ℝ) * vol)}
  have hgood : 1 - δ ≤ KSMain.eventProb P (out ⁻¹' E) := by
    rw [← KSGlue.eventProb_map P out E, volumeTape_law V input hM]
    exact hLV
  have hsub : out ⁻¹' E ⊆ F := by
    intro t ht
    obtain ⟨q, eq, hlo, hhi⟩ := ht
    have hq : |(q : ℝ) - vol| ≤ error * vol := by
      rw [abs_le]
      constructor <;> nlinarith
    have hsr : (0 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hs
    change |((scale * ratDecode (out t) : ℚ) : ℝ) - (scale : ℝ) * vol| ≤ _
    rw [eq, ratDecode_encRat, Rat.cast_mul, ← mul_sub, abs_mul, abs_of_nonneg hsr]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hq hsr
  have hF := hgood.trans (eventProb_mono P hsub)
  have eqF : {t : Fin M → Bool | error * ((scale : ℝ) * vol) <
      |(volumeTapeEstimate V scale input (List.ofFn t) : ℝ) - (scale : ℝ) * vol|} = Fᶜ := by
    ext t
    simp only [F, Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  rw [eqF, eventProb_compl]
  linarith

end PurePrivacy1694.KST81.A28
