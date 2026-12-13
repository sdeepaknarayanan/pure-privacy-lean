import Solutions.SBMPartialSDPEvaluators
import Solutions.SBMPartialSDPPostCost

/-! Certified rational endpoints with actual PolyBit computation on quoted A.18 inputs. -/

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81

variable {N n p : ℕ}

/-- The exact GLS query and rational parameters of its repair. -/
def certifiedRepairQuote (index : Fin N ≃ Edge n) (T : Fin p → Fin n → Fin n → ℚ)
    (w : Fin p → ℚ) (shift : ℚ) (a : Fin N → ℚ) (weight ε : ℚ) : List Bool :=
  repairQuote (certifiedQuery index T w shift a weight ε) (center n p N) (liftedObjective a weight)
    (innerRadius n p) (optimizerTolerance n p a weight ε) ε

/-- The quote-to-interval program for the implemented penalized score. -/
theorem poly_quotedPenalizedInterval (hGLS : Cited.GLSWeakOptimization) :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {N n p : ℕ} (_hn : 1 ≤ n) (_hp : 0 < p) (index : Fin N ≃ Edge n) (G : Graph n)
        (σ : Fin p → Fin n → Fin n → Bool) (w : Fin p → ℚ) (_hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3)
        (Λ ε : ℚ) (_hΛ : 0 ≤ Λ) (_hε : 0 < ε),
        ∃ v : ℚ,
          f (certifiedRepairQuote index (signCoefficients σ) w (1 / 2)
            (empiricalCoefficients index G) Λ ε) = bitPair (Cited.encRat v) (Cited.encRat (v + ε)) ∧
          let M := penalizedScore G σ (Λ : ℝ) (WithLp.toLp 2 (Cited.toReal w))
          (v : ℝ) ≤ M ∧ M ≤ ((v + ε : ℚ) : ℝ) := by
  obtain ⟨opt, ho, hopt⟩ := penalizedInterval_of_GLS hGLS
  obtain ⟨f, hf, ef⟩ := poly_repairIntervalEndpoints opt ho
  refine ⟨f, hf, ?_⟩
  intro N n p hn hp index G σ w hw Λ ε hΛ hε
  let a := empiricalCoefficients index G
  let query := certifiedQuery index (signCoefficients σ) w (1 / 2) a Λ ε
  obtain ⟨q, hq, hlo, hhi⟩ := hopt hn hp index G σ w hw Λ ε hΛ hε
  refine ⟨objectiveValue a Λ (repairOutput n p a Λ ε q), ?_, hlo, hhi⟩
  exact ef query (center n p N) (liftedObjective a Λ) q (innerRadius n p)
    (optimizerTolerance n p a Λ ε) ε hq

/-- The quote-to-interval program for the empirical SDP optimum. -/
theorem poly_quotedEmpiricalInterval (hGLS : Cited.GLSWeakOptimization) :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {N n : ℕ} (_hn : 1 ≤ n) (index : Fin N ≃ Edge n) (G : Graph n)
        (ε : ℚ) (_hε : 0 < ε),
        ∃ v : ℚ,
          f (certifiedRepairQuote index (0 : Fin 1 → Fin n → Fin n → ℚ) 0 0
            (empiricalCoefficients index G) 0 ε) = bitPair (Cited.encRat v) (Cited.encRat (v + ε)) ∧
          (v : ℝ) ≤ empiricalOpt G ∧ empiricalOpt G ≤ ((v + ε : ℚ) : ℝ) := by
  obtain ⟨opt, ho, hopt⟩ := empiricalInterval_of_GLS hGLS
  obtain ⟨f, hf, ef⟩ := poly_repairIntervalEndpoints opt ho
  refine ⟨f, hf, ?_⟩
  intro N n hn index G ε hε
  let a := empiricalCoefficients index G
  let query := certifiedQuery index (0 : Fin 1 → Fin n → Fin n → ℚ) 0 0 a 0 ε
  obtain ⟨q, hq, hlo, hhi⟩ := hopt hn index G ε hε
  refine ⟨objectiveValue a 0 (repairOutput n 1 a 0 ε q), ?_, hlo, hhi⟩
  exact ef query (center n 1 N) (liftedObjective a 0) q (innerRadius n 1)
    (optimizerTolerance n 1 a 0 ε) ε hq

/-- The decoder emits the exact rational lifted coordinates. Inserting the
unit diagonal via the chart gives its feasible output matrix. -/
theorem poly_quotedDecoder (hGLS : Cited.GLSWeakOptimization) :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {N n p : ℕ} (_hn : 1 ≤ n) (_hp : 0 < p) (index : Fin N ≃ Edge n)
        (σ : Fin p → Fin n → Fin n → Bool) (w : Fin p → ℚ) (_hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3)
        (ε : ℚ) (_hε : 0 < ε),
        ∃ z : Fin (N + 1) → ℚ,
          f (certifiedRepairQuote index (signCoefficients σ) w 0 (0 : Fin N → ℚ) 1 ε) =
            encQVec z ∧
          let Xz := (corrMatrix index z).map (Rat.castHom ℝ)
          Xz ∈ elliptope n ∧
            ∀ X ∈ elliptope n, residual σ Xz (WithLp.toLp 2 (Cited.toReal w)) ≤
              residual σ X (WithLp.toLp 2 (Cited.toReal w)) + (ε : ℝ) := by
  obtain ⟨opt, ho, hopt⟩ := decoder_of_GLS hGLS
  obtain ⟨f, hf, ef⟩ := poly_repairInterval opt ho
  refine ⟨fun u => bitFst (f u), PolyBit.comp PolyBit.fst hf, ?_⟩
  intro N n p hn hp index σ w hw ε hε
  let a : Fin N → ℚ := 0
  let query := certifiedQuery index (signCoefficients σ) w 0 a 1 ε
  obtain ⟨q, hq, hX, hR⟩ := hopt hn hp index σ w hw ε hε
  let z := repairOutput n p a 1 ε q
  refine ⟨z, ?_, hX, hR⟩
  have e := ef query (center n p N) (liftedObjective a 1) q (innerRadius n p)
    (optimizerTolerance n p a 1 ε) ε hq
  change bitFst (f (repairQuote query (center n p N) (liftedObjective a 1)
    (innerRadius n p) (optimizerTolerance n p a 1 ε) ε)) = encQVec z
  rw [e]
  simp only [repairIntervalCodec, Codec.prod_encode, bitFst_bitPair]
  exact runVecCodec_ofFn z

end PurePrivacy1694.SBMPartial.A18
