import Solutions.SBMPartialSDPObjective
import Solutions.SBMPartialSDPGLS
import Solutions.SBMPartialPenalized

/-! Exact A.18 score, empirical optimum and decoder guarantees from the cited GLS theorem. -/

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81
open scoped BigOperators

variable {N n p : ℕ}

def signCoefficients (σ : Fin p → Fin n → Fin n → Bool) : Fin p → Fin n → Fin n → ℚ :=
  fun l i j => if σ l i j then 1 else -1

private theorem signCoefficient_cast (σ : Fin p → Fin n → Fin n → Bool) (l : Fin p) (i j : Fin n) :
    realSketch (signCoefficients σ) l i j = sign (σ l i j) := by
  cases h : σ l i j <;> simp [realSketch, signCoefficients, sign, h]

private theorem signCoefficient_bounded (σ : Fin p → Fin n → Fin n → Bool) :
    ∀ l i j, |(signCoefficients σ l i j : ℝ)| ≤ 1 := by
  intro l i j
  change |realSketch (signCoefficients σ) l i j| ≤ 1
  rw [signCoefficient_cast]
  cases σ l i j <;> simp [sign]

/-- The score coefficients computed from the observed edge count. -/
def empiricalCoefficients (index : Fin N ≃ Edge n) (G : Graph n) : Fin N → ℚ :=
  fun k => (if G (index k) then 1 else 0) -
    (∑ e : Edge n, (if G e then (1 : ℚ) else 0)) / (n.choose 2 : ℚ)

theorem chartScore_empirical (index : Fin N ≃ Edge n) (G : Graph n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    chartScore index (empiricalCoefficients index G) X = empiricalScore G X := by
  rw [empiricalScore_eq]
  unfold chartScore
  refine Fintype.sum_equiv index _ _ ?_
  intro k
  have he (e : Edge n) : ((if G e then (1 : ℚ) else 0 : ℚ) : ℝ) = edgeValue G e := by
    cases h : G e <;> simp [edgeValue, h]
  have hc : (((∑ e : Edge n, (if G e then (1 : ℚ) else 0)) : ℚ) : ℝ) = edgeCount G := by
    rw [Rat.cast_sum, edgeCount]
    exact Finset.sum_congr rfl (fun e _ => he e)
  unfold empiricalCoefficients
  rw [Rat.cast_sub, Rat.cast_div, hc, Rat.cast_natCast, he]

private theorem residual_eq (σ : Fin p → Fin n → Fin n → Bool) (w : Fin p → ℚ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    Cited.eNorm (sketch (realSketch (signCoefficients σ)) X - Cited.toReal w) / Real.sqrt p =
      residual σ X (WithLp.toLp 2 (Cited.toReal w)) := by
  unfold residual Cited.eNorm
  congr 1
  calc
    _ = Real.sqrt (‖rawSketch σ X - WithLp.toLp 2 (Cited.toReal w)‖ ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      apply congrArg Real.sqrt
      apply Finset.sum_congr rfl
      intro l _
      change ((∑ i, ∑ j, realSketch (signCoefficients σ) l i j * X i j) - Cited.toReal w l) ^ 2 =
        ((∑ i, ∑ j, sign (σ l i j) * X i j) - Cited.toReal w l) ^ 2
      simp only [signCoefficient_cast]
    _ = _ := Real.sqrt_sq (norm_nonneg _)

theorem reducedObjective_penalized (index : Fin N ≃ Edge n) (G : Graph n)
    (σ : Fin p → Fin n → Fin n → Bool) (w : Fin p → ℚ) (Λ : ℚ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    reducedObjective index (realSketch (signCoefficients σ)) (Cited.toReal w)
      ((1 / 2 : ℚ) : ℝ) (empiricalCoefficients index G) Λ X =
    penalizedObjective G σ (Λ : ℝ) X (WithLp.toLp 2 (Cited.toReal w)) := by
  unfold reducedObjective leastHeight penalizedObjective
  rw [chartScore_empirical, residual_eq]
  norm_num

/-- The actual optimization query used at the requested score or decoder precision. -/
def certifiedQuery (index : Fin N ≃ Edge n) (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ)
    (shift : ℚ) (a : Fin N → ℚ) (weight ε : ℚ) : List Bool :=
  Cited.optQuery (N + 1) (2 * heightCap n p) (bodyName index T w shift (heightCap n p))
    (liftedObjective a weight) (optimizerTolerance n p a weight ε)

/-- An exact output rational and an interval of width `ε` for the implemented
penalized score, obtained from a single uniform GLS bit program. -/
theorem penalizedInterval_of_GLS (hGLS : Cited.GLSWeakOptimization) :
    ∃ opt : List Bool → List Bool, PolyBit opt ∧
      ∀ {N n p : ℕ} (_hn : 1 ≤ n) (_hp : 0 < p) (index : Fin N ≃ Edge n) (G : Graph n)
        (σ : Fin p → Fin n → Fin n → Bool) (w : Fin p → ℚ) (_hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3)
        (Λ ε : ℚ) (_hΛ : 0 ≤ Λ) (_hε : 0 < ε),
        ∃ q : Fin (N + 1) → ℚ,
          opt (certifiedQuery index (signCoefficients σ) w (1 / 2)
            (empiricalCoefficients index G) Λ ε) = Cited.encOptVec (some q) ∧
          let v := objectiveValue (empiricalCoefficients index G) Λ
            (repairOutput n p (empiricalCoefficients index G) Λ ε q)
          let M := penalizedScore G σ (Λ : ℝ) (WithLp.toLp 2 (Cited.toReal w))
          (v : ℝ) ≤ M ∧ M ≤ ((v + ε : ℚ) : ℝ) := by
  obtain ⟨opt, ho, hopt⟩ := liftedWeakOptimization_of_GLS hGLS
  refine ⟨opt, ho, ?_⟩
  intro N n p hn hp index G σ w hw Λ ε hΛ hε
  let a := empiricalCoefficients index G
  let T := signCoefficients σ
  let z := WithLp.toLp 2 (Cited.toReal w)
  let M := penalizedScore G σ (Λ : ℝ) z
  have ht := optimizerTolerance_pos hn hp a Λ hε
  obtain ⟨o, eo, hv⟩ := hopt hn hp index T w (1 / 2) (by norm_num)
    (signCoefficient_bounded σ) hw (liftedObjective a Λ) _ ht
  have hM : IsGreatest
      (reducedObjective index (realSketch T) (Cited.toReal w) ((1 / 2 : ℚ) : ℝ) a Λ '' elliptope n) M := by
    obtain ⟨X, hX, hMX, hmax⟩ := penalizedScore_is_max G σ (Λ : ℝ) z
    constructor
    · exact ⟨X, hX, (reducedObjective_penalized index G σ w Λ X).trans hMX.symm⟩
    · rintro _ ⟨Y, hY, rfl⟩
      exact (reducedObjective_penalized index G σ w Λ Y).le.trans (hmax Y hY)
  obtain ⟨q, hq, hlo, hhi⟩ := certified_lifted_interval hn hp index T w (by norm_num)
    (signCoefficient_bounded σ) hw a hΛ hε o hv M hM
  rw [hq] at eo
  exact ⟨q, eo, hlo, hhi⟩

/-- Empirical optimal values require only a fixed zero sketch and are enclosed
to the requested rational width by the same type of GLS bit program. -/
theorem empiricalInterval_of_GLS (hGLS : Cited.GLSWeakOptimization) :
    ∃ opt : List Bool → List Bool, PolyBit opt ∧
      ∀ {N n : ℕ} (_hn : 1 ≤ n) (index : Fin N ≃ Edge n) (G : Graph n) (ε : ℚ) (_hε : 0 < ε),
        ∃ q : Fin (N + 1) → ℚ,
          opt (certifiedQuery index (0 : Fin 1 → Fin n → Fin n → ℚ) 0 0
            (empiricalCoefficients index G) 0 ε) = Cited.encOptVec (some q) ∧
          let v := objectiveValue (empiricalCoefficients index G) 0
            (repairOutput n 1 (empiricalCoefficients index G) 0 ε q)
          (v : ℝ) ≤ empiricalOpt G ∧ empiricalOpt G ≤ ((v + ε : ℚ) : ℝ) := by
  obtain ⟨opt, ho, hopt⟩ := liftedWeakOptimization_of_GLS hGLS
  refine ⟨opt, ho, ?_⟩
  intro N n hn index G ε hε
  let a := empiricalCoefficients index G
  let T : Fin 1 → Fin n → Fin n → ℚ := 0
  let w : Fin 1 → ℚ := 0
  have hT : ∀ l i j, |(T l i j : ℝ)| ≤ 1 := by simp [T]
  have hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3 := by
    intro l
    simp [w, pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht := optimizerTolerance_pos hn (Nat.one_pos) a 0 hε
  obtain ⟨o, eo, hv⟩ := hopt hn Nat.one_pos index T w 0 le_rfl hT hw (liftedObjective a 0) _ ht
  have hF : reducedObjective index (realSketch T) (Cited.toReal w) ((0 : ℚ) : ℝ) a 0 =
      empiricalScore G := by
    funext X
    simp [reducedObjective, a, chartScore_empirical]
  have hM : IsGreatest
      (reducedObjective index (realSketch T) (Cited.toReal w) ((0 : ℚ) : ℝ) a 0 '' elliptope n)
      (empiricalOpt G) := by
    rw [hF]
    obtain ⟨X, hX, hXeq, hmax⟩ := empiricalOpt_is_max G
    constructor
    · exact ⟨X, hX, hXeq.symm⟩
    · rintro _ ⟨Y, hY, rfl⟩
      exact hmax Y hY
  obtain ⟨q, hq, hlo, hhi⟩ := certified_lifted_interval hn Nat.one_pos index T w le_rfl
    hT hw a le_rfl hε o hv _ hM
  rw [hq] at eo
  exact ⟨q, eo, hlo, hhi⟩

/-- The public decoder sees only the sign sketch and obtains an exactly feasible
rational matrix within the requested residual tolerance. -/
theorem decoder_of_GLS (hGLS : Cited.GLSWeakOptimization) :
    ∃ opt : List Bool → List Bool, PolyBit opt ∧
      ∀ {N n p : ℕ} (_hn : 1 ≤ n) (_hp : 0 < p) (index : Fin N ≃ Edge n)
        (σ : Fin p → Fin n → Fin n → Bool) (w : Fin p → ℚ) (_hw : ∀ l, |(w l : ℝ)| ≤ (n : ℝ) ^ 3)
        (ε : ℚ) (_hε : 0 < ε),
        ∃ q : Fin (N + 1) → ℚ,
          opt (certifiedQuery index (signCoefficients σ) w 0 (0 : Fin N → ℚ) 1 ε) =
            Cited.encOptVec (some q) ∧
          let Xq := (corrMatrix index (repairOutput n p (0 : Fin N → ℚ) 1 ε q)).map (Rat.castHom ℝ)
          Xq ∈ elliptope n ∧
            ∀ X ∈ elliptope n, residual σ Xq (WithLp.toLp 2 (Cited.toReal w)) ≤
              residual σ X (WithLp.toLp 2 (Cited.toReal w)) + (ε : ℝ) := by
  obtain ⟨opt, ho, hopt⟩ := liftedWeakOptimization_of_GLS hGLS
  refine ⟨opt, ho, ?_⟩
  intro N n p hn hp index σ w hw ε hε
  let T := signCoefficients σ
  have ht := optimizerTolerance_pos hn hp (0 : Fin N → ℚ) 1 hε
  obtain ⟨o, eo, hv⟩ := hopt hn hp index T w 0 le_rfl (signCoefficient_bounded σ) hw
    (liftedObjective (0 : Fin N → ℚ) 1) _ ht
  have hv' : Cited.WOPTValid
      (body index (realSketch T) (Cited.toReal w) 0 (heightCap n p : ℝ))
      (liftedObjective (0 : Fin N → ℚ) 1) (optimizerTolerance n p (0 : Fin N → ℚ) 1 ε) o := by
    simpa only [Rat.cast_zero] using hv
  obtain ⟨q, hq, hX, hR⟩ := repaired_decoder hn hp index T w (signCoefficient_bounded σ) hw hε o hv'
  rw [hq] at eo
  exact ⟨q, eo, hX, fun X hXin => by simpa only [T, residual_eq] using hR X hXin⟩

end PurePrivacy1694.SBMPartial.A18
