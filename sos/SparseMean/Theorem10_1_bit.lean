import SparseMean.Assembly.UtilPublicSketch
import SparseMean.Assembly.AlgPublicSketch
import SparseMean.TM.HKMNHyp
import SparseMean.TM.RunConcrete

/-!
# Theorem 10.1 on a multitape Turing machine

The solver comes from the verified sum-of-squares algorithm. The deficit-score
instance of `HKMNPure` supplies the sampler and its finite-coin law. A single
tuning of the absolute constants and coin schedule serves both privacy and
utility.
-/

open Turing.MultiTapeTM SoS.Solver MeasureTheory

namespace SparseMean

open Assembly Bit TM

private theorem lawOf_records_eq_of_coinsEnough
    {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) {coins coins' : ℕ → ℕ}
    (hCoins : C.CoinsEnough coins) (hCoins' : C.CoinsEnough coins')
    {n d k : ℕ} {R ε α β : ℚ} (l : ℕ) (X : Bit.Data n d) :
    lawOf (alg C) coins ((k, d, R, ε, α, β), l, records X) =
      lawOf (alg C) coins' ((k, d, R, ε, α, β), l, records X) := by
  let x : Inst := ((k, d, R, ε, α, β), l, records X)
  let c := C.cst x.1 x.2.1 x.2.2.length
  change lawOf (alg C) coins x = lawOf (alg C) coins' x
  cases hv : C.valid x.1 x.2.2.length
  · rw [lawOf_alg_invalid C coins x hv, lawOf_alg_invalid C coins' x hv]
  · have hs : shapeOK x = true := shapeOK_records (k, d, R, ε, α, β) rfl l X
    rw [lawOf_alg C coins hCoins x c rfl hv hs, lawOf_alg C coins' hCoins' x c rfl hv hs]

private theorem theorem10_1_bit_of_parts {CG Cres CA Cp : ℝ}
    (hG : GaussianCoreWith CG Cres) (hCG : 0 < CG) (hCres : 0 < Cres)
    (hRIP : UtilRad.SparseRIPWith CA) (hCA : 0 ≤ CA)
    {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) (hγ : SampGrid γ₅) (hlaw : SampLaw S coinsS γ₅ Cp)
    (coins : ℕ → ℕ) (K D : ℕ)
    (hCoins : (parts (tuneOf Cres CA Cp) solve S coinsS).CoinsEnough coins)
    (hRun : RunsWithin (alg (parts (tuneOf Cres CA Cp) solve S coinsS)) coins K D) :
    Bit.Theorem10_1 := by
  let T := tuneOf Cres CA Cp
  refine ⟨Cut CG Cres CA Cp, T.c, Cut_pos hCG.le, tuneOf_c_pos_real, etaQ T.c,
    tuneOf_etaQ_clause Cres CA Cp, alg (parts T solve S coinsS), coins, K, D, hRun, ?_⟩
  intro n d k R ε α β hk hkd hd hε0 hε1 hβ0 hβ1 hα0 hαc hR
  constructor
  · intro l
    have hp := concrete_dp T tuneOf_OK hsolve S coinsS γ₅ (tuneOf_Cp_ge (Cres := Cres) (CA := CA))
      (fun p => (hγ p).1) hlaw k d R ε α β hε0.le n l
    have hEq (X : Bit.Data n d) :=
      lawOf_records_eq_of_coinsEnough (parts T solve S coinsS)
        hCoins (coinsEnough_parts T solve S coinsS) (k := k) (R := R)
        (ε := ε) (α := α) (β := β) l X
    simpa only [hEq] using hp
  · exact utility_concrete hG hCG hCres hRIP hCA hsolve S coinsS γ₅ hγ hlaw coins hCoins
      n d k R ε α β hk hkd hd hε0 hε1 hβ0 hβ1 hα0 hαc hR

private theorem goodPrefix_bad_mass {Cst Sk Rec : Type} (C : Parts Cst Sk Rec)
    (c : Cst) (d : ℕ) (G : Set Sk) :
    (MaxCut.coins (C.m c * d)).toOuterMeasure
        {pre | pre.length = C.m c * d ∧ C.sketch c pre ∈ G}ᶜ =
      (C.skLaw c d).toOuterMeasure Gᶜ := by
  rw [Parts.skLaw, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext pre
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    MaxCut.mem_support_coins]
  tauto

private theorem theorem10_1_publicSketch_of_parts {CG Cres CA Cp : ℝ}
    (hG : GaussianCoreWith CG Cres) (hCG : 0 < CG) (hCres : 0 < Cres)
    (hRIP : UtilRad.SparseRIPWith CA) (hCA : 0 ≤ CA)
    {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) (hγ : SampGrid γ₅) (hlaw : SampLaw S coinsS γ₅ Cp)
    (coins : ℕ → ℕ) (K D : ℕ)
    (hCoins : (parts (tuneOf Cres CA Cp) solve S coinsS).CoinsEnough coins)
    (hRun : RunsWithin (alg (parts (tuneOf Cres CA Cp) solve S coinsS)) coins K D) :
    Bit.Theorem10_1PublicSketch := by
  let T := tuneOf Cres CA Cp
  let P := parts T solve S coinsS
  refine ⟨Cut CG Cres CA Cp, T.c, Cut_pos hCG.le, tuneOf_c_pos_real, etaQ T.c,
    tuneOf_etaQ_clause Cres CA Cp, alg P, coins, K, D, P.publicSketchCoins, hRun, ?_⟩
  intro n d k R ε α β hk hkd hd hε0 hε1 hβ0 hβ1 hα0 hαc hR
  let p : Params := (k, d, R, ε, α, β)
  refine ⟨?_, ?_, ?_⟩
  · intro l X
    have h := P.publicSketchCoins_le coins hCoins (p, l, records X)
      (shapeOK_records p rfl l X)
    simpa only [records, List.length_ofFn] using h
  · intro l pre hpre
    exact concrete_fixedPrefix_dp T tuneOf_OK hsolve S coinsS γ₅
      (tuneOf_Cp_ge (Cres := Cres) (CA := CA)) (fun a => (hγ a).1) hlaw
      coins hCoins k d R ε α β hε0.le n l pre hpre
  · intro hn
    let l := meshOf k (etaQ T.c α)
    let c := cstOf T p l n
    obtain ⟨hv, Gsk, hsk, hutil⟩ := utility_concrete_publicSketch hG hCG hCres hRIP hCA
      hsolve S coinsS γ₅ hγ hlaw n d k R ε α β hk hkd hd hε0 hε1 hβ0 hβ1 hα0 hαc hR hn
    have hvalid : P.valid p n = true := decide_eq_true hv
    have hlen : P.publicSketchCoins p l n = P.m c * d := by
      simp only [Parts.publicSketchCoins, hvalid, ite_true]
      rfl
    refine ⟨{pre | pre.length = P.m c * d ∧ P.sketch c pre ∈ Gsk}, ?_, ?_, ?_⟩
    · intro pre hpre
      exact hpre.1.trans hlen.symm
    · change (MaxCut.coins (P.publicSketchCoins p l n)).toOuterMeasure _ ≤ _
      rw [hlen, goodPrefix_bad_mass]
      exact hsk
    · intro μs hsp hμR Rb hRb
      obtain ⟨Gdata, hdata, htail⟩ := hutil μs hsp hμR Rb hRb
      refine ⟨Gdata, hdata, ?_⟩
      intro pre hpre Xs hXs η₀ hη₀ X hX
      let Z : Bit.Data n d := fun i => roundRec l Rb (X i)
      let x : Inst := (p, l, records Z)
      have hc : P.cst x.1 x.2.1 x.2.2.length = c :=
        UtilRad.parts_cst_records T solve S coinsS p l Z
      have hvx : P.valid x.1 x.2.2.length = true := by
        simpa only [x, records, List.length_ofFn] using hvalid
      change (fixedPrefixLaw (alg P) coins x pre).toOuterMeasure _ ≤ _
      rw [P.fixedPrefixLaw_alg coins hCoins x c hc hvx
        (shapeOK_records p rfl l Z) pre hpre.1]
      exact htail (P.sketch c pre) hpre.2 Xs hXs η₀ hη₀ X hX

private theorem theorem10_1_bit_both :
    HKMNPure → GaussianCore → SparseRIP → Bit.Theorem10_1 ∧ Bit.Theorem10_1PublicSketch := by
  intro hHKMN hGaussian hSparseRIP
  obtain ⟨CG, Cres, hCG, hCres, hG⟩ := gaussianCoreWith_of_core hGaussian
  obtain ⟨CA, hCA, hRIP⟩ := UtilRad.sparseRIPWith_of hSparseRIP
  obtain ⟨C, solve, hSolveMachine, hSolve⟩ := SoS.Solver.exists_solver_quadratic
  obtain ⟨K₀, E, hScore⟩ := deficit_hyp hSolveMachine hSolve
  obtain ⟨Cp, F, _, hSampler⟩ := hHKMN
  obtain ⟨S, coinsS, K', γ₅, hCoinsBound, hSamplerMachine, hCoinsMachine, hGrid, hLaw⟩ :=
    hSampler _ _ encSP encRec (deficitScore Cst.dp) K₀ E hScore
  have hSolveMachine' : ComputableInTimeAndSpace solve encInput encOutput (timeBound (C + 1))
      (fun x => timeBound (C + 1) x + (encInput x).length) :=
    hSolveMachine.mono (timeBound_le_succ C)
      (fun x => Nat.add_le_add_right (timeBound_le_succ C x) _)
  obtain ⟨coins, K, D, hCoins, hRun⟩ :=
    runsWithin_concrete (tuneOf Cres CA Cp) tuneOf_c_le (by omega) hSolveMachine' S coinsS
      K' (F E) hCoinsBound hSamplerMachine hCoinsMachine
  have hCA0 : 0 ≤ CA := by linarith
  exact ⟨theorem10_1_bit_of_parts hG hCG hCres hRIP hCA0 hSolve S coinsS γ₅ hGrid hLaw
      coins K D hCoins hRun,
    theorem10_1_publicSketch_of_parts hG hCG hCres hRIP hCA0 hSolve S coinsS γ₅ hGrid hLaw
      coins K D hCoins hRun⟩

/-- The finite-bit Theorem 10.1 from the sampler, Gaussian core, and sparse RIP hypotheses. -/
theorem theorem10_1_bit : HKMNPure → GaussianCore → SparseRIP → Bit.Theorem10_1 :=
  fun hHKMN hGaussian hSparseRIP => (theorem10_1_bit_both hHKMN hGaussian hSparseRIP).1

/-- The same finite-bit algorithm supports corruptions that see the sketch coins. -/
theorem theorem10_1_bit_publicSketch :
    HKMNPure → GaussianCore → SparseRIP → Bit.Theorem10_1PublicSketch :=
  fun hHKMN hGaussian hSparseRIP => (theorem10_1_bit_both hHKMN hGaussian hSparseRIP).2

end SparseMean
