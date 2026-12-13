import SparseMean.Assembly.UtilFinal

/-!
# Utility conditional on the public sketch

The RIP event depends only on the public constants. On that event and the clean data event,
the same algorithm has conditional failure probability at most `β/4` for every admissible
corruption, including a corruption chosen after seeing the sketch.
-/

open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit SparseMean.TM SparseMean.Deficit SoS.Solver

/-- Conditional output utility for the two radius stages and sampler at a fixed RIP sketch. -/
theorem publicSketch_final_step {T : Tune} {Cp Cres : ℝ} {solve : Input → Output}
    (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) (hγ : SampGrid γ₅) (hlaw : SampLaw S coinsS γ₅ Cp)
    (hCres : 0 ≤ Cres) (hCp : Cp ≤ T.Cp)
    {n d k : ℕ} {R ε α β : ℚ} (hv : ValidIn T (k, d, R, ε, α, β) n)
    (hSC : SampConds T k d R ε α β n (2 * Cres + 1))
    (hRC : UtilRad.RadConds T Cres k d R ε α β n)
    {μs : Vec d} (hsp : IsSparse k μs) (hμR : ‖μs‖ ≤ R) {Rb : ℚ} {Xs : Fin n → Vec d}
    (hXs : Xs ∈ dataEvent n k T.c α Cres μs (UtilRad.RbMin R n d β Rb))
    {η₀ : ℝ} (hη₀ : η₀ ≤ etaOf T.c α) {X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X)
    (sk : List Bool)
    (hsk : sk ∈ UtilRad.Gsk (cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n)) :
    let C := parts T solve S coinsS
    let ℓ₀ := meshOf k (etaQ T.c α)
    let c := cstOf T (k, d, R, ε, α, β) ℓ₀ n
    let Y := (records fun i => roundRec ℓ₀ Rb (X i)).map (C.norm c)
    (pipeline (PMF.pure sk) (C.law₁ c) (C.law₂ c) (C.law₃ c) (C.decOut c) Y).toOuterMeasure
      {y | (α : ℝ) ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2} ≤ ENNReal.ofReal (β / 4) := by
  dsimp only
  set c := cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n
  set C := parts T solve S coinsS
  set Y := (records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i)).map (C.norm c)
  let B := UtilRad.Brad c Y μs
  have hrad : ∀ s ∈ UtilRad.Gsk c,
      ((C.law₁ c Y s).bind fun j₁ => (C.law₂ c Y s j₁).map (C.Lhat c j₁)).toOuterMeasure (B s) ≤
        ENNReal.ofReal ((β : ℝ) / 8) := by
    intro s hs
    obtain ⟨hW, hS⟩ := UtilRad.data_WS T hCres rfl hv hRC hsp hμR hXs hη₀ hX s hs
    exact UtilRad.radius_bad_le_concrete T hsolve S coinsS rfl hv hRC.c_pos hRC.c_le
      hRC.Crob_pos hRC.C0_nonneg hRC.tau_c hRC.tau_f Y hsp hμR s hW hS
  have hB : ∀ s ∈ UtilRad.Gsk c, ∀ L : ℚ, L ∉ B s →
      profExact c (skRows c s) Y L ≤ 5 / 2 * ((etaHat T α : ℚ) : ℝ) * n ∧
      (L : ℝ) ≤ l1Norm μs + 4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ) := by
    intro s _ L hL
    unfold B UtilRad.Brad at hL
    simp only [Set.mem_ofPred_eq, not_not] at hL
    obtain ⟨hprof, hLμ⟩ := hL
    refine ⟨hprof, ?_⟩
    have heq : Real.sqrt (k : ℝ) * (4 * ((c.del0 : ℚ) : ℝ)) =
        4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ) := by
      show Real.sqrt (k : ℝ) * (4 * ((del0Hat T α : ℚ) : ℝ)) = _
      ring
    rwa [← heq]
  have hsamp := utilSampler_hsamp T hsolve S coinsS γ₅ hCp hγ hlaw hv hRC.c_pos hRC.c_le hSC
    hsp hμR hXs hη₀ hX c rfl Y rfl (UtilRad.Gsk c) B (fun _ hs => hs) hB
  have hsk_pure : (PMF.pure sk).toOuterMeasure (UtilRad.Gsk c)ᶜ ≤ 0 := by
    rw [PMF.toOuterMeasure_pure_apply]
    simp [hsk]
  refine (pipeline_bad_le (p_samp := ENNReal.ofReal ((β : ℝ) / 8)) (PMF.pure sk) (C.law₁ c) (C.law₂ c) (C.law₃ c) (C.decOut c) Y
    (C.Lhat c) (UtilRad.Gsk c) B {y | (α : ℝ) ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2}
    hsk_pure hrad ?_).trans ?_
  · intro s hs j₁ j₂ hL
    obtain ⟨decV, hdec, hle⟩ := hsamp s hs j₁ j₂ hL
    rw [Parts.law₃_map_decOut, PMF.toOuterMeasure_map_apply]
    refine le_trans (PMF.toOuterMeasure_mono _ fun θ hθ => ?_) hle
    exact outBad_sub μs α _ (decV θ) (hdec θ) hθ.1
  · have hβ : (0 : ℝ) ≤ β := by exact_mod_cast hv.2.2.2.2.2.1.le
    have h8 : 0 ≤ (β : ℝ) / 8 := by positivity
    rw [zero_add, ← ENNReal.ofReal_add h8 h8]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Public good sketches and good clean samples are selected before corruptions. For any
combination in these events, the conditional output error bound is uniform over all admissible
corruptions. The tuning and sample-size constant are those of `utility_concrete`. -/
theorem utility_concrete_publicSketch {CG Cres CA Cp : ℝ} (hG : GaussianCoreWith CG Cres)
    (hCG : 0 < CG) (hCres : 0 < Cres) (hRIP : UtilRad.SparseRIPWith CA) (hCA : 0 ≤ CA)
    {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) (hγ : SampGrid γ₅) (hlaw : SampLaw S coinsS γ₅ Cp) :
    let T := tuneOf Cres CA Cp
    let C := parts T solve S coinsS
    ∀ (n d k : ℕ) (R ε α β : ℚ), 1 ≤ k → k ≤ d → 2 ≤ d → 0 < ε → ε ≤ 1 → 0 < β →
      β < 1 / 10 → 0 < α → (α : ℝ) ≤ (T.c : ℝ) → 2 ≤ R →
      Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n →
      let ℓ₀ := meshOf k (etaQ T.c α)
      let c := cstOf T (k, d, R, ε, α, β) ℓ₀ n
      ValidIn T (k, d, R, ε, α, β) n ∧
      ∃ Gsk : Set (List Bool),
        (C.skLaw c d).toOuterMeasure Gskᶜ ≤ ENNReal.ofReal ((β : ℝ) / 8) ∧
        ∀ μs : Vec d, IsSparse k μs → ‖μs‖ ≤ R → ∀ Rb : ℚ, RbarOK R n d β Rb →
          ∃ Gdata : Set (Fin n → Vec d),
            sampleLaw μs n Gdataᶜ ≤ ENNReal.ofReal ((β : ℝ) / 2) ∧
            ∀ sk ∈ Gsk, ∀ Xs ∈ Gdata, ∀ η₀ : ℝ, η₀ ≤ etaOf (T.c : ℝ) α →
              ∀ X : Fin n → Vec d, IsCorruption η₀ Xs X →
                let Y := (records fun i => roundRec ℓ₀ Rb (X i)).map (C.norm c)
                (pipeline (PMF.pure sk) (C.law₁ c) (C.law₂ c) (C.law₃ c) (C.decOut c) Y).toOuterMeasure
                  {y | (α : ℝ) ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2} ≤
                    ENNReal.ofReal ((β : ℝ) / 4) := by
  dsimp only
  intro n d k R ε α β hk hkd hd hε0 hε1 hβ0 hβ1 hα0 hαc hR hn
  set T := tuneOf Cres CA Cp
  set c := cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n
  have P : FrozenHyp (T.c : ℝ) d k R ε α β := ⟨hk, hkd, hd, hε0, hε1, hβ0, hβ1, hα0, hαc, hR⟩
  have hv := validIn_of_cut hCG P hn
  have hSC := sampConds_of_cut hCG hCres.le P hn
  have hRC := radConds_of_cut hCG hCres.le P hn
  have hm : mQ T.CA d k β ≠ d →
      CA * ((min (2 * k) d : ℕ) * Real.log d + Real.log (1 / ((β : ℝ) / 8))) ≤ mQ T.CA d k β :=
    fun hne => sketch_rip_size hCA (tuneOf_CA_ge (Cres := Cres) (Cp := Cp)) hβ0
      (by linarith) (lt_of_le_of_ne (mQ_le_d _ _ _ _) hne)
  refine ⟨hv, UtilRad.Gsk c, ?_, ?_⟩
  · have hβ0R : (0 : ℝ) < β := by exact_mod_cast hβ0
    have hβ1R : (β : ℝ) < 1 := by
      exact_mod_cast (hβ1.trans (by norm_num) : β < 1)
    exact UtilRad.sketch_bad_le T solve S coinsS hRIP c hk hd (by positivity) (by linarith)
      (mQ_eq_or_sq T.CA d k β) hm
  · intro μs hsp hμR Rb hRb
    have hdata := dataEvent_size P.sizeHyp (tuneOf_sizeK hCG.le) (cut_one hn)
    refine ⟨dataEvent n k T.c α Cres μs (UtilRad.RbMin R n d β Rb), ?_, ?_⟩
    · exact UtilRad.dataEvent_RbMin_compl_le hG hCG μs hk hkd hd tuneOf_c_pos
        (by linarith [tuneOf_c_le_real (Cres := Cres) (CA := CA) (Cp := Cp)]) hα0 hαc hβ0 hβ1 hμR
        hRb (by have := hv.2.2.2.2.2.2.2.2.2.2.1; omega) hdata
    · intro sk hsk Xs hXs η₀ hη₀ X hX
      exact publicSketch_final_step hsolve S coinsS γ₅ hγ hlaw hCres.le tuneOf_Cp_ge hv hSC hRC
        hsp hμR hXs hη₀ hX sk hsk

end SparseMean.Assembly
