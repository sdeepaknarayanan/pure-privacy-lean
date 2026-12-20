module

public import ListDecoding.FiniteBlockBounds
public import ListDecoding.CandidateTableLaw
public import ListDecoding.SubsampleE3
public import ListDecoding.SubsampleE2

/-! Utility of the implemented certified block decoder and its independent tapes. -/

@[expose] public section

open SoS.Solver Finset
open scoped BigOperators ENNReal

namespace ListDecoding

/-- The deterministic data condition supplied to a decoder by a certified block. -/
def FiniteBlockGood (f : FiniteStageParameters) (p : Parameters) (Y : Output)
    (θ : Vec f.block.layout.dimension) : Prop :=
  let X := decoderBlockData f.block.layout (fun j k => (Y.getD j []).getD k 0)
  (∀ i, ‖X i‖ ≤ (f.block.Rbar : ℝ)) ∧
  ∃ I : Finset (Fin f.block.layout.records), I.card = f.block.inliers ∧
    ‖Cited.subsetMean X I - θ‖ ≤ (3 : ℝ) ^ (1 / (p.t : ℝ)) * modelMomentScale p ∧
    MomentBound X I (Cited.subsetMean X I) p.t (f.block.momentUpper : ℝ)

theorem finiteBlockInliers_eq_subsampleCount (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hShape : BlockShape p n T) : (chooseFiniteParameters c p n d T ell).block.inliers = subsampleGoodCount p n T := by
  have hTR : (T : ℚ) ≠ 0 := by exact_mod_cast hShape.1.ne'
  have hN : (T : ℚ) * ((n / T : ℕ) : ℚ) = n := by exact_mod_cast Nat.mul_div_cancel' hShape.2.1
  change ⌊p.α / 4 * ((n / T : ℕ) : ℚ)⌋₊ = ⌊p.α * (n : ℚ) / (4 * (T : ℚ))⌋₊
  congr 1
  rw [← hN]
  field_simp

theorem finiteBlockGood_of_certifiedBlock (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hp : p.Valid n d 1) (hShape : BlockShape p n T) (k : ℕ) (ht : p.t = 2 * k)
    (rows : List (Fin n)) (hLen : rows.length = n / T) (hNodup : rows.Nodup)
    (u : QData n (chooseFiniteParameters c p n d T ell).block.layout.dimension)
    (θ : Vec (chooseFiniteParameters c p n d T ell).block.layout.dimension)
    (hNorm : ∀ i, ‖ofRat (u i)‖ ≤ ((chooseFiniteParameters c p n d T ell).block.Rbar : ℝ))
    (hCert : CertifiedBlock (fun i => ofRat (u i)) θ k (modelMomentScale p)
      (subsampleGoodCount p n T) rows) :
    FiniteBlockGood (chooseFiniteParameters c p n d T ell) p (rows.map (fun i => List.ofFn (u i))) θ := by
  let f := chooseFiniteParameters c p n d T ell
  let Y := rows.map (fun i => List.ofFn (u i))
  let X := decoderBlockData f.block.layout (fun j k => (Y.getD j []).getD k 0)
  let Z := fun i => ofRat (u i)
  let e : Fin f.block.layout.records ↪ Fin n :=
    ⟨fun i => rows.get (i.cast hLen.symm), hNodup.injective_get.comp (finCongr hLen.symm).injective⟩
  have hData (i : Fin f.block.layout.records) : X i = Z (e i) := by
    apply PiLp.ext
    intro j
    have hi : i.val < rows.length := (i.cast hLen.symm).isLt
    have hiY : i.val < Y.length := by simpa only [Y, List.length_map] using hi
    change (((Y.getD i.val []).getD j.val 0 : ℚ) : ℝ) = (u (e i) j : ℝ)
    rw [List.getD_eq_getElem Y [] hiY]
    change ((((rows.map (fun i => List.ofFn (u i)))[i.val]).getD j.val 0 : ℚ) : ℝ) = (u (e i) j : ℝ)
    rw [List.getElem_map]
    change (((List.ofFn (u (e i))).getD j.val 0 : ℚ) : ℝ) = (u (e i) j : ℝ)
    rw [List.getD_eq_getElem (List.ofFn (u (e i))) 0
      (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
  obtain ⟨G, hSub, hCard, _, hShift, hRecent⟩ := hCert
  let I := univ.filter (fun i => e i ∈ G)
  have hMap : I.map e = G := by
    ext i
    simp only [I, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      obtain ⟨j, hj⟩ := List.get_of_mem (List.mem_toFinset.mp (hSub hi))
      let idx : Fin f.block.layout.records := j.cast hLen
      have he : e idx = i := hj
      exact ⟨idx, he.symm ▸ hi, he⟩
  have hMean : Cited.subsetMean X I = Cited.subsetMean Z G := by
    rw [← hMap]
    simp only [Cited.subsetMean, card_map, sum_map, hData]
  have hEmp (v : Vec f.block.layout.dimension) :
      empiricalMoment X I v p.t = empiricalMoment Z G v p.t := by
    rw [← hMap]
    simp only [empiricalMoment, card_map, sum_map, hData]
  have hCard' : I.card = f.block.inliers := by
    rw [← card_map e, hMap, hCard, finiteBlockInliers_eq_subsampleCount c p n d T ell hShape]
  have hMomentEq : (f.block.momentUpper : ℝ) =
      (2 * (3 : ℝ) ^ (1 / (p.t : ℝ)) * modelMomentScale p) ^ p.t :=
    finiteBlockMomentUpper_eq c p n d T ell (by have := hp.2.2.1; omega) hp.2.2.2.1 hp.2.2.2.2.1
  refine ⟨?_, I, hCard', ?_, ?_⟩
  · intro i
    change ‖X i‖ ≤ (f.block.Rbar : ℝ)
    rw [hData]
    exact hNorm (e i)
  · change ‖Cited.subsetMean X I - θ‖ ≤ _
    rw [hMean, ht]
    exact hShift
  · change MomentBound X I (Cited.subsetMean X I) p.t (f.block.momentUpper : ℝ)
    unfold MomentBound at hRecent ⊢
    rw [hEmp, hMean, hMomentEq, ht]
    exact hRecent

theorem finiteBlockDecoder_certified_miss {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hcDegree : 5 ≤ c.degreeMultiplier) (hcPrecision : 62 ≤ c.precisionMultiplier)
    (hp : p.Valid n d 1) (hShape : BlockShape p n T) (htn : p.t ≤ n)
    (Y : Output) (θ : Vec (chooseFiniteParameters c p n d T ell).block.layout.dimension)
    (hθ : ‖θ‖ ≤ (p.R : ℝ))
    (hGood : FiniteBlockGood (chooseFiniteParameters c p n d T ell) p Y θ) :
    let f := chooseFiniteParameters c p n d T ell
    ((MaxCut.coins (blockDrawBudget f)).toOuterMeasure
      {bits | ¬ Hits (finiteBlockDecoder solve f bits 0 Y) θ (41 * errorFactor p.model p.t p.α)}).toReal <
      1 / 100 := by
  let f := chooseFiniteParameters c p n d T ell
  let b := f.block
  let obs := fun j k => (Y.getD j []).getD k 0
  let X := decoderBlockData b.layout obs
  let B := (finiteBlockMagnitude p n : ℝ)
  let Z := modelMomentScale p
  let K := 2 * (3 : ℝ) ^ (1 / (p.t : ℝ)) * Z
  obtain ⟨hn, _, ht, hEven, hα, hα₁, _, _, _, _, hR, _⟩ := hp
  obtain ⟨h4, hαn, hm, hkpos, hFrac, hαFrac⟩ := finiteBlockCount_bounds c p n d T ell hα hα₁ hShape
  have hrank : 1 ≤ finiteSketchRank p := (by norm_num : (1 : ℕ) ≤ 2).trans (finiteBlockRank_two_le p ht hα hα₁)
  obtain ⟨hB, hnB, hqB, hmB, htB, hRbar, hRbarB⟩ :=
    finiteBlockMagnitude_bounds c p n d T ell (by omega) htn hrank hR
  obtain ⟨hUpper, hGram, hUpperB, hGramB⟩ := finiteBlockMoment_bounds c p n d T ell
    hα hαn ht hEven hB hnB htB hqB
  have hB₁ : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 3).trans hB
  have hBrat : 1 ≤ finiteBlockMagnitude p n := by
    change (1 : ℝ) ≤ (finiteBlockMagnitude p n : ℝ) at hB₁
    exact_mod_cast hB₁
  obtain ⟨hH, hH', hτ, hτeq, hE⟩ := finiteBlockThreshold_bounds c p n d T ell hcPrecision ht hEven hBrat
  obtain ⟨hDeg, hDegEven⟩ := finiteBlockDegree_bounds c p n d T ell hcDegree ht hEven
  obtain ⟨hX, I, hIcard, hMeanClose, hCert⟩ := hGood
  let μ := Cited.subsetMean X I
  have hI : I.Nonempty := Finset.card_pos.mp (hIcard.symm ▸ hkpos)
  have hμ : ‖μ‖ ≤ (b.Rbar : ℝ) := subsetMean_of_bounded_norm X I hI (fun i _ => hX i)
  have hMean := decoderBlockData_sum_eq_subsetMean b.layout obs I hI
  let k := p.t / 2 - 1
  have htEq : b.layout.order = 2 * (k + 1) := by
    change p.t = 2 * (p.t / 2 - 1 + 1)
    obtain ⟨j, hj⟩ := hEven
    omega
  have htB₂ : (b.layout.order : ℝ) ≤ B ^ 2 := by
    have hB₂ : B ≤ B ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right (by linarith only [hB]) hB₁
    exact htB.trans hB₂
  have hE100 : (f.threshold : ℝ) * B ^ (30 * b.layout.order) ≤ 1 / 100 := by
    have hB₂ : 1 ≤ B ^ 2 := one_le_pow₀ hB₁
    have h := mul_le_mul_of_nonneg_left hB₂ (by norm_num : (0 : ℝ) ≤ 100)
    exact hE.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by simpa only [mul_one] using h))
  obtain ⟨M, hM, _, hW, hIn, hMom⟩ := solveBlockMoments_certified_estimates hsolve b obs f.threshold I μ k
    hI hIcard.symm htEq hDeg hDegEven hH hH' hB hqB hmB htB₂ hMean hRbar hRbarB hμ hX
    hUpper.le hGram hUpperB hGramB (finiteBlockGramScale_exact c p n d T ell).le hCert
    (finiteBlockRadius_exact c p n d T ell).le hE100
  let a := (I.card : ℝ) / b.layout.records
  have ha₀ : 0 < a := by
    have hi : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
    have hm' : (0 : ℝ) < b.layout.records := by exact_mod_cast hm
    exact div_pos hi hm'
  have ha₁ : a ≤ 1 := by
    have hm' : (0 : ℝ) < b.layout.records := by exact_mod_cast hm
    apply (div_le_one hm').mpr
    have hi : I.card ≤ b.layout.records := by simpa only [Fintype.card_fin] using I.card_le_univ
    exact_mod_cast hi
  have haN : 1 / (n : ℝ) ≤ a := by dsimp only [a]; rwa [hIcard]
  have haF : (p.α : ℝ) / 8 ≤ a := by dsimp only [a]; rwa [hIcard]
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hα₁R : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  let S := f.aggregation.candidatesPerBlock
  have hS : (80 : ℝ) / (p.α : ℝ) ≤ S := by
    change (80 : ℝ) / (p.α : ℝ) ≤ (aggregationSlots p.α : ℝ)
    have h := Nat.le_ceil ((80 : ℚ) / p.α)
    exact_mod_cast h
  have hSa := decoder_draw_count_enough hαR haF hS
  have hTV (l : ℕ) (hl : l + 1 ≤ b.layout.records) :
      ((l + 1 : ℝ) ^ 2 * (2 ^ f.candidateDrawWidth : ℝ)⁻¹) ≤ (f.radialAccuracy : ℝ) / S :=
    finiteBlockCategorical_budget c p n d T ell hn hα l (hl.trans (Nat.div_le_self _ _)) hH hH' hτ
  have hZ : 1 ≤ Z := modelMomentScale_one_le p ht hα hα₁
  have hK : 1 ≤ K := decoder_momentScale_ge_one ht hZ
  have hτ' : (f.radialAccuracy : ℝ) ≤ 1 / 1000 := hτeq.trans_le (decoder_tauNum_le n)
  have hBound : 0 ≤ f.aggregation.bound := (by norm_num : (0 : ℚ) ≤ 1).trans hR
  have hMom' : (∑ i ∈ I ∩ blockReturnedRetained M f.threshold, (M.weight i : ℝ) *
      ‖ofRat (fun j => M.numerator i j / M.weight i) - μ‖ ^ p.t) ≤
        (2 * K) ^ p.t * (I.card : ℝ) + (f.threshold : ℝ) * B ^ (30 * p.t) := by
    have hEq := finiteBlockMomentUpper_eq c p n d T ell (by omega) hEven hα
    change (b.momentUpper : ℝ) = K ^ p.t at hEq
    change _ ≤ (I.card : ℝ) * ((2 : ℝ) ^ p.t * b.momentUpper) + (f.threshold : ℝ) * B ^ (30 * p.t) at hMom
    rw [hEq, ← mul_pow, mul_comm (I.card : ℝ)] at hMom
    exact hMom
  have hHit (i : Fin b.layout.records) (hi : ‖ofRat (fun j => M.numerator i j / M.weight i) - μ‖ ≤
      4 * K * a ^ (-(1 : ℝ) / (p.t : ℝ))) :
      ‖ofRat (candidateProjectedPoint M f.aggregation.bound f.radialAccuracy i) - θ‖ ≤
        41 * errorFactor p.model p.t p.α := by
    rw [errorFactor_eq_modelMomentScale p hα (by omega)]
    have h := decoder_projected_distance_le ht hαR hα₁R haF hZ hBound hτ hτ' hθ hi hMeanClose
    simpa only [candidateProjectedPoint, mul_assoc] using h
  have hMiss := blockReadout_miss_lt M f.threshold f.aggregation.bound f.radialAccuracy hn ht hH
    ha₀ ha₁ haN hK hnB hE I hI μ θ _ S f.candidateDrawWidth hSa hτ.le hτ' hTV hW hIn hMom' hHit
  change ((MaxCut.coins (blockDrawBudget f)).toOuterMeasure
    ((fun bits => finiteBlockDecoder solve f bits 0 Y) ⁻¹'
      {L | ¬ Hits L θ (41 * errorFactor p.model p.t p.α)})).toReal < 1 / 100
  rw [← PMF.toOuterMeasure_map_apply]
  have hfun : (fun bits => finiteBlockDecoder solve f bits 0 Y) =
      blockReadout (some M) f.threshold f.aggregation.bound f.radialAccuracy S f.candidateDrawWidth ∘
        List.take (blockDrawBudget f) := by
    funext bits
    simp only [Function.comp_apply, finiteBlockDecoder, Nat.zero_mul, List.drop_zero, runBlockDecoder]
    rw [hM]
  have htake : (MaxCut.coins (blockDrawBudget f)).map (List.take (blockDrawBudget f)) =
      MaxCut.coins (blockDrawBudget f) := by
    simpa only [Nat.add_zero] using MaxCut.coins_map_take (blockDrawBudget f) 0
  rw [hfun, ← PMF.map_comp, htake]
  exact hMiss

/-- E3 for the implemented decoder on the fixed certified blocks. -/
theorem finiteBlockDecoder_E3_of_certified {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hcDegree : 5 ≤ c.degreeMultiplier) (hcPrecision : 62 ≤ c.precisionMultiplier)
    (hp : p.Valid n d 1) (hShape : BlockShape p n T) {C_RIP c_RIP C : ℝ} (hC : 14 ≤ C)
    (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    (blocks : Fin T → Output) (θ : Vec (chooseFiniteParameters c p n d T ell).block.layout.dimension)
    (hθ : ‖θ‖ ≤ (p.R : ℝ)) (hGood : ∀ i, FiniteBlockGood (chooseFiniteParameters c p n d T ell) p (blocks i) θ) :
    let f := chooseFiniteParameters c p n d T ell
    (MaxCut.coins (T * blockDrawBudget f)).toOuterMeasure
      {tape | ¬ DecoderE3 (fun i => Hits (finiteBlockDecoder solve f tape i.val (blocks i)) θ
        (41 * errorFactor p.model p.t p.α))} ≤ ENNReal.ofReal ((p.β : ℝ) / 4) := by
  intro f
  apply finiteBlockDecoder_E3_failure hC hp hShape hSamples solve f blocks θ
  intro i
  exact (finiteBlockDecoder_certified_miss hsolve c p n d T ell hcDegree hcPrecision hp hShape
    (finiteBlockOrder_le_n ((by norm_num : (1 : ℝ) ≤ 14).trans hC) hp hShape hSamples) (blocks i) θ hθ (hGood i)).le

/-- The input to each block decoder after a fixed public partition. -/
def indexedDecoderBlocks {n q : ℕ} (T : ℕ) (π : Equiv.Perm (Fin n)) (u : QData n q) (i : Fin T) : Output :=
  ((partitionSlices T (n / T) (List.ofFn π)).getD i.val []).map (fun j => List.ofFn (u j))

private theorem partitionSlices_nodup_of_mem {A : Type} {T b : ℕ} {order block : List A}
    (h : order.Nodup) (hb : block ∈ partitionSlices T b order) : block.Nodup := by
  induction T generalizing order with
  | zero => simp [partitionSlices] at hb
  | succ T ih =>
    rw [partitionSlices, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact h.take
    · exact ih h.drop hb

/-- Conditional on E2, the actual independent decoder tapes fail E3 on at most `β/4`. -/
theorem finiteBlockDecoder_E3_of_subsampleE2 {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hcDegree : 5 ≤ c.degreeMultiplier) (hcPrecision : 62 ≤ c.precisionMultiplier)
    (hp : p.Valid n d 1) (hShape : BlockShape p n T) {C_RIP c_RIP C : ℝ} (hC : 14 ≤ C)
    (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    (k : ℕ) (ht : p.t = 2 * k) (π : Equiv.Perm (Fin n))
    (u : QData n (chooseFiniteParameters c p n d T ell).block.layout.dimension)
    (θ : Vec (chooseFiniteParameters c p n d T ell).block.layout.dimension) (hθ : ‖θ‖ ≤ (p.R : ℝ))
    (hNorm : ∀ i, ‖ofRat (u i)‖ ≤ ((chooseFiniteParameters c p n d T ell).block.Rbar : ℝ))
    (hE2 : SubsampleE2 (fun i => ofRat (u i)) θ k (modelMomentScale p) (subsampleGoodCount p n T) T π) :
    let f := chooseFiniteParameters c p n d T ell
    (MaxCut.coins (T * blockDrawBudget f)).toOuterMeasure
      {tape | ¬ DecoderE3 (fun i => Hits (finiteBlockDecoder solve f tape i.val (indexedDecoderBlocks T π u i)) θ
        (41 * errorFactor p.model p.t p.α))} ≤ ENNReal.ofReal ((p.β : ℝ) / 4) := by
  intro f
  refine finiteBlockDecoder_E3_of_certified hsolve c p n d T ell hcDegree hcPrecision hp
    hShape hC hSamples (indexedDecoderBlocks T π u) θ hθ ?_
  intro i
  let ids := partitionSlices T (n / T) (List.ofFn π)
  let rows := ids.getD i.val []
  have hi : i.val < ids.length := by rw [partitionSlices_length]; exact i.isLt
  have hRows : rows ∈ ids := by dsimp only [rows]; rw [List.getD_eq_getElem ids [] hi]; exact List.getElem_mem hi
  have hLen : rows.length = n / T := by
    refine partitionSlices_length_of_mem ?_ hRows
    rw [List.length_ofFn, Nat.mul_div_cancel' hShape.2.1]
  have hNodup : rows.Nodup := partitionSlices_nodup_of_mem (List.nodup_ofFn_ofInjective π.injective) hRows
  exact finiteBlockGood_of_certifiedBlock c p n d T ell hp hShape k ht rows hLen hNodup u θ hNorm (hE2 rows hRows)

private theorem partitionSlices_map_for_decoder {A F : Type} (f : A → F) (T m : ℕ) (l : List A) :
    partitionSlices T m (l.map f) = (partitionSlices T m l).map (List.map f) := by
  induction T generalizing l with
  | zero => rfl
  | succ T ih => simp only [partitionSlices, List.map_cons, ← List.map_take, ← List.map_drop, ih]

/-- The successful indexed decoders supply the near-candidate count of the machine's
actual `decodeSlices` call, including repeated candidate values. -/
theorem decoderE3_randomKeySlices_near {n q T width : ℕ}
    (bits : Fin (n * width) → Bool) (u : QData n q) (read : ℕ → List ℚ)
    (hRead : ∀ i : Fin n, read i.val = List.ofFn (u i))
    (decode : ℕ → Output → Output) (θ : Vec q) (Δ : ℝ)
    (hE3 : DecoderE3 (fun i : Fin T =>
      Hits (decode i.val (indexedDecoderBlocks T (keyPermutation (tapeKeys bits)) u i)) θ Δ)) :
    (9 / 10 : ℝ) * T ≤ candidateBallCount q
      (decodeSlices decode read 0 (partitionSlices T (n / T) (randomKeyOrder n width (List.ofFn bits)))) θ Δ := by
  let π := keyPermutation (tapeKeys bits)
  let ids := partitionSlices T (n / T) (List.ofFn π)
  rw [randomKeyOrder_eq_keyPermutation, partitionSlices_map_for_decoder]
  have hLen : (ids.map (List.map Fin.val)).length = T := by
    simp only [List.length_map, ids, partitionSlices_length]
  refine decoderE3_decodeSlices_near decode read (ids.map (List.map Fin.val)) hLen θ Δ ?_
  have hBlock (i : Fin T) : ((ids.map (List.map Fin.val)).get (Fin.cast hLen.symm i)).map read =
      indexedDecoderBlocks T π u i := by
    have hi : i.val < ids.length := by simpa only [ids, partitionSlices_length] using i.isLt
    change (((ids.map (List.map Fin.val))[i.val]'(Fin.cast hLen.symm i).isLt).map read) =
      (ids.getD i.val []).map (fun j => List.ofFn (u j))
    rw [List.getElem_map, List.getD_eq_getElem ids [] hi, List.map_map]
    apply List.map_congr_left
    intro j _
    exact hRead j
  simpa only [hBlock] using hE3

end ListDecoding
