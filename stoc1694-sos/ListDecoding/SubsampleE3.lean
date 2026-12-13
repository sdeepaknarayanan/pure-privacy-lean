module

public import ListDecoding.FiniteStages
public import ListDecoding.AggregationUtility
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ListDecoding

open Cslib.Probability.PMF

noncomputable section

/-- Event E3 says that at least nine tenths of the block decoders succeed. -/
def DecoderE3 {T : ℕ} (good : Fin T → Prop) : Prop := by
  classical
  exact (9 / 10 : ℝ) * T ≤ ((univ.filter good).card : ℝ)

/-- Independent block decoders with miss probability at most one percent have
the multiplicative Chernoff failure bound for E3. -/
theorem decoderE3_product_failure {T : ℕ} {Ω : Fin T → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, PMF (Ω i)) (good : ∀ i, Ω i → Prop)
    (hMiss : ∀ i, (p i).toOuterMeasure {a | ¬ good i a} ≤ ENNReal.ofReal (1 / 100)) :
    (pi p).toOuterMeasure {outcome | ¬ DecoderE3 (fun i ↦ good i (outcome i))} ≤
      ENNReal.ofReal (Real.exp (-(T : ℝ) / 14)) := by
  classical
  let score (i : Fin T) (a : Ω i) : ℝ := if ¬ good i a then 1 else 0
  let μ := (T : ℝ) / 100
  let P := pi p
  let Bad : Set (∀ i, Ω i) := {outcome | (1 + (9 : ℝ)) * μ ≤ ∑ i, score i (outcome i)}
  have h_score (i : Fin T) (a : Ω i) : score i a ∈ Set.Icc 0 1 := by
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean : (∑ i, ∑ a, (p i a).toReal * score i a) ≤ μ := calc
    _ = ∑ i, ((p i).toOuterMeasure {a | ¬ good i a}).toReal := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toOuterMeasure_toReal_eq_sum_ite]
      rfl
    _ ≤ ∑ _i : Fin T, (1 / 100 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMiss i)
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 100)] using h
    _ = _ := by simp only [μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hChernoff : (P.toOuterMeasure Bad).toReal ≤ Real.exp (-(9 ^ 2 * μ / (2 + 9))) :=
    pi_sum_ge_one_add_mul p score (fun i a _ ↦ h_score i a) hmean (by norm_num)
  have hExp : Real.exp (-(9 ^ 2 * μ / (2 + 9))) ≤ Real.exp (-(T : ℝ) / 14) := by
    apply Real.exp_le_exp.mpr
    dsimp only [μ]
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have hTail : P.toOuterMeasure Bad ≤ ENNReal.ofReal (Real.exp (-(T : ℝ) / 14)) := by
    rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top P Bad)]
    exact ENNReal.ofReal_le_ofReal (hChernoff.trans hExp)
  refine (measure_mono ?_).trans hTail
  intro outcome hBad
  let G := (univ : Finset (Fin T)).filter (fun i ↦ good i (outcome i))
  let F := (univ : Finset (Fin T)).filter (fun i ↦ ¬ good i (outcome i))
  have hCard : (G.card : ℝ) + (F.card : ℝ) = T := by
    dsimp only [G, F]
    exact_mod_cast (by
      simpa only [card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
          (fun i ↦ good i (outcome i)))
  have hSum : (∑ i, score i (outcome i)) = (F.card : ℝ) := by
    dsimp only [score, F]
    rw [Finset.sum_boole]
  have hFew : (G.card : ℝ) < (9 / 10 : ℝ) * T := lt_of_not_ge hBad
  change (1 + (9 : ℝ)) * μ ≤ ∑ i, score i (outcome i)
  rw [hSum]
  dsimp only [μ]
  linarith

/-- The frozen first block-count condition implies the logarithmic E3 budget.
The same absolute constant may be enlarged to also meet the other stages' bounds. -/
theorem preciseSamples_decoder_log_bound {p : Parameters} {n d T : ℕ}
    {C_RIP c_RIP C : ℝ} (hC : 14 ≤ C) (hp : p.Valid n d 1)
    (hShape : BlockShape p n T) (hSamples : PreciseSamples C_RIP c_RIP C p n d T) :
    14 * Real.log (4 / (p.β : ℝ)) ≤ (T : ℝ) := by
  let a : ℝ := p.α
  let e : ℝ := p.ε
  let b : ℝ := p.β
  let R : ℝ := p.R
  let r := rank p.model a p.t
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hp.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hp.2.2.2.2.2.1
  have he : 0 < e := by dsimp [e]; exact_mod_cast hp.2.2.2.2.2.2.1
  have he1 : e ≤ 1 := by dsimp [e]; exact_mod_cast hp.2.2.2.2.2.2.2.1
  have hb : 0 < b := by dsimp [b]; exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hb1 : b ≤ 1 := by
    dsimp [b]
    exact_mod_cast (show p.β ≤ 1 by linarith [hp.2.2.2.2.2.2.2.2.2.1])
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast hp.2.2.2.2.2.2.2.2.2.2.1
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hp.2.1
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast hShape.1
  have hn4 : (4 : ℝ) ≤ n := by
    have hn := mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg (α := ℝ) n)
    have hshape : (T : ℝ) ≤ a * (n : ℝ) / 4 := hShape.2.2
    linarith
  have hr : 0 < r := by
    dsimp only [r, rank]
    apply Nat.ceil_pos.mpr
    refine mul_pos ?_ (Real.rpow_pos_of_pos ha _)
    split <;> norm_num
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hCoeff : (14 : ℝ) ≤ C * (r : ℝ) / (e * a ^ 2) := by
    apply (le_div_iff₀ (show 0 < e * a ^ 2 by positivity)).mpr
    have hDen : e * a ^ 2 ≤ 1 := by
      simpa using mul_le_mul he1 (pow_le_one₀ ha.le ha1) (by positivity : 0 ≤ a ^ 2) zero_le_one
    calc
      _ ≤ (14 : ℝ) * 1 := mul_le_mul_of_nonneg_left hDen (by norm_num)
      _ ≤ C * (r : ℝ) := mul_le_mul hC hr1 zero_le_one (by linarith)
  have hArg : 4 / b ≤ 2 * (n : ℝ) * d * R / (a * b) := by
    apply (le_div_iff₀ (mul_pos ha hb)).mpr
    rw [show (4 / b) * (a * b) = 4 * a by field_simp]
    have hP : (8 : ℝ) ≤ 2 * (n : ℝ) * d * R := calc
      _ = (2 : ℝ) * 4 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
    linarith
  have hLog : Real.log (4 / b) ≤ Real.log (2 * (n : ℝ) * d * R / (a * b)) :=
    Real.log_le_log (by positivity) hArg
  have hLog0 : 0 ≤ Real.log (4 / b) := Real.log_nonneg ((le_div_iff₀ hb).2 (by linarith))
  have hSample : C * (r : ℝ) / (e * a ^ 2) *
      Real.log (2 * (n : ℝ) * d * R / (a * b)) ≤ (T : ℝ) := hSamples.2.1
  exact (mul_le_mul hCoeff hLog hLog0 (by linarith)).trans hSample

/-- The E3 failure budget for independent decoder tapes under the exact public sample conditions. -/
theorem decoderE3_product_failure_precise {T n d : ℕ} {p : Parameters}
    {C_RIP c_RIP C : ℝ} (hC : 14 ≤ C) (hp : p.Valid n d 1)
    (hShape : BlockShape p n T) (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    {Ω : Fin T → Type*} [∀ i, Fintype (Ω i)] (law : ∀ i, PMF (Ω i))
    (good : ∀ i, Ω i → Prop)
    (hMiss : ∀ i, (law i).toOuterMeasure {a | ¬ good i a} ≤ ENNReal.ofReal (1 / 100)) :
    (pi law).toOuterMeasure {outcome | ¬ DecoderE3 (fun i ↦ good i (outcome i))} ≤
      ENNReal.ofReal ((p.β : ℝ) / 4) := by
  refine (decoderE3_product_failure law good hMiss).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hT := preciseSamples_decoder_log_bound hC hp hShape hSamples
  have hβ : (0 : ℝ) < p.β := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  calc
    _ ≤ Real.exp (-Real.log (4 / (p.β : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]


/-- A flat tape and its equal-width rows represent the same array of fair bits. -/
def decoderTapeEquiv (T width : ℕ) :
    (Fin (T * width) → Bool) ≃ (Fin T → Fin width → Bool) where
  toFun bits i j := bits (finProdFinEquiv (i, j))
  invFun chunks index := chunks (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2
  left_inv bits := by
    funext index
    change bits ((@finProdFinEquiv T width) ((@finProdFinEquiv T width).symm index)) =
      bits index
    rw [Equiv.apply_symm_apply]
  right_inv chunks := by
    funext i j
    simp

theorem decoderTapeEquiv_row {T width : ℕ} (bits : Fin (T * width) → Bool) (i : Fin T) :
    List.ofFn (decoderTapeEquiv T width bits i) =
      ((List.ofFn bits).drop (i.val * width)).take width := by
  have hEnd : i.val * width + width ≤ T * width := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro j hj hj'
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, decoderTapeEquiv,
      Equiv.coe_fn_mk]
    congr 1
    apply Fin.ext
    change j + width * i.val = i.val * width + j
    rw [Nat.mul_comm width, Nat.add_comm j]

/-- E3 on the actual flat decoder tape. Each block uses only its prescribed slice.
The block inputs and success predicates may depend on the already fixed projection and partition. -/
theorem decoderE3_flat_tape_failure {T n d width : ℕ} {p : Parameters}
    {C_RIP c_RIP C : ℝ} (hC : 14 ≤ C) (hp : p.Valid n d 1)
    (hShape : BlockShape p n T) (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    (good : Fin T → List Bool → Prop)
    (hMiss : ∀ i, (MaxCut.coins width).toOuterMeasure {a | ¬ good i a} ≤ ENNReal.ofReal (1 / 100)) :
    (MaxCut.coins (T * width)).toOuterMeasure
      {tape | ¬ DecoderE3 (fun i ↦ good i ((tape.drop (i.val * width)).take width))} ≤
        ENNReal.ofReal ((p.β : ℝ) / 4) := by
  have hMissBits (i : Fin T) :
      (uniformOfFintype (Fin width → Bool)).toOuterMeasure {bits | ¬ good i (List.ofFn bits)} ≤
      ENNReal.ofReal (1 / 100) := by
    have h := hMiss i
    rw [MaxCut.coins, PMF.toOuterMeasure_map_apply] at h
    exact h
  have h := decoderE3_product_failure_precise hC hp hShape hSamples
    (fun _ : Fin T ↦ uniformOfFintype (Fin width → Bool))
    (fun i bits ↦ good i (List.ofFn bits)) hMissBits
  rw [pi_uniformOfFintype, ← uniformOfFintype_map_equiv (decoderTapeEquiv T width),
    PMF.toOuterMeasure_map_apply] at h
  rw [MaxCut.coins, PMF.toOuterMeasure_map_apply]
  convert h using 2
  ext bits
  change (¬ DecoderE3 (fun i ↦ good i (((List.ofFn bits).drop (i.val * width)).take width))) ↔
    (¬ DecoderE3 (fun i ↦ good i (List.ofFn (decoderTapeEquiv T width bits i))))
  simp only [decoderTapeEquiv_row]


/-- Reading a block from the global tape agrees with a decoder at offset zero on its slice. -/
theorem finiteBlockDecoder_own_slice
    (solve : SoS.Solver.Input → SoS.Solver.Output) (c : FiniteStageParameters)
    (tape : List Bool) (i : ℕ) (X : Output) :
    finiteBlockDecoder solve c tape i X =
      finiteBlockDecoder solve c
        ((tape.drop (i * blockDrawBudget c)).take (blockDrawBudget c)) 0 X := by
  simp only [finiteBlockDecoder, Nat.zero_mul, List.drop_zero, List.take_take, Nat.min_self]

/-- The implemented block decoder has the E3 guarantee on the tape after a fixed
projection and fixed partition whenever each decoder has the stated local miss bound. -/
theorem finiteBlockDecoder_E3_failure {T n d : ℕ} {p : Parameters}
    {C_RIP c_RIP C : ℝ} (hC : 14 ≤ C) (hp : p.Valid n d 1)
    (hShape : BlockShape p n T) (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (c : FiniteStageParameters)
    (blocks : Fin T → Output) (μ : Vec c.block.layout.dimension) (Δ : ℝ)
    (hMiss : ∀ i, ((MaxCut.coins (blockDrawBudget c)).toOuterMeasure
      {bits | ¬ Hits (finiteBlockDecoder solve c bits 0 (blocks i)) μ Δ}).toReal ≤ 1 / 100) :
    (MaxCut.coins (T * blockDrawBudget c)).toOuterMeasure
      {tape | ¬ DecoderE3 (fun i ↦ Hits (finiteBlockDecoder solve c tape i.val (blocks i)) μ Δ)} ≤
        ENNReal.ofReal ((p.β : ℝ) / 4) := by
  let good (i : Fin T) (bits : List Bool) :=
    Hits (finiteBlockDecoder solve c bits 0 (blocks i)) μ Δ
  have hMiss' (i : Fin T) :
      (MaxCut.coins (blockDrawBudget c)).toOuterMeasure {bits | ¬ good i bits} ≤
      ENNReal.ofReal (1 / 100) := by
    have hf := toOuterMeasure_ne_top (MaxCut.coins (blockDrawBudget c)) {bits | ¬ good i bits}
    apply (ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by norm_num)]
    exact hMiss i
  have h := decoderE3_flat_tape_failure hC hp hShape hSamples good hMiss'
  refine (measure_mono ?_).trans h
  intro tape ht
  change ¬ DecoderE3 (fun i ↦ Hits (finiteBlockDecoder solve c
    ((tape.drop (i.val * blockDrawBudget c)).take (blockDrawBudget c)) 0 (blocks i)) μ Δ)
  simp_rw [← finiteBlockDecoder_own_slice]
  exact ht


private theorem one_le_candidateBallCount_of_hits {r : ℕ} {L : Output} {μ : Vec r} {Δ : ℝ}
    (h : Hits L μ Δ) : 1 ≤ candidateBallCount r L μ Δ := by
  classical
  obtain ⟨y, hy, v, rfl, hnorm⟩ := h
  have hv : Cited.densestPoint r (List.ofFn v) = ofRat v := by
    apply PiLp.ext
    intro i
    change (((List.ofFn v)[i.val]! : ℚ) : ℝ) = (v i : ℝ)
    rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]
  have hmem : List.ofFn v ∈ L.filter
      (fun y ↦ decide (‖Cited.densestPoint r y - μ‖ ≤ Δ)) :=
    List.mem_filter.mpr ⟨hy, decide_eq_true (hv.symm ▸ hnorm)⟩
  exact List.length_pos_of_mem hmem

/-- Each successful block contributes a candidate to the aggregation ball, including
when two blocks contribute the same point. -/
theorem decoderE3_candidateBallCount {T r : ℕ} (L : Fin T → Output) (μ : Vec r) (Δ : ℝ)
    (h : DecoderE3 (fun i ↦ Hits (L i) μ Δ)) :
    (9 / 10 : ℝ) * T ≤ candidateBallCount r (List.ofFn L).flatten μ Δ := by
  classical
  have hSum (ls : List Output) :
      candidateBallCount r ls.flatten μ Δ = (ls.map (fun x ↦ candidateBallCount r x μ Δ)).sum := by
    induction ls with
    | nil => rfl
    | cons x ls ih =>
      simp only [List.flatten_cons, List.map_cons, List.sum_cons]
      rw [← ih]
      simp only [candidateBallCount, List.filter_append, List.length_append]
  let good (i : Fin T) := Hits (L i) μ Δ
  have hCount : (univ.filter good).card ≤ candidateBallCount r (List.ofFn L).flatten μ Δ := calc
    _ = ∑ i, if good i then (1 : ℕ) else 0 := by rw [Finset.sum_boole]; simp
    _ ≤ ∑ i, candidateBallCount r (L i) μ Δ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : good i
      · rw [ite_eq_left hi]
        exact one_le_candidateBallCount_of_hits hi
      · simp [hi]
    _ = _ := by rw [hSum, List.map_ofFn, List.sum_ofFn]; rfl
  exact (show (9 / 10 : ℝ) * T ≤ ((univ.filter good).card : ℝ) from h).trans
    (by exact_mod_cast hCount)

/-- Concatenating the block lists indexed by their slice positions gives the
actual candidate list passed to aggregation. -/
theorem decodeSlices_eq_blockLists (decode : ℕ → Output → Output) (read : ℕ → List ℚ)
    (start : ℕ) (slices : List (List ℕ)) :
    decodeSlices decode read start slices =
      (List.ofFn (fun i : Fin slices.length ↦ decode (start + i.val)
        ((slices.get i).map read))).flatten := by
  induction slices generalizing start with
  | nil => simp [decodeSlices]
  | cons x xs ih =>
    simp only [decodeSlices, List.length_cons, List.ofFn_succ, List.flatten_cons, List.get_cons_zero,
      Fin.val_zero, Nat.add_zero]
    rw [ih]
    congr 1
    congr 1
    apply congrArg List.ofFn
    funext i
    simp [Nat.add_comm, Nat.add_left_comm]

/-- The E3 predicate supplies the exact ball-count premise of private aggregation
on the concatenation read by the implementation. -/
theorem decoderE3_decodeSlices_near {T r : ℕ} (decode : ℕ → Output → Output) (read : ℕ → List ℚ)
    (slices : List (List ℕ)) (hLength : slices.length = T) (μ : Vec r) (Δ : ℝ)
    (h : DecoderE3 (fun i : Fin T ↦
      Hits (decode i.val ((slices.get (Fin.cast hLength.symm i)).map read)) μ Δ)) :
    (9 / 10 : ℝ) * T ≤ candidateBallCount r (decodeSlices decode read 0 slices) μ Δ := by
  subst T
  rw [decodeSlices_eq_blockLists]
  apply decoderE3_candidateBallCount
  simpa using h

end

end ListDecoding
