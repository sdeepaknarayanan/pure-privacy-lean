module

public import ListDecoding.FiniteStages
public import ListDecoding.AggregationUtility
public import CslibFrontier.Privacy.DifferentialPrivacy.Composition

/-!
# Pure privacy of the finite post-projection stage

The candidate norm bound verifies the domain of every DensestBall call.
Disjoint tape intervals give the exact adaptive law for a fixed projection,
partition, and decoder tape. The first private release is composed with that law.
-/

@[expose] public section

open Cslib.Privacy
open scoped Matrix

namespace ListDecoding

theorem finiteBlockDecoder_candidate (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteStageParameters) (blockTape : List Bool) (i : ℕ) (X : Output)
    (hR : 0 ≤ c.aggregation.bound) (hτ : 0 < c.radialAccuracy) :
    ∀ y ∈ finiteBlockDecoder solve c blockTape i X,
      ∃ x : QPoint c.block.layout.dimension, y = List.ofFn x ∧
        ‖ofRat x‖ ≤ (c.aggregation.bound : ℝ) :=
  runBlockDecoder_norm_le _ _ _ _ _ _ _ _ _ hR hτ

private theorem decodeSlices_mem {decode : ℕ → Output → Output} {read : ℕ → List ℚ}
    {start : ℕ} {slices : List (List ℕ)} {y : List ℚ} (hy : y ∈ decodeSlices decode read start slices) :
    ∃ i Z, y ∈ decode i Z := by
  induction slices generalizing start with
  | nil => simp [decodeSlices] at hy
  | cons slice slices ih =>
    rcases List.mem_append.mp hy with hy | hy
    · exact ⟨start, slice.map read, hy⟩
    · exact ih hy

private theorem norm_cast_densestPoint {d : ℕ} (x : QPoint d) :
    Cited.densestPoint d (List.ofFn x) = ofRat x := by
  apply PiLp.ext
  intro i
  change (((List.ofFn x)[i.val]! : ℚ) : ℝ) = (x i : ℝ)
  rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]

private theorem list_normSq_cast {d : ℕ} (y : List ℚ) (hy : y.length = d) :
    (y.map fun q : ℚ => (q : ℝ) ^ 2).sum = ‖Cited.densestPoint d y‖ ^ 2 := by
  have hz : List.ofFn (fun i : Fin d => y[i.val]!) = y := by
    apply List.ext_getElem
    · simp [hy]
    · intro i hi hi'
      rw [List.getElem_ofFn, getElem!_pos y i hi']
  rw [← hz, norm_cast_densestPoint, List.map_ofFn, List.sum_ofFn, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem finiteCandidates_valid (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteStageParameters) (tape : List Bool) (read : ℕ → List ℚ) (slices : List (List ℕ))
    (hD : c.block.layout.dimension = c.aggregation.dimension) (hd : 0 < c.aggregation.dimension)
    (hS : 0 < c.aggregation.candidatesPerBlock) (hρ : 0 < c.aggregation.radius)
    (hR : c.aggregation.radius < c.aggregation.bound)
    (hε : 0 < c.aggregation.ε) (hε₁ : c.aggregation.ε ≤ 1)
    (hβ : 0 < c.aggregation.β) (hβ₁ : c.aggregation.β ≤ 1)
    (hτ : 0 < c.radialAccuracy)
    {Z : Output} (hZ : ∀ y ∈ Z, y ∈ decodeSlices (finiteBlockDecoder solve c tape) read 0 slices) :
    (c.aggregation.densestInput Z).Valid := by
  let p := c.aggregation
  have hbound : 0 < p.bound := hρ.trans hR
  have hs : (1 : ℚ) ≤ p.candidatesPerBlock := by exact_mod_cast hS
  have hs₂ : (1 : ℚ) ≤ (p.candidatesPerBlock : ℚ) ^ 2 := one_le_pow₀ hs
  have he : p.ε / (4 * (p.candidatesPerBlock : ℚ) ^ 2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hb : p.β / (2 * (p.candidatesPerBlock : ℚ)) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  refine ⟨hd, div_pos hρ hbound, (div_lt_one hbound).mpr hR,
    div_pos hε (by positivity), he, div_pos hβ (by positivity), hb, ?_⟩
  intro u hu
  change u ∈ ((Z.map (List.map (· / p.bound)) : Output) : Multiset (List ℚ)) at hu
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hu)
  obtain ⟨i, W, hw⟩ := decodeSlices_mem (hZ y hy)
  obtain ⟨x, rfl, hx⟩ := finiteBlockDecoder_candidate solve c tape i W hbound.le hτ _ hw
  have hlen : (List.ofFn x).length = p.dimension := List.length_ofFn.trans hD
  have hlen' : ((List.ofFn x).map (· / p.bound)).length = p.dimension :=
    (List.length_map _).trans hlen
  refine ⟨hlen', ?_⟩
  rw [list_normSq_cast _ hlen', densestPoint_div p.bound hlen]
  have hx' : ‖Cited.densestPoint p.dimension (List.ofFn x)‖ ≤ (p.bound : ℝ) := by
    dsimp [p]
    rw [← hD, norm_cast_densestPoint]
    exact hx
  have hs' : 0 < (p.bound : ℝ) := by exact_mod_cast hbound
  have hn : ‖(p.bound : ℝ)⁻¹ • Cited.densestPoint p.dimension (List.ofFn x)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_inv_mul]
    exact (div_le_one hs').mpr hx'
  nlinarith [norm_nonneg ((p.bound : ℝ)⁻¹ • Cited.densestPoint p.dimension (List.ofFn x))]

/-- Independent prefixes yield the same law as drawing the two tapes in sequence. -/
theorem mapCoins_split {A : Type} (a b : ℕ) (f : List Bool → List Bool → A) :
    (MaxCut.coins (a + b)).map (fun tape => f (tape.take a) (tape.drop a)) =
      (MaxCut.coins a).bind (fun l => (MaxCut.coins b).map (f l)) := by
  rw [MaxCut.coins_add, PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro l hl
  have hlen := MaxCut.mem_support_coins.mp hl
  rw [PMF.map_comp]
  congr 1
  funext r
  simp [← hlen]

/-- Equal-shape inputs ensure the partition and block slicing use the same public offsets. -/
noncomputable def finiteProjectionTailLaw {d q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ) (c : FiniteStageParameters)
    (U : Matrix (Fin d) (Fin q) ℚ) (n T : ℕ) (beta : ℚ) (X : Output) : PMF Output :=
  (MaxCut.coins (n * partitionKeyWidth n beta + T * blockDrawBudget c +
      c.aggregation.rounds * c.aggregationWidth)).map
    (finiteAfterProjection solve choose coins c U T beta X)

theorem finiteProjectionTailLaw_eq {d q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ) (c : FiniteStageParameters)
    (U : Matrix (Fin d) (Fin q) ℚ) (n T : ℕ) (beta : ℚ) (X : Output) (hX : X.length = n) :
    finiteProjectionTailLaw solve choose coins c U n T beta X =
      (MaxCut.coins (n * partitionKeyWidth n beta)).bind (fun partitionTape =>
        (MaxCut.coins (T * blockDrawBudget c)).bind (fun decoderTape =>
          (aggregationTapes c.aggregationWidth c.aggregation.rounds).map (fun aggregationTape =>
            let slices := partitionSlices T (n / T) (randomKeyOrder n (partitionKeyWidth n beta) partitionTape)
            let read := fun i => List.ofFn (clipPoint c.Rbar (U.transpose *ᵥ listPoint d (X.getD i [])))
            let candidates := decodeSlices (finiteBlockDecoder solve c decoderTape) read 0 slices
            (c.aggregation.aggregate choose coins candidates aggregationTape).map (liftStageCenter U)))) := by
  let a := n * partitionKeyWidth n beta
  let b := T * blockDrawBudget c
  let f := fun (partitionTape decoderTape : List Bool) (aggregationTape : List (List Bool)) =>
    let slices := partitionSlices T (n / T) (randomKeyOrder n (partitionKeyWidth n beta) partitionTape)
    let read := fun i => List.ofFn (clipPoint c.Rbar (U.transpose *ᵥ listPoint d (X.getD i [])))
    let candidates := decodeSlices (finiteBlockDecoder solve c decoderTape) read 0 slices
    (c.aggregation.aggregate choose coins candidates aggregationTape).map (liftStageCenter U)
  have hEq : finiteAfterProjection solve choose coins c U T beta X = fun tape =>
      f (tape.take a) ((tape.drop a).take b)
        (coinBlocks c.aggregationWidth c.aggregation.rounds ((tape.drop a).drop b)) := by
    funext tape
    rw [finiteAfterProjection, hX]
  rw [finiteProjectionTailLaw, hEq, add_assoc]
  rw [mapCoins_split a _ (fun l r => f l (r.take b)
    (coinBlocks c.aggregationWidth c.aggregation.rounds (r.drop b)))]
  congr 1
  funext partitionTape
  rw [mapCoins_split b _ (fun l r => f partitionTape l
    (coinBlocks c.aggregationWidth c.aggregation.rounds r))]
  congr 1
  funext decoderTape
  rw [← coinBlocks_law, PMF.map_comp]
  rfl

private theorem mix_private {D R B : Type} {Adj : D → D → Prop} {ε : ℝ}
    (P : PMF B) (Q : B → D → PMF R)
    (h : ∀ coins, DifferentiallyPrivate Adj (Q coins) ε 0) :
    DifferentiallyPrivate Adj (fun x => P.bind (fun coins => Q coins x)) ε 0 := by
  apply DifferentiallyPrivate.of_apply_le
  intro x y hxy r
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro coins
  dsimp only
  rw [mul_left_comm]
  gcongr
  exact DifferentiallyPrivate.iff_apply_le.mp (h coins) hxy r

/-- Privacy after fixing the first-stage frame. The width assumption concerns only
the length of the supplied padding for the approved DensestBall machine. It may
depend on the encoded input length, since all extra bits are discarded. -/
theorem finiteProjectionTailLaw_private {D : Type} {Adj : D → D → Prop} {d q : ℕ}
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (coins : Cited.DensestBallInput → ℕ)
    (hprivate : ∀ ε : ℚ, DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε)
        (Cited.densestBallLaw choose coins) (ε : ℝ) 0)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = coins a →
      (choose (a, r)).length = a.dimension)
    (c : FiniteStageParameters) (padding : D → ℕ) (U : Matrix (Fin d) (Fin q) ℚ) (n T : ℕ) (beta : ℚ)
    (data : D → Output) (hshape : ∀ X, (data X).length = n)
    (hread : ∀ ⦃X Y⦄, Adj X Y → ∃ j, ∀ i ≠ j, (data X).getD i [] = (data Y).getD i [])
    (hD : c.block.layout.dimension = c.aggregation.dimension) (hd : 0 < c.aggregation.dimension)
    (hS : 0 < c.aggregation.candidatesPerBlock) (hρ : 0 < c.aggregation.radius)
    (hε : 0 < c.aggregation.ε) (hε₁ : c.aggregation.ε ≤ 1) (hβ : 0 < c.aggregation.β)
    (hβ₁ : c.aggregation.β ≤ 1) (hτ : 0 < c.radialAccuracy)
    (hwidth : ∀ X decoderTape partitionTape Z,
      let read := fun i => List.ofFn (clipPoint c.Rbar (U.transpose *ᵥ listPoint d ((data X).getD i [])))
      let slices := partitionSlices T (n / T) (randomKeyOrder n (partitionKeyWidth n beta) partitionTape)
      Z.Sublist (decodeSlices (finiteBlockDecoder solve c decoderTape) read 0 slices) →
        coins (c.aggregation.densestInput Z) ≤ padding X) :
    DifferentiallyPrivate Adj
      (fun X => finiteProjectionTailLaw solve choose coins {c with aggregationWidth := padding X}
        U n T beta (data X)) c.aggregation.ε 0 := by
  have hBlock (w : ℕ) : finiteBlockDecoder solve {c with aggregationWidth := w} =
      finiteBlockDecoder solve c := rfl
  have hBudget (w : ℕ) : blockDrawBudget {c with aggregationWidth := w} = blockDrawBudget c := rfl
  simp_rw [finiteProjectionTailLaw_eq solve choose coins _ U n T beta _ (hshape _), hBlock, hBudget]
  apply mix_private
  intro partitionTape
  apply mix_private
  intro decoderTape
  let read (X : D) := fun i =>
    List.ofFn (clipPoint c.Rbar (U.transpose *ᵥ listPoint d ((data X).getD i [])))
  let slices := partitionSlices T (n / T) (randomKeyOrder n (partitionKeyWidth n beta) partitionTape)
  let decode := finiteBlockDecoder solve c decoderTape
  let p := c.aggregation
  change DifferentiallyPrivate Adj (fun X => (aggregationTapes (padding X) p.rounds).map
    (fun tapes => (p.aggregate choose coins (decodeSlices decode (read X) 0 slices) tapes).map
      (liftStageCenter U))) p.ε 0
  by_cases hc : p.bound ≤ p.radius
  · simp only [AggregationParameters.aggregate, ite_eq_left hc]
    change DifferentiallyPrivate Adj (fun X => (aggregationTapes (padding X) p.rounds).map
      (fun _ => [liftStageCenter U (zeroPoint p.dimension)])) p.ε 0
    have heq (X : D) : (aggregationTapes (padding X) p.rounds).map
        (fun _ => [liftStageCenter U (zeroPoint p.dimension)]) =
        PMF.pure [liftStageCenter U (zeroPoint p.dimension)] := PMF.map_const _ _
    simp_rw [heq]
    apply DifferentiallyPrivate.of_apply_le
    intro X Y hXY out
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by exact_mod_cast hε.le)))
  · have hr := lt_of_not_ge hc
    have hvalid (X : D) : (p.densestInput (decodeSlices decode (read X) 0 slices)).Valid :=
      finiteCandidates_valid solve c decoderTape (read X) slices hD hd hS hρ hr hε hε₁ hβ hβ₁ hτ
        (fun _ h => h)
    have hproj : ∀ ⦃X Y⦄, Adj X Y → ∃ j, ∀ i ≠ j, read X i = read Y i := by
      intro X Y hXY
      obtain ⟨j, hj⟩ := hread hXY
      exact ⟨j, fun i hi => congrArg (fun v => List.ofFn (clipPoint c.Rbar (U.transpose *ᵥ listPoint d v)))
        (hj i hi)⟩
    have heq (X : D) : (aggregationTapes (padding X) p.rounds).map
        (fun tapes => (p.aggregate choose coins (decodeSlices decode (read X) 0 slices) tapes).map
          (liftStageCenter U)) =
        (p.roundsLaw choose coins p.rounds (decodeSlices decode (read X) 0 slices)).map
          (List.map (liftStageCenter U)) := by
      rw [← p.aggregate_law_of_radius_lt choose coins hlen (padding X) (hvalid X)
        (hwidth X decoderTape partitionTape) hr, PMF.map_comp]
      rfl
    simp_rw [heq]
    exact (fixedBlockAggregation_private p hS choose coins hprivate read decode slices
      (partitionSlices_random_nodup n T (partitionKeyWidth n beta) partitionTape) hproj
      (fun i X => (finiteBlockDecoder_length solve c decoderTape i X).le) hvalid).map
      (List.map (liftStageCenter U))

/-- Adaptive pure composition, with the optional projection processed before the final output. -/
theorem finiteAdaptive_private {D P : Type} {Adj : D → D → Prop}
    {first : D → PMF P} {last : P → D → PMF Output} {ε : ℝ}
    (hfirst : DifferentiallyPrivate Adj first (ε / 2) 0)
    (hlast : ∀ P₀, DifferentiallyPrivate Adj (last P₀) (ε / 2) 0) :
    DifferentiallyPrivate Adj (fun X => (first X).bind (fun P₀ => last P₀ X)) ε 0 := by
  have h := (hfirst.bind_pair hlast).map (Prod.snd : P × Output → Output)
  change DifferentiallyPrivate Adj (fun x => (((first x).bind fun r₁ =>
    (last r₁ x).bind fun r₂ => PMF.pure (r₁, r₂))).map Prod.snd) (ε / 2 + ε / 2) (0 + 0) at h
  have heq (x : D) : (((first x).bind fun r₁ =>
      (last r₁ x).bind fun r₂ => PMF.pure (r₁, r₂))).map Prod.snd =
      (first x).bind (fun r₁ => last r₁ x) := by
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_pure]
  simpa only [heq, show ε / 2 + ε / 2 = ε by ring, add_zero] using h

end ListDecoding
