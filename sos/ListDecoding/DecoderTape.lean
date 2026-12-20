module

public import ListDecoding.BlockReadout
public import ListDecoding.BlockDecoderUtility
public import ListDecoding.CoinBlocks

/-!
# Independent finite draws in a block-decoder tape
-/

@[expose] public section

namespace ListDecoding

theorem aggregationTapes_map_draw {A : Type} (width count : ℕ) (draw : List Bool → A) :
    (aggregationTapes width count).map (List.map draw) =
      decoderDrawsLaw ((MaxCut.coins width).map draw) count := by
  induction count with
  | zero => simp [aggregationTapes, decoderDrawsLaw]
  | succ count ih =>
    rw [aggregationTapes, decoderDrawsLaw, PMF.map_bind, PMF.bind_map]
    congr 1
    funext first
    simp only [Function.comp_apply, ← ih, PMF.map_comp]
    rfl

/-- The actual deinterleaved block tape produces the independent candidate law. -/
theorem blockReadout_law {n d : ℕ} (M : Option (BlockMoments n d)) (threshold R τ : ℚ)
    (slots width : ℕ) :
    let table := (M.map (fun moments => blockCandidateTable moments threshold R τ)).getD []
    (MaxCut.coins (slots * width)).map (blockReadout M threshold R τ slots width) =
      decoderDrawsLaw ((MaxCut.coins width).map (fun bits =>
        List.ofFn (drawFromCandidateTable width table bits))) slots := by
  intro table
  let draw := fun bits => List.ofFn (drawFromCandidateTable width table bits)
  have hrun : blockReadout M threshold R τ slots width = List.map draw ∘ coinBlocks width slots := by
    funext bits
    rw [Function.comp_apply, coinBlocks_eq_ofFn, List.map_ofFn]
    rfl
  rw [hrun, ← PMF.map_comp, coinBlocks_law, aggregationTapes_map_draw]

/-- The event of missing the target in the whole block is the intersection of
the misses of its independently read candidate slots. -/
theorem blockReadout_miss_eq {n d : ℕ} (M : Option (BlockMoments n d)) (threshold R τ : ℚ)
    (slots width : ℕ) (μ : Vec d) (Δ : ℝ) :
    let table := (M.map (fun moments => blockCandidateTable moments threshold R τ)).getD []
    ((MaxCut.coins (slots * width)).map (blockReadout M threshold R τ slots width)).toOuterMeasure
      {L | ¬ Hits L μ Δ} =
      (((MaxCut.coins width).map (fun bits =>
        List.ofFn (drawFromCandidateTable width table bits))).toOuterMeasure
        {y | ¬ Hits [y] μ Δ}) ^ slots := by
  intro table
  rw [blockReadout_law]
  have hs : {L : Output | ¬ Hits L μ Δ} = {L : Output | ∀ y ∈ L, y ∈ {y | ¬ Hits [y] μ Δ}} := by
    ext L
    simp only [Hits, Set.mem_ofPred_eq, not_exists, not_and, List.mem_singleton]
    constructor
    · intro h y hy z hz
      subst z
      exact h y hy
    · intro h y hy
      exact h y hy y rfl
  rw [hs, decoderDrawsLaw_all]

end ListDecoding
