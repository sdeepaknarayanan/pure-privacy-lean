module

public import Solutions.SBMPartialGridRows
public import Solutions.SBMPartialSchedule

@[expose] public section

set_option autoImplicit false

open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Grid

/-- The public scalar controlling pointwise log accuracy. -/
def logError (lam : ℚ) : ℚ := min (lam / 4) (1 / 1000)

/-- The TV threshold for the rounded grid walk. -/
def walkError (k M : ℕ) (lam W : ℚ) : ℚ :=
  logError lam * (1 / (2 : ℚ) ^ atomExponent k M (lam * W)) / 16

def steps (k M : ℕ) (lam W : ℚ) : ℕ :=
  walkSteps k M (atomExponent k M (lam * W)) (ceilLog₂ (1 / walkError k M lam W))

/-- Requested width of the certified probability interval at a single
direction in one row. -/
def rowWidth (k M : ℕ) (lam W : ℚ) : ℚ :=
  walkError k M lam W / (8 * (k : ℚ) * (steps k M lam W : ℚ))

def rowBits (k M : ℕ) (lam W : ℚ) : ℕ :=
  ceilLog₂ (1 / rowWidth k M lam W)

theorem logError_pos {lam : ℚ} (hlam : 0 < lam) : 0 < logError lam := by
  unfold logError
  exact lt_min (by positivity) (by norm_num)

theorem walkError_pos {k M : ℕ} {lam W : ℚ} (hlam : 0 < lam) :
    0 < walkError k M lam W := by
  unfold walkError
  have := logError_pos hlam
  positivity

theorem steps_pos {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (lam W : ℚ) :
    0 < steps k M lam W := by
  unfold steps walkSteps
  positivity

theorem rowWidth_pos {k M : ℕ} {lam W : ℚ} (hk : 0 < k) (hM : 0 < M)
    (hlam : 0 < lam) : 0 < rowWidth k M lam W := by
  unfold rowWidth
  have := walkError_pos (k := k) (M := M) (W := W) hlam
  have := steps_pos hk hM lam W
  positivity

/-- Privacy of the exact finite-tape grid sampler once a certified
probability interval is supplied for each entry. The gap is for the ideal
grid walk, while the concluded law is the sampler with dyadic rounding and
the public schedule. -/
theorem finiteGrid_private {D : Type*} {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (lam W : ℚ) (hlam : 0 < lam) (adj : D → D → Prop) (Δ : ℝ)
    (F : D → Vertex k M → ℝ)
    (hsens : ∀ d d', adj d d' → ∀ v, |F d v - F d' v| ≤ Δ)
    (hosc : ∀ d v w, F d v - F d w ≤ (W : ℝ))
    (hgap : ∀ d, Mixing.HasGap (walk hk (lam : ℝ) (F d)) (reference (lam : ℝ) (F d))
      (1 / (64 * (k : ℝ) ^ 2 * (M : ℝ) ^ 2)))
    (lower : D → Vertex k M → Fin (2 * k) → ℚ) (start : Vertex k M)
    (hlo : ∀ d v i, (lower d v i : ℝ) ≤ directionProbability (lam : ℝ) (F d) v i)
    (hwidth : ∀ d v i,
      directionProbability (lam : ℝ) (F d) v i - lower d v i ≤ (rowWidth k M lam W : ℝ)) :
    SBM.FinitePureDP adj
      (fun d => mass ((tapeLaw (rowBits k M lam W) (steps k M lam W)).map
        (run (SBM.roundedNeighborStep (q := rowBits k M lam W) (lower d) directionNext) start)))
      (2 * (lam : ℝ) * Δ + 2 * (logError lam : ℝ)) := by
  let B := atomExponent k M (lam * W)
  let p₀ : ℝ := 1 / (2 : ℝ) ^ B
  let a : ℝ := logError lam
  let δ : ℝ := walkError k M lam W
  let T := steps k M lam W
  let q := rowBits k M lam W
  let ζ : ℝ := rowWidth k M lam W
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
  have ha : 0 ≤ a := by
    change (0 : ℝ) ≤ (logError lam : ℝ)
    exact_mod_cast (logError_pos hlam).le
  have haSmall : a ≤ 1 / 1000 := by
    have h : (logError lam : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by
      exact_mod_cast (min_le_right (lam / 4) (1 / 1000))
    simpa only [a, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hδ : δ ≤ a * p₀ / 16 := by
    unfold δ walkError p₀ a B
    push_cast
    exact le_rfl
  have hq : (2 ^ q : ℝ)⁻¹ ≤ ζ := by
    dsimp [q, rowBits, ζ]
    have h := dyadic_ceilLog₂_le
      (one_div_pos.mpr (rowWidth_pos (W := W) hk hM hlam))
    simpa only [one_div, Rat.cast_inv, inv_inv] using h
  have hζ : 0 < ζ := by
    change (0 : ℝ) < (rowWidth k M lam W : ℝ)
    exact_mod_cast rowWidth_pos (W := W) hk hM hlam
  have hn : (T : ℝ) * ((2 * k : ℕ) * (ζ + (2 ^ q : ℝ)⁻¹)) ≤ δ / 2 := by
    calc
      _ ≤ (T : ℝ) * ((2 * k : ℕ) * (ζ + ζ)) := by gcongr
      _ = _ := by
        have hT := steps_pos hk hM lam W
        have hTR : (0 : ℝ) < T := by exact_mod_cast hT
        have hkR : (0 : ℝ) < k := by exact_mod_cast hk
        unfold ζ rowWidth
        push_cast
        change (T : ℝ) * (2 * (k : ℝ) * (δ / (8 * (k : ℝ) * T) +
          δ / (8 * (k : ℝ) * T))) = δ / 2
        field_simp
        <;> ring
  have hJ : 1 / (2 : ℝ) ^ ceilLog₂ (1 / walkError k M lam W) ≤ δ := by
    have h := dyadic_ceilLog₂_le (x := 1 / walkError k M lam W) (by
      have := walkError_pos (k := k) (M := M) (W := W) hlam
      positivity)
    simpa only [δ, one_div, Rat.cast_inv, inv_inv] using h
  apply SBM.finite_sampler_pureDP_from_intervals adj lower directionNext
    (fun d => directionProbability (lam : ℝ) (F d))
    (fun d => directionProbability_nonneg _ (F d))
    (fun d => directionProbability_sum_le hk _ (F d))
    (fun d => reference (lam : ℝ) (F d)) T start _ a p₀ ζ δ hlo hwidth
  · intro d d' hadj v
    exact reference_mass_private hlamR.le (F d) (F d') (hsens d d' hadj) v
  · positivity
  · intro d v
    exact grid_reference_floor lam W hlam.le (F d) (hosc d) v
  · exact ha
  · exact haSmall
  · exact hn
  · intro d
    simp_rw [directionProbability_walk hk (lam : ℝ) (F d)]
    exact ideal_mixing_budget hk hM B _ (walk_reversible hk _ (F d))
      (walk_lazy hk _ (F d)) (hgap d)
      (grid_reference_floor lam W hlam.le (F d) (hosc d)) hJ start
  · exact hδ

end PurePrivacy1694.SBMPartial.Grid
