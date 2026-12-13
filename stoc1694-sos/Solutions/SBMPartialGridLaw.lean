module

public import Solutions.SBMPartialGridEnvelope
public import Solutions.SBMPartialHatTail

@[expose] public section

set_option autoImplicit false

/-! Privacy and score utility of the same scheduled finite grid law. -/

open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Grid

/-- A mesh vertex lies in the physical box where the score oracle is certified. -/
theorem point_mem_scoringBox {k M : ℕ} (hM : 0 < M) {R : ℝ} (hR : 0 < R)
    (v : Vertex k M) : point R v ∈ scoringBox k R := by
  intro i
  change |-R + ((v i).val : ℝ) * (2 * R / (M : ℝ))| ≤ R
  have hv : ((v i).val : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show (v i).val ≤ M by omega)
  have hℓ : 0 ≤ 2 * R / (M : ℝ) := by positivity
  have hMℓ : (M : ℝ) * (2 * R / (M : ℝ)) = 2 * R := by field_simp
  rw [abs_le]
  exact ⟨by linarith [mul_nonneg (show (0 : ℝ) ≤ (v i).val by positivity) hℓ],
    by linarith [mul_le_mul_of_nonneg_right hv hℓ]⟩

/-- The law conclusions of A.16 for certified row lower endpoints, with the
privacy interface used by the gate and the paper's original score-loss tail. -/
theorem finiteGrid_law {D : Type*} {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hPoincare : SBMPartial.Cited.WeightedPoincare)
    {R : ℝ} (hR : 0 < R) (lam W : ℚ) (hlam : 0 < lam) (L : NNReal)
    (hsize : 40 * (lam : ℝ) * (L : ℝ) * R * (k : ℝ) ≤ (M : ℝ))
    (adj : D → D → Prop) (Δ : ℝ) (F : D → MeshSpace k → ℝ)
    (hconcave : ∀ d, ConcaveOn ℝ (scoringBox k R) (F d))
    (hLip : ∀ d, LipschitzOnWith L (F d) (scoringBox k R))
    (hsens : ∀ d d', adj d d' → ∀ x ∈ scoringBox k R, |F d x - F d' x| ≤ Δ)
    (hosc : ∀ d, ∀ x ∈ scoringBox k R, ∀ y ∈ scoringBox k R, |F d x - F d y| ≤ (W : ℝ))
    (lower : D → Vertex k M → Fin (2 * k) → ℚ) (start : Vertex k M)
    (hlo : ∀ d v i, (lower d v i : ℝ) ≤ directionProbability (lam : ℝ) (F d ∘ point R) v i)
    (hwidth : ∀ d v i,
      directionProbability (lam : ℝ) (F d ∘ point R) v i - lower d v i ≤ (rowWidth k M lam W : ℝ)) :
    SBM.Gated.PureDP adj (fun d => finiteGridLaw lam W (lower d) start)
      (2 * (lam : ℝ) * Δ + 2 * (logError lam : ℝ)) ∧
    ∀ (d : D) (t : ℝ), KSMain.eventProb (finiteGridLaw lam W (lower d) start)
      {v | 2 * ((k : ℝ) * Real.log 2 + t + 1) / (lam : ℝ) <
        sSup (F d '' scoringBox k R) - F d (point R v)} ≤ Real.exp (-t) := by
  let V (d : D) : Vertex k M → ℝ := F d ∘ point R
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hsmall : (lam : ℝ) * (L : ℝ) * (2 * R / (M : ℝ)) * Real.sqrt (k : ℝ) ≤ 1 / 20 :=
    mesh_b0_le hk hM hR.le hlamR.le L hsize
  have hgap (d : D) : Mixing.HasGap (walk hk (lam : ℝ) (V d)) (reference (lam : ℝ) (V d))
      (1 / (64 * (k : ℝ) ^ 2 * (M : ℝ) ^ 2)) :=
    gridGap_of_boxScore hk hM hPoincare hR (lam : ℝ) hlamR.le L (F d) (hconcave d) (hLip d) hsmall
  have hsensV (d d' : D) (hd : adj d d') (v : Vertex k M) : |V d v - V d' v| ≤ Δ :=
    hsens d d' hd (point R v) (point_mem_scoringBox hM hR v)
  have hoscV (d : D) (v w : Vertex k M) : V d v - V d w ≤ (W : ℝ) :=
    (le_abs_self _).trans (hosc d (point R v) (point_mem_scoringBox hM hR v)
      (point R w) (point_mem_scoringBox hM hR w))
  constructor
  · change SBM.FinitePureDP adj (fun d => mass (finiteGridLaw lam W (lower d) start)) _
    exact finiteGrid_private hk hM lam W hlam adj Δ V hsensV hoscV hgap lower start hlo hwidth
  · intro d t
    apply finite_sampler_score_tail_of_exp_envelope hM hR (lam : ℝ) hlamR L (F d)
      (hconcave d) (hLip d) hsmall (logError lam : ℝ) t (logError_le_one_thousandth lam)
      (finiteGridLaw lam W (lower d) start)
    intro v
    exact (finiteGrid_exp_envelope hk hM lam W hlam (V d) (hoscV d) (hgap d) (lower d)
      start (hlo d) (hwidth d) v).2

end PurePrivacy1694.SBMPartial.Grid
