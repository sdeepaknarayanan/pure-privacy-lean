module

public import ListDecoding.OracleReplay

/-!
# Word-level membership queries for A.69

The sampler issues rational queries in local coordinates. The caller translates each
valid word to the global lattice space, checks the public ball exactly, and evaluates
the rational deficit estimate.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

/-- The framed rational point word read by an HKMN membership oracle. -/
def hkmnPointWord {d : ℕ} (x : QPoint d) : List Bool :=
  Encoding.encList Encoding.encRat (List.ofFn x)

/-- The word decoder checks both the dimension and the canonical rational encoding. -/
def decodeHKMNPoint (d : ℕ) (word : List Bool) : Option (QPoint d) := do
  let coordinates ← (frames word).mapM decodeHKMNRat
  let x : QPoint d := fun i => coordinates.getD i.val 0
  if coordinates.length = d ∧ hkmnPointWord x = word then some x else none

@[simp] theorem decodeHKMNPoint_pointWord {d : ℕ} (x : QPoint d) :
    decodeHKMNPoint d (hkmnPointWord x) = some x := by
  have hframes : frames (hkmnPointWord x) = (List.ofFn x).map Encoding.encRat := by
    change frames (Turing.MultiTapeTM.encList
      (show ℚ ↪ List Bool from Encoding.encRat) (List.ofFn x)) = _
    exact frames_encList _ _
  have hm (qs : List ℚ) : (qs.map Encoding.encRat).mapM decodeHKMNRat = some qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp [ih]
  unfold decodeHKMNPoint
  rw [hframes, hm]
  simp

/-- Translated membership test at one level, after the rational score solver is supplied. -/
def levelOracle {d : ℕ} (radius threshold : ℚ) (center : QPoint d)
    (estimate : QPoint d → ℚ) (word : List Bool) : Bool :=
  match decodeHKMNPoint d word with
  | none => false
  | some localPoint =>
    let x : QPoint d := fun i => center i + localPoint i
    if ∑ i, (x i) ^ 2 ≤ radius ^ 2 then decide (estimate x ≤ threshold) else false

private theorem norm_ofRat_sq {d : ℕ} (x : QPoint d) :
    ‖ofRat x‖ ^ 2 = ((∑ i, (x i) ^ 2 : ℚ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  rfl

theorem levelOracle_spec {d : ℕ} {radius threshold : ℚ} (hr : 0 ≤ radius)
    (center x : QPoint d) (estimate : QPoint d → ℚ) :
    levelOracle radius threshold center estimate (hkmnPointWord x) = true ↔
      ofRat (fun i => center i + x i) ∈ Metric.closedBall 0 (radius : ℝ) ∧
        estimate (fun i => center i + x i) ≤ threshold := by
  rw [levelOracle, decodeHKMNPoint_pointWord]
  have ht : (∑ i : Fin d, (center i + x i) ^ 2 : ℚ) ≤ radius ^ 2 ↔
      ofRat (fun i => center i + x i) ∈ Metric.closedBall 0 (radius : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs := norm_ofRat_sq (fun i => center i + x i)
    have hr' : (0 : ℝ) ≤ radius := by exact_mod_cast hr
    calc
      _ ↔ ((∑ i : Fin d, (center i + x i) ^ 2 : ℚ) : ℝ) ≤ ((radius : ℝ) ^ 2) := by
        exact_mod_cast (Iff.rfl : _ ↔ _)
      _ ↔ _ := by
        rw [← hs]
        exact sq_le_sq₀ (norm_nonneg _) hr'
  by_cases h : (∑ i : Fin d, (center i + x i) ^ 2 : ℚ) ≤ radius ^ 2
  · simp [h, ht.mp h]
  · simp [h, mt ht.mpr h]

/-- A uniformly accurate deficit estimate satisfies Definition A.8 on the two
offset sublevels. Both sets are in coordinates relative to the same center. -/
theorem levelOracle_membership {d : ℕ} {radius threshold : ℚ} (hr : 0 ≤ radius)
    (center : QPoint d) (estimate : QPoint d → ℚ) (deficit : Vec d → ℝ) (δ : ℝ)
    (hest : ∀ x : QPoint d, ofRat x ∈ Metric.closedBall 0 (radius : ℝ) →
      |(estimate x : ℝ) - deficit (ofRat x)| ≤ δ) :
    let body := fun T : ℝ => {x : Vec d |
      ofRat center + x ∈ Metric.closedBall 0 (radius : ℝ) ∧ deficit (ofRat center + x) ≤ T}
    Cited.HKMNMembershipOracle (body ((threshold : ℝ) - δ)) (body ((threshold : ℝ) + δ))
      {w | levelOracle radius threshold center estimate w = true} := by
  dsimp only
  intro x
  have heq : ofRat (fun i => center i + x i) = ofRat center + ofRat x := by
    ext i
    simp [ofRat]
  constructor
  · rintro ⟨hball, hdef⟩
    have ha := (abs_le.mp (hest _ (heq.symm ▸ hball))).2
    apply (levelOracle_spec hr center x estimate).mpr
    refine ⟨heq.symm ▸ hball, ?_⟩
    rw [heq] at ha
    exact_mod_cast (show (estimate (fun i => center i + x i) : ℝ) ≤ threshold by linarith)
  · intro h
    obtain ⟨hball, htest⟩ := (levelOracle_spec hr center x estimate).mp h
    have ha := (abs_le.mp (hest _ hball)).1
    have ht : (estimate (fun i => center i + x i) : ℝ) ≤ threshold := by exact_mod_cast htest
    rw [heq] at hball ha
    exact ⟨hball, by linarith⟩


/-- Round to the nearest mesh multiple, choosing the lower multiple at a tie. -/
def nearestMesh (mesh x : ℚ) : ℚ :=
  mesh * (⌈x / mesh - 1 / 2⌉ : ℤ)

theorem nearestMesh_error {mesh : ℚ} (hm : 0 < mesh) (x : ℚ) :
    |nearestMesh mesh x - x| ≤ mesh / 2 := by
  have hlow := Int.le_ceil (x / mesh - 1 / 2)
  have hhigh := (Int.ceil_lt_add_one (x / mesh - 1 / 2)).le
  have hmul : mesh * (x / mesh) = x := by field_simp
  have ha := mul_le_mul_of_nonneg_left hlow hm.le
  have hb := mul_le_mul_of_nonneg_left hhigh hm.le
  unfold nearestMesh
  rw [abs_le]
  constructor <;> nlinarith [ha, hb]

/-- Euclidean error for the record of rounded query coordinates. -/
theorem nearestMesh_norm {d : ℕ} {mesh : ℚ} (hm : 0 < mesh) (x : QPoint d) :
    ‖ofRat (fun i => nearestMesh mesh (x i)) - ofRat x‖ ≤
      Real.sqrt d * (mesh : ℝ) / 2 := by
  have hm' : 0 < (mesh : ℝ) := by exact_mod_cast hm
  have hnon : 0 ≤ Real.sqrt (d : ℝ) * (mesh : ℝ) / 2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hnon).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord (i : Fin d) : ((nearestMesh mesh (x i) : ℝ) - (x i : ℝ)) ^ 2 ≤
      ((mesh : ℝ) / 2) ^ 2 := by
    have hh : |(nearestMesh mesh (x i) : ℝ) - (x i : ℝ)| ≤ (mesh : ℝ) / 2 := by
      exact_mod_cast nearestMesh_error hm (x i)
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
  calc
    _ = ∑ i, ((nearestMesh mesh (x i) : ℝ) - (x i : ℝ)) ^ 2 := by rfl
    _ ≤ ∑ _ : Fin d, ((mesh : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      rw [show (Real.sqrt (d : ℝ) * (mesh : ℝ) / 2) ^ 2 =
        (Real.sqrt (d : ℝ)) ^ 2 * ((mesh : ℝ) / 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]

end ListDecoding
