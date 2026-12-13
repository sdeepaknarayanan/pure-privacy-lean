module

public import ListDecoding.ScoreSchedule

/-!
# The first accepted threshold in the finite mixture
-/

@[expose] public section

namespace ListDecoding

theorem levelThreshold_mono (m offset : ℚ) : Monotone (levelThreshold m offset) := by
  intro i j hij
  have h : (i : ℚ) ≤ j := by exact_mod_cast hij
  unfold levelThreshold
  linarith

/-- For a point in the sampling ball, the first accepted level has the exact
rounding window used for A.69's density comparison. -/
theorem firstLevelThreshold_bounds (m cap offset estimate : ℚ) (σ γ : ℝ)
    (hpos : 0 < offset) (hoff : offset ≤ 1 / 8) (hcap : estimate ≤ cap)
    (hm : (m : ℝ) ≤ σ + 1 / 32) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 8)
    (hest : |(estimate : ℝ) - σ| ≤ γ) :
    ∃ j ≤ levelLastIndex m cap,
      (∀ i : ℕ, estimate ≤ levelThreshold m offset i ↔ j ≤ i) ∧
      σ - γ ≤ (levelThreshold m offset j : ℝ) ∧
      (levelThreshold m offset j : ℝ) ≤ σ + 1 / 4 := by
  have htop : estimate ≤ levelThreshold m offset (levelLastIndex m cap) :=
    hcap.trans ((le_add_of_nonneg_right (by norm_num : (0 : ℚ) ≤ 1 / 16)).trans
      (levelLastIndex_covers hpos))
  let F := fun i => estimate ≤ levelThreshold m offset i
  have hex : ∃ i, F i := ⟨levelLastIndex m cap, htop⟩
  let j := Nat.find hex
  have hmin : j ≤ levelLastIndex m cap := Nat.find_min' hex htop
  have hj : F j := Nat.find_spec hex
  have hF (i : ℕ) : F i ↔ j ≤ i := by
    refine ⟨Nat.find_min' hex, fun hi => hj.trans (levelThreshold_mono m offset hi)⟩
  have hcast : (estimate : ℝ) ≤ levelThreshold m offset j := by exact_mod_cast hj
  have hwindow := abs_le.mp hest
  refine ⟨j, hmin, hF, ?_, ?_⟩
  · linarith only [hcast, hwindow.1]
  · cases hjz : j with
    | zero =>
      rw [levelThreshold]
      push_cast
      have hoff' : (offset : ℝ) ≤ 1 / 8 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hoff
        norm_num at h ⊢
        exact h
      linarith only [hoff', hm]
    | succ i =>
      have hreject : levelThreshold m offset i < estimate := by
        apply lt_of_not_ge
        intro h
        have hh := (hF i).mp h
        omega
      have hr : (levelThreshold m offset i : ℝ) < estimate := by exact_mod_cast hreject
      have hs : (levelThreshold m offset j : ℝ) = (levelThreshold m offset i : ℝ) + 1 / 8 := by
        rw [hjz]
        unfold levelThreshold
        push_cast
        ring
      rw [← hjz]
      linarith only [hr, hs, hwindow.2, hγ']

end ListDecoding
