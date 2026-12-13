module

public import ListDecoding.ScoreOptimizers

/-!
# Finite schedule of A.69

The low-ball search always returns a threshold in the clipped interval.
The computed component bound covers the baseline and every counted level,
independently of the decisions made by the exact rational solver.
-/

@[expose] public section

namespace ListDecoding

theorem scoreInterval_bounds (test : ℚ → Bool) {cap : ℚ} (hc : 0 ≤ cap) (k : ℕ) :
    0 ≤ (scoreInterval test cap k).1 ∧ (scoreInterval test cap k).1 ≤ (scoreInterval test cap k).2 ∧
      (scoreInterval test cap k).2 ≤ cap := by
  induction k with
  | zero => simp [scoreInterval, hc]
  | succ k ih =>
    obtain ⟨hl, ho, hr⟩ := ih
    rw [scoreInterval, scoreStep]
    dsimp only
    split <;> dsimp only <;> constructor
    · exact hl
    · constructor <;> linarith
    · linarith
    · exact ⟨by linarith, hr⟩

theorem certificateLowBall_threshold_bounds {q : ℕ}
    (solve : SoS.Solver.Input → SoS.Solver.Output) (p : CertificateProgramParams)
    (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ) (level cap accuracy : ℚ) (hc : 0 ≤ cap) :
    let m := (certificateLowBall solve p X Z level cap accuracy).1
    0 ≤ m ∧ m ≤ cap := by
  unfold certificateLowBall
  dsimp only
  split
  · exact ⟨hc, le_rfl⟩
  · split
    · exact ⟨hc, le_rfl⟩
    · split
      · exact ⟨hc, le_rfl⟩
      · have h := scoreInterval_bounds
          (fun T => (solveCertificateAt solve p X Z level T (accuracy / 32) none).isSome)
          hc (scoreBisectionSteps cap (accuracy / 32))
        exact ⟨h.1.trans h.2.1, h.2.2⟩

theorem scoreLevelComponents_length (p : ScoreSamplerParameters) (width k : ℕ)
    (L : ℚ × QPoint p.dimension) (estimate : QPoint p.dimension → ℚ) (offset : List Bool) :
    (scoreLevelComponents p width k L estimate offset).length = levelLastIndex L.1 (p.cap k) + 1 := by
  simp [scoreLevelComponents]

theorem scoreLevels_countCalls_le (p : ScoreSamplerParameters) (width : ℕ)
    (L : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ)
    (offset : ℕ → List Bool) (hε : 0 < p.epsilon)
    (hL : ∀ k, 0 ≤ (L k).1 ∧ (L k).1 ≤ p.cap k) :
    1 + ((List.range p.levels).flatMap fun i =>
      scoreLevelComponents p width (i + 1) (L (i + 1)) (estimate (i + 1)) (offset i)).length
      ≤ ⌈p.maxCalls⌉₊ := by
  let bound := ⌈8 * p.cap p.levels⌉₊ + 1
  let lengthAt := fun i => (scoreLevelComponents p width (i + 1) (L (i + 1))
    (estimate (i + 1)) (offset i)).length
  have hterm (i : ℕ) (hi : i ∈ List.range p.levels) : lengthAt i ≤ bound := by
    dsimp [lengthAt, bound]
    rw [scoreLevelComponents_length, levelLastIndex]
    refine Nat.add_le_add_right (Nat.ceil_mono ?_) _
    have hcast : ((i + 1 : ℕ) : ℚ) ≤ (p.levels : ℚ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr (List.mem_range.mp hi))
    unfold ScoreSamplerParameters.cap
    linarith [(hL (i + 1)).1]
  have htimes : ∀ I : List ℕ, (∀ i ∈ I, lengthAt i ≤ bound) →
      (I.flatMap (fun i => scoreLevelComponents p width (i + 1) (L (i + 1))
        (estimate (i + 1)) (offset i))).length ≤ I.length * bound := by
    intro I hI
    induction I with
    | nil => simp
    | cons i I ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hI i (List.mem_cons_self ..))
        (ih fun i hi => hI i (List.mem_cons_of_mem _ hi))).trans_eq (Nat.add_comm _ _)
  have hbq : (bound : ℚ) ≤ 8 * p.cap p.levels + 3 := by
    have hc : 0 ≤ 8 * p.cap p.levels := by
      unfold ScoreSamplerParameters.cap ScoreSamplerParameters.lambda
      positivity
    have h := Nat.ceil_lt_add_one hc
    dsimp [bound]
    push_cast
    linarith
  apply le_trans (Nat.add_le_add_left (htimes (List.range p.levels) hterm) 1)
  rw [List.length_range]
  have hq : ((1 + p.levels * bound : ℕ) : ℚ) ≤ p.maxCalls := by
    unfold ScoreSamplerParameters.maxCalls
    push_cast
    exact add_le_add_right (mul_le_mul_of_nonneg_left hbq (Nat.cast_nonneg _)) 1
  exact_mod_cast hq.trans (Nat.le_ceil p.maxCalls)

theorem offsetMesh_pos (width : ℕ) : 0 < offsetMesh width := by
  unfold offsetMesh
  positivity

/-- The public offset grid is fine enough for the simultaneous shell-volume bound. -/
theorem scoreOffsetWidth_small (p : ScoreSamplerParameters) (Cs cs Cc cc : ℕ)
    (hnum : 0 < p.failureBudget * p.shellVolume Cs cs Cc cc)
    (hden : 0 < 4 * p.maxCalls * (2 * p.radius) ^ p.dimension) :
    offsetMesh (p.offsetWidth Cs cs Cc cc) ≤
      p.failureBudget * (1 / 8) * p.shellVolume Cs cs Cc cc /
        (4 * p.maxCalls * (2 * p.radius) ^ p.dimension) := by
  let a := 4 * p.maxCalls * (2 * p.radius) ^ p.dimension
  let b := p.failureBudget * p.shellVolume Cs cs Cc cc
  change (1 / 8 : ℚ) / (2 : ℚ) ^ p.offsetWidth Cs cs Cc cc ≤ _
  have hw : a / b ≤ (2 : ℚ) ^ p.offsetWidth Cs cs Cc cc := by
    refine (MaxCut.le_two_pow_clogQ (a / b)).trans ?_
    apply pow_le_pow_right₀ (by norm_num)
    exact le_max_right _ _
  have hh := (div_le_iff₀ hnum).mp hw
  have hm : (2 : ℚ) ^ p.offsetWidth Cs cs Cc cc > 0 := by positivity
  apply (le_div_iff₀ hden).mpr
  have hj : (1 / 8 : ℚ) / (2 : ℚ) ^ p.offsetWidth Cs cs Cc cc * a ≤ b / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    linarith only [hh]
  dsimp only [a, b] at hj
  linarith

/-- The membership query mesh is no coarser than the exact Euclidean error allowance. -/
theorem scoreQueryMesh_sq_le (p : ScoreSamplerParameters) (width : ℕ)
    (_hd : 0 < p.dimension) (hν : 0 < p.slack) :
    (p.queryMesh width) ^ 2 * p.dimension ≤ (p.slack * offsetMesh width) ^ 2 := by
  let x : ℚ := (p.dimension : ℚ) / (p.slack * offsetMesh width) ^ 2
  let k := MaxCut.clogQ x
  let w := (k + 1) / 2
  have hk : k ≤ 2 * w := by dsimp [w]; omega
  have hx : x ≤ ((2 : ℚ) ^ w) ^ 2 := by
    rw [← pow_mul, mul_comm w 2]
    exact (MaxCut.le_two_pow_clogQ x).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hu : 0 < p.slack * offsetMesh width := mul_pos hν (offsetMesh_pos width)
  have h := (div_le_iff₀ (pow_pos hu 2)).mp hx
  change (((2 : ℚ) ^ w)⁻¹) ^ 2 * p.dimension ≤ _
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
  exact h

end ListDecoding
