module

public import Solutions.SBMPartialMetropolis

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Grid

/-- The two vertices differ by a single mesh step in precisely one coordinate. -/
def Adjacent {k M : ℕ} (v w : Vertex k M) : Prop :=
  ∃ i : Fin k, ((v i).val + 1 = (w i).val ∨ (w i).val + 1 = (v i).val) ∧
    ∀ j, j ≠ i → v j = w j

instance decidableAdjacent {k M : ℕ} : DecidableRel (@Adjacent k M) := by
  intro v w
  unfold Adjacent
  infer_instance

theorem adjacent_symm {k M : ℕ} : Std.Symm (@Adjacent k M) := by
  constructor
  rintro v w ⟨i, hstep, hagree⟩
  exact ⟨i, hstep.symm, fun j hj => (hagree j hj).symm⟩

theorem adjacent_irrefl {k M : ℕ} (v : Vertex k M) : ¬ Adjacent v v := by
  rintro ⟨i, h | h, _⟩ <;> omega

/-- Enumerate one direction of a move. Proposing a move out of the grid stays at
the vertex. The implemented sampler can therefore use exactly `2*k` entries. -/
def next {k M : ℕ} (v : Vertex k M) (dir : Fin k × Bool) : Vertex k M :=
  let i := dir.1
  if dir.2 then
    if h : (v i).val + 1 < M + 1 then Function.update v i ⟨(v i).val + 1, h⟩ else v
  else
    if h : 0 < (v i).val then Function.update v i ⟨(v i).val - 1, by have := (v i).isLt; omega⟩
    else v

theorem exists_next_of_adjacent {k M : ℕ} {v w : Vertex k M}
    (h : Adjacent v w) : ∃ dir, next v dir = w := by
  obtain ⟨i, hstep, hagree⟩ := h
  rcases hstep with hup | hdown
  · have hi : (v i).val + 1 < M + 1 := by simpa only [hup] using (w i).isLt
    refine ⟨(i, true), ?_⟩
    change (if h : (v i).val + 1 < M + 1 then Function.update v i ⟨(v i).val + 1, h⟩ else v) = w
    rw [dif_pos hi]
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact Fin.ext hup
    · rw [Function.update_of_ne hj]
      exact hagree j hj
  · have hi : 0 < (v i).val := by omega
    refine ⟨(i, false), ?_⟩
    simp only [next, Bool.false_eq_true, ↓reduceIte, dif_pos hi]
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      apply Fin.ext
      change (v i).val - 1 = (w i).val
      omega
    · rw [Function.update_of_ne hj]
      exact hagree j hj

theorem card_neighbors_le {k M : ℕ} (v : Vertex k M) :
    (Finset.univ.filter (Adjacent v)).card ≤ 2 * k := by
  classical
  have hsubset : Finset.univ.filter (Adjacent v) ⊆ Finset.univ.image (next v) := by
    intro w hw
    obtain ⟨dir, hdir⟩ := exists_next_of_adjacent (Finset.mem_filter.mp hw).2
    exact Finset.mem_image.mpr ⟨dir, Finset.mem_univ _, hdir⟩
  calc
    _ ≤ (Finset.univ.image (next v)).card := Finset.card_le_card hsubset
    _ ≤ Fintype.card (Fin k × Bool) := Finset.card_image_le.trans_eq Finset.card_univ
    _ = 2 * k := by simp [mul_comm]

/-- A single mesh step changes the number of boundary coordinates by at most one. -/
theorem boundaryCount_adjacent_le {k M : ℕ} {v w : Vertex k M}
    (h : Adjacent v w) : boundaryCount v ≤ boundaryCount w + 1 := by
  classical
  obtain ⟨i, _, hagree⟩ := h
  let B (u : Vertex k M) : Finset (Fin k) :=
    Finset.univ.filter fun j => (u j).val = 0 ∨ (u j).val = M
  have hsubset : B v ⊆ insert i (B w) := by
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · apply Finset.mem_insert_of_mem
      have hm := (Finset.mem_filter.mp hj).2
      rw [hagree j hji] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  exact (Finset.card_le_card hsubset).trans (Finset.card_insert_le _ _)

/-- The boundary factor and score comparison control the reference-mass ratio
across all nearest-neighbor edges. -/
theorem reference_mass_adjacent_le {k M : ℕ} {v w : Vertex k M} {lam b : ℝ}
    (F : Vertex k M → ℝ) (h : Adjacent v w) (hscore : lam * F v ≤ lam * F w + b) :
    mass (reference lam F) v ≤ 2 * Real.exp b * mass (reference lam F) w := by
  have hd : (2 : ℝ) ^ boundaryCount w ≤ 2 * (2 : ℝ) ^ boundaryCount v := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (boundaryCount_adjacent_le (adjacent_symm.symm _ _ h))
  have hn : Real.exp (lam * F v) ≤ Real.exp b * Real.exp (lam * F w) := by
    rw [← Real.exp_add, add_comm b]
    exact Real.exp_le_exp.mpr hscore
  have hw : weight lam F v ≤ 2 * Real.exp b * weight lam F w := by
    unfold weight
    calc
      (Real.exp (lam * F v) / (2 : ℝ) ^ boundaryCount v) ≤
          (Real.exp b * Real.exp (lam * F w)) / (2 : ℝ) ^ boundaryCount v :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ ≤ (Real.exp b * Real.exp (lam * F w)) / ((2 : ℝ) ^ boundaryCount w / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          ((div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr (by simpa [mul_comm] using hd))
      _ = _ := by rw [div_div_eq_mul_div]; ring
  rw [reference_mass, reference_mass]
  calc
    _ ≤ (2 * Real.exp b * weight lam F w) / normalizer lam F :=
      div_le_div_of_nonneg_right hw (normalizer_pos lam F).le
    _ = _ := by ring

theorem proposal_half {k M : ℕ} (hk : 0 < k) (lam : ℝ) (F : Vertex k M → ℝ)
    (v : Vertex k M) :
    (∑ w, Metropolis.offDiag (reference lam F) Adjacent (1 / (4 * (k : ℝ))) v w) ≤
      1 / 2 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcard : ((Finset.univ.filter (Adjacent v)).card : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast card_neighbors_le v
  calc
    _ ≤ ((Finset.univ.filter (Adjacent v)).card : ℝ) * (1 / (4 * (k : ℝ))) :=
      Metropolis.offDiag_sum_le _ _ (by positivity) _
    _ ≤ (2 * (k : ℝ)) * (1 / (4 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1 / 2 := by
      field_simp
      norm_num

/-- The ideal grid walk with one proposal of mass `1/(4*k)` per nearest neighbor. -/
noncomputable def walk {k M : ℕ} (hk : 0 < k) (lam : ℝ) (F : Vertex k M → ℝ) :
    Vertex k M → PMF (Vertex k M) :=
  Metropolis.row (reference lam F) Adjacent (proposal := 1 / (4 * (k : ℝ))) (by positivity)
    (fun v => (proposal_half hk lam F v).trans (by norm_num))

theorem walk_lazy {k M : ℕ} (hk : 0 < k) (lam : ℝ) (F : Vertex k M → ℝ) :
    Mixing.Lazy (walk hk lam F) :=
  Metropolis.row_lazy _ _ (by positivity) (proposal_half hk lam F)

theorem walk_reversible {k M : ℕ} (hk : 0 < k) (lam : ℝ) (F : Vertex k M → ℝ) :
    Mixing.Reversible (walk hk lam F) (reference lam F) := by
  apply Metropolis.row_reversible _ _ adjacent_symm
  intro v
  rw [reference_mass]
  exact div_pos (weight_pos lam F v) (normalizer_pos lam F)

end PurePrivacy1694.SBMPartial.Grid
