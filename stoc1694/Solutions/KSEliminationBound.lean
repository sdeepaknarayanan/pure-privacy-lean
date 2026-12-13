import Mathlib

/-!
# Bit complexity of rational symmetric elimination

This file formalizes the separation oracle used in Lemma A.13 (printed p. 209) and Lemma A.24
(printed p. 229) of STOC 2027 submission 1694. For a rational symmetric matrix `M`, rational
symmetric elimination either certifies that `M` is positive semidefinite or returns a rational
vector `v` with `vᵀ M v < 0`. The paper states without proof that all certificates have bit
length polynomial in the input. We prove this here for reduced rational arithmetic.

The procedure `eliminate` runs an explicit iteration `step` on states (current matrix, remaining
index set, list of pivot records). One step looks at the remaining indices: a negative diagonal
entry stops with a unit witness; otherwise a positive diagonal entry at the smallest such index is
used for a Schur-complement pivot; otherwise a nonzero off-diagonal entry stops with a witness on
two coordinates; otherwise the remaining block is zero and the matrix is positive semidefinite.
A witness on the remaining indices is turned into a witness on all coordinates by
back-substitution through the pivot records.

Main results.
* `eliminate_correct`: after `N + 1` steps the procedure has stopped, and its answer is correct.
* `eliminate_psd_real`: a `psd` answer also gives `0 ≤ xᵀ M x` for every real vector `x`.
* `eliminate_bitSize`: if every entry of `M` has bit size at most `b`, then every live entry of
  every intermediate matrix, every pivot record, and every coordinate of the returned witness has
  bit size at most `bitBound N b = 4 (N + 1)³ (b + 1)`.

The proof of the size bound follows Edmonds' argument. After pivoting on a set `S`, the live entry
at `(i, j)` equals `det M[S ∪ {i}, S ∪ {j}] / det M[S, S]`, and `det M[S, S]` is the product of the
pivots, hence positive. Both facts come from one invariant of back-substitution (`WInv`), which
expresses every column of the current matrix as a column combination of `M`, together with the
block-triangular determinant formula. The witness coordinates on `S` solve
`M[S, S] x = -M[S, R] y`, so Cramer's rule writes them as ratios of minors. Multiplying `M` by the
product `D` of all its denominators turns every minor into an integer minor, and the elementary
bound `|det| ≤ k! c^k` (Mathlib's `Matrix.det_le`) controls those.
-/

set_option autoImplicit false

open scoped BigOperators
open Matrix

namespace PurePrivacy1694.Elim

variable {N : ℕ}

/-! ### The procedure -/

/-- The bit size of a rational number in lowest terms. -/
def ratSize (q : ℚ) : ℕ := Nat.size q.num.natAbs + Nat.size q.den

/-- A pivot record: the pivot index, the pivot value, and the pivot row on the indices that
remain after the pivot (zero elsewhere). -/
structure Pivot (N : ℕ) where
  idx : Fin N
  val : ℚ
  row : Fin N → ℚ

/-- A state of the elimination. Only the entries of `A` on `R × R` are live. The pivot records
are stored most recent first. -/
structure State (N : ℕ) where
  A : Matrix (Fin N) (Fin N) ℚ
  R : Finset (Fin N)
  pivots : List (Pivot N)

/-- The phase of the iteration: still running, stopped with a certificate of positive
semidefiniteness, or stopped with a witness supported on the remaining indices. -/
inductive Phase (N : ℕ) where
  | running (s : State N)
  | psd (s : State N)
  | stopped (s : State N) (y : Fin N → ℚ)

/-- The state carried by a phase. -/
def Phase.state : Phase N → State N
  | .running s => s
  | .psd s => s
  | .stopped s _ => s

/-- The initial state: the input matrix with all indices remaining and no pivots. -/
def init (M : Matrix (Fin N) (Fin N) ℚ) : State N := ⟨M, Finset.univ, []⟩

/-- The smallest remaining index with a negative diagonal entry. -/
def findNeg (s : State N) : Option (Fin N) :=
  (List.finRange N).find? fun i => decide (i ∈ s.R ∧ s.A i i < 0)

/-- The smallest remaining index with a positive diagonal entry. -/
def findPos (s : State N) : Option (Fin N) :=
  (List.finRange N).find? fun i => decide (i ∈ s.R ∧ 0 < s.A i i)

/-- The lexicographically smallest pair of distinct remaining indices with a nonzero entry. -/
def findOff (s : State N) : Option (Fin N × Fin N) :=
  (List.finRange N ×ˢ List.finRange N).find? fun ij =>
    decide (ij.1 ∈ s.R ∧ ij.2 ∈ s.R ∧ ij.1 ≠ ij.2 ∧ s.A ij.1 ij.2 ≠ 0)

/-- One Schur-complement pivot at `p`. Entries on the new remaining set are updated, all other
entries are left unchanged, and the pivot record is pushed. -/
def pivotStep (s : State N) (p : Fin N) : State N where
  A := Matrix.of fun i j =>
    if i ∈ s.R.erase p ∧ j ∈ s.R.erase p then s.A i j - s.A i p * s.A p j / s.A p p else s.A i j
  R := s.R.erase p
  pivots := ⟨p, s.A p p, fun j => if j ∈ s.R.erase p then s.A p j else 0⟩ :: s.pivots

/-- The standard basis vector at `i`. -/
def unitVec (i : Fin N) : Fin N → ℚ := fun r => if r = i then 1 else 0

/-- The witness `e_i - sign(a) e_j` on two coordinates. -/
def twoWitness (a : ℚ) (i j : Fin N) : Fin N → ℚ :=
  fun r => if r = i then 1 else if r = j then (if 0 < a then -1 else 1) else 0

/-- One step of rational symmetric elimination. -/
def step : Phase N → Phase N
  | .running s =>
    match findNeg s with
    | some i => .stopped s (unitVec i)
    | none =>
      match findPos s with
      | some p => .running (pivotStep s p)
      | none =>
        match findOff s with
        | some ij => .stopped s (twoWitness (s.A ij.1 ij.2) ij.1 ij.2)
        | none => .psd s
  | .psd s => .psd s
  | .stopped s y => .stopped s y

/-- Back-substitution through one pivot record: set the pivot coordinate so that the pivot row
annihilates the vector. -/
def extend (q : Pivot N) (y : Fin N → ℚ) : Fin N → ℚ :=
  Function.update y q.idx (-(∑ j, q.row j * y j) / q.val)

/-- Back-substitution through a list of pivot records, most recent first. -/
def backSub : List (Pivot N) → (Fin N → ℚ) → Fin N → ℚ
  | [], y => y
  | q :: qs, y => backSub qs (extend q y)

/-- The phase after `k` steps. -/
def runPhases (M : Matrix (Fin N) (Fin N) ℚ) (k : ℕ) : Phase N :=
  step^[k] (.running (init M))

/-- The answer of the procedure. The value `unfinished` never occurs (`eliminate_correct`). -/
inductive Result (N : ℕ) where
  | psd
  | witness (v : Fin N → ℚ)
  | unfinished

/-- Whether the answer certifies positive semidefiniteness. -/
def Result.isPsd : Result N → Bool
  | .psd => true
  | _ => false

/-- Rational symmetric elimination run for `N + 1` steps, followed by back-substitution. -/
def eliminate (M : Matrix (Fin N) (Fin N) ℚ) : Result N :=
  match runPhases M (N + 1) with
  | .psd _ => .psd
  | .stopped s y => .witness (backSub s.pivots y)
  | .running _ => .unfinished

/-- The explicit polynomial bit bound. -/
def bitBound (N b : ℕ) : ℕ := 4 * (N + 1) ^ 3 * (b + 1)

/-! ### Quadratic forms and reachable states -/

private def quadOn (R : Finset (Fin N)) (A : Matrix (Fin N) (Fin N) ℚ) (x : Fin N → ℚ) : ℚ :=
  ∑ a ∈ R, x a * ∑ b ∈ R, A a b * x b

private lemma quadOn_univ (M : Matrix (Fin N) (Fin N) ℚ) (x : Fin N → ℚ) :
    quadOn Finset.univ M x = ∑ i, ∑ j, x i * M i j * x j := by
  unfold quadOn
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private inductive Reach (M : Matrix (Fin N) (Fin N) ℚ) : State N → Prop
  | base : Reach M (init M)
  | piv {s : State N} {p : Fin N} : Reach M s → p ∈ s.R → 0 < s.A p p → Reach M (pivotStep s p)

/-- The back-substitution invariant. For `y` supported on the remaining set, the vector
`v = backSub y` agrees with `y` there, `M v` vanishes on the pivots, and on the remaining set
`M v` equals the current matrix applied to `y`. -/
private def WInv (M : Matrix (Fin N) (Fin N) ℚ) (s : State N) : Prop :=
  ∀ y : Fin N → ℚ, (∀ r, r ∉ s.R → y r = 0) →
    (∀ r ∈ s.R, backSub s.pivots y r = y r) ∧
    (∀ t, t ∉ s.R → (M *ᵥ backSub s.pivots y) t = 0) ∧
    (∀ r ∈ s.R, (M *ᵥ backSub s.pivots y) r = ∑ j ∈ s.R, s.A r j * y j)

private lemma wInv_base (M : Matrix (Fin N) (Fin N) ℚ) : WInv M (init M) := by
  intro y _
  refine ⟨fun r _ => rfl, fun t ht => absurd (Finset.mem_univ t) ht, fun r _ => ?_⟩
  simp [init, backSub, Matrix.mulVec, dotProduct]

private lemma sum_row_mask (R : Finset (Fin N)) (f y : Fin N → ℚ) :
    ∑ j, (if j ∈ R then f j else 0) * y j = ∑ j ∈ R, f j * y j := by
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma wInv_piv {M : Matrix (Fin N) (Fin N) ℚ} {s : State N} {p : Fin N}
    (hW : WInv M s) (hp : p ∈ s.R) (hd : s.A p p ≠ 0) : WInv M (pivotStep s p) := by
  intro y hy
  have hR : (pivotStep s p).R = s.R.erase p := rfl
  rw [hR] at hy ⊢
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ j ∈ s.R.erase p, s.A p j * y j := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = Function.update y p (-L / s.A p p) := ⟨_, rfl⟩
  have hBS : backSub (pivotStep s p).pivots y = backSub s.pivots z := by
    simp only [pivotStep, backSub, extend, sum_row_mask, ← hL, ← hz]
  have hzy : ∀ r, r ≠ p → z r = y r := fun r hr => by rw [hz, Function.update_of_ne hr]
  have hzp : z p = -L / s.A p p := by rw [hz, Function.update_self]
  have hzR : ∀ r, r ∉ s.R → z r = 0 := by
    intro r hr
    have hrp : r ≠ p := fun h => hr (h ▸ hp)
    rw [hzy r hrp]
    exact hy r (fun h => hr (Finset.mem_of_mem_erase h))
  obtain ⟨h1, h2, h3⟩ := hW z hzR
  have hsplit : ∀ r, ∑ j ∈ s.R, s.A r j * z j =
      s.A r p * (-L / s.A p p) + ∑ j ∈ s.R.erase p, s.A r j * y j := by
    intro r
    rw [← Finset.add_sum_erase _ _ hp, hzp]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hzy j (Finset.ne_of_mem_erase hj)]
  rw [hBS]
  refine ⟨fun r hr => ?_, fun t ht => ?_, fun r hr => ?_⟩
  · rw [h1 r (Finset.mem_of_mem_erase hr), hzy r (Finset.ne_of_mem_erase hr)]
  · by_cases htR : t ∈ s.R
    · have htp : t = p := by
        by_contra hne
        exact ht (Finset.mem_erase.2 ⟨hne, htR⟩)
      rw [htp, h3 p hp, hsplit, ← hL, ← mul_div_assoc, mul_div_cancel_left₀ _ hd]
      ring
    · exact h2 t htR
  · rw [h3 r (Finset.mem_of_mem_erase hr), hsplit]
    have hA : ∀ j ∈ s.R.erase p, (pivotStep s p).A r j * y j =
        s.A r j * y j - s.A r p / s.A p p * (s.A p j * y j) := by
      intro j hj
      simp only [pivotStep, Matrix.of_apply, if_pos (And.intro hr hj)]
      ring
    rw [Finset.sum_congr rfl hA, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hL]
    ring

private lemma reach_wInv {M : Matrix (Fin N) (Fin N) ℚ} {s : State N} (h : Reach M s) :
    WInv M s := by
  induction h with
  | base => exact wInv_base M
  | piv _ hp hpos ih => exact wInv_piv ih hp hpos.ne'

private lemma reach_symm {M : Matrix (Fin N) (Fin N) ℚ} (hM : M.IsSymm) {s : State N}
    (h : Reach M s) : ∀ i j, s.A i j = s.A j i := by
  induction h with
  | base => intro i j; exact (hM.apply i j).symm
  | @piv s p _ _ _ ih =>
    intro i j
    simp only [pivotStep, Matrix.of_apply]
    by_cases hi : i ∈ s.R.erase p <;> by_cases hj : j ∈ s.R.erase p
    · rw [if_pos ⟨hi, hj⟩, if_pos ⟨hj, hi⟩, ih j i, ih j p, ih p i]
      ring
    · rw [if_neg (fun h => hj h.2), if_neg (fun h => hj h.1)]
      exact ih i j
    · rw [if_neg (fun h => hi h.1), if_neg (fun h => hi h.2)]
      exact ih i j
    · rw [if_neg (fun h => hi h.1), if_neg (fun h => hi h.2)]
      exact ih i j

private lemma quadOn_pivot {s : State N} {p : Fin N} (hp : p ∈ s.R) (hd : s.A p p ≠ 0)
    (hsym : ∀ i j, s.A i j = s.A j i) (x : Fin N → ℚ) :
    quadOn s.R s.A x = quadOn (pivotStep s p).R (pivotStep s p).A x +
      s.A p p * (x p + (∑ j ∈ s.R.erase p, s.A p j * x j) / s.A p p) ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ j ∈ s.R.erase p, s.A p j * x j := ⟨_, rfl⟩
  rw [← hL]
  have hR : (pivotStep s p).R = s.R.erase p := rfl
  have hin : ∀ a, ∑ b ∈ s.R, s.A a b * x b =
      s.A a p * x p + ∑ b ∈ s.R.erase p, s.A a b * x b :=
    fun a => (Finset.add_sum_erase _ _ hp).symm
  have hin' : ∀ a ∈ s.R.erase p, ∑ b ∈ s.R.erase p, (pivotStep s p).A a b * x b =
      ∑ b ∈ s.R.erase p, s.A a b * x b - s.A a p / s.A p p * L := by
    intro a ha
    rw [hL, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [pivotStep, Matrix.of_apply, if_pos (And.intro ha hb)]
    ring
  have hrhs : ∑ a ∈ s.R.erase p, x a * ∑ b ∈ s.R.erase p, (pivotStep s p).A a b * x b =
      ∑ a ∈ s.R.erase p, x a * (∑ b ∈ s.R.erase p, s.A a b * x b - s.A a p / s.A p p * L) :=
    Finset.sum_congr rfl fun a ha => by rw [hin' a ha]
  have hT : ∑ a ∈ s.R.erase p, x a * s.A a p = L := by
    rw [hL]
    exact Finset.sum_congr rfl fun a _ => by rw [hsym a p]; ring
  have hsplit2 : ∑ a ∈ s.R.erase p, x a * (s.A a p * x p + ∑ b ∈ s.R.erase p, s.A a b * x b) =
      ∑ a ∈ s.R.erase p, x a * (∑ b ∈ s.R.erase p, s.A a b * x b - s.A a p / s.A p p * L) +
        (x p + L / s.A p p) * ∑ a ∈ s.R.erase p, x a * s.A a p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  unfold quadOn
  rw [hR, hrhs]
  simp_rw [hin]
  rw [← Finset.add_sum_erase s.R _ hp, ← hL, hsplit2, hT]
  field_simp
  ring

private lemma reach_psd {M : Matrix (Fin N) (Fin N) ℚ} (hM : M.IsSymm) {s : State N}
    (h : Reach M s) (x : Fin N → ℚ) : quadOn s.R s.A x ≤ quadOn Finset.univ M x := by
  induction h with
  | base => exact le_rfl
  | @piv s p hs hp hpos ih =>
    have h1 := quadOn_pivot hp hpos.ne' (reach_symm hM hs) x
    have h2 : 0 ≤ s.A p p * (x p + (∑ j ∈ s.R.erase p, s.A p j * x j) / s.A p p) ^ 2 :=
      mul_nonneg hpos.le (sq_nonneg _)
    linarith

/-! ### Stopping witnesses -/

private lemma sum_two {R : Finset (Fin N)} {i j : Fin N} (hi : i ∈ R) (hj : j ∈ R) (hij : i ≠ j)
    (f : Fin N → ℚ) (hf : ∀ a, a ≠ i → a ≠ j → f a = 0) : ∑ a ∈ R, f a = f i + f j := by
  rw [← Finset.sum_pair hij]
  symm
  apply Finset.sum_subset
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hi
    · rw [Finset.mem_singleton.1 ha]; exact hj
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact hf a ha.1 ha.2

private lemma quadOn_unit {R : Finset (Fin N)} {A : Matrix (Fin N) (Fin N) ℚ} {i : Fin N}
    (hi : i ∈ R) : quadOn R A (unitVec i) = A i i := by
  unfold quadOn
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [unitVec]
    · intro b _ hb; simp [unitVec, hb]
    · intro h; exact absurd hi h
  · intro b _ hb; simp [unitVec, hb]
  · intro h; exact absurd hi h

private lemma quadOn_two {R : Finset (Fin N)} {A : Matrix (Fin N) (Fin N) ℚ} {i j : Fin N}
    (hi : i ∈ R) (hj : j ∈ R) (hij : i ≠ j) (a : ℚ) :
    quadOn R A (twoWitness a i j) =
      A i i + (if 0 < a then -1 else 1) * (A i j + A j i) +
        (if 0 < a then -1 else 1) * (if 0 < a then -1 else 1) * A j j := by
  have hyi : twoWitness a i j i = 1 := by simp [twoWitness]
  have hyj : twoWitness a i j j = if 0 < a then -1 else 1 := by
    simp [twoWitness, Ne.symm hij]
  have hy0 : ∀ r, r ≠ i → r ≠ j → twoWitness a i j r = 0 := by
    intro r hri hrj; simp [twoWitness, hri, hrj]
  unfold quadOn
  have hin : ∀ c, ∑ b ∈ R, A c b * twoWitness a i j b =
      A c i * twoWitness a i j i + A c j * twoWitness a i j j :=
    fun c => sum_two hi hj hij _ fun r hri hrj => by rw [hy0 r hri hrj, mul_zero]
  simp_rw [hin]
  rw [sum_two hi hj hij _ fun r hri hrj => by rw [hy0 r hri hrj, zero_mul], hyi, hyj]
  ring

private def LocalWit (s : State N) (y : Fin N → ℚ) : Prop :=
  (∀ r, r ∉ s.R → y r = 0) ∧ ∀ r, ∃ z : ℤ, (z : ℚ) = y r ∧ |z| ≤ 1

private def PhaseOK (M : Matrix (Fin N) (Fin N) ℚ) : Phase N → Prop
  | .running s => Reach M s
  | .psd s => Reach M s ∧ ∀ i ∈ s.R, ∀ j ∈ s.R, s.A i j = 0
  | .stopped s y => Reach M s ∧ LocalWit s y ∧ (M.IsSymm → quadOn s.R s.A y < 0)

private lemma findNeg_some {s : State N} {i : Fin N} (h : findNeg s = some i) :
    i ∈ s.R ∧ s.A i i < 0 := by
  unfold findNeg at h
  simpa using List.find?_some h

private lemma findNeg_none {s : State N} (h : findNeg s = none) : ∀ i ∈ s.R, ¬ s.A i i < 0 := by
  intro i hi
  unfold findNeg at h
  have := List.find?_eq_none.1 h i (List.mem_finRange i)
  simp only [decide_eq_true_eq, not_and] at this
  exact this hi

private lemma findPos_some {s : State N} {i : Fin N} (h : findPos s = some i) :
    i ∈ s.R ∧ 0 < s.A i i := by
  unfold findPos at h
  simpa using List.find?_some h

private lemma findPos_none {s : State N} (h : findPos s = none) : ∀ i ∈ s.R, ¬ 0 < s.A i i := by
  intro i hi
  unfold findPos at h
  have := List.find?_eq_none.1 h i (List.mem_finRange i)
  simp only [decide_eq_true_eq, not_and] at this
  exact this hi

private lemma findOff_some {s : State N} {ij : Fin N × Fin N} (h : findOff s = some ij) :
    ij.1 ∈ s.R ∧ ij.2 ∈ s.R ∧ ij.1 ≠ ij.2 ∧ s.A ij.1 ij.2 ≠ 0 := by
  unfold findOff at h
  simpa using List.find?_some h

private lemma findOff_none {s : State N} (h : findOff s = none) :
    ∀ i ∈ s.R, ∀ j ∈ s.R, i ≠ j → s.A i j = 0 := by
  intro i hi j hj hij
  unfold findOff at h
  have := List.find?_eq_none.1 h (i, j)
    (List.mem_product.2 ⟨List.mem_finRange i, List.mem_finRange j⟩)
  simp only [decide_eq_true_eq, not_and, not_not] at this
  exact this hi hj hij

private lemma step_ok {M : Matrix (Fin N) (Fin N) ℚ} {ph : Phase N} (h : PhaseOK M ph) :
    PhaseOK M (step ph) := by
  cases ph with
  | psd s => exact h
  | stopped s y => exact h
  | running s =>
    have hs : Reach M s := h
    simp only [step]
    cases h1 : findNeg s with
    | some i =>
      obtain ⟨hi, hneg⟩ := findNeg_some h1
      simp only [PhaseOK]
      refine ⟨hs, ⟨fun r hr => ?_, fun r => ?_⟩, fun _ => ?_⟩
      · have : r ≠ i := fun h => hr (h ▸ hi)
        simp [unitVec, this]
      · by_cases hr : r = i
        · exact ⟨1, by simp [unitVec, hr], by simp⟩
        · exact ⟨0, by simp [unitVec, hr], by simp⟩
      · rw [quadOn_unit hi]
        exact hneg
    | none =>
      cases h2 : findPos s with
      | some p =>
        obtain ⟨hp, hpos⟩ := findPos_some h2
        exact Reach.piv hs hp hpos
      | none =>
        cases h3 : findOff s with
        | some ij =>
          obtain ⟨hi, hj, hij, hne⟩ := findOff_some h3
          have hdiag : ∀ k ∈ s.R, s.A k k = 0 := fun k hk =>
            le_antisymm (not_lt.1 (findPos_none h2 k hk)) (not_lt.1 (findNeg_none h1 k hk))
          simp only [PhaseOK]
          refine ⟨hs, ⟨fun r hr => ?_, fun r => ?_⟩, fun hM => ?_⟩
          · have h1' : r ≠ ij.1 := fun h => hr (h ▸ hi)
            have h2' : r ≠ ij.2 := fun h => hr (h ▸ hj)
            simp [twoWitness, h1', h2']
          · by_cases hr1 : r = ij.1
            · exact ⟨1, by simp [twoWitness, hr1], by simp⟩
            · by_cases hr2 : r = ij.2
              · by_cases ha : 0 < s.A ij.1 ij.2
                · subst hr2
                  exact ⟨-1, by simp [twoWitness, hij.symm, ha], by simp⟩
                · subst hr2
                  exact ⟨1, by simp [twoWitness, hij.symm, ha], by simp⟩
              · exact ⟨0, by simp [twoWitness, hr1, hr2], by simp⟩
          · rw [quadOn_two hi hj hij, hdiag _ hi, hdiag _ hj, reach_symm hM hs ij.2 ij.1]
            by_cases ha : 0 < s.A ij.1 ij.2
            · rw [if_pos ha]; linarith
            · rw [if_neg ha]
              have : s.A ij.1 ij.2 < 0 := lt_of_le_of_ne (not_lt.1 ha) hne
              linarith
        | none =>
          simp only [PhaseOK]
          refine ⟨hs, fun i hi j hj => ?_⟩
          by_cases hij : i = j
          · subst hij
            exact le_antisymm (not_lt.1 (findPos_none h2 i hi)) (not_lt.1 (findNeg_none h1 i hi))
          · exact findOff_none h3 i hi j hj hij

private lemma runPhases_succ (M : Matrix (Fin N) (Fin N) ℚ) (k : ℕ) :
    runPhases M (k + 1) = step (runPhases M k) :=
  Function.iterate_succ_apply' _ _ _

private lemma runPhases_ok (M : Matrix (Fin N) (Fin N) ℚ) : ∀ k, PhaseOK M (runPhases M k)
  | 0 => (Reach.base : Reach M (init M))
  | k + 1 => by rw [runPhases_succ]; exact step_ok (runPhases_ok M k)

private lemma step_running {s s' : State N} (h : step (.running s) = .running s') :
    ∃ p ∈ s.R, s' = pivotStep s p := by
  simp only [step] at h
  cases h1 : findNeg s with
  | some i => simp [h1] at h
  | none =>
    cases h2 : findPos s with
    | some p =>
      simp only [h1, h2, Phase.running.injEq] at h
      exact ⟨p, (findPos_some h2).1, h.symm⟩
    | none =>
      cases h3 : findOff s <;> simp [h1, h2, h3] at h

private lemma runPhases_card (M : Matrix (Fin N) (Fin N) ℚ) :
    ∀ k (s : State N), runPhases M k = .running s → s.R.card + k = N
  | 0, s, h => by
    have h' : Phase.running (init M) = Phase.running s := h
    simp only [Phase.running.injEq] at h'
    subst h'
    simp [init]
  | k + 1, s, h => by
    rw [runPhases_succ] at h
    cases hk : runPhases M k with
    | running s0 =>
      rw [hk] at h
      obtain ⟨p, hp, rfl⟩ := step_running h
      have h0 := runPhases_card M k s0 hk
      have hcard := Finset.card_erase_of_mem hp
      have hpos : 0 < s0.R.card := Finset.card_pos.2 ⟨p, hp⟩
      show (s0.R.erase p).card + (k + 1) = N
      omega
    | psd s0 => rw [hk] at h; simp [step] at h
    | stopped s0 y => rw [hk] at h; simp [step] at h

private lemma quad_backSub {M : Matrix (Fin N) (Fin N) ℚ} {s : State N} (hW : WInv M s)
    {y : Fin N → ℚ} (hy : ∀ r, r ∉ s.R → y r = 0) :
    ∑ i, ∑ j, backSub s.pivots y i * M i j * backSub s.pivots y j = quadOn s.R s.A y := by
  obtain ⟨h1, h2, h3⟩ := hW y hy
  generalize backSub s.pivots y = v at h1 h2 h3 ⊢
  have hrow : ∀ i, ∑ j, v i * M i j * v j = v i * (M *ᵥ v) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hrow]
  rw [← Finset.sum_add_sum_compl s.R]
  have hc : ∑ i ∈ s.Rᶜ, v i * (M *ᵥ v) i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h2 i (Finset.mem_compl.1 hi), mul_zero]
  rw [hc, add_zero]
  unfold quadOn
  exact Finset.sum_congr rfl fun i hi => by rw [h1 i hi, h3 i hi]

/-- Correctness of rational symmetric elimination: for a symmetric rational matrix, the procedure
stops within `N + 1` steps and returns either a certificate of positive semidefiniteness or a
rational vector with negative quadratic form. -/
theorem eliminate_correct (M : Matrix (Fin N) (Fin N) ℚ) (hM : M.IsSymm) :
    (eliminate M = .psd ∧ ∀ x : Fin N → ℚ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j) ∨
      ∃ v, eliminate M = .witness v ∧ ∑ i, ∑ j, v i * M i j * v j < 0 := by
  have hok := runPhases_ok M (N + 1)
  have hcard := runPhases_card M (N + 1)
  unfold eliminate
  cases h : runPhases M (N + 1) with
  | running s => exact absurd (hcard s h) (by omega)
  | psd s =>
    rw [h] at hok
    obtain ⟨hs, hzero⟩ := hok
    left
    refine ⟨rfl, fun x => ?_⟩
    rw [← quadOn_univ]
    have h0 : quadOn s.R s.A x = 0 := Finset.sum_eq_zero fun i hi => by
      rw [Finset.sum_eq_zero fun j hj => by rw [hzero i hi j hj, zero_mul], mul_zero]
    rw [← h0]
    exact reach_psd hM hs x
  | stopped s y =>
    rw [h] at hok
    obtain ⟨hs, ⟨hy, _⟩, hneg⟩ := hok
    right
    refine ⟨_, rfl, ?_⟩
    rw [quad_backSub (reach_wInv hs) hy]
    exact hneg hM

/-- A `psd` answer also certifies positive semidefiniteness against real test vectors. -/
theorem eliminate_psd_real (M : Matrix (Fin N) (Fin N) ℚ) (hM : M.IsSymm)
    (h : eliminate M = .psd) (x : Fin N → ℝ) : 0 ≤ ∑ i, ∑ j, x i * (M i j : ℝ) * x j := by
  have hq : ∀ q : Fin N → ℚ, 0 ≤ ∑ i, ∑ j, q i * M i j * q j := by
    rcases eliminate_correct M hM with ⟨_, hpsd⟩ | ⟨v, hv, _⟩
    · exact hpsd
    · rw [h] at hv
      cases hv
  have hd : DenseRange (Pi.map fun (_ : Fin N) => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun x : Fin N → ℝ => 0 ≤ ∑ i, ∑ j, x i * (M i j : ℝ) * x j) x
    (isClosed_le continuous_const (by fun_prop)) fun q => ?_
  simp only [Pi.map_apply]
  exact_mod_cast hq q

/-! ### Determinant identities -/

private def subM {α : Type*} (M : Matrix (Fin N) (Fin N) α) (S : Finset (Fin N)) :
    Matrix S S α :=
  M.submatrix Subtype.val Subtype.val

private def bord {α : Type*} (M : Matrix (Fin N) (Fin N) α) (S : Finset (Fin N)) (i j : Fin N) :
    Matrix (S ⊕ Unit) (S ⊕ Unit) α :=
  M.submatrix (Sum.elim Subtype.val fun _ => i) (Sum.elim Subtype.val fun _ => j)

private lemma bord_eq_fromBlocks {α : Type*} (M : Matrix (Fin N) (Fin N) α)
    (S : Finset (Fin N)) (i j : Fin N) :
    bord M S i j = Matrix.fromBlocks (subM M S) (Matrix.of fun s _ => M s.1 j)
      (Matrix.of fun _ t => M i t.1) (Matrix.of fun _ _ => M i j) := by
  ext (x | x) (y | y) <;> rfl

private lemma det_bord_eq (M : Matrix (Fin N) (Fin N) ℚ) (S : Finset (Fin N)) (i j : Fin N)
    (u : S → ℚ) (a : ℚ) (hcol : ∀ t : S, M t.1 j + ∑ w : S, M t.1 w.1 * u w = 0)
    (ha : M i j + ∑ w : S, M i w.1 * u w = a) :
    (bord M S i j).det = (subM M S).det * a := by
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (S ⊕ Unit) (S ⊕ Unit) ℚ,
      U = Matrix.fromBlocks 1 (Matrix.of fun w _ => u w) 0 1 := ⟨_, rfl⟩
  have hU : U.det = 1 := by rw [hUdef, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]
  have hprod : bord M S i j * U = Matrix.fromBlocks (subM M S) 0
      (Matrix.of fun _ t => M i t.1) (Matrix.of fun _ _ => a) := by
    rw [bord_eq_fromBlocks, hUdef, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    congr 1
    · ext t x
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, subM,
        Matrix.submatrix_apply, Matrix.zero_apply]
      rw [add_comm]
      exact hcol t
    · ext x y
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
      rw [add_comm]
      exact ha
  have h := congrArg Matrix.det hprod
  rw [det_mul, hU, mul_one, det_fromBlocks_zero₁₂,
    det_unique (Matrix.of fun (_ : Unit) (_ : Unit) => a)] at h
  rw [h]
  rfl

private def insEquiv (S : Finset (Fin N)) (p : Fin N) (hp : p ∉ S) :
    S ⊕ Unit ≃ (insert p S : Finset (Fin N)) where
  toFun := Sum.elim (fun s => ⟨s.1, Finset.mem_insert_of_mem s.2⟩)
    fun _ => ⟨p, Finset.mem_insert_self p S⟩
  invFun x := if h : x.1 = p then Sum.inr () else
    Sum.inl ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left h⟩
  left_inv := by
    rintro (s | u)
    · have : s.1 ≠ p := fun h => hp (h ▸ s.2)
      simp [this]
    · simp
  right_inv := by
    rintro ⟨x, hx⟩
    by_cases h : x = p
    · subst h; simp
    · simp [h]

private lemma det_subM_insert (M : Matrix (Fin N) (Fin N) ℚ) (S : Finset (Fin N)) (p : Fin N)
    (hp : p ∉ S) : (subM M (insert p S)).det = (bord M S p p).det := by
  rw [← det_submatrix_equiv_self (insEquiv S p hp) (subM M (insert p S))]
  congr 1
  ext (x | x) (y | y) <;> rfl

private lemma entry_identity {M : Matrix (Fin N) (Fin N) ℚ} {s : State N} (hW : WInv M s)
    {i j : Fin N} (hi : i ∈ s.R) (hj : j ∈ s.R) :
    (bord M s.Rᶜ i j).det = (subM M s.Rᶜ).det * s.A i j := by
  have hy : ∀ r, r ∉ s.R → unitVec j r = 0 := fun r hr => by
    have : r ≠ j := fun h => hr (h ▸ hj)
    simp [unitVec, this]
  obtain ⟨h1, h2, h3⟩ := hW (unitVec j) hy
  generalize backSub s.pivots (unitVec j) = v at h1 h2 h3
  have hsplit : ∀ t, (M *ᵥ v) t = M t j + ∑ w : (s.Rᶜ : Finset (Fin N)), M t w.1 * v w.1 := by
    intro t
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_sum_compl s.R, Finset.sum_coe_sort s.Rᶜ (fun w => M t w * v w)]
    congr 1
    have : ∑ w ∈ s.R, M t w * v w = ∑ w ∈ s.R, M t w * unitVec j w :=
      Finset.sum_congr rfl fun w hw => by rw [h1 w hw]
    rw [this]
    simp [unitVec, hj]
  refine det_bord_eq M s.Rᶜ i j (fun w => v w.1) (s.A i j) (fun t => ?_) ?_
  · rw [← hsplit]
    exact h2 t.1 (Finset.mem_compl.1 t.2)
  · rw [← hsplit, h3 i hi]
    simp [unitVec, hj]

private lemma reach_detPos {M : Matrix (Fin N) (Fin N) ℚ} {s : State N} (h : Reach M s) :
    0 < (subM M s.Rᶜ).det := by
  induction h with
  | base =>
    show 0 < (subM M (Finset.univ : Finset (Fin N))ᶜ).det
    have : IsEmpty ↥((Finset.univ : Finset (Fin N))ᶜ) :=
      ⟨fun x => (Finset.mem_compl.1 x.2) (Finset.mem_univ _)⟩
    rw [Matrix.det_isEmpty]
    exact one_pos
  | @piv s p hs hp hpos ih =>
    show 0 < (subM M (s.R.erase p)ᶜ).det
    rw [Finset.compl_erase, det_subM_insert M _ p (fun h => Finset.mem_compl.1 h hp),
      entry_identity (reach_wInv hs) hp hp]
    exact mul_pos ih hpos

/-! ### Integer bounds -/

private lemma size_le_of_le_pow {n K : ℕ} (h : n ≤ 2 ^ K) : Nat.size n ≤ K + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K)))

private lemma ratSize_div_le (a d : ℤ) (hd : d ≠ 0) :
    ratSize ((a : ℚ) / d) ≤ Nat.size a.natAbs + Nat.size d.natAbs := by
  rw [← Rat.divInt_eq_div]
  unfold ratSize
  apply add_le_add
  · apply Nat.size_le_size
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a hd))
  · apply Nat.size_le_size
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hd) (Int.natCast_dvd.1 (Rat.den_dvd a d))

private lemma ratSize_int_small (z : ℤ) (hz : |z| ≤ 1) : ratSize (z : ℚ) ≤ 2 := by
  unfold ratSize
  rw [Rat.num_intCast, Rat.den_intCast, Nat.size_one]
  have h1 : (z.natAbs : ℤ) ≤ 1 := by rw [Int.natCast_natAbs]; exact hz
  have h2 : Nat.size z.natAbs ≤ 1 := Nat.size_le.2 (by omega)
  omega

private lemma ratSize_zero : ratSize 0 = 1 := by simp [ratSize]

private lemma fact_pow_le {m L : ℕ} (hm : m ≤ N) :
    Nat.factorial m * (2 ^ L) ^ m ≤ 2 ^ (N * N + N * L) := by
  have h1 : Nat.factorial m ≤ 2 ^ (N * N) :=
    calc Nat.factorial m ≤ m ^ m := Nat.factorial_le_pow m
      _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le m
      _ = 2 ^ (m * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (N * N) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hm hm)
  have h2 : (2 ^ L) ^ m ≤ 2 ^ (N * L) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right L hm)
  calc Nat.factorial m * (2 ^ L) ^ m ≤ 2 ^ (N * N) * 2 ^ (N * L) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (N * N + N * L) := by rw [← pow_add]

private lemma det_natAbs_le {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℤ) {L : ℕ}
    (hZ : ∀ a c, |Z a c| ≤ 2 ^ L) (hm : Fintype.card ι ≤ N) :
    Z.det.natAbs ≤ 2 ^ (N * N + N * L) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) hZ
  rw [nsmul_eq_mul] at h
  have h2 : (Z.det.natAbs : ℤ) ≤
      ((Nat.factorial (Fintype.card ι) * (2 ^ L) ^ Fintype.card ι : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact h
  exact le_trans (by exact_mod_cast h2) (fact_pow_le hm)

private lemma det_cast_scaled {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℚ)
    (Z : Matrix ι ι ℤ) (D : ℚ) (hZ : ∀ a c, (Z a c : ℚ) = D * X a c) :
    (Z.det : ℚ) = D ^ Fintype.card ι * X.det := by
  have hmap : Z.map (Int.cast : ℤ → ℚ) = D • X := by
    ext a c
    simp [hZ]
  rw [← det_smul, ← hmap]
  exact (Int.castRingHom ℚ).map_det Z

private def denProd (M : Matrix (Fin N) (Fin N) ℚ) : ℕ := ∏ i, ∏ j, (M i j).den

private lemma den_dvd_denProd (M : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    (M i j).den ∣ denProd M :=
  (Finset.dvd_prod_of_mem (fun j => (M i j).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (M i j).den) (Finset.mem_univ i))

private lemma denProd_pos (M : Matrix (Fin N) (Fin N) ℚ) : 0 < denProd M :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).den_pos

private lemma denProd_le (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ)
    (hb : ∀ i j, ratSize (M i j) ≤ b) : denProd M ≤ 2 ^ (b * N * N) := by
  have hden : ∀ i j, (M i j).den ≤ 2 ^ b := fun i j =>
    (Nat.size_le.1 (le_trans (Nat.le_add_left _ _) (hb i j))).le
  calc denProd M ≤ ∏ _i : Fin N, ∏ _j : Fin N, 2 ^ b :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => hden i j
    _ = 2 ^ (b * N * N) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private def intMat (M : Matrix (Fin N) (Fin N) ℚ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => (M i j).num * ((denProd M / (M i j).den : ℕ) : ℤ)

private lemma intMat_cast (M : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    (intMat M i j : ℚ) = denProd M * M i j := by
  have hdvd := den_dvd_denProd M i j
  have hD : (denProd M : ℚ) = ((M i j).den : ℚ) * ((denProd M / (M i j).den : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  simp only [intMat, Matrix.of_apply, Int.cast_mul, Int.cast_natCast]
  rw [hD, ← Rat.mul_den_eq_num]
  ring

private def Lexp (N b : ℕ) : ℕ := N + b + b * N * N

private def K0 (N b : ℕ) : ℕ := N * N + N * Lexp N b

private lemma intMat_le (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ)
    (hb : ∀ i j, ratSize (M i j) ≤ b) (i j : Fin N) :
    |intMat M i j| ≤ 2 ^ (b + b * N * N) := by
  have hnum : (M i j).num.natAbs < 2 ^ b :=
    Nat.size_le.1 (le_trans (Nat.le_add_right _ _) (hb i j))
  have hq : denProd M / (M i j).den ≤ 2 ^ (b * N * N) :=
    (Nat.div_le_self _ _).trans (denProd_le M b hb)
  simp only [intMat, Matrix.of_apply]
  rw [abs_mul, Nat.abs_cast, pow_add]
  have h1 : |(M i j).num| ≤ 2 ^ b := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hnum.le
  have h2 : ((denProd M / (M i j).den : ℕ) : ℤ) ≤ 2 ^ (b * N * N) := by exact_mod_cast hq
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma intMat_le_L (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ)
    (hb : ∀ i j, ratSize (M i j) ≤ b) (i j : Fin N) : |intMat M i j| ≤ 2 ^ Lexp N b :=
  (intMat_le M b hb i j).trans (pow_le_pow_right₀ (by norm_num) (by unfold Lexp; omega))

/-! ### Size of the live entries, the pivots and the witness -/

private lemma entry_bound (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ) {s : State N} (hs : Reach M s)
    (hb : ∀ i j, ratSize (M i j) ≤ b) {i j : Fin N} (hi : i ∈ s.R) (hj : j ∈ s.R) :
    ratSize (s.A i j) ≤ 2 * K0 N b + b * N * N + 2 := by
  have hk : s.Rᶜ.card + 1 ≤ N := by
    have h1 := Finset.card_compl_add_card s.R
    have h2 : 0 < s.R.card := Finset.card_pos.2 ⟨i, hi⟩
    rw [Fintype.card_fin] at h1
    omega
  have hD : (0 : ℚ) < denProd M := by exact_mod_cast denProd_pos M
  obtain ⟨z1, hz1def⟩ : ∃ z, z = (bord (intMat M) s.Rᶜ i j).det := ⟨_, rfl⟩
  obtain ⟨z2, hz2def⟩ : ∃ z, z = (subM (intMat M) s.Rᶜ).det := ⟨_, rfl⟩
  have hz1 : (z1 : ℚ) = (denProd M : ℚ) ^ (s.Rᶜ.card + 1) * (bord M s.Rᶜ i j).det := by
    rw [hz1def, det_cast_scaled (bord M s.Rᶜ i j) (bord (intMat M) s.Rᶜ i j) (denProd M)
      (fun a c => intMat_cast M _ _)]
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
  have hz2 : (z2 : ℚ) = (denProd M : ℚ) ^ s.Rᶜ.card * (subM M s.Rᶜ).det := by
    rw [hz2def, det_cast_scaled (subM M s.Rᶜ) (subM (intMat M) s.Rᶜ) (denProd M)
      (fun a c => intMat_cast M _ _)]
    simp only [Fintype.card_coe]
  have hpos := reach_detPos hs
  have hid := entry_identity (reach_wInv hs) hi hj
  have hz2pos : (0 : ℚ) < z2 := by rw [hz2]; exact mul_pos (pow_pos hD _) hpos
  have hz2ne : (denProd M : ℤ) * z2 ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (denProd_pos M).ne') (Int.cast_pos.1 hz2pos).ne'
  have hA : s.A i j = (z1 : ℚ) / (((denProd M : ℤ) * z2 : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, hz1, hz2, hid, eq_div_iff (mul_ne_zero hD.ne'
      (mul_ne_zero (pow_ne_zero _ hD.ne') hpos.ne'))]
    ring
  rw [hA]
  refine (ratSize_div_le z1 _ hz2ne).trans ?_
  have hb1 : z1.natAbs ≤ 2 ^ K0 N b := by
    rw [hz1def]
    exact det_natAbs_le _ (fun a c => intMat_le_L M b hb _ _) (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]; exact hk)
  have hb2 : z2.natAbs ≤ 2 ^ K0 N b := by
    rw [hz2def]
    exact det_natAbs_le _ (fun a c => intMat_le_L M b hb _ _) (by rw [Fintype.card_coe]; omega)
  have hb3 : ((denProd M : ℤ) * z2).natAbs ≤ 2 ^ (b * N * N + K0 N b) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul (denProd_le M b hb) hb2
  have h1 := size_le_of_le_pow hb1
  have h3 := size_le_of_le_pow hb3
  omega

private lemma pivot_bound (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ) {s : State N} (hs : Reach M s)
    (hb : ∀ i j, ratSize (M i j) ≤ b) : ∀ q ∈ s.pivots,
      ratSize q.val ≤ 2 * K0 N b + b * N * N + 2 ∧
        ∀ j, ratSize (q.row j) ≤ 2 * K0 N b + b * N * N + 2 := by
  induction hs with
  | base => intro q hq; simp [init] at hq
  | @piv s p hs hp hpos ih =>
    intro q hq
    simp only [pivotStep, List.mem_cons] at hq
    rcases hq with rfl | hq
    · refine ⟨entry_bound M b hs hb hp hp, fun j => ?_⟩
      dsimp only
      split_ifs with hj
      · exact entry_bound M b hs hb hp (Finset.mem_of_mem_erase hj)
      · rw [ratSize_zero]; omega
    · exact ih q hq

private lemma witness_bound (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ) {s : State N}
    (hs : Reach M s) (hb : ∀ i j, ratSize (M i j) ≤ b) {y : Fin N → ℚ} (hy : LocalWit s y)
    (t : Fin N) : ratSize (backSub s.pivots y t) ≤ 2 * K0 N b + 2 := by
  obtain ⟨hsupp, hint⟩ := hy
  obtain ⟨h1, h2, h3⟩ := reach_wInv hs y hsupp
  generalize backSub s.pivots y = v at h1 h2 h3 ⊢
  by_cases htR : t ∈ s.R
  · rw [h1 t htR]
    obtain ⟨z, hz, hz1⟩ := hint t
    rw [← hz]
    exact (ratSize_int_small z hz1).trans (by omega)
  · have htS : t ∈ s.Rᶜ := Finset.mem_compl.2 htR
    choose yz hyz hyz1 using hint
    have hD : (0 : ℚ) < denProd M := by exact_mod_cast denProd_pos M
    let rhs : (s.Rᶜ : Finset (Fin N)) → ℚ := fun u => -∑ r ∈ s.R, M u.1 r * y r
    have hsys : subM M s.Rᶜ *ᵥ (fun u => v u.1) = rhs := by
      ext u
      have hu := h2 u.1 (Finset.mem_compl.1 u.2)
      simp only [Matrix.mulVec, dotProduct] at hu ⊢
      rw [← Finset.sum_add_sum_compl s.R, ← Finset.sum_coe_sort s.Rᶜ] at hu
      have hR : ∑ r ∈ s.R, M u.1 r * v r = ∑ r ∈ s.R, M u.1 r * y r :=
        Finset.sum_congr rfl fun r hr => by rw [h1 r hr]
      rw [hR] at hu
      simp only [rhs, subM, Matrix.submatrix_apply]
      linarith
    have hcr' : (subM M s.Rᶜ).cramer rhs = (subM M s.Rᶜ).det • (fun u => v u.1) := by
      rw [cramer_eq_adjugate_mulVec, ← hsys, mulVec_mulVec, adjugate_mul, smul_mulVec,
        one_mulVec]
    have hcr : ((subM M s.Rᶜ).updateCol ⟨t, htS⟩ rhs).det = (subM M s.Rᶜ).det * v t := by
      rw [← cramer_apply, hcr']
      rfl
    let rhsZ : (s.Rᶜ : Finset (Fin N)) → ℤ := fun u => -∑ r ∈ s.R, intMat M u.1 r * yz r
    have hrhsZ : ∀ u, (rhsZ u : ℚ) = denProd M * rhs u := by
      intro u
      simp only [rhsZ, rhs, Int.cast_neg, Int.cast_sum, Int.cast_mul, intMat_cast, hyz,
        Finset.mul_sum, mul_neg]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
    have hrhsZ_le : ∀ u, |rhsZ u| ≤ 2 ^ Lexp N b := by
      intro u
      simp only [rhsZ, abs_neg]
      have hcardR : (s.R.card : ℤ) ≤ 2 ^ N := by
        have : s.R.card ≤ 2 ^ N :=
          (le_trans (Finset.card_le_univ s.R) (by rw [Fintype.card_fin])).trans
            (Nat.lt_two_pow_self).le
        exact_mod_cast this
      calc |∑ r ∈ s.R, intMat M u.1 r * yz r| ≤ ∑ r ∈ s.R, |intMat M u.1 r * yz r| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ s.R, (2 : ℤ) ^ (b + b * N * N) := Finset.sum_le_sum fun r _ => by
            rw [abs_mul]
            calc |intMat M u.1 r| * |yz r| ≤ 2 ^ (b + b * N * N) * 1 :=
                  mul_le_mul (intMat_le M b hb _ _) (hyz1 r) (abs_nonneg _) (by positivity)
              _ = _ := mul_one _
        _ = (s.R.card : ℤ) * 2 ^ (b + b * N * N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ N * 2 ^ (b + b * N * N) := by gcongr
        _ = 2 ^ Lexp N b := by rw [← pow_add, Lexp, add_assoc]
    obtain ⟨z3, hz3def⟩ : ∃ z, z = ((subM (intMat M) s.Rᶜ).updateCol ⟨t, htS⟩ rhsZ).det :=
      ⟨_, rfl⟩
    obtain ⟨z2, hz2def⟩ : ∃ z, z = (subM (intMat M) s.Rᶜ).det := ⟨_, rfl⟩
    have hcast : ∀ a c, (((subM (intMat M) s.Rᶜ).updateCol ⟨t, htS⟩ rhsZ) a c : ℚ) =
        denProd M * ((subM M s.Rᶜ).updateCol ⟨t, htS⟩ rhs) a c := by
      intro a c
      simp only [updateCol_apply]
      split_ifs
      · exact hrhsZ a
      · exact intMat_cast M _ _
    have hle : ∀ a c, |((subM (intMat M) s.Rᶜ).updateCol ⟨t, htS⟩ rhsZ) a c| ≤ 2 ^ Lexp N b := by
      intro a c
      simp only [updateCol_apply]
      split_ifs
      · exact hrhsZ_le a
      · exact intMat_le_L M b hb _ _
    have hz3 : (z3 : ℚ) = (denProd M : ℚ) ^ s.Rᶜ.card *
        ((subM M s.Rᶜ).updateCol ⟨t, htS⟩ rhs).det := by
      rw [hz3def, det_cast_scaled _ _ (denProd M) hcast]
      simp only [Fintype.card_coe]
    have hz2 : (z2 : ℚ) = (denProd M : ℚ) ^ s.Rᶜ.card * (subM M s.Rᶜ).det := by
      rw [hz2def, det_cast_scaled (subM M s.Rᶜ) (subM (intMat M) s.Rᶜ) (denProd M)
        (fun a c => intMat_cast M _ _)]
      simp only [Fintype.card_coe]
    have hpos := reach_detPos hs
    have hz2pos : (0 : ℚ) < z2 := by rw [hz2]; exact mul_pos (pow_pos hD _) hpos
    have hz2ne : z2 ≠ 0 := (Int.cast_pos.1 hz2pos).ne'
    have hv : v t = (z3 : ℚ) / (z2 : ℚ) := by
      rw [hz3, hz2, hcr, eq_div_iff (mul_ne_zero (pow_ne_zero _ hD.ne') hpos.ne')]
      ring
    rw [hv]
    refine (ratSize_div_le z3 z2 hz2ne).trans ?_
    have hcard : Fintype.card (s.Rᶜ : Finset (Fin N)) ≤ N := by
      rw [Fintype.card_coe]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    have hb3 : z3.natAbs ≤ 2 ^ K0 N b := by rw [hz3def]; exact det_natAbs_le _ hle hcard
    have hb2 : z2.natAbs ≤ 2 ^ K0 N b := by
      rw [hz2def]; exact det_natAbs_le _ (fun a c => intMat_le_L M b hb _ _) hcard
    have := size_le_of_le_pow hb3
    have := size_le_of_le_pow hb2
    omega

private lemma K0_bound (N b : ℕ) : 2 * K0 N b + b * N * N + 2 ≤ bitBound N b := by
  have key : 4 * (N + 1) ^ 3 * (b + 1) = (2 * (N * N + N * (N + b + b * N * N)) + b * N * N + 2) +
      (2 * b * N ^ 3 + 11 * b * N ^ 2 + 10 * b * N + 4 * b + 4 * N ^ 3 + 8 * N ^ 2 + 12 * N + 2) := by
    ring
  unfold bitBound K0 Lexp
  omega

/-- Bit-size bound for rational symmetric elimination: if every entry of `M` has bit size at most
`b`, then every live entry of every intermediate matrix, every pivot record, and every coordinate
of the returned witness has bit size at most `bitBound N b = 4 (N + 1)³ (b + 1)`. -/
theorem eliminate_bitSize (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ)
    (hb : ∀ i j, ratSize (M i j) ≤ b) :
    (∀ k, ∀ i ∈ (runPhases M k).state.R, ∀ j ∈ (runPhases M k).state.R,
        ratSize ((runPhases M k).state.A i j) ≤ bitBound N b) ∧
    (∀ k, ∀ q ∈ (runPhases M k).state.pivots,
        ratSize q.val ≤ bitBound N b ∧ ∀ j, ratSize (q.row j) ≤ bitBound N b) ∧
    (∀ v, eliminate M = .witness v → ∀ i, ratSize (v i) ≤ bitBound N b) := by
  have hreach : ∀ k, Reach M (runPhases M k).state := by
    intro k
    have hok := runPhases_ok M k
    cases h : runPhases M k with
    | running s => rw [h] at hok; exact hok
    | psd s => rw [h] at hok; exact hok.1
    | stopped s y => rw [h] at hok; exact hok.1
  have hB1 := K0_bound N b
  have hB2 : 2 * K0 N b + 2 ≤ bitBound N b := le_trans (by omega) hB1
  refine ⟨fun k i hi j hj => (entry_bound M b (hreach k) hb hi hj).trans hB1,
    fun k q hq => ?_, fun v hv i => ?_⟩
  · obtain ⟨h1, h2⟩ := pivot_bound M b (hreach k) hb q hq
    exact ⟨h1.trans hB1, fun j => (h2 j).trans hB1⟩
  · unfold eliminate at hv
    have hok := runPhases_ok M (N + 1)
    cases h : runPhases M (N + 1) with
    | running s => rw [h] at hv; simp at hv
    | psd s => rw [h] at hv; simp at hv
    | stopped s y =>
      rw [h] at hv hok
      obtain ⟨hs, hy, _⟩ := hok
      simp only [Result.witness.injEq] at hv
      subst hv
      exact (witness_bound M b hs hb hy i).trans hB2

/-! ### Concrete checks -/

private def witnessNeg (M : Matrix (Fin N) (Fin N) ℚ) : Result N → Bool
  | .witness v => decide (∑ i, ∑ j, v i * M i j * v j < 0)
  | _ => false

private def witnessIs (v₀ : Fin N → ℚ) : Result N → Bool
  | .witness v => decide (∀ i, v i = v₀ i)
  | _ => false

/-- A positive definite matrix. -/
private def exPD : Matrix (Fin 3) (Fin 3) ℚ := !![2, 1, 0; 1, 2, 1; 0, 1, 2]

/-- A positive semidefinite matrix whose elimination ends with a zero block. -/
private def exPSD : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 0; 1, 1, 0; 0, 0, 0]

/-- An indefinite matrix: one pivot, then a negative diagonal entry. -/
private def exNeg : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 0; 2, 1, 0; 0, 0, 1]

/-- An indefinite matrix: one pivot, then a zero diagonal with a nonzero off-diagonal entry. -/
private def exOff : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

#guard (eliminate exPD).isPsd
#guard (eliminate exPSD).isPsd
#guard witnessNeg exNeg (eliminate exNeg)
#guard witnessIs ![-2, 1, 0] (eliminate exNeg)
#guard witnessNeg exOff (eliminate exOff)
#guard witnessIs ![1, -1, 0] (eliminate exOff)

end PurePrivacy1694.Elim
