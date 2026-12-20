module

public import ListDecoding.SpectralFrameBits
public import ListDecoding.ScoreResourceBounds
public import MaxCut.TM.RatSum

/-! The complete encoded column list has polynomial size in its rational input. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM Matrix SpectralDecode
open scoped BigOperators

/-- A list of `m` entries of width at most `b` costs `m * (2*b + 1)` bits. -/
theorem length_encList_uniform_le {A : Type*} (enc : A ↪ List Bool) (xs : List A) (b : ℕ)
    (h : ∀ x ∈ xs, (enc x).length ≤ b) :
    (encList enc xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [length_encList, List.map_cons, List.sum_cons, List.length_cons]
    have h₁ := h x (List.mem_cons_self)
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [length_encList] at h₂
    calc
      _ ≤ (2 * b + 1) + xs.length * (2 * b + 1) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₁) 1) h₂
      _ = _ := (Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm

/-- Uniform coordinate lengths bound the actual column serialization. -/
theorem length_encOutput_projectionColumns_le {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℚ) (b : ℕ)
    (h : ∀ i j, scoreRatBits (U i j) ≤ b) :
    (encOutput (projectionColumns U)).length ≤ r * (2 * (d * (2 * b + 1)) + 1) := by
  change (encList (encList encRat) (List.ofFn fun j : Fin r => List.ofFn fun i : Fin d => U i j)).length ≤ _
  refine (length_encList_uniform_le (encList encRat) _ (d * (2 * b + 1)) ?_).trans ?_
  · intro col hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    refine (length_encList_uniform_le encRat _ b ?_).trans ?_
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact h i j
    · simp
  · simp

/-- Exact rational summation has linear bit cost in the input entry widths. -/
theorem scoreRatBits_finSum_le {d : ℕ} (f : Fin d → ℚ) (b : ℕ)
    (h : ∀ i, scoreRatBits (f i) ≤ b) : scoreRatBits (∑ i, f i) ≤ 3 * (d * b + 1) + 3 := by
  let xs := List.ofFn f
  have h1 := MaxCut.TM.length_sum_take_le xs xs.length
  rw [List.take_length, List.sum_ofFn] at h1
  refine h1.trans ?_
  have h2 : (xs.map fun a => (encRat a).length).sum ≤ d * b := by
    rw [List.map_ofFn, List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin d, b := Finset.sum_le_sum fun i _ => h i
      _ = _ := by simp
  omega

/-- The encoded width of a rational square-energy sum. -/
def energyBitsBound (d b : ℕ) : ℕ := 3 * (d * (3 * (d * (2 * b) + 1) + 3) + 1) + 3

theorem scoreRatBits_squareEnergy_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ)
    (h : ∀ i j, scoreRatBits (A i j) ≤ b) : scoreRatBits (squareEnergy A) ≤ energyBitsBound d b := by
  unfold squareEnergy energyBitsBound
  apply scoreRatBits_finSum_le
  intro i
  apply scoreRatBits_finSum_le
  intro j
  rw [pow_two]
  simpa only [two_mul] using (length_encRat_mul_le (A i j) (A i j)).trans (Nat.add_le_add (h i j) (h i j))

/-- A public majorant for the native Jacobi precision and iteration count. -/
def spectralScheduleBound (d b e : ℕ) : ℕ × ℕ :=
  let energy := 3 * (scoreRatBits 1 + energyBitsBound d b)
  let threshold := e + 2 * (2 * d + 4)
  (scoreRatBits 64 + energy + 2 * threshold, d ^ 2 * (2 * energy + 4 * e))

private theorem dyadicBudget_le_bits (q : ℚ) : dyadicBudget q ≤ scoreRatBits q := by
  change dyadicBudget q ≤ (encRat q).length
  rw [dyadicBudget, length_encRat]
  omega

theorem spectralSchedule_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (ε : ℚ) (b e : ℕ)
    (hA : ∀ i j, scoreRatBits (A i j) ≤ b) (hε : scoreRatBits ε ≤ e) :
    let B := 1 + squareEnergy A
    let τ := ε / (d : ℚ)
    dyadicBudget (64 * B / τ) ≤ (spectralScheduleBound d b e).1 ∧
      d ^ 2 * dyadicBudget (B ^ 2 / ε ^ 2) ≤ (spectralScheduleBound d b e).2 := by
  intro B τ
  let E := 3 * (scoreRatBits 1 + energyBitsBound d b)
  let H := e + 2 * (2 * d + 4)
  have hB : scoreRatBits B ≤ E :=
    (length_encRat_add_le 1 (squareEnergy A)).trans
      (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (scoreRatBits_squareEnergy_le A b hA) _))
  have hτ : scoreRatBits τ ≤ H :=
    (length_encRat_div_le ε (d : ℚ)).trans
      (Nat.add_le_add hε (Nat.mul_le_mul_left 2 (scoreRatBits_natCast_le d)))
  constructor
  · refine (dyadicBudget_le_bits _).trans ((length_encRat_div_le _ _).trans ?_)
    exact Nat.add_le_add ((length_encRat_mul_le 64 B).trans (Nat.add_le_add_left hB _))
      (Nat.mul_le_mul_left 2 hτ)
  · apply Nat.mul_le_mul_left
    refine (dyadicBudget_le_bits _).trans ((length_encRat_div_le _ _).trans ?_)
    have h1 : scoreRatBits (B ^ 2) ≤ 2 * E := by
      simpa only [pow_two, two_mul] using (length_encRat_mul_le B B).trans (Nat.add_le_add hB hB)
    have h2 : scoreRatBits (ε ^ 2) ≤ 2 * e := by
      simpa only [pow_two, two_mul] using (length_encRat_mul_le ε ε).trans (Nat.add_le_add hε hε)
    change scoreRatBits (B ^ 2) + 2 * scoreRatBits (ε ^ 2) ≤ 2 * E + 4 * e
    omega

/-- Public encoded width for a frame obtained from a matrix with bounded entry lengths. -/
def spectralFrameLengthBound (d b e : ℕ) : ℕ :=
  let s := spectralScheduleBound d b e
  let bits := 3 * ((2 * s.1 + 1) * s.2) + 6
  d * (2 * (d * (2 * bits + 1)) + 1)

theorem rationalSpectralColumns_encodedLength_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (ε : ℚ) (r b e : ℕ) (hA : ∀ i j, scoreRatBits (A i j) ≤ b) (hε : scoreRatBits ε ≤ e) :
    (encOutput (projectionColumns (rationalSpectralColumns A ε r))).length ≤ spectralFrameLengthBound d b e := by
  let s := spectralScheduleBound d b e
  let bits := 3 * ((2 * s.1 + 1) * s.2) + 6
  have h := spectralSchedule_le A ε b e hA hε
  have hU : ∀ (i : Fin d) (j : Fin (min r d)), scoreRatBits (rationalSpectralColumns A ε r i j) ≤ bits := by
    intro i j
    refine (rationalSpectralColumns_coordinateBits A ε r i j).trans ?_
    unfold bits s
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h.1) 1) h.2)) 6
  exact (length_encOutput_projectionColumns_le _ bits hU).trans
    (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))

theorem spectralFrameLengthBound_polyBounded {I : Type} {size d b e : I → ℕ}
    (hd : PolyBounded size d) (hb : PolyBounded size b) (he : PolyBounded size e) :
    PolyBounded size (fun a => spectralFrameLengthBound (d a) (b a) (e a)) := by
  let c (n : ℕ) := (PolyBounded.const (size := size) n)
  have row := (c 3).mul ((hd.mul ((c 2).mul hb)).add (c 1)) |>.add (c 3)
  have hE := (c 3).mul (((c (scoreRatBits 1)).add ((c 3).mul ((hd.mul row).add (c 1)) |>.add (c 3))))
  have hT := he.add ((c 2).mul (((c 2).mul hd).add (c 4)))
  have hP := ((c (scoreRatBits 64)).add hE).add ((c 2).mul hT)
  have hN := (hd.pow 2).mul (((c 2).mul hE).add ((c 4).mul he))
  have hbits := ((c 3).mul ((((c 2).mul hP).add (c 1)).mul hN)).add (c 6)
  exact hd.mul (((c 2).mul (hd.mul (((c 2).mul hbits).add (c 1)))).add (c 1))

end ListDecoding
