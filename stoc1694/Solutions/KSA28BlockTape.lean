import Solutions.KSRunTape

set_option autoImplicit false

/-! The flat cache tape is equivalent to independent equal-width blocks. -/

namespace PurePrivacy1694.KST81.A28

/-- View a flat tape as row-major consecutive blocks. -/
def blockTapeEquiv (r b : ℕ) : (Fin (r * b) → Bool) ≃ (Fin r → Fin b → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem blockTapeEquiv_apply {r b : ℕ} (t : Fin (r * b) → Bool) (i : Fin r) (j : Fin b) :
    blockTapeEquiv r b t i j = t (finProdFinEquiv (i, j)) := rfl

/-- The polynomial bit splitter reads the blocks of `blockTapeEquiv` in order. -/
theorem chunks_ofFn {r b : ℕ} (t : Fin (r * b) → Bool) :
    chunks b r (List.ofFn t) = List.ofFn (fun i => List.ofFn (blockTapeEquiv r b t i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [chunks_getElem, List.getElem_ofFn]
  have hlt : i < r := by simpa using hi
  have hfit : i * b + b ≤ r * b := by
    have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
    rwa [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h
  rw [takeList_of_le (by simp; omega)]
  apply List.ext_getElem (by simp; omega)
  intro j hleft hright
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn,
    blockTapeEquiv_apply]
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

/-- Uniform flat bits become uniform block vectors under `blockTapeEquiv`. -/
theorem blockTapeEquiv_uniform (r b : ℕ) :
    (PMF.uniformOfFintype (Fin (r * b) → Bool)).map (blockTapeEquiv r b) =
      PMF.uniformOfFintype (Fin r → Fin b → Bool) :=
  KSA37.uniform_map_equiv (blockTapeEquiv r b)

/-- A block-vector event has the same probability on the corresponding flat tape. -/
theorem blockTapeEquiv_eventProb (r b : ℕ) (A : Set (Fin r → Fin b → Bool)) :
    KSMain.eventProb (PMF.uniformOfFintype (Fin (r * b) → Bool)) (blockTapeEquiv r b ⁻¹' A) =
      KSMain.eventProb (PMF.uniformOfFintype (Fin r → Fin b → Bool)) A := by
  rw [← KSGlue.eventProb_map, blockTapeEquiv_uniform]

end PurePrivacy1694.KST81.A28
