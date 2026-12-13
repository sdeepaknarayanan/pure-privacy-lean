import Solutions.KSRunAssembly

set_option autoImplicit false

/-! A uniform polynomial bound on valid graph, sketch and key names for the volume oracle. -/

namespace PurePrivacy1694.KST81.A28

open KSA37 PolyComputable Polynomial

variable {d γ ε : ℝ}

/-- The raw name sent to the volume oracle has polynomial length on the key cube. -/
theorem cacheName_length_le (pub : A37Public d γ ε) :
    ∃ P : Polynomial ℕ, ∀ (n : ℕ) (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n)
      (g : Fin n → ℤ), g ∈ keyBoxAt pub n →
      (bitPair (KSMain.encodeGraph G) (bitPair (encSketch T) (encZVec g))).length ≤ P.eval n := by
  obtain ⟨f, hf, ef⟩ := pc_runGridBound pub
  obtain ⟨Q, hQ⟩ := hf.length_le
  refine ⟨2 * (X + 1 + X * X) + 2 * (C (4 * pub.prm.CT) * X * (X * X)) +
    X * (2 * (2 * Q + 5) + 2) + 3, ?_⟩
  intro n G T g hg
  have hsize : (gridBound pub n).size ≤ Q.eval n := by
    have h := hQ (unaryCodec.encode n)
    rw [ef n, Codec.nat_encode_length, unaryCodec_length] at h
    exact h
  have hCoord (i : Fin n) : (ratCodec.encode (g i : ℚ)).length ≤ 2 * Q.eval n + 5 := by
    unfold keyBoxAt at hg
    rw [Fintype.mem_piFinset] at hg
    have hi := Finset.mem_Icc.mp (hg i)
    have ha : ((g i).natAbs : ℤ) ≤ (gridBound pub n : ℤ) := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr hi
    have habs : (g i).natAbs ≤ gridBound pub n := by exact_mod_cast ha
    have h := (Nat.size_le_size habs).trans hsize
    change (PolyRational.citedCodec.encode (g i : ℚ)).length ≤ _
    rw [PolyRational.citedCodec_length, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
    omega
  have hkey : (encZVec g).length ≤ 1 + n * (2 * (2 * Q.eval n + 5) + 2) := by
    have h := list_encode_length_le ratCodec (List.ofFn fun i => (g i : ℚ))
      (2 * Q.eval n + 5) (by
        intro q hq
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
        exact hCoord i)
    simpa only [List.length_ofFn, runVecCodec_ofFn_int] using h
  have hsketch : (encSketch T).length ≤ (4 * pub.prm.CT) * n * (n * n) := by
    rw [encSketch, List.length_ofFn]
    exact Nat.mul_le_mul_right (n * n) (KSParams.sketchDim_le pub.prm.CT n)
  rw [bitPair_length, bitPair_length, KSMain.encodeGraph_length]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_one, eval_ofNat]
  omega

end PurePrivacy1694.KST81.A28
