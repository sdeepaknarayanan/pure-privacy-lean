module

public import MaxCut.Sketch
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lemma 9.11: recovery up to the trace

Let the sketch satisfy RIP at rank `4s` with constant `1/10`, and let `M, M'` be positive
semidefinite with the same trace `W`. If `‖sketch M - v‖ ≤ ρ₀` and `‖sketch M' - v‖ ≤ ρ₀ + ξ`,
then `‖M' - M‖_F ≤ 6ρ₀ + 4ξ + 2W/√s` (`sketch_recovery`).

The paper derives this from its stable recovery lemma for nuclear norm minimization, applied with
the best rank-`s` approximation and then the bound `‖M - M_s‖_* ≤ W`. Here the same cone-and-block
argument is run directly with the trivial approximation `0`, which gives the same bound:

1. **Cone.** The eigenvalues `γⱼ` of `D = M' - M` satisfy `∑ⱼ |γⱼ| ≤ 2W`, since
   `∑ⱼ |γⱼ| = ⟨Q, M'⟩ - ⟨Q, M⟩` for `Q = U diag(sign γ) Uᵀ` and `|⟨Q, P⟩| ≤ tr P` for `P ⪰ 0`.
2. **Blocks.** Sort the eigen-indices by `|γⱼ|`, decreasing, and cut them into blocks of `2s`.
   Every eigenvalue of block `b + 1` is at most the average absolute eigenvalue of block `b`, so
   `‖D_{b+1}‖_F ≤ ‖D_b‖_*/√(2s)`, and the tail blocks have total Frobenius norm at most
   `2W/√(2s)`.
3. **RIP.** The first block `D₀` has rank at most `2s`, and restricted orthogonality against the
   tail gives `0.9 ‖D₀‖_F ≤ 1.05 ‖sketch D‖ + 0.1 ∑_{b ≥ 1} ‖D_b‖_F`.
-/

@[expose] public section

open Matrix

namespace MaxCut

variable {n k : ℕ}

/-! ### The cone condition -/

theorem abs_frob_psd_le_of_quad {Q P : Matrix (Fin n) (Fin n) ℝ}
    (hq : ∀ y : Fin n → ℝ, |y ⬝ᵥ (Q *ᵥ y)| ≤ 1 * (y ⬝ᵥ y)) (hP : IsPSD P) :
    |frob Q P| ≤ trace P := by
  obtain ⟨B, hB⟩ := hP.exists_eq_mul_transpose
  have h := abs_frob_le_of_quad_le hq B
  rw [one_mul] at h
  rw [hB, ← hB]
  calc |frob Q P| ≤ frob B B := by rw [hB]; exact h
    _ = trace P := by rw [hB, frob_eq_trace_mul_transpose]

/-- The sum of the absolute eigenvalues of `M' - M` is at most `tr M + tr M'`. -/
theorem sum_abs_eigenvalues_le {M M' : Matrix (Fin n) (Fin n) ℝ} (hM : IsPSD M) (hM' : IsPSD M')
    (hD : (M' - M).IsHermitian) :
    ∑ j, |hD.eigenvalues j| ≤ trace M + trace M' := by
  set γ := hD.eigenvalues
  set sg : Fin n → ℝ := fun j ↦ if 0 ≤ γ j then 1 else -1
  set Q := specIdx hD sg
  have hq : ∀ y : Fin n → ℝ, |y ⬝ᵥ (Q *ᵥ y)| ≤ 1 * (y ⬝ᵥ y) := by
    intro y
    rw [quad_specIdx, one_mul, ← sum_eigCoord_sq hD]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp only [sg]
    split_ifs <;> simp [abs_mul, abs_pow, sq_abs]
  have hQD : frob Q (M' - M) = ∑ j, |γ j| := by
    conv_lhs => rw [← specIdx_eigenvalues hD]
    rw [frob_specIdx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sg]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  rw [← hQD, frob_sub_right]
  have h1 := abs_frob_psd_le_of_quad hq hM'
  have h2 := abs_frob_psd_le_of_quad hq hM
  linarith [le_abs_self (frob Q M'), neg_abs_le (frob Q M)]

/-! ### Blocks of sorted eigenvalues -/

section Blocks

variable (γ : Fin n → ℝ) (m : ℕ)

/-- The eigen-indices sorted by `|γⱼ|`, decreasing. -/
noncomputable def sortPerm : Equiv.Perm (Fin n) := Tuple.sortDesc fun j ↦ |γ j|

/-- The block of `j`: its position in the sorted order, divided by `m`. -/
noncomputable def blk (j : Fin n) : ℕ := ((sortPerm γ).symm j : ℕ) / m

/-- The weights of block `b`. -/
noncomputable def blockW (b : ℕ) : Fin n → ℝ := fun j ↦ if blk γ m j = b then γ j else 0

/-- `‖D_b‖_*`: the sum of the absolute eigenvalues in block `b`. -/
noncomputable def blockNuc (b : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ blk γ m j = b), |γ j|

theorem abs_le_of_lt_pos {i j : Fin n}
    (h : ((sortPerm γ).symm i : ℕ) < (sortPerm γ).symm j) : |γ j| ≤ |γ i| := by
  have hanti := Tuple.antitone_sortDesc fun j ↦ |γ j|
  have := hanti (le_of_lt (show (sortPerm γ).symm i < (sortPerm γ).symm j from h))
  simpa [sortPerm, Function.comp_apply] using this

theorem card_block_le (hm : 0 < m) (b : ℕ) :
    (Finset.univ.filter fun j ↦ blk γ m j = b).card ≤ m := by
  classical
  set T := Finset.univ.filter fun j ↦ blk γ m j = b
  have hinj : Set.InjOn (fun j : Fin n ↦ ((sortPerm γ).symm j : ℕ) - m * b) T := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    replace hi := hi.2
    replace hj := hj.2
    simp only [blk] at hi hj
    simp only at hij
    have hi' := Nat.div_mul_le_self ((sortPerm γ).symm i : ℕ) m
    have hj' := Nat.div_mul_le_self ((sortPerm γ).symm j : ℕ) m
    rw [hi] at hi'
    rw [hj] at hj'
    have : ((sortPerm γ).symm i : ℕ) = (sortPerm γ).symm j := by
      rw [mul_comm] at hi' hj'; omega
    exact (sortPerm γ).symm.injective (Fin.ext this)
  have hmaps : Set.MapsTo (fun j : Fin n ↦ ((sortPerm γ).symm j : ℕ) - m * b) T
      (Finset.range m) := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj
    replace hj := hj.2
    simp only [blk] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    have h1 := Nat.lt_div_mul_add (a := ((sortPerm γ).symm j : ℕ)) hm
    rw [hj] at h1
    rw [mul_comm] at h1
    omega
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using this

theorem le_card_block (hm : 0 < m) {b : ℕ} {j : Fin n} (hj : blk γ m j = b + 1) :
    m ≤ (Finset.univ.filter fun i ↦ blk γ m i = b).card := by
  classical
  have hpos : m * (b + 1) ≤ ((sortPerm γ).symm j : ℕ) := by
    have := Nat.div_mul_le_self ((sortPerm γ).symm j : ℕ) m
    simp only [blk] at hj
    rw [hj, mul_comm] at this
    exact this
  have hlt := ((sortPerm γ).symm j).isLt
  let f : Fin m → Fin n := fun p ↦ sortPerm γ ⟨m * b + p, by
    have := p.isLt
    nlinarith⟩
  have hf : Function.Injective f := by
    intro p q h
    have := (sortPerm γ).injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have hsub : Finset.univ.map ⟨f, hf⟩ ⊆ Finset.univ.filter fun i ↦ blk γ m i = b := by
    intro i hi
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hi
    obtain ⟨p, rfl⟩ := hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [blk, f, Equiv.symm_apply_apply]
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact Nat.le_add_right _ _
    · rw [add_mul, one_mul, mul_comm]; exact Nat.add_lt_add_left p.isLt _
  have := Finset.card_le_card hsub
  simpa using this

theorem blockW_sq_sum (b : ℕ) :
    ∑ j, blockW γ m b j * blockW γ m b j =
      ∑ j ∈ Finset.univ.filter (fun j ↦ blk γ m j = b), γ j ^ 2 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [blockW]
  split_ifs <;> simp [sq]

/-- `‖D_{b+1}‖_F² ≤ ‖D_b‖_*² / m`. -/
theorem block_tail_le (hm : 0 < m) (b : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ blk γ m j = b + 1), γ j ^ 2 ≤ blockNuc γ m b ^ 2 / m := by
  classical
  set T := Finset.univ.filter fun j ↦ blk γ m j = b + 1
  set T' := Finset.univ.filter fun j ↦ blk γ m j = b
  rcases T.eq_empty_or_nonempty with hT | ⟨j0, hj0⟩
  · rw [hT, Finset.sum_empty]; positivity
  have hj0' : blk γ m j0 = b + 1 := by simpa [T] using hj0
  have hcard' := le_card_block γ m hm hj0'
  have hcardT := card_block_le γ m hm (b + 1)
  have hNuc : 0 ≤ blockNuc γ m b := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  -- every eigenvalue of block `b + 1` is at most the average of block `b`
  have havg : ∀ j ∈ T, |γ j| ≤ blockNuc γ m b / m := by
    intro j hj
    have hjb : blk γ m j = b + 1 := by simpa [T] using hj
    have hle : ∀ i ∈ T', |γ j| ≤ |γ i| := by
      intro i hi
      have hib : blk γ m i = b := by simpa [T'] using hi
      apply abs_le_of_lt_pos
      simp only [blk] at hib hjb
      have h1 := Nat.lt_div_mul_add (a := ((sortPerm γ).symm i : ℕ)) hm
      have h2 := Nat.div_mul_le_self ((sortPerm γ).symm j : ℕ) m
      rw [hib] at h1
      rw [hjb] at h2
      nlinarith
    have : (T'.card : ℝ) * |γ j| ≤ blockNuc γ m b := by
      have e : (T'.card : ℝ) * |γ j| = ∑ _i ∈ T', |γ j| := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [e, blockNuc]
      exact Finset.sum_le_sum hle
    have hmR : (m : ℝ) ≤ T'.card := by exact_mod_cast hcard'
    rw [le_div_iff₀ (by exact_mod_cast hm)]
    nlinarith [abs_nonneg (γ j)]
  calc ∑ j ∈ T, γ j ^ 2 ≤ ∑ _j ∈ T, (blockNuc γ m b / m) ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (havg j hj) 2
    _ = T.card * (blockNuc γ m b / m) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * (blockNuc γ m b / m) ^ 2 := by
        gcongr
    _ = blockNuc γ m b ^ 2 / m := by
        have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp

theorem blk_lt (hm : 0 < m) (j : Fin n) : blk γ m j < n / m + 1 := by
  simp only [blk]
  have := ((sortPerm γ).symm j).isLt
  exact Nat.lt_succ_of_le (Nat.div_le_div_right this.le)

theorem sum_blockW (hm : 0 < m) :
    ∑ b ∈ Finset.range (n / m + 1), blockW γ m b = γ := by
  funext j
  rw [Finset.sum_apply]
  simp only [blockW]
  rw [Finset.sum_ite_eq (Finset.range (n / m + 1)) (blk γ m j)]
  simp [blk_lt γ m hm j]

theorem sum_blockNuc (hm : 0 < m) :
    ∑ b ∈ Finset.range (n / m + 1), blockNuc γ m b = ∑ j, |γ j| := by
  simp only [blockNuc]
  rw [Finset.sum_fiberwise_of_maps_to]
  intro j _
  simp [blk_lt γ m hm j]

end Blocks

/-! ### Lemma 9.11 -/

/-- **Lemma 9.11** (recovery up to the trace). -/
theorem sketch_recovery {Z : Fin k → Matrix (Fin n) (Fin n) ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hRIP : RIP Z (4 * s) (1 / 10)) {M M' : Matrix (Fin n) (Fin n) ℝ} (hM : IsPSD M)
    (hM' : IsPSD M') {W : ℝ} (htr : trace M = W) (htr' : trace M' = W)
    (v : EuclideanSpace ℝ (Fin k)) {ρ₀ ξ : ℝ}
    (h1 : ‖sketch Z M - v‖ ≤ ρ₀) (h2 : ‖sketch Z M' - v‖ ≤ ρ₀ + ξ) :
    frobNorm (M' - M) ≤ 6 * ρ₀ + 4 * ξ + 2 * W / Real.sqrt s := by
  classical
  have hDsymm : (M' - M).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, hM.1.eq, hM'.1.eq]
  set hD := hDsymm
  set γ := hD.eigenvalues
  set m := 2 * s
  have hm : 0 < m := by omega
  set B := n / m + 1
  set Db : ℕ → Matrix (Fin n) (Fin n) ℝ := fun b ↦ specIdx hD (blockW γ m b)
  have hDsum : M' - M = ∑ b ∈ Finset.range B, Db b := by
    rw [specIdx_sum, sum_blockW γ m hm, specIdx_eigenvalues]
  have hfrobDb : ∀ b, frob (Db b) (Db b) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ blk γ m j = b), γ j ^ 2 := by
    intro b; rw [frob_specIdx, blockW_sq_sum]
  -- the cone condition
  have hW : 0 ≤ W := by
    rw [← htr]
    obtain ⟨V, hV⟩ := hM.exists_eq_mul_transpose
    rw [hV, ← frob_eq_trace_mul_transpose]
    exact frob_self_nonneg V
  have hcone : ∑ j, |γ j| ≤ 2 * W := by
    have := sum_abs_eigenvalues_le hM hM' hD
    rw [htr, htr'] at this
    linarith
  -- the tail blocks
  set S1 := ∑ b ∈ Finset.range B with b ≠ 0, frobNorm (Db b)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have htail : S1 ≤ 2 * W / Real.sqrt m := by
    have hb : ∀ b, frobNorm (Db (b + 1)) ≤ blockNuc γ m b / Real.sqrt m := by
      intro b
      rw [frobNorm, hfrobDb]
      have hNuc : 0 ≤ blockNuc γ m b := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      calc Real.sqrt _ ≤ Real.sqrt (blockNuc γ m b ^ 2 / m) :=
            Real.sqrt_le_sqrt (block_tail_le γ m hm b)
        _ = blockNuc γ m b / Real.sqrt m := by
            rw [Real.sqrt_div' _ hmR.le, Real.sqrt_sq hNuc]
    have hS1 : S1 = ∑ b ∈ Finset.range (n / m), frobNorm (Db (b + 1)) := by
      simp only [S1, B]
      rw [Finset.sum_filter, Finset.sum_range_succ']
      simp
    have hlast : 0 ≤ blockNuc γ m (n / m) / Real.sqrt m :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Real.sqrt_nonneg _)
    calc S1 = ∑ b ∈ Finset.range (n / m), frobNorm (Db (b + 1)) := hS1
      _ ≤ ∑ b ∈ Finset.range (n / m), blockNuc γ m b / Real.sqrt m :=
          Finset.sum_le_sum fun b _ ↦ hb b
      _ ≤ ∑ b ∈ Finset.range B, blockNuc γ m b / Real.sqrt m := by
          simp only [B]; rw [Finset.sum_range_succ]; linarith
      _ = (∑ j, |γ j|) / Real.sqrt m := by rw [← Finset.sum_div, sum_blockNuc γ m hm]
      _ ≤ 2 * W / Real.sqrt m := by gcongr
  -- the head block
  set a := frobNorm (Db 0)
  have hDb0 : Db 0 = specIdx hD (blockW γ m 0) := rfl
  have hcard0 : (Finset.univ.filter fun j ↦ blockW γ m 0 j ≠ 0).card ≤ 4 * s := by
    refine (Finset.card_le_card ?_).trans ((card_block_le γ m hm 0).trans (by omega))
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra h
    exact hj.2 (by simp [blockW, h])
  have hripD0 := hRIP (Db 0) (specIdx_isSymm hD _) ((rank_specIdx_le hD _).trans hcard0)
  have hsk0 : ‖sketch Z (Db 0)‖ ≤ 21 / 20 * a := by
    have h := hripD0.2
    rw [← frobNorm_sq] at h
    have ha : 0 ≤ a := frobNorm_nonneg _
    nlinarith [norm_nonneg (sketch Z (Db 0))]
  have hortho : ∀ b ∈ (Finset.range B).filter (· ≠ 0),
      |inner ℝ (sketch Z (Db 0)) (sketch Z (Db b))| ≤ 1 / 10 * a * frobNorm (Db b) := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_filter.1 hb).2
    refine abs_inner_sketch_le (by norm_num) hRIP hD _ _ (fun j ↦ ?_) ?_
    · by_cases h0 : blk γ m j = 0
      · have : blk γ m j ≠ b := by rw [h0]; exact Ne.symm hb0
        simp only [blockW, if_pos h0, if_neg this, mul_zero]
      · simp [blockW, h0]
    · refine (Finset.card_le_card (t := (Finset.univ.filter fun j ↦ blk γ m j = 0) ∪
        (Finset.univ.filter fun j ↦ blk γ m j = b)) ?_).trans ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h0 : blk γ m j = 0
        · exact Or.inl ⟨Finset.mem_univ _, h0⟩
        · refine Or.inr ⟨Finset.mem_univ _, ?_⟩
          by_contra hb'
          rcases hj.2 with h | h <;> exact h (by simp [blockW, h0, hb'])
      · refine (Finset.card_union_le _ _).trans ?_
        have := card_block_le γ m hm 0
        have := card_block_le γ m hm b
        omega
  -- ‖sketch D‖ ≤ 2ρ₀ + ξ
  have hskD : ‖sketch Z (M' - M)‖ ≤ 2 * ρ₀ + ξ := by
    rw [sketch_sub, show sketch Z M' - sketch Z M = (sketch Z M' - v) - (sketch Z M - v) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  -- the RIP inequality for the head block
  have hhead : 9 / 10 * a ≤ 21 / 20 * (2 * ρ₀ + ξ) + 1 / 10 * S1 := by
    have hsplit : sketch Z (M' - M) = sketch Z (Db 0) +
        ∑ b ∈ (Finset.range B).filter (· ≠ 0), sketch Z (Db b) := by
      rw [hDsum, sketch_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range B) (· ≠ 0)]
      have : (Finset.range B).filter (fun b ↦ ¬ b ≠ 0) = {0} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_range, not_not, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.2
        · rintro rfl; exact ⟨by simp [B], rfl⟩
      rw [this, Finset.sum_singleton, add_comm]
    have hlow : 9 / 10 * a ^ 2 ≤ ‖sketch Z (Db 0)‖ ^ 2 := by
      have h := hripD0.1
      rw [← frobNorm_sq] at h
      linarith
    have hinner : ‖sketch Z (Db 0)‖ ^ 2 =
        inner ℝ (sketch Z (Db 0)) (sketch Z (M' - M)) -
          ∑ b ∈ (Finset.range B).filter (· ≠ 0), inner ℝ (sketch Z (Db 0)) (sketch Z (Db b)) := by
      rw [hsplit, inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
      ring
    have hbound : ‖sketch Z (Db 0)‖ ^ 2 ≤ 21 / 20 * a * (2 * ρ₀ + ξ) + 1 / 10 * a * S1 := by
      rw [hinner]
      have e1 : inner ℝ (sketch Z (Db 0)) (sketch Z (M' - M)) ≤ 21 / 20 * a * (2 * ρ₀ + ξ) := by
        refine (real_inner_le_norm _ _).trans ?_
        exact mul_le_mul hsk0 hskD (norm_nonneg _)
          (mul_nonneg (by norm_num) (frobNorm_nonneg _))
      have e2 : -∑ b ∈ (Finset.range B).filter (· ≠ 0),
          inner ℝ (sketch Z (Db 0)) (sketch Z (Db b)) ≤ 1 / 10 * a * S1 := by
        rw [← Finset.sum_neg_distrib]
        simp only [S1, Finset.mul_sum]
        rw [Finset.sum_filter]
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun b hb ↦ ?_
        split_ifs with hb0
        · exact (neg_le_abs _).trans
            (hortho b (Finset.mem_filter.2 ⟨hb, hb0⟩))
        · rfl
      linarith
    have ha : 0 ≤ a := frobNorm_nonneg _
    rcases ha.eq_or_lt with ha0 | hapos
    · rw [← ha0]
      have : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
      have : 0 ≤ 2 * ρ₀ + ξ := (norm_nonneg _).trans hskD
      linarith
    · have := hlow.trans hbound
      have h' : a * (9 / 10 * a) ≤ a * (21 / 20 * (2 * ρ₀ + ξ) + 1 / 10 * S1) := by nlinarith
      exact le_of_mul_le_mul_left h' hapos
  -- total
  have hFsum : frobNorm (M' - M) ≤ a + S1 := by
    rw [hDsum]
    refine (frobNorm_sum_le _ _).trans (le_of_eq ?_)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range B) (· ≠ 0)]
    have : (Finset.range B).filter (fun b ↦ ¬ b ≠ 0) = {0} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_range, not_not, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro rfl; exact ⟨by simp [B], rfl⟩
    rw [this, Finset.sum_singleton, add_comm]
  have hsm : Real.sqrt m = Real.sqrt 2 * Real.sqrt s := by
    rw [show (m : ℝ) = 2 * s by push_cast [m]; ring, Real.sqrt_mul (by norm_num)]
  have hs2 : (10 : ℝ) / 9 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hs)
  have htail' : 10 / 9 * S1 ≤ 2 * W / Real.sqrt s := by
    calc 10 / 9 * S1 ≤ 10 / 9 * (2 * W / Real.sqrt m) := by gcongr
      _ = 10 / 9 / Real.sqrt 2 * (2 * W / Real.sqrt s) := by rw [hsm]; field_simp
      _ ≤ 1 * (2 * W / Real.sqrt s) := by
          gcongr
          rw [div_le_one (by positivity)]; exact hs2
      _ = _ := one_mul _
  have hρ : 0 ≤ ρ₀ := (norm_nonneg _).trans h1
  have hξ : 0 ≤ ρ₀ + ξ := (norm_nonneg _).trans h2
  linarith

end MaxCut
