import SparseMean.SoS.SquareForm

/-!
# A degree-4 bound for bilinear forms in sparse directions

For `F` with `|F_ab| ≤ s/k` (`s ≥ 0`), `𝒜_k ⊢₄ {vᵀ F v ≤ s}`. This is the second
identity in the proof of Lemma 10.21 (`deferred_proofs.tex`, lines 113–116), with `Z = F`; it is
written here as a sum over all ordered pairs `(i, j)` (which also covers the diagonal):

`4(s - vᵀFv) = ∑_{i,j} (c - F_ij)(zᵢvⱼ + zⱼvᵢ)² + (c + F_ij)(zᵢvⱼ - zⱼvᵢ)² + 4c (k - ∑ zᵢ) - R`,

`c = s/k`, where `R` is an explicit combination of the equalities of `𝒜_k`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {d : ℕ}

theorem totalDegree_vX (i : Fin d) : (vX i).totalDegree ≤ 1 := by simp [vX]
theorem totalDegree_zX (i : Fin d) : (zX i).totalDegree ≤ 1 := by simp [zX]

/-- `𝒜_k ⊢₄ {vᵀ F v ≤ s}` for every `F` with `|F_ab| ≤ s/k` (symmetry is not needed). -/
theorem cert_bilinear {k : ℕ} (hk : 1 ≤ k) (F : Fin d → Fin d → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hFs : ∀ a b, |F a b| ≤ s / k) :
    ∃ Z : ℝ, Derives (akSystem d k) 4 1 Z (C s - ∑ a, ∑ b, C (F a b) * (vX a * vX b)) := by
  classical
  set c : ℝ := s / k with hc
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : 0 ≤ c := div_nonneg hs hk'.le
  have hcs : s = c * k := by rw [hc]; field_simp
  set v := (vX : Fin d → MvPolynomial (FVar d) ℝ)
  set z := (zX : Fin d → MvPolynomial (FVar d) ℝ)
  -- the sum of squares
  set Pos : MvPolynomial (FVar d) ℝ := ∑ i, ∑ j,
    (C (c - F i j) * (z i * v j + z j * v i) ^ 2 + C (c + F i j) * (z i * v j - z j * v i) ^ 2)
  have hPos : IsSumSq Pos := by
    refine IsSumSq.sum fun i _ => IsSumSq.sum fun j _ => IsSumSq.add ?_ ?_
    · exact isSumSq_C_mul (by linarith [(abs_le.1 (hFs i j)).2]) (IsSumSq.sq _)
    · exact isSumSq_C_mul (by linarith [(abs_le.1 (hFs i j)).1]) (IsSumSq.sq _)
  have hdeg1 : ∀ i j, ((z i * v j + z j * v i) ^ 2).totalDegree ≤ 4 ∧
      ((z i * v j - z j * v i) ^ 2).totalDegree ≤ 4 := fun i j => by
    have h1 : (z i * v j).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (add_le_add (totalDegree_zX i) (totalDegree_vX j))
    have h2 : (z j * v i).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (add_le_add (totalDegree_zX j) (totalDegree_vX i))
    constructor
    · exact (totalDegree_pow _ _).trans (by
        have := (totalDegree_add (z i * v j) (z j * v i)).trans (max_le h1 h2); omega)
    · exact (totalDegree_pow _ _).trans (by
        have := (totalDegree_sub (z i * v j) (z j * v i)).trans (max_le h1 h2); omega)
  have hPosdeg : Pos.totalDegree ≤ 4 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (hdeg1 i j).1)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (hdeg1 i j).2)
  have Dpos := Derives.of_isSumSq (akSystem d k) (q := 1) hPos hPosdeg le_rfl
  -- the inequality axiom
  have Dg := (Derives.of_mem (A := akSystem d k) (k := 4) (q := 1)
    (show gPoly d k ∈ (akSystem d k).ineq from rfl) ((totalDegree_gPoly_le k).trans (by norm_num))
    (le_refl 1)).C_mul
    (show (0 : ℝ) ≤ 4 * c by positivity)
  -- the combination of the equalities
  set ax1 : Fin d → MvPolynomial (FVar d) ℝ := fun i => axPoly (Sum.inl i)
  set ax2 : Fin d → MvPolynomial (FVar d) ℝ := fun i => axPoly (Sum.inr (Sum.inl i))
  set ax3 : MvPolynomial (FVar d) ℝ := axPoly (Sum.inr (Sum.inr ()))
  set R : MvPolynomial (FVar d) ℝ := ∑ i, ∑ j,
    (C (2 * c) * v j ^ 2 * ax1 i + C (2 * c) * v i ^ 2 * ax1 j -
      C (4 * F i j) * (z j * v j) * ax2 i - C (4 * F i j) * v i * ax2 j) +
    C (4 * c) * (∑ i, z i) * ax3
  have hmem : ∀ l : AxIdx d, axPoly l ∈ (akSystem d k).eq := fun l => ⟨l, rfl⟩
  have hax1 : ∀ i, (ax1 i).totalDegree ≤ 2 := fun i => totalDegree_axPoly_le _
  have hax2 : ∀ i, (ax2 i).totalDegree ≤ 2 := fun i => totalDegree_axPoly_le _
  have hax3 : ax3.totalDegree ≤ 2 := totalDegree_axPoly_le _
  have hv1 : ∀ j, (v j).totalDegree ≤ 1 := totalDegree_vX
  have hz1 : ∀ j, (z j).totalDegree ≤ 1 := totalDegree_zX
  have hvsq : ∀ j, (v j ^ 2).totalDegree ≤ 2 := fun j =>
    (totalDegree_pow _ _).trans (by have := hv1 j; omega)
  have hd : ∀ (r : ℝ) (p h : MvPolynomial (FVar d) ℝ), p.totalDegree + h.totalDegree ≤ 4 →
      (C r * p).totalDegree + h.totalDegree ≤ 4 := fun r p h hph => by
    have := totalDegree_mul (C r) p
    rw [totalDegree_C, zero_add] at this
    omega
  have DR : ∃ Z, DerivesEq (akSystem d k) 4 Z R := by
    refine ⟨_, (DerivesEq.sum _ fun i _ => DerivesEq.sum _ fun j _ =>
      (((DerivesEq.ideal (hmem (Sum.inl i)) _ ?_).add (DerivesEq.ideal (hmem (Sum.inl j)) _ ?_)).sub
        (DerivesEq.ideal (hmem (Sum.inr (Sum.inl i))) _ ?_)).sub
          (DerivesEq.ideal (hmem (Sum.inr (Sum.inl j))) _ ?_)).add
      (DerivesEq.ideal (hmem (Sum.inr (Sum.inr ()))) _ ?_)⟩
    · exact hd _ _ _ (by have := hvsq j; have := totalDegree_axPoly_le (Sum.inl i : AxIdx d); omega)
    · exact hd _ _ _ (by have := hvsq i; have := totalDegree_axPoly_le (Sum.inl j : AxIdx d); omega)
    · exact hd _ _ _ (by
        have := (totalDegree_mul (z j) (v j)).trans (add_le_add (hz1 j) (hv1 j))
        have := totalDegree_axPoly_le (Sum.inr (Sum.inl i) : AxIdx d); omega)
    · exact hd _ _ _ (by have := hv1 i; have := totalDegree_axPoly_le (Sum.inr (Sum.inl j) : AxIdx d); omega)
    · exact hd _ _ _ (by
        have := (totalDegree_finsetSum Finset.univ (fun i => z i)).trans
          (Finset.sup_le fun i _ => hz1 i)
        have := totalDegree_axPoly_le (Sum.inr (Sum.inr ()) : AxIdx d); omega)
  obtain ⟨ZR, hR⟩ := DR
  have D4 := (Dpos.add Dg).add (hR.neg.derives (q := 1))
  -- the polynomial identity
  have hsym : ∑ i, ∑ j, z j * v i ^ 2 = ∑ i, ∑ j, z i * v j ^ 2 := Finset.sum_comm
  have hprod : ∑ i, ∑ j, z i * v j ^ 2 = (∑ i, z i) * ∑ j, v j ^ 2 := by
    rw [Finset.sum_mul_sum]
  have hterm : ∀ i j, C (c - F i j) * (z i * v j + z j * v i) ^ 2 +
      C (c + F i j) * (z i * v j - z j * v i) ^ 2 -
      (C (2 * c) * v j ^ 2 * ax1 i + C (2 * c) * v i ^ 2 * ax1 j -
        C (4 * F i j) * (z j * v j) * ax2 i - C (4 * F i j) * v i * ax2 j) =
      C (2 * c) * (z i * v j ^ 2 + z j * v i ^ 2) - C (4 * F i j) * (v i * v j) := by
    intro i j
    simp only [ax1, ax2, axPoly, C_sub, C_add, C_mul, map_ofNat]
    ring
  have hid : 4 * (C s - ∑ a, ∑ b, C (F a b) * (v a * v b)) =
      Pos + C (4 * c) * gPoly d k + -R := by
    have e1 : Pos - (R - C (4 * c) * (∑ i, z i) * ax3) =
        ∑ i, ∑ j, (C (2 * c) * (z i * v j ^ 2 + z j * v i ^ 2) - C (4 * F i j) * (v i * v j)) := by
      simp only [Pos, R, add_sub_cancel_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    have e2 : ∑ i, ∑ j, (C (2 * c) * (z i * v j ^ 2 + z j * v i ^ 2) -
        C (4 * F i j) * (v i * v j)) =
        C (4 * c) * ((∑ i, z i) * ∑ j, v j ^ 2) - 4 * ∑ a, ∑ b, C (F a b) * (v a * v b) := by
      have L1 : ∑ i, ∑ j, (C (2 * c) * (z i * v j ^ 2 + z j * v i ^ 2) -
          C (4 * F i j) * (v i * v j)) =
          C (2 * c) * ∑ i, ∑ j, z i * v j ^ 2 + C (2 * c) * ∑ i, ∑ j, z j * v i ^ 2 -
            4 * ∑ a, ∑ b, C (F a b) * (v a * v b) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [C_mul, map_ofNat]; ring
      rw [L1, hsym, hprod]
      simp only [C_mul, map_ofNat]; ring
    have e3 : ax3 = ∑ j, v j ^ 2 - 1 := rfl
    have e4 : gPoly d k = C (k : ℝ) - ∑ i, z i := rfl
    rw [hcs, C_mul, e4]
    simp only [C_mul, map_ofNat] at e1 e2 ⊢
    rw [e3] at e1
    linear_combination (-1 : MvPolynomial (FVar d) ℝ) * e1 - e2
  have D := (D4.congr hid.symm).C_mul (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  refine ⟨_, D.congr ?_⟩
  have h4 : (C (1 / 4 : ℝ) : MvPolynomial (FVar d) ℝ) * 4 = 1 := by
    rw [show (4 : MvPolynomial (FVar d) ℝ) = C 4 from (map_ofNat C 4).symm, ← C_mul]; norm_num
  rw [← mul_assoc, h4, one_mul]

end SparseMean
