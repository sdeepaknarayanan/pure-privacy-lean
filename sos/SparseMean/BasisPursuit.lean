import SparseMean.Shelling

/-!
# The `ℓ₁` cone, the sketch bound, and stable recovery by basis pursuit

* `cone_bound`: the cone inequality in the proof of Lemma 10.7 (`lem:sparse-sketch`).
* `sketch_bound`: the deterministic content of Lemma 10.7.
* `bp_stable`: Fact 6.27 (`fact:sparse-bp`), second (robust) form, with `C_BP = 6`.
* `bp_minimizer_bound`: Fact 6.27, first form.
* `exists_bpMin`: the program of step 5 has a minimizer whenever it is feasible.

The paper cites Fact 6.27 to Candès (2008); the robust form is not stated there, so both forms
are proved here by the standard cone-and-shelling argument.
-/

open scoped BigOperators

noncomputable section

namespace SparseMean

variable {d m : ℕ}

theorem restrictTo_compl_eq_zero {S : Finset (Fin d)} {μ : Vec d} (hμ : supp μ ⊆ S) :
    restrictTo Sᶜ μ = 0 := by
  ext i
  by_cases h : i ∈ S
  · simp [h]
  · simp [Finset.mem_compl, h, (supp_subset_iff.1 hμ) i h]

/-- Cone inequality: if `supp μ ⊆ S` and `‖z‖₁ ≤ ‖μ‖₁ + Δ`, then `h = z - μ` satisfies
`‖h_{S^c}‖₁ ≤ ‖h_S‖₁ + Δ`. -/
theorem cone_bound {S : Finset (Fin d)} {μ z : Vec d} (hμ : supp μ ⊆ S) {Δ : ℝ}
    (hz : l1Norm z ≤ l1Norm μ + Δ) :
    l1Norm (restrictTo Sᶜ (z - μ)) ≤ l1Norm (restrictTo S (z - μ)) + Δ := by
  have e1 : restrictTo S (z - μ) = restrictTo S z - μ := by
    rw [restrictTo_sub, restrictTo_of_supp_subset hμ]
  have e2 : restrictTo Sᶜ (z - μ) = restrictTo Sᶜ z := by
    rw [restrictTo_sub, restrictTo_compl_eq_zero hμ, sub_zero]
  have hsplit := l1Norm_eq_add_compl S z
  have h3 : l1Norm μ ≤ l1Norm (restrictTo S z) + l1Norm (restrictTo S z - μ) := by
    have := l1Norm_sub_le (restrictTo S z) (restrictTo S z - μ)
    simpa using this
  rw [e1, e2]
  linarith

/-- `‖h_S‖₁ ≤ √k ‖h‖_{2,k}` for `|S| ≤ k`. -/
theorem l1_restrict_le_sparseNorm {k : ℕ} {S : Finset (Fin d)} (hS : S.card ≤ k) (h : Vec d) :
    l1Norm (restrictTo S h) ≤ Real.sqrt k * sparseNorm k h := by
  rw [l1Norm_restrictTo]
  refine (sum_abs_le_sqrt_card_mul_norm S h).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hS))
    (norm_restrictTo_le_sparseNorm hS h) (norm_nonneg _) (Real.sqrt_nonneg _)

/-- The deterministic content of **Lemma 10.3** (`lem:sparse-sketch`): if `‖A(x)‖₂ ≤ 2‖x‖₂` on
`k`-sparse `x`, `μ⋆` is `k`-sparse and `‖z‖₁ ≤ ‖μ⋆‖₁ + Δ`, then
`‖A(z) - A(μ⋆)‖₂ ≤ 6 ‖z - μ⋆‖_{2,k} + 2Δ/√k`. -/
theorem sketch_bound {k : ℕ} (hk : 0 < k) (A : Vec d →ₗ[ℝ] Vec m)
    (hA : ∀ x : Vec d, IsSparse k x → ‖A x‖ ≤ 2 * ‖x‖) {μs z : Vec d} (hμ : IsSparse k μs)
    {Δ : ℝ} (hz : l1Norm z ≤ l1Norm μs + Δ) :
    ‖A z - A μs‖ ≤ 6 * sparseNorm k (z - μs) + 2 * Δ / Real.sqrt k := by
  set h := z - μs with hh
  set S := supp μs
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk'
  have hcone := cone_bound (S := S) (subset_refl _) hz
  have hS := l1_restrict_le_sparseNorm (k := k) hμ h
  have hl1 : l1Norm h ≤ 2 * Real.sqrt k * sparseNorm k h + Δ := by
    rw [l1Norm_eq_add_compl S h]
    linarith
  obtain ⟨B0, p, B, -, hB0k, hB, hsum, hbound⟩ := shelling hk h Finset.univ
  rw [restrictTo_univ] at hsum
  have hbound' : ∑ t, ‖restrictTo (B t) h‖ ≤ l1Norm h / Real.sqrt k := hbound
  have hAh : ‖A h‖ ≤ 2 * ‖restrictTo B0 h‖ + 2 * ∑ t, ‖restrictTo (B t) h‖ := by
    have e : A h = A (restrictTo B0 h) + ∑ t, A (restrictTo (B t) h) := by
      rw [← map_sum, ← map_add, ← hsum]
    rw [e]
    calc ‖A (restrictTo B0 h) + ∑ t, A (restrictTo (B t) h)‖
        ≤ ‖A (restrictTo B0 h)‖ + ∑ t, ‖A (restrictTo (B t) h)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ 2 * ‖restrictTo B0 h‖ + ∑ t, 2 * ‖restrictTo (B t) h‖ :=
          add_le_add (hA _ (isSparse_restrictTo hB0k h))
            (Finset.sum_le_sum fun t _ => hA _ (isSparse_restrictTo (hB t).2 h))
      _ = _ := by rw [Finset.mul_sum]
  have h0 := norm_restrictTo_le_sparseNorm hB0k h
  have hdiv : l1Norm h / Real.sqrt k ≤ 2 * sparseNorm k h + Δ / Real.sqrt k := by
    rw [div_le_iff₀ hsk, add_mul, div_mul_cancel₀ _ hsk.ne']
    linarith
  rw [← map_sub]
  have : 2 * Δ / Real.sqrt k = 2 * (Δ / Real.sqrt k) := by ring
  rw [this]
  linarith

/-! ### Restricted orthogonality -/

theorem isSparse_union {s : ℕ} {x : Vec d} {S T : Finset (Fin d)} (hx : supp x ⊆ S ∪ T)
    (h : S.card + T.card ≤ s) : IsSparse s x :=
  isSparse_of_supp_subset hx ((Finset.card_union_le _ _).trans h)

/-- Restricted orthogonality: under RIP at sparsity `s` with constant `δ`, vectors with disjoint
supports of total size at most `s` have `|⟨A(x), A(y)⟩| ≤ δ ‖x‖ ‖y‖`. -/
theorem restricted_orthogonality {s : ℕ} {δ : ℝ} {A : Vec d →ₗ[ℝ] Vec m} (hA : IsRIP s δ A)
    {x y : Vec d} {S T : Finset (Fin d)} (hxS : supp x ⊆ S) (hyT : supp y ⊆ T)
    (hST : Disjoint S T) (hs : S.card + T.card ≤ s) :
    |inner ℝ (A x) (A y)| ≤ δ * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  set u := ‖x‖⁻¹ • x
  set v := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnx.ne']
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hny.ne']
  have huS : supp u ⊆ S := (supp_smul_subset _ _).trans hxS
  have hvT : supp v ⊆ T := (supp_smul_subset _ _).trans hyT
  have huv : inner ℝ u v = 0 :=
    inner_eq_zero_of_disjoint (Finset.disjoint_of_subset_left huS
      (Finset.disjoint_of_subset_right hvT hST))
  have hsub : ∀ w : Vec d, supp w ⊆ S ∪ T → IsSparse s w := fun w hw => isSparse_union hw hs
  have hp := hA (u + v) (hsub _ ((supp_add_subset u v).trans (Finset.union_subset_union huS hvT)))
  have hm := hA (u - v) (hsub _ ((supp_sub_subset u v).trans (Finset.union_subset_union huS hvT)))
  have np : ‖u + v‖ ^ 2 = 2 := by rw [norm_add_sq_real, huv, hu, hv]; norm_num
  have nm : ‖u - v‖ ^ 2 = 2 := by rw [norm_sub_sq_real, huv, hu, hv]; norm_num
  rw [np, map_add, norm_add_sq_real] at hp
  rw [nm, map_sub, norm_sub_sq_real] at hm
  have key : |inner ℝ (A u) (A v)| ≤ δ := by
    rw [abs_le]; constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]
  have hAx : A x = ‖x‖ • A u := by
    rw [← map_smul]; congr 1; simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
  have hAy : A y = ‖y‖ • A v := by
    rw [← map_smul]; congr 1; simp [v, smul_smul, mul_inv_cancel₀ hny.ne']
  rw [hAx, hAy, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, abs_of_pos hnx,
    abs_of_pos hny]
  have := mul_le_mul_of_nonneg_left key (mul_pos hnx hny).le
  nlinarith

/-! ### Stable recovery -/

/-- **Fact 6.27** (`fact:sparse-bp`), second form, with `C_BP = 6`. Let `A` satisfy RIP at
sparsity `2k` with constant `1/10`, let `μ` be `k`-sparse and `‖A(μ) - θ‖₂ ≤ E`. If
`‖A(z) - θ‖₂ ≤ E + ξ` and `‖z‖₁ ≤ ‖μ‖₁ + ξ`, then `‖z - μ‖₂ ≤ 6 (E + 2ξ)`. -/
theorem bp_stable {k : ℕ} (hk : 0 < k) {A : Vec d →ₗ[ℝ] Vec m} (hA : IsRIP (2 * k) (1 / 10) A)
    {μ : Vec d} (hμ : IsSparse k μ) {θ : Vec m} {E ξ : ℝ} (hξ : 0 ≤ ξ)
    (hμθ : ‖A μ - θ‖ ≤ E) {z : Vec d} (hz1 : ‖A z - θ‖ ≤ E + ξ)
    (hz2 : l1Norm z ≤ l1Norm μ + ξ) : ‖z - μ‖ ≤ 6 * (E + 2 * ξ) := by
  set h := z - μ with hh
  set T0 := supp μ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk'
  have hsk1 : 1 ≤ Real.sqrt k := by
    rw [Real.one_le_sqrt]; exact_mod_cast hk
  -- `‖A h‖ ≤ 2E + ξ`
  have hAh : ‖A h‖ ≤ 2 * E + ξ := by
    have : A h = (A z - θ) - (A μ - θ) := by rw [hh, map_sub]; abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  -- the cone condition
  have hcone := cone_bound (S := T0) (subset_refl _) hz2
  have hT0 : l1Norm (restrictTo T0 h) ≤ Real.sqrt k * ‖restrictTo T0 h‖ := by
    rw [l1Norm_restrictTo]
    refine (sum_abs_le_sqrt_card_mul_norm T0 h).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hμ)) (norm_nonneg _)
  -- shelling outside `T0`
  obtain ⟨T1, p, B, hT1, hT1k, hB, hsum, hbound⟩ := shelling hk h T0ᶜ
  set W := ∑ t, ‖restrictTo (B t) h‖
  have hW : W ≤ ‖restrictTo T0 h‖ + ξ := by
    have h1 : W ≤ l1Norm (restrictTo T0ᶜ h) / Real.sqrt k := by
      rw [l1Norm_restrictTo]; exact hbound
    have h2 : l1Norm (restrictTo T0ᶜ h) / Real.sqrt k ≤ ‖restrictTo T0 h‖ + ξ / Real.sqrt k := by
      rw [div_le_iff₀ hsk, add_mul, div_mul_cancel₀ _ hsk.ne']
      nlinarith [norm_nonneg (restrictTo T0 h)]
    have h3 : ξ / Real.sqrt k ≤ ξ := div_le_self hξ hsk1
    linarith
  -- pieces
  have hT1h : restrictTo T1 h = restrictTo T1 (restrictTo T0ᶜ h) := by
    rw [restrictTo_restrictTo, Finset.inter_eq_left.2 hT1]
  set a := restrictTo T0 h
  set b := restrictTo T1 h
  set w := ∑ t, restrictTo (B t) h
  set u := a + b
  have hdisj01 : Disjoint T0 T1 := Finset.disjoint_of_subset_right hT1 disjoint_compl_right
  have hdecomp : h = u + w := by
    have := restrictTo_add_compl T0 h
    rw [hsum] at this
    rw [← this]; simp only [u, a, b, w]; abel
  have hab : inner ℝ a b = 0 :=
    inner_eq_zero_of_disjoint (Finset.disjoint_of_subset_left (supp_restrictTo_subset _ _)
      (Finset.disjoint_of_subset_right (supp_restrictTo_subset _ _) hdisj01))
  have hu2 : ‖u‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by rw [norm_add_sq_real, hab]; ring
  have hau : ‖a‖ ≤ ‖u‖ := by nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg u]
  have hbu : ‖b‖ ≤ ‖u‖ := by nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg u]
  -- RIP on `u`
  have hus : IsSparse (2 * k) u := by
    refine isSparse_union (S := T0) (T := T1) ((supp_add_subset a b).trans
      (Finset.union_subset_union (supp_restrictTo_subset _ _) (supp_restrictTo_subset _ _))) ?_
    have : T0.card ≤ k := hμ
    omega
  obtain ⟨hlow, hup⟩ := hA u hus
  have hAu : ‖A u‖ ≤ 21 / 20 * ‖u‖ := by
    have : ‖A u‖ ^ 2 ≤ (21 / 20 * ‖u‖) ^ 2 := by nlinarith [sq_nonneg ‖u‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  -- cross terms
  have hcross : |inner ℝ (A u) (A w)| ≤ 1 / 10 * (‖a‖ + ‖b‖) * W := by
    simp only [w, map_sum, inner_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show 1 / 10 * (‖a‖ + ‖b‖) * W = ∑ t, 1 / 10 * (‖a‖ + ‖b‖) * ‖restrictTo (B t) h‖ by
      rw [Finset.mul_sum]]
    refine Finset.sum_le_sum fun t _ => ?_
    have hBt0 : Disjoint T0 (B t) :=
      Finset.disjoint_of_subset_right ((hB t).1.trans Finset.sdiff_subset) disjoint_compl_right
    have hBt1 : Disjoint T1 (B t) :=
      Finset.disjoint_of_subset_right ((hB t).1) Finset.disjoint_sdiff
    have hcardT0 : T0.card ≤ k := hμ
    have r0 := restricted_orthogonality hA (supp_restrictTo_subset T0 h)
      (supp_restrictTo_subset (B t) h) hBt0 (by have := (hB t).2; omega)
    have r1 := restricted_orthogonality hA (supp_restrictTo_subset T1 h)
      (supp_restrictTo_subset (B t) h) hBt1 (by have := (hB t).2; omega)
    rw [map_add, inner_add_left]
    refine (abs_add_le _ _).trans ?_
    nlinarith [norm_nonneg (restrictTo (B t) h)]
  have hinner : ‖A u‖ ^ 2 ≤ ‖A u‖ * ‖A h‖ + |inner ℝ (A u) (A w)| := by
    have e : ‖A u‖ ^ 2 = inner ℝ (A u) (A h) - inner ℝ (A u) (A w) := by
      have hAh' : A h = A u + A w := by rw [← map_add, ← hdecomp]
      rw [hAh', inner_add_right, real_inner_self_eq_norm_sq]; ring
    rw [e]
    have := real_inner_le_norm (A u) (A h)
    have := neg_abs_le (inner ℝ (A u) (A w))
    linarith
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hE : 0 ≤ E := (norm_nonneg _).trans hμθ
  -- solve for `‖u‖`
  have hU : ‖u‖ ≤ 3 * E + 9 / 5 * ξ := by
    have hmain : 9 / 10 * ‖u‖ ^ 2 ≤ ‖u‖ * (21 / 20 * (2 * E + ξ) + 1 / 5 * (‖u‖ + ξ)) := by
      have h1 : ‖A u‖ * ‖A h‖ ≤ 21 / 20 * ‖u‖ * (2 * E + ξ) :=
        mul_le_mul hAu hAh (norm_nonneg _) (by positivity)
      have h2 : 1 / 10 * (‖a‖ + ‖b‖) * W ≤ 1 / 5 * ‖u‖ * (‖u‖ + ξ) := by
        have hab2 : ‖a‖ + ‖b‖ ≤ 2 * ‖u‖ := by linarith
        have hW' : W ≤ ‖u‖ + ξ := by linarith
        have := mul_le_mul hab2 hW' hWnn (by positivity)
        linarith
      have h3 : 9 / 10 * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 := by linarith
      linarith
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hpos, mul_nonneg hξ hpos.le]
  have hw : ‖w‖ ≤ W := norm_sum_le _ _
  have : ‖h‖ ≤ ‖u‖ + ‖w‖ := by rw [hdecomp]; exact norm_add_le _ _
  linarith

/-- **Fact 6.27** (`fact:sparse-bp`), first form: every minimizer of the basis-pursuit program
is within `6E` of `μ`. -/
theorem bp_minimizer_bound {k : ℕ} (hk : 0 < k) {A : Vec d →ₗ[ℝ] Vec m}
    (hA : IsRIP (2 * k) (1 / 10) A) {μ : Vec d} (hμ : IsSparse k μ) {θ : Vec m} {E : ℝ}
    (hμθ : ‖A μ - θ‖ ≤ E) {z : Vec d} (hz : IsBPMin A θ E z) : ‖z - μ‖ ≤ 6 * E := by
  have := bp_stable hk hA hμ le_rfl hμθ (by simpa using hz.1) (by simpa using hz.2 μ hμθ)
  simpa using this

theorem continuous_l1Norm : Continuous (l1Norm : Vec d → ℝ) := by
  unfold l1Norm
  fun_prop

/-- The program of step 5 has a minimizer whenever it is feasible. -/
theorem exists_bpMin (A : Vec d →ₗ[ℝ] Vec m) (θ : Vec m) (E : ℝ) {z0 : Vec d}
    (hz0 : ‖A z0 - θ‖ ≤ E) : ∃ z, IsBPMin A θ E z := by
  set K := {z : Vec d | ‖A z - θ‖ ≤ E ∧ l1Norm z ≤ l1Norm z0}
  have hAc : Continuous A := LinearMap.continuous_of_finiteDimensional A
  have hKc : IsClosed K :=
    (isClosed_le ((hAc.sub continuous_const).norm) continuous_const).inter
      (isClosed_le continuous_l1Norm continuous_const)
  have hKb : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt d * l1Norm z0, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_restrictTo_le_of_abs_le Finset.univ z (l1Norm_nonneg z0) fun i _ =>
      (Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans hz.2
    simpa using this
  obtain ⟨z, hzK, hmin⟩ := (Metric.isCompact_of_isClosed_isBounded hKc hKb).exists_isMinOn
    ⟨z0, hz0, le_rfl⟩ continuous_l1Norm.continuousOn
  refine ⟨z, hzK.1, fun z' hz' => ?_⟩
  by_cases h : l1Norm z' ≤ l1Norm z0
  · exact hmin ⟨hz', h⟩
  · exact hzK.2.trans (le_of_lt (not_le.1 h))

end SparseMean
