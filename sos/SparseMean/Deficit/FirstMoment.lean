import SparseMean.Deficit.Defs

/-!
# First-moment consequences of approximate satisfaction (`DEFICIT.md` §5.2)

For `Ẽ` satisfying `𝒫^L_T` up to `a`, with `m̄ = Ẽ[μ̃]`. Each bound uses one constraint and
`Ẽ[q]² ≤ Ẽ[q²]`, exact for degree `≤ 4`:
* the norms of `A m̄` and `m̄`;
* the `ℓ₁` norm of `m̄`;
* the top-`k` bound on `m̄ - Ẽ[μ]`, which replaces `‖μ̃ - 𝓛μ‖_{2,k} ≤ ψ + νT`.

The slack terms are left as coefficient norms of the constraints.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d m : ℕ} {ι : Type} [Fintype ι]
variable {P : Params d m} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d}
  {T a : ℝ} {E : PseudoExpectation (DVar n d ι) 8}

/-- `Ẽ[q]² ≤ Ẽ[q²]` for `deg q ≤ 4`. -/
theorem sq_apply_le {σ : Type*} (F : PseudoExpectation σ 8) {q : MvPolynomial σ ℝ}
    (hq : q.totalDegree ≤ 4) : F q ^ 2 ≤ F (q ^ 2) := by
  have hdeg : 2 * (q - C (F q)).totalDegree ≤ 8 := by
    have := totalDegree_sub_C_le (p := q) (r := F q)
    omega
  have h := F.map_mul_self_nonneg hdeg
  have e : (q - C (F q)) * (q - C (F q)) = q ^ 2 - C (2 * F q) * q + C (F q ^ 2) := by
    simp only [C_mul, C_pow, map_ofNat]; ring
  rw [e, map_add, map_sub, PseudoExpectation.map_C_mul] at h
  have h1 : F (C (F q ^ 2)) = F q ^ 2 := by
    rw [show (C (F q ^ 2) : MvPolynomial σ ℝ) = C (F q ^ 2) * 1 by ring,
      PseudoExpectation.map_C_mul, PseudoExpectation.map_one, mul_one]
  rw [h1] at h
  nlinarith

/-- One inequality of the program: `Ẽ p ≥ -a ‖p‖`. -/
theorem apply_ineq_ge (hE : E.ApproxSatisfies (sys P eqs X T) a) {p : MvPolynomial (DVar n d ι) ℝ}
    (hp : p ∈ ineqs P T) (hdeg : p.totalDegree ≤ 8) : -(a * coeffNorm p) ≤ E p :=
  hE.neg_le_apply_of_mem hp hdeg

section Members

theorem normA_mem : normA P.R P.A ∈ ineqs (n := n) (ι := ι) P T := by
  simp [ineqs]
theorem normR_mem : normR P.R ∈ ineqs (n := n) (ι := ι) P T := by
  simp [ineqs]
theorem gL_mem : gL P.L ∈ ineqs (n := n) (ι := ι) P T := by
  simp [ineqs]
theorem topK_mem : topK P.psiB P.k ∈ ineqs (n := n) (ι := ι) P T := by
  simp [ineqs]
theorem sub_mem (j : Fin d) : sV j - muT j ∈ ineqs (n := n) (ι := ι) P T := by
  simp only [ineqs, Set.mem_union, Set.mem_range]; tauto
theorem add_mem (j : Fin d) : sV j + muT j ∈ ineqs (n := n) (ι := ι) P T := by
  simp only [ineqs, Set.mem_union, Set.mem_range]; tauto
theorem yT_mem (j : Fin d) :
    yT j - (muT j - meanD j) ^ 2 ∈ ineqs (n := n) (ι := ι) P T := by
  simp only [ineqs, Set.mem_union, Set.mem_range]; tauto
theorem tV_mem (j : Fin d) : tV j ∈ ineqs (n := n) (ι := ι) P T := by
  simp only [ineqs, Set.mem_union, Set.mem_range]; tauto
theorem tyl_mem (j : Fin d) : tV j - yT j + lamV ∈ ineqs (n := n) (ι := ι) P T := by
  simp only [ineqs, Set.mem_union, Set.mem_range]; tauto

end Members

theorem totalDegree_X_le {σ : Type*} (v : σ) : (MvPolynomial.X v : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  simp

omit [Fintype ι] in
theorem totalDegree_sketchP_le (i : Fin m) :
    (sketchP (n := n) (ι := ι) P.A i).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_le _

/-- **The sketch norm**: `‖A Ẽ[μ̃]‖² ≤ 4R² + a ‖4R² - ‖Aμ̃‖²‖`. -/
theorem sketch_norm_sq_le (hE : E.ApproxSatisfies (sys P eqs X T) a) :
    ∑ i, (∑ j, P.A i j * meanT E j) ^ 2 ≤ 4 * P.R ^ 2 + a * coeffNorm (normA (n := n) (ι := ι) P.R P.A) := by
  have hdeg : (normA (n := n) (ι := ι) P.R P.A).totalDegree ≤ 8 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).le.trans (by norm_num)) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_sketchP_le (n := n) (ι := ι) (P := P) i
    omega
  have h1 := apply_ineq_ge hE normA_mem hdeg
  have hmean : ∀ i, ∑ j, P.A i j * meanT E j = E (sketchP (n := n) (ι := ι) P.A i) := fun i => by
    simp [sketchP, meanT, map_sum, PseudoExpectation.map_C_mul]
  have h2 : ∀ i, E (sketchP (n := n) (ι := ι) P.A i) ^ 2 ≤ E (sketchP P.A i ^ 2) := fun i =>
    sq_apply_le E ((totalDegree_sketchP_le i).trans (by norm_num))
  have h3 : E (normA (n := n) (ι := ι) P.R P.A) = 4 * P.R ^ 2 - ∑ i, E (sketchP P.A i ^ 2) := by
    rw [normA, map_sub, map_sum]
    congr 1
    rw [show (C (4 * P.R ^ 2) : MvPolynomial (DVar n d ι) ℝ) = C (4 * P.R ^ 2) * 1 by ring,
      PseudoExpectation.map_C_mul, PseudoExpectation.map_one, mul_one]
  simp only [hmean]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  linarith

/-- **The Euclidean norm**: `‖Ẽ[μ̃]‖² ≤ R² + a ‖R² - ‖μ̃‖²‖`. -/
theorem mean_norm_sq_le (hE : E.ApproxSatisfies (sys P eqs X T) a) :
    ∑ j, meanT E j ^ 2 ≤ P.R ^ 2 + a * coeffNorm (normR (n := n) (d := d) (ι := ι) P.R) := by
  have hdeg : (normR (n := n) (d := d) (ι := ι) P.R).totalDegree ≤ 8 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).le.trans (by norm_num)) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_X_le (σ := DVar n d ι) (Sum.inr (Sum.inl (0, j)))
    simp only [muT, cand]; omega
  have h1 := apply_ineq_ge hE normR_mem hdeg
  have h2 : ∀ j, meanT E j ^ 2 ≤ E (muT (n := n) (ι := ι) j ^ 2) := fun j =>
    sq_apply_le E (by simp [muT, cand])
  have h3 : E (normR (n := n) (d := d) (ι := ι) P.R) = P.R ^ 2 - ∑ j, E (muT j ^ 2) := by
    rw [normR, map_sub, map_sum]
    congr 1
    rw [show (C (P.R ^ 2) : MvPolynomial (DVar n d ι) ℝ) = C (P.R ^ 2) * 1 by ring,
      PseudoExpectation.map_C_mul, PseudoExpectation.map_one, mul_one]
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
  linarith

/-- **The `ℓ₁` norm**: `∑ⱼ |Ẽ[μ̃ⱼ]| ≤ L + a (‖L - ∑ s‖ + ∑ⱼ max ‖sⱼ - μ̃ⱼ‖ ‖sⱼ + μ̃ⱼ‖)`. -/
theorem mean_l1_le (hE : E.ApproxSatisfies (sys P eqs X T) a) (ha : 0 ≤ a) :
    ∑ j, |meanT E j| ≤ P.L + a * (coeffNorm (gL (n := n) (d := d) (ι := ι) P.L) +
      ∑ j, (coeffNorm (sV j - muT j : MvPolynomial (DVar n d ι) ℝ) +
        coeffNorm (sV j + muT j : MvPolynomial (DVar n d ι) ℝ))) := by
  have hdeg1 : ∀ j : Fin d, (sV (n := n) (ι := ι) j - muT j).totalDegree ≤ 8 := fun j =>
    (totalDegree_sub _ _).trans (max_le (by simp [sV, cand]) (by simp [muT, cand]))
  have hdeg2 : ∀ j : Fin d, (sV (n := n) (ι := ι) j + muT j).totalDegree ≤ 8 := fun j =>
    (totalDegree_add _ _).trans (max_le (by simp [sV, cand]) (by simp [muT, cand]))
  have hdegL : (gL (n := n) (d := d) (ι := ι) P.L).totalDegree ≤ 8 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).le.trans (by norm_num)) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    simp [sV, cand]
  have hj : ∀ j, |meanT E j| ≤ E (sV (n := n) (ι := ι) j) +
      a * (coeffNorm (sV j - muT j : MvPolynomial (DVar n d ι) ℝ) +
        coeffNorm (sV j + muT j : MvPolynomial (DVar n d ι) ℝ)) := by
    intro j
    have h1 := apply_ineq_ge hE (sub_mem j) (hdeg1 j)
    have h2 := apply_ineq_ge hE (add_mem j) (hdeg2 j)
    rw [map_sub] at h1
    rw [map_add] at h2
    have hn1 := coeffNorm_nonneg (sV (n := n) (ι := ι) j - muT j)
    have hn2 := coeffNorm_nonneg (sV (n := n) (ι := ι) j + muT j)
    simp only [meanT]
    rw [abs_le]; constructor <;> nlinarith
  have hL := apply_ineq_ge hE gL_mem hdegL
  have hLe : E (gL (n := n) (d := d) (ι := ι) P.L) = P.L - ∑ j, E (sV j) := by
    rw [gL, map_sub, map_sum]
    congr 1
    rw [show (C P.L : MvPolynomial (DVar n d ι) ℝ) = C P.L * 1 by ring,
      PseudoExpectation.map_C_mul, PseudoExpectation.map_one, mul_one]
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  rw [mul_add]
  linarith

/-- The slack of the top-`k` bound: the norms of the constraints it uses. -/
def topkSlack (P : Params d m) : ℝ :=
  coeffNorm (topK (n := n) (d := d) (ι := ι) P.psiB P.k) +
    ∑ j : Fin d, (coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ))

omit [Fintype ι] in
theorem totalDegree_muT_sub_meanD_le (j : Fin d) :
    (muT j - meanD j : MvPolynomial (DVar n d ι) ℝ).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le (by simp [muT, cand]) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  simp [yD]

/-- **The top-`k` bound** (`DEFICIT.md` §5.2, item 3): for `|S| = k`,
`∑_{j∈S} (Ẽ[μ̃ⱼ] - Ẽ[μⱼ])² ≤ ψ̄² + a · topkSlack`. -/
theorem topk_bound (hE : E.ApproxSatisfies (sys P eqs X T) a) (ha : 0 ≤ a)
    (S : Finset (Fin d)) (hS : S.card = P.k) :
    ∑ j ∈ S, (meanT E j - E (meanD j)) ^ 2 ≤ P.psiB ^ 2 + a * topkSlack (n := n) (ι := ι) P := by
  classical
  have hdq : ∀ j : Fin d,
      (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ).totalDegree ≤ 8 := fun j => by
    refine (totalDegree_sub _ _).trans (max_le (by simp [yT, cand]) ?_)
    refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_muT_sub_meanD_le (n := n) (ι := ι) j
    omega
  have hdr : ∀ j : Fin d, (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ).totalDegree ≤ 8 :=
    fun j => (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans
      (max_le (by simp [tV, cand]) (by simp [yT, cand]))) (by simp [lamV]))
  have hdt : ∀ j : Fin d, (tV j : MvPolynomial (DVar n d ι) ℝ).totalDegree ≤ 8 :=
    fun j => by simp [tV, cand]
  have hdk : (topK (n := n) (d := d) (ι := ι) P.psiB P.k).totalDegree ≤ 8 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_C _).le.trans (by norm_num)) ?_)) ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; simp [lamV])
    · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => by simp [tV, cand])
  -- per-coordinate facts
  have hq : ∀ j, (meanT E j - E (meanD j)) ^ 2 ≤ E (yT j) +
      a * coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ) := fun j => by
    have h1 := apply_ineq_ge hE (yT_mem j) (hdq j)
    have h2 := sq_apply_le E ((totalDegree_muT_sub_meanD_le (n := n) (ι := ι) j).trans
      (by norm_num))
    rw [map_sub] at h1
    rw [map_sub] at h2
    simp only [meanT]
    linarith
  have hr : ∀ j, E (yT j) ≤ E (tV j) + E lamV +
      a * coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) := fun j => by
    have h1 := apply_ineq_ge hE (tyl_mem j) (hdr j)
    rw [map_add, map_sub] at h1
    linarith
  have ht : ∀ j, -(a * coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ)) ≤ E (tV j) := fun j =>
    apply_ineq_ge hE (tV_mem j) (hdt j)
  have hk := apply_ineq_ge hE topK_mem hdk
  have hkE : E (topK (n := n) (d := d) (ι := ι) P.psiB P.k) =
      P.psiB ^ 2 - P.k * E lamV - ∑ j, E (tV j) := by
    rw [topK, map_sub, map_sub, map_sum, PseudoExpectation.map_C_mul]
    congr 2
    rw [show (C (P.psiB ^ 2) : MvPolynomial (DVar n d ι) ℝ) = C (P.psiB ^ 2) * 1 by ring,
      PseudoExpectation.map_C_mul, PseudoExpectation.map_one, mul_one]
  -- sums
  have s1 : ∑ j ∈ S, (meanT E j - E (meanD j)) ^ 2 ≤ ∑ j ∈ S, (E (tV j) + E lamV) +
      a * ∑ j ∈ S, (coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) +
        coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hq j, hr j]
  have s2 : ∑ j ∈ S, (E (tV j) + E lamV) = ∑ j ∈ S, E (tV j) + P.k * E lamV := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hS, nsmul_eq_mul]
  have s3 : ∑ j ∈ S, E (tV j) ≤ ∑ j, E (tV j) +
      a * ∑ j, coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ) := by
    rw [← Finset.sum_add_sum_compl S (fun j => E (tV j)),
      ← Finset.sum_add_sum_compl S (fun j => coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ))]
    have h1 : ∀ j ∈ Sᶜ, -(a * coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ)) ≤ E (tV j) :=
      fun j _ => ht j
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h2
    have h3 : 0 ≤ a * ∑ j ∈ S, coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ) :=
      mul_nonneg ha (Finset.sum_nonneg fun j _ => coeffNorm_nonneg _)
    nlinarith
  have s4 : ∑ j ∈ S, (coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ)) ≤
      ∑ j, (coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) +
        coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun j _ _ => add_nonneg (coeffNorm_nonneg _) (coeffNorm_nonneg _)
  have hslack : topkSlack (n := n) (ι := ι) P =
      coeffNorm (topK (n := n) (d := d) (ι := ι) P.psiB P.k) +
        ∑ j, coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ) +
        ∑ j, (coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) +
          coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ)) := by
    simp only [topkSlack, Finset.sum_add_distrib]; ring
  rw [hslack]
  have := mul_le_mul_of_nonneg_left s4 ha
  nlinarith

/-- **The top-`k` bound for every set of at most `k` coordinates** (`k ≤ d`). -/
theorem topk_bound_le (hE : E.ApproxSatisfies (sys P eqs X T) a) (ha : 0 ≤ a) (hkd : P.k ≤ d)
    (S : Finset (Fin d)) (hS : S.card ≤ P.k) :
    ∑ j ∈ S, (meanT E j - E (meanD j)) ^ 2 ≤ P.psiB ^ 2 + a * topkSlack (n := n) (ι := ι) P := by
  obtain ⟨S', hSS', hcard⟩ := Finset.exists_superset_card_eq hS (by simpa using hkd)
  refine le_trans ?_ (topk_bound hE ha S' hcard)
  exact Finset.sum_le_sum_of_subset_of_nonneg hSS' fun _ _ _ => sq_nonneg _

end SparseMean.Deficit
