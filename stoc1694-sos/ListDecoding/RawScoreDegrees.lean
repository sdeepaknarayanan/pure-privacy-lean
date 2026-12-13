module

public import ListDecoding.DecoderRawMoment
public import ListDecoding.CertificateProgram

/-!
# Degree bounds for the rows evaluated by the score search
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Finset

namespace ListDecoding.RawCertificate

theorem totalDegree_indeterminate_le (n i : ℕ) :
    ((indeterminate n i).toPoly n).totalDegree ≤ 1 := by
  by_cases h : i < n
  · rw [toPoly_indeterminate (⟨i, h⟩ : Fin n)]
    simp
  · have he : (List.range n).map (fun j => if j = i then 1 else 0) = List.replicate n 0 := by
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        have hj' : j < n := by simpa using hj'
        simp [show j ≠ i by omega]
    unfold indeterminate
    rw [he]
    change ((constant n 1).toPoly n).totalDegree ≤ 1
    rw [toPoly_constant, totalDegree_C]
    decide

private theorem scoreFlatMap_degree {A : Type*} {n D : ℕ} (l : List A) (f : A → RawPoly)
    (h : ∀ i ∈ l, ((f i).toPoly n).totalDegree ≤ D) :
    (RawPoly.toPoly n (l.flatMap f)).totalDegree ≤ D := by
  rw [MaxCut.toPoly_flatMap]
  induction l with
  | nil => simp
  | cons i tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

private theorem scoreSub_degree {n D : ℕ} (f g : RawPoly) (hf : (f.toPoly n).totalDegree ≤ D)
    (hg : (g.toPoly n).totalDegree ≤ D) :
    ((RawCertificate.sub f g).toPoly n).totalDegree ≤ D := by
  rw [toPoly_sub]
  exact (totalDegree_sub _ _).trans (max_le hf hg)

private theorem scoreScale_degree {n D : ℕ} (c : ℚ) (g : RawPoly) (hg : (g.toPoly n).totalDegree ≤ D) :
    ((RawCertificate.scale c g).toPoly n).totalDegree ≤ D := by
  rw [toPoly_scale]
  exact (totalDegree_mul _ _).trans (by simpa using hg)

private theorem scoreMul_degree {n D E : ℕ} (f g : RawPoly) (hf : (f.toPoly n).totalDegree ≤ D)
    (hg : (g.toPoly n).totalDegree ≤ E) :
    ((RawCertificate.mul n f g).toPoly n).totalDegree ≤ D + E := by
  rw [toPoly_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hf hg)

private theorem scoreSq_degree (n i : ℕ) :
    ((RawCertificate.pow n (indeterminate n i) 2).toPoly n).totalDegree ≤ 2 := by
  rw [toPoly_pow]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_right 2 (totalDegree_indeterminate_le n i))

theorem weightSum_degree (a : Layout) : ((weightSum a).toPoly a.size).totalDegree ≤ 1 :=
  scoreFlatMap_degree _ _ fun i _ => totalDegree_indeterminate_le a.size i

theorem weightInequality_degree (a : Layout) (g : RawPoly) (hg : g ∈ weightInequalities a) :
    (g.toPoly a.size).totalDegree ≤ 1 := by
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact totalDegree_indeterminate_le _ _
  · exact scoreSub_degree _ _ (by simp [toPoly_constant]) (totalDegree_indeterminate_le _ _)

theorem booleanEquation_degree (a : Layout) (g : RawPoly) (hg : g ∈ booleanEquations a) :
    (g.toPoly a.size).totalDegree ≤ 2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  exact scoreSub_degree _ _ (scoreSq_degree _ _) ((totalDegree_indeterminate_le _ _).trans (by decide))

theorem agreementEquation_degree (a : Layout) (X : ℕ → ℕ → ℚ) (g : RawPoly)
    (hg : g ∈ agreementEquations a X) :
    (g.toPoly a.size).totalDegree ≤ 2 := by
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact scoreMul_degree _ _ (totalDegree_indeterminate_le _ _)
    (scoreSub_degree _ _ (by simp [toPoly_constant]) (totalDegree_indeterminate_le _ _))

theorem meanRadius_degree (a : Layout) (R : ℚ) :
    ((meanRadius a R).toPoly a.size).totalDegree ≤ 2 := by
  unfold meanRadius
  exact scoreSub_degree _ _ (by rw [toPoly_constant, totalDegree_C]; decide)
    (scoreFlatMap_degree _ _ fun j _ => scoreSq_degree _ _)

theorem gramRadius_degree (a : Layout) : ((gramRadius a).toPoly a.size).totalDegree ≤ 2 := by
  unfold gramRadius
  exact scoreSub_degree _ _ (by simp [toPoly_constant])
    (scoreFlatMap_degree _ _ fun j _ => scoreSq_degree _ _)

theorem covarianceEquation_degree (a : Layout) (m bound : ℚ) (g : RawPoly)
    (hg : g ∈ covarianceEquations a m bound) : (g.toPoly a.size).totalDegree ≤ 2 := by
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  apply scoreSub_degree
  · apply scoreSub_degree
    · simp [toPoly_constant]
    · apply scoreScale_degree
      apply scoreFlatMap_degree
      intro k _
      have hd (l : ℕ) : ((deviation a a.size k l).toPoly a.size).totalDegree ≤ 1 :=
        scoreSub_degree _ _ (totalDegree_indeterminate_le _ _) (totalDegree_indeterminate_le _ _)
      exact scoreMul_degree _ _ (hd i) (hd j)
  · apply scoreFlatMap_degree
    intro k _
    exact scoreMul_degree _ _ (totalDegree_indeterminate_le _ _) (totalDegree_indeterminate_le _ _)

theorem rawSketch_degree {q : ℕ} (a : Layout) (Z : Fin q → ℕ → ℕ → ℚ) (i : Fin q) :
    ((rawSketch a Z i).toPoly a.size).totalDegree ≤ 2 := by
  unfold rawSketch
  apply scoreFlatMap_degree
  intro j _
  apply scoreFlatMap_degree
  intro k _
  exact scoreScale_degree _ _ (scoreMul_degree _ _
    (totalDegree_indeterminate_le _ _) (totalDegree_indeterminate_le _ _))

end ListDecoding.RawCertificate
