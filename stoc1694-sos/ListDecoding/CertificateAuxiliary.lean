module

public import ListDecoding.DecoderRawMoment
public import ListDecoding.CertificateProgram

/-!
# Auxiliary raw rows depend only on the latent variables
-/

@[expose] public section

open SoS.Solver MvPolynomial

namespace ListDecoding.RawCertificate

def AvoidPrefix (m : ℕ) (p : RawPoly) : Prop :=
  ∀ t ∈ p, ∀ j < m, t.1.getD j 0 = 0

theorem avoidPrefix_constant (m n : ℕ) (c : ℚ) : AvoidPrefix m (constant n c) := by
  intro t ht j hj
  obtain rfl := List.mem_singleton.mp ht
  simp

theorem avoidPrefix_indeterminate {m n i : ℕ} (h : m ≤ i) :
    AvoidPrefix m (indeterminate n i) := by
  intro t ht j hj
  obtain rfl := List.mem_singleton.mp ht
  have hj' : j ≠ i := by omega
  by_cases hn : j < n
  · simp [List.getD_eq_getElem?_getD, hn, hj']
  · simp [List.getD_eq_getElem?_getD, hn]

theorem AvoidPrefix.scale {m : ℕ} {p : RawPoly} (hp : AvoidPrefix m p) (c : ℚ) :
    AvoidPrefix m (scale c p) := by
  intro t ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  exact hp v hv

theorem AvoidPrefix.sub {m : ℕ} {p q : RawPoly} (hp : AvoidPrefix m p) (hq : AvoidPrefix m q) :
    AvoidPrefix m (sub p q) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hp t ht
  · exact (hq.scale _) t ht

private theorem getD_addE_of_lt {n j : ℕ} (hj : j < n) (x y : List ℕ) :
    (SoS.Solver.Poly.addE n x y).getD j 0 = x.getD j 0 + y.getD j 0 := by
  simp [SoS.Solver.Poly.addE, List.getD_eq_getElem?_getD, hj]

theorem AvoidPrefix.mul {m n : ℕ} {p q : RawPoly} (h : m ≤ n)
    (hp : AvoidPrefix m p) (hq : AvoidPrefix m q) : AvoidPrefix m (mul n p q) := by
  intro t ht j hj
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  rw [getD_addE_of_lt (hj.trans_le h), hp u hu j hj, hq v hv j hj, add_zero]

theorem AvoidPrefix.pow {m n : ℕ} {p : RawPoly} (h : m ≤ n)
    (hp : AvoidPrefix m p) (t : ℕ) : AvoidPrefix m (pow n p t) := by
  induction t with
  | zero => exact avoidPrefix_constant _ _ _
  | succ t ih => exact hp.mul h ih

theorem AvoidPrefix.flatMap {m : ℕ} {I : Type} (indices : List I) (terms : I → RawPoly)
    (h : ∀ i ∈ indices, AvoidPrefix m (terms i)) : AvoidPrefix m (indices.flatMap terms) := by
  intro t ht
  obtain ⟨i, hi, ht'⟩ := List.mem_flatMap.mp ht
  exact h i hi t ht'

private theorem records_le_extendedSize (a : Layout) : a.records ≤ a.extendedSize := by
  unfold Layout.extendedSize Layout.size Layout.covarianceStart Layout.gramStart Layout.mean
  omega

private theorem records_le_size_aux (a : Layout) : a.records ≤ a.size := by
  unfold Layout.size Layout.covarianceStart Layout.gramStart Layout.mean
  omega

theorem avoidPrefix_deviation (a : Layout) (size i j : ℕ) : AvoidPrefix a.records (deviation a size i j) :=
  (avoidPrefix_indeterminate (by unfold Layout.y; omega)).sub
    (avoidPrefix_indeterminate (by unfold Layout.mean; omega))

theorem avoidPrefix_directionAt (a : Layout) (i : ℕ) : AvoidPrefix a.records (directionAt a i) := by
  apply AvoidPrefix.flatMap
  intro j _
  exact (avoidPrefix_deviation a _ i j).mul (records_le_extendedSize a)
    (avoidPrefix_indeterminate (by linarith [records_le_size_aux a]))

theorem avoidPrefix_normPower (a : Layout) : AvoidPrefix a.records (directionNormPower a) := by
  unfold directionNormPower
  apply AvoidPrefix.pow (records_le_extendedSize a)
  apply AvoidPrefix.flatMap
  intro j _
  apply AvoidPrefix.pow (records_le_extendedSize a)
  apply avoidPrefix_indeterminate
  exact (records_le_size_aux a).trans (Nat.le_add_right _ _)

theorem avoidPrefix_gramPolynomial (a : Layout) : AvoidPrefix a.records (gramPolynomial a) := by
  unfold gramPolynomial
  apply AvoidPrefix.flatMap
  intro i _
  apply AvoidPrefix.flatMap
  intro j _
  apply AvoidPrefix.flatMap
  intro k _
  let g := mul a.extendedSize (indeterminate a.extendedSize (a.gram i k))
      (indeterminate a.extendedSize (a.gram j k))
  have hg : AvoidPrefix a.records g := (avoidPrefix_indeterminate (by
      unfold Layout.gram Layout.gramStart Layout.mean; omega)).mul (records_le_extendedSize a)
    (avoidPrefix_indeterminate (by unfold Layout.gram Layout.gramStart Layout.mean; omega))
  intro t ht j hj
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  rw [getD_addE_of_lt (hj.trans_le (records_le_extendedSize a))]
  have hjs : j < a.size := hj.trans_le (records_le_size_aux a)
  rw [List.getD_append _ _ _ _ (by simpa only [List.length_replicate] using hjs),
    hg v hv j hj]
  simp

theorem AvoidPrefix.directionCoefficient {a : Layout} {p : RawPoly} (hp : AvoidPrefix a.records p)
    (e : List ℕ) : AvoidPrefix a.records (directionCoefficient a e p) := by
  intro t ht j hj
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  have hj' : j < a.size := hj.trans_le (records_le_size_aux a)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ite_true]
  simpa [List.getD_eq_getElem?_getD] using hp v (List.mem_filter.mp hv).1 j hj

theorem avoidPrefix_momentEquation (a : Layout) (inliers bound gramScale : ℚ) {g : RawPoly}
    (h : g ∈ momentEquations a inliers bound gramScale) : AvoidPrefix a.records g := by
  unfold momentEquations at h
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
  apply AvoidPrefix.directionCoefficient
  apply AvoidPrefix.sub
  · apply AvoidPrefix.sub
    · exact (avoidPrefix_normPower a).scale _
    · apply AvoidPrefix.scale
      exact AvoidPrefix.flatMap _ _ (fun i _ => (avoidPrefix_directionAt a i).pow
        (records_le_extendedSize a) a.order)
  · exact (avoidPrefix_gramPolynomial a).scale _

theorem avoidPrefix_meanRadius (a : Layout) (R : ℚ) :
    AvoidPrefix a.records (meanRadius a R) := by
  unfold meanRadius
  apply AvoidPrefix.sub (avoidPrefix_constant _ _ _)
  apply AvoidPrefix.flatMap
  intro j _
  apply AvoidPrefix.pow (records_le_size_aux a)
  exact avoidPrefix_indeterminate (by unfold Layout.mean; omega)

theorem avoidPrefix_gramRadius (a : Layout) : AvoidPrefix a.records (gramRadius a) := by
  unfold gramRadius
  apply AvoidPrefix.sub (avoidPrefix_constant _ _ _)
  apply AvoidPrefix.flatMap
  intro j _
  apply AvoidPrefix.pow (records_le_size_aux a)
  exact avoidPrefix_indeterminate (by unfold Layout.gramStart Layout.mean; omega)

theorem avoidPrefix_covarianceEquation (a : Layout) (inliers bound : ℚ) {g : RawPoly}
    (h : g ∈ covarianceEquations a inliers bound) : AvoidPrefix a.records g := by
  unfold covarianceEquations at h
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  apply AvoidPrefix.sub
  · apply AvoidPrefix.sub (avoidPrefix_constant _ _ _)
    apply AvoidPrefix.scale
    apply AvoidPrefix.flatMap
    intro k _
    exact (avoidPrefix_deviation a _ k i).mul (records_le_size_aux a) (avoidPrefix_deviation a _ k j)
  · apply AvoidPrefix.flatMap
    intro k _
    have hcov (i : ℕ) : a.records ≤ a.covariance i k := by
      unfold Layout.covariance Layout.covarianceStart Layout.gramStart Layout.mean
      omega
    exact (avoidPrefix_indeterminate (hcov i)).mul (records_le_size_aux a)
      (avoidPrefix_indeterminate (hcov j))

theorem avoidPrefix_rawSketch {q : ℕ} (a : Layout) (Z : Fin q → ℕ → ℕ → ℚ) (i : Fin q) :
    AvoidPrefix a.records (rawSketch a Z i) := by
  unfold rawSketch
  apply AvoidPrefix.flatMap
  intro j _
  apply AvoidPrefix.flatMap
  intro k _
  apply AvoidPrefix.scale
  exact (avoidPrefix_indeterminate (by unfold Layout.mean; omega)).mul (records_le_size_aux a)
    (avoidPrefix_indeterminate (by unfold Layout.mean; omega))

/-- Setting a prefix of variables to zero fixes all rows whose monomials avoid the prefix. -/
theorem AvoidPrefix.toPoly_aeval {m n : ℕ} {p : RawPoly} (h : AvoidPrefix m p) :
    aeval (fun j : Fin n => if j.val < m then (0 : MvPolynomial (Fin n) ℝ) else X j) (p.toPoly n) =
      p.toPoly n := by
  induction p with
  | nil => simp [MaxCut.toPoly_nil]
  | cons t p ih =>
    have ht := h t List.mem_cons_self
    have hp := fun v hv => h v (List.mem_cons_of_mem _ hv)
    rw [MaxCut.toPoly_cons, map_add, ih hp]
    congr 1
    rw [MaxCut.toPoly_single, map_mul, map_prod, aeval_C]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [map_pow, aeval_X]
    by_cases hj : j.val < m
    · rw [ht j.val hj]
      simp
    · rw [ite_eq_right hj]

end ListDecoding.RawCertificate
