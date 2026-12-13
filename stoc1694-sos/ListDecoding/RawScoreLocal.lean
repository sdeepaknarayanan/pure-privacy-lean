module

public import ListDecoding.RawScoreSystem

/-!
# Local rows of the executable certificate as semantic selection constraints
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Matrix Finset

namespace ListDecoding

theorem CertificateFeasibleAt.localAt {q : ℕ} {p : CertificateProgramParams}
    {X : ℕ → ℕ → ℚ} {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T θ y)
    {s : ℚ} {g : RawPoly} {f : SelectionPoly p.layout.records p.layout.Auxiliary}
    (hg : p.localBlock s g ∈ certificateBlocks p X Z k T θ)
    (hf : g.toPoly p.layout.size = rename p.layout.selectionEquiv f) :
    LocalCertificate (rawCertificateEvaluation p y) p.degree f (s : ℝ) := by
  have hPSD := h (p.localBlock s g) hg
  have hrow (v : Fin (testDimension p.layout.size p.degree g) → ℝ) :
      -(0 * ∑ j, v j ^ 2) ≤
      v ⬝ᵥ ((evalAffineBlock (localizingProgram p.layout.size p.degree g s) y) *ᵥ v) := by
    rw [zero_mul, neg_zero]
    exact hPSD.dotProduct_mulVec_nonneg v
  have hc := localizingProgram_lower g s 0 y hrow
  rw [add_zero, hf] at hc
  exact hc.relabel p.layout.selectionEquiv (normalizedMomentMap p.layout.size p.degree y)

theorem CertificateFeasibleAt.weightRows {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T θ y) (i : Fin p.layout.records) :
    let L := rawCertificateEvaluation p y
    let s : ℝ := ((p.nu * T : ℚ) : ℝ)
    LocalCertificate L p.degree (MvPolynomial.X (.inl i)) s ∧
      LocalCertificate L p.degree (1 - MvPolynomial.X (.inl i)) s := by
  let a := p.layout
  let w := RawCertificate.indeterminate a.size i.val
  have hw : w.toPoly a.size = rename a.selectionEquiv (MvPolynomial.X (Sum.inl i)) := by
    rw [rename_X, a.selectionEquiv_weight]
    exact RawCertificate.toPoly_indeterminate ⟨i.val, a.weight_lt_size i.isLt⟩
  have hm (g : RawPoly) (hg : g ∈ RawCertificate.weightInequalities a) :
      p.localBlock (p.nu * T) g ∈ certificateBlocks p X Z k T θ := by
    simp only [certificateBlocks, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨g, Or.inl hg, rfl⟩))
  refine ⟨h.localAt (hm w ?_) hw, h.localAt (hm (RawCertificate.sub
    (RawCertificate.constant a.size 1) w) ?_) ?_⟩
  · unfold RawCertificate.weightInequalities
    exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, by simp [w]⟩
  · unfold RawCertificate.weightInequalities
    exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, by simp [w]⟩
  · rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant, hw, map_sub, map_one]
    norm_num
    rfl

theorem CertificateFeasibleAt.equationAt {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T θ y)
    {g : RawPoly} {f : SelectionPoly p.layout.records p.layout.Auxiliary}
    (hg : g ∈ RawCertificate.booleanEquations p.layout ++ RawCertificate.agreementEquations p.layout X ++
      RawCertificate.momentEquations p.layout p.inliers p.momentUpper p.momentGramScale ++
      RawCertificate.covarianceEquations p.layout p.inliers p.covarianceUpper)
    (hf : g.toPoly p.layout.size = rename p.layout.selectionEquiv f) :
    EqualityCertificate (rawCertificateEvaluation p y) p.degree f ((p.nu * T : ℚ) : ℝ) := by
  refine ⟨h.localAt ?_ hf, h.localAt (g := RawCertificate.scale (-1) g) ?_ ?_⟩
  · simp only [certificateBlocks, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨g, by simpa only [List.mem_append] using hg, by simp⟩)
  · simp only [certificateBlocks, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨g, by simpa only [List.mem_append] using hg, by simp⟩)
  · rw [RawCertificate.toPoly_scale, hf, map_neg]
    norm_num

theorem CertificateFeasibleAt.booleanRow {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T θ y) (i : Fin p.layout.records) :
    EqualityCertificate (rawCertificateEvaluation p y) p.degree
      (MvPolynomial.X (.inl i) ^ 2 - MvPolynomial.X (.inl i)) ((p.nu * T : ℚ) : ℝ) := by
  let a := p.layout
  let w := RawCertificate.indeterminate a.size i.val
  let g := RawCertificate.sub (RawCertificate.pow a.size w 2) w
  apply h.equationAt (g := g)
  · have hg : g ∈ RawCertificate.booleanEquations a := by
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl hg))
  · have hw : w.toPoly a.size = rename a.selectionEquiv (MvPolynomial.X (Sum.inl i)) := by
      rw [rename_X, a.selectionEquiv_weight]
      exact RawCertificate.toPoly_indeterminate ⟨i.val, a.weight_lt_size i.isLt⟩
    change (RawCertificate.sub (RawCertificate.pow a.size w 2) w).toPoly a.size = _
    rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_pow, hw, map_sub, map_pow]

theorem CertificateFeasibleAt.agreementRow {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T θ y) (i : Fin p.layout.records)
    (j : Fin p.layout.dimension) :
    EqualityCertificate (rawCertificateEvaluation p y) p.degree
      (ListDecoding.agreementRow p.layout.latentAux (fun i j => X i j) i j)
      ((p.nu * T : ℚ) : ℝ) := by
  let a := p.layout
  let g := RawCertificate.mul a.size (RawCertificate.indeterminate a.size i.val)
    (RawCertificate.sub (RawCertificate.constant a.size (X i j))
      (RawCertificate.indeterminate a.size (a.y i j)))
  apply h.equationAt (g := g) _ (RawCertificate.agreement_toPoly a X i j)
  have hg : g ∈ RawCertificate.agreementEquations a X :=
    List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr
      ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩⟩
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr hg))

theorem CertificateFeasibleAt.auxiliaryRows {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T θ y) :
    (∀ f ∈ (rawCertificateSystem p Z).ineq, LocalCertificate (rawCertificateEvaluation p y) p.degree
      (rename Sum.inr f) ((p.nu * T : ℚ) : ℝ)) ∧
    (∀ f ∈ (rawCertificateSystem p Z).eqs, EqualityCertificate (rawCertificateEvaluation p y) p.degree
      (rename Sum.inr f) ((p.nu * T : ℚ) : ℝ)) := by
  let a := p.layout
  constructor
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    have hw : RawCertificate.AvoidPrefix a.records g := by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact RawCertificate.avoidPrefix_meanRadius a p.R
      · obtain rfl := List.mem_singleton.mp hg
        exact RawCertificate.avoidPrefix_gramRadius a
    apply h.localAt _ (a.rename_auxiliary hw).symm
    simp only [certificateBlocks, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨g, Or.inr hg, rfl⟩))
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    have hw : RawCertificate.AvoidPrefix a.records g := by
      rcases List.mem_append.mp hg with hm | hc
      · exact RawCertificate.avoidPrefix_momentEquation a _ _ _ hm
      · exact RawCertificate.avoidPrefix_covarianceEquation a _ _ hc
    apply h.equationAt _ (a.rename_auxiliary hw).symm
    simp only [List.mem_append] at hg ⊢
    rcases hg with hm | hc
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hc

theorem CertificateFeasibleAt.cardinalRows {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T θ y) :
    let L := rawCertificateEvaluation p y
    let s : ℝ := (((1 + p.inliers - k) * (p.nu * T) : ℚ) : ℝ)
    LocalCertificate L p.degree (selectionSum p.layout.records p.layout.Auxiliary - C (k : ℝ)) s ∧
      LocalCertificate L p.degree (C (p.inliers : ℝ) - selectionSum p.layout.records p.layout.Auxiliary) s := by
  let a := p.layout
  let s := (1 + p.inliers - k) * (p.nu * T)
  let lo := RawCertificate.sub (RawCertificate.weightSum a) (RawCertificate.constant a.size k)
  let hi := RawCertificate.sub (RawCertificate.constant a.size p.inliers) (RawCertificate.weightSum a)
  refine ⟨h.localAt (g := lo) ?_ ?_, h.localAt (g := hi) ?_ ?_⟩
  · simp [certificateBlocks, lo, a, s]
  · change (RawCertificate.sub (RawCertificate.weightSum a) (RawCertificate.constant a.size k)).toPoly a.size = _
    rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant, RawCertificate.weightSum_toPoly,
      map_sub, rename_C]
  · simp [certificateBlocks, hi, a, s]
  · change (RawCertificate.sub (RawCertificate.constant a.size p.inliers) (RawCertificate.weightSum a)).toPoly a.size = _
    rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant, RawCertificate.weightSum_toPoly,
      map_sub, rename_C]

theorem CertificateFeasibleAt.positiveRow {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T θ y) :
    LocalCertificate (rawCertificateEvaluation p y) p.degree 1 ((p.nu * T : ℚ) : ℝ) := by
  apply h.localAt (g := RawCertificate.constant p.layout.size 1)
  · simp [certificateBlocks]
  · rw [RawCertificate.toPoly_constant, map_one]
    norm_num

end ListDecoding
