module

public import ListDecoding.RawScoreSystem
public import ListDecoding.CertificateLocalRows
public import ListDecoding.Recovery

/-! Read an attained score certificate in the concrete raw indices used by A.64. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS SoS.Solver Finset Matrix RawCertificate
open CertificateMomentMatrices Recovery
open scoped BigOperators

noncomputable section

def scoreRawEvaluation (a : Layout) (L : SelectionPoly a.records a.Auxiliary →ₗ[ℝ] ℝ) :
    MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ := L.comp (rename a.selectionEquiv.symm).toLinearMap

theorem scoreRawEvaluation_rename (a : Layout) (L : SelectionPoly a.records a.Auxiliary →ₗ[ℝ] ℝ)
    (f : SelectionPoly a.records a.Auxiliary) : scoreRawEvaluation a L (rename a.selectionEquiv f) = L f := by
  simp only [scoreRawEvaluation, LinearMap.comp_apply, AlgHom.toLinearMap_apply, rename_rename, Equiv.symm_comp_self,
    rename_id, AlgHom.id_apply]

theorem scoreRawEvaluation_weight (a : Layout) (L : SelectionPoly a.records a.Auxiliary →ₗ[ℝ] ℝ)
    (i : Fin a.records) : scoreRawEvaluation a L (scoreWeight a i) = L (X (.inl i)) := by
  rw [scoreWeight_eq_X, scoreWeightIndex, ← a.selectionEquiv_weight, ← rename_X, scoreRawEvaluation_rename]

theorem scoreRawEvaluation_overlap (a : Layout) (L : SelectionPoly a.records a.Auxiliary →ₗ[ℝ] ℝ)
    (I : Finset (Fin a.records)) :
    scoreRawEvaluation a L (∑ i ∈ I, scoreWeight a i) = L (∑ i ∈ I, X (.inl i)) := by
  simp only [map_sum, scoreRawEvaluation_weight]

private theorem utilityRawLocal (a : Layout) {L : SelectionPoly a.records a.Auxiliary →ₗ[ℝ] ℝ}
    {D : ℕ} {g : MvPolynomial (Fin a.size) ℝ} {f : SelectionPoly a.records a.Auxiliary} {s : ℝ}
    (hg : g = rename a.selectionEquiv f) (h : LocalCertificate L D f s) :
    LocalCertificate (scoreRawEvaluation a L) D g s := by
  apply LocalCertificate.relabel a.selectionEquiv.symm
  rw [hg, rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply]
  exact h

private theorem utilityRawEq (a : Layout) {L : SelectionPoly a.records a.Auxiliary →ₗ[ℝ] ℝ}
    {D : ℕ} {g : MvPolynomial (Fin a.size) ℝ} {f : SelectionPoly a.records a.Auxiliary} {s : ℝ}
    (hg : g = rename a.selectionEquiv f) (h : EqualityCertificate L D f s) :
    EqualityCertificate (scoreRawEvaluation a L) D g s :=
  ⟨utilityRawLocal a hg h.1, utilityRawLocal a (by rw [hg, map_neg]) h.2⟩

/-- The exact local rows and their two numerical slack scales. -/
structure UtilityRawRows (p : CertificateProgramParams) (data : ℕ → ℕ → ℚ)
    (level threshold : ℝ) (L : MvPolynomial (Fin p.layout.size) ℝ →ₗ[ℝ] ℝ) : Prop where
  one : L 1 = 1
  positive : LocalCertificate L p.degree 1 ((p.nu : ℝ) * threshold)
  countHigh : LocalCertificate L p.degree (C (p.inliers : ℝ) - ∑ i, scoreWeight p.layout i)
    ((1 + (p.inliers : ℝ) - level) * ((p.nu : ℝ) * threshold))
  countLow : LocalCertificate L p.degree ((∑ i, scoreWeight p.layout i) - C level)
    ((1 + (p.inliers : ℝ) - level) * ((p.nu : ℝ) * threshold))
  select : ∀ i, LocalCertificate L p.degree (scoreWeight p.layout i) ((p.nu : ℝ) * threshold)
  complement : ∀ i, LocalCertificate L p.degree (1 - scoreWeight p.layout i) ((p.nu : ℝ) * threshold)
  boolean : ∀ i, EqualityCertificate L p.degree (scoreWeight p.layout i ^ 2 - scoreWeight p.layout i)
    ((p.nu : ℝ) * threshold)
  moment : ∀ g ∈ momentEquations p.layout p.inliers p.momentUpper p.momentGramScale,
    EqualityCertificate L p.degree (g.toPoly p.layout.size) ((p.nu : ℝ) * threshold)
  agreement : ∀ g ∈ agreementEquations p.layout data,
    EqualityCertificate L p.degree (g.toPoly p.layout.size) ((p.nu : ℝ) * threshold)
  covariance : ∀ g ∈ covarianceEquations p.layout p.inliers p.covarianceUpper,
    EqualityCertificate L p.degree (g.toPoly p.layout.size) ((p.nu : ℝ) * threshold)
  radius : LocalCertificate L p.degree ((meanRadius p.layout p.R).toPoly p.layout.size)
    ((p.nu : ℝ) * threshold)

theorem ScoreCertificate.utilityRawRows {q : ℕ} {p : CertificateProgramParams}
    {Z : Fin q → ℕ → ℕ → ℚ} {data : ℕ → ℕ → ℚ} {level threshold : ℝ} {θ : Vec q}
    {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (h : ScoreCertificate (rawCertificateSystem p Z) (fun i j => data i j) level threshold θ L) :
    UtilityRawRows p data level threshold (scoreRawEvaluation p.layout L) := by
  let a := p.layout
  have hw (i : Fin a.records) : scoreWeight a i = rename a.selectionEquiv (X (.inl i)) := by
    rw [rename_X, a.selectionEquiv_weight]
    rfl
  have hsum : (∑ i, scoreWeight a i) = rename a.selectionEquiv (selectionSum a.records a.Auxiliary) := by
    rw [selectionSum, map_sum]
    exact sum_congr rfl fun i _ => hw i
  refine ⟨by simpa [scoreRawEvaluation] using h.normalization, utilityRawLocal a (map_one _).symm h.positive,
    utilityRawLocal a (by rw [map_sub, rename_C, hsum]; rfl) h.cardinalUpper,
    utilityRawLocal a (by rw [map_sub, rename_C, hsum]) h.cardinalLower,
    fun i => utilityRawLocal a (hw i) (h.weightLower i),
    fun i => utilityRawLocal a (by rw [map_sub, map_one, hw i]) (h.weightUpper i),
    fun i => utilityRawEq a (by rw [map_sub, map_pow, hw i]) (h.boolean i), ?_, ?_, ?_, ?_⟩
  · intro g hg
    have hp := avoidPrefix_momentEquation a p.inliers p.momentUpper p.momentGramScale hg
    apply utilityRawEq a (a.rename_auxiliary hp).symm
    apply h.auxiliaryEq
    exact List.mem_map.mpr ⟨g, List.mem_append_left _ hg, rfl⟩
  · intro g hg
    obtain ⟨i, hi, hgi⟩ := List.mem_flatMap.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hgi
    let ii : Fin a.records := ⟨i, List.mem_range.mp hi⟩
    let jj : Fin a.dimension := ⟨j, List.mem_range.mp hj⟩
    exact utilityRawEq a (agreement_toPoly a data ii jj) (h.agreement ii jj)
  · intro g hg
    have hp := avoidPrefix_covarianceEquation a p.inliers p.covarianceUpper hg
    apply utilityRawEq a (a.rename_auxiliary hp).symm
    apply h.auxiliaryEq
    exact List.mem_map.mpr ⟨g, List.mem_append_right _ hg, rfl⟩
  · apply utilityRawLocal a (a.rename_auxiliary (avoidPrefix_meanRadius a p.R)).symm
    apply h.auxiliaryIneq
    exact List.mem_map.mpr ⟨meanRadius a p.R, List.mem_cons_self, rfl⟩

private theorem utilitySum_range {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Coords.sum_map_getElem]
  exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp

/-- Pad a finite matrix sketch to the natural indices of the raw system. -/
def utilitySketchRows {q d : ℕ} (Z : Fin q → Matrix (Fin d) (Fin d) ℚ) : Fin q → ℕ → ℕ → ℚ :=
  fun l i j => if hi : i < d then if hj : j < d then Z l ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

theorem scoreRawEvaluation_sketch {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → Matrix (Fin p.layout.dimension) (Fin p.layout.dimension) ℚ)
    (L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ) :
    MaxCut.sketch (realSketch Z) (secondMoment (scoreRawEvaluation p.layout L) (scoreMean p.layout)) =
      (rawCertificateSystem p (utilitySketchRows Z)).sketch L := by
  let a := p.layout
  let F := scoreRawEvaluation a L
  ext l
  have he : F ((rawSketch a (utilitySketchRows Z) l).toPoly a.size) =
      (rawCertificateSystem p (utilitySketchRows Z)).sketch L l := by
    change F ((rawSketch a (utilitySketchRows Z) l).toPoly a.size) = L (rename Sum.inr
      (a.forgetSelection ((rawSketch a (utilitySketchRows Z) l).toPoly a.size)))
    exact (congrArg F (a.rename_auxiliary (avoidPrefix_rawSketch a (utilitySketchRows Z) l)).symm).trans
      (scoreRawEvaluation_rename a L _)
  rw [← he]
  change (∑ i : Fin a.dimension, ∑ j : Fin a.dimension, (Z l i j : ℝ) * F (scoreMean a i * scoreMean a j)) = _
  unfold rawSketch
  rw [MaxCut.toPoly_flatMap, utilitySum_range, map_sum]
  apply sum_congr rfl
  intro i _
  rw [MaxCut.toPoly_flatMap, utilitySum_range, map_sum]
  apply sum_congr rfl
  intro j _
  rw [toPoly_scale, toPoly_mul, toPoly_indeterminate (⟨a.mean i, a.mean_lt_size i.isLt⟩ : Fin a.size),
    toPoly_indeterminate (⟨a.mean j, a.mean_lt_size j.isLt⟩ : Fin a.size), C_mul', map_smul, smul_eq_mul]
  have hi : (i : ℕ) < p.layout.dimension := i.isLt
  have hj : (j : ℕ) < p.layout.dimension := j.isLt
  simp only [utilitySketchRows, dite_eq_left hi, dite_eq_left hj, scoreMean]
  rfl

end

end ListDecoding
