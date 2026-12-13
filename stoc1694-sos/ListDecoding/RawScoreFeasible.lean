module

public import ListDecoding.RawScoreComplete
public import ListDecoding.RawScoreDegrees
public import ListDecoding.CertificateReadout

/-!
# Exact score certificates pass the finite affine test
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Matrix Finset

namespace ListDecoding

theorem readCertificateMoments_sketch {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ)
    (h1 : L 1 = 1) (hD : 2 ≤ p.degree) :
    certificateSketch p Z (readCertificateMoments p L) = (rawCertificateSystem p Z).sketch L := by
  have hinv (i : Fin q) := p.layout.rename_auxiliary (RawCertificate.avoidPrefix_rawSketch p.layout Z i)
  ext i
  change normalizedMomentMap p.layout.size p.degree (readCertificateMoments p L)
    ((rawSketch p.layout Z i).toPoly p.layout.size) =
    L (rename Sum.inr (p.layout.forgetSelection ((rawSketch p.layout Z i).toPoly p.layout.size)))
  rw [readCertificateMoments_eq _ _ h1 _
    ((RawCertificate.rawSketch_degree p.layout Z i).trans hD)]
  conv_lhs => rw [← hinv i, rename_rename]
  simp

theorem readCertificateMoments_weight (p : CertificateProgramParams)
    (L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ)
    (h1 : L 1 = 1) (hD : 1 ≤ p.degree) (i : Fin p.layout.records) :
    normalizedMomentMap p.layout.size p.degree (readCertificateMoments p L)
      ((RawCertificate.indeterminate p.layout.size i.val).toPoly p.layout.size) = L (X (.inl i)) := by
  rw [readCertificateMoments_eq _ _ h1 _
    ((RawCertificate.totalDegree_indeterminate_le _ _).trans hD)]
  have he := (p.layout.selectionEquiv_weight i).symm
  rw [RawCertificate.toPoly_indeterminate ⟨i.val, p.layout.weight_lt_size i.isLt⟩, he, rename_X]
  simp

theorem readCertificateMoments_ball {q : ℕ} {p : CertificateProgramParams}
    {Z : Fin q → ℕ → ℕ → ℚ} {X : QData p.layout.records p.layout.dimension}
    {k T : ℚ} {θ : Vec q} {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (h : ScoreCertificate (rawCertificateSystem p Z) X k T θ L) :
    1 + ∑ i, (readCertificateMoments p L i) ^ 2 ≤ ((p.momentRadius + p.nu * T : ℚ) : ℝ) ^ 2 := by
  have hm := h.momentBound
  rw [readCertificateMoments_norm p Z L h.normalization] at hm
  change 1 + ∑ i, (readCertificateMoments p L i) ^ 2 ≤
    ((p.momentRadius : ℝ) + (p.nu : ℝ) * (T : ℝ)) ^ 2 at hm
  exact_mod_cast hm

private theorem readArrow {n q : ℕ} (head body : ℚ) (v : Fin q → AffineScalar n)
    (y : Fin n → ℝ) (z : Fin q → ℝ) (hb : 0 < body)
    (hf : ∀ i, ((v i).constant : ℝ) + ∑ j, ((v i).linear j : ℝ) * y j = z i)
    (hs : ∑ i, z i ^ 2 ≤ (head : ℝ) * (body : ℝ)) :
    (evalAffineBlock (arrowBlock head body v) y).PosSemidef := by
  rw [evalAffineBlock_arrow head body v y]
  have hcast : (0 : ℝ) < body := by exact_mod_cast hb
  apply (arrowMatrix_psd_iff _ _ _ hcast).2
  simpa only [hf] using hs

private theorem rawWeight {p : CertificateProgramParams} (i : Fin p.layout.records) :
    (RawCertificate.indeterminate p.layout.size i.val).toPoly p.layout.size =
      rename p.layout.selectionEquiv (X (Sum.inl i)) := by
  rw [rename_X, p.layout.selectionEquiv_weight]
  exact RawCertificate.toPoly_indeterminate ⟨i.val, p.layout.weight_lt_size i.isLt⟩

private theorem rawCorresponding {p : CertificateProgramParams} {g : RawPoly}
    (hd : (g.toPoly p.layout.size).totalDegree ≤ p.degree)
    {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (hL : L 1 = 1)
    {f : SelectionPoly p.layout.records p.layout.Auxiliary} {s : ℚ}
    (hf : g.toPoly p.layout.size = rename p.layout.selectionEquiv f)
    (h : EqualityCertificate L p.degree f (s : ℝ)) :
    (evalAffineBlock (p.localBlock s g).2 (readCertificateMoments p L)).PosSemidef ∧
      (evalAffineBlock (p.localBlock s (RawCertificate.scale (-1) g)).2
        (readCertificateMoments p L)).PosSemidef := by
  refine ⟨readCertificateMoments_local hL _ _ hd hf h.1,
    readCertificateMoments_local hL _ _ ?_ ?_ h.2⟩
  · rw [RawCertificate.toPoly_scale]
    norm_num
    exact hd
  · rw [RawCertificate.toPoly_scale, hf, map_neg]
    norm_num

private theorem readInequality {q : ℕ} {p : CertificateProgramParams}
    {Z : Fin q → ℕ → ℕ → ℚ} {X : QData p.layout.records p.layout.dimension}
    {k T : ℚ} {θ : Vec q} {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (h : ScoreCertificate (rawCertificateSystem p Z) X k T θ L) (hD : 2 ≤ p.degree)
    {g : RawPoly} (hg : g ∈ RawCertificate.weightInequalities p.layout ++
      [RawCertificate.meanRadius p.layout p.R, RawCertificate.gramRadius p.layout]) :
    (evalAffineBlock (p.localBlock (p.nu * T) g).2 (readCertificateMoments p L)).PosSemidef := by
  let a := p.layout
  have hs : ((p.nu * T : ℚ) : ℝ) = (rawCertificateSystem p Z).ν * (T : ℝ) := by
    change _ = (p.nu : ℝ) * (T : ℝ)
    norm_cast
  rcases List.mem_append.mp hg with hg | hg
  · have hd := (RawCertificate.weightInequality_degree a g hg).trans (by omega : 1 ≤ p.degree)
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    let j : Fin a.records := ⟨i, List.mem_range.mp hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · apply readCertificateMoments_local h.normalization _ _ hd (rawWeight j)
      rw [hs]
      exact h.weightLower j
    · apply readCertificateMoments_local h.normalization _ _ hd (f := 1 - MvPolynomial.X (.inl j))
      · rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant, rawWeight j, map_sub, map_one]
        norm_num
      · rw [hs]
        exact h.weightUpper j
  · let f := a.forgetSelection (g.toPoly a.size)
    have hf : f ∈ (rawCertificateSystem p Z).ineq := List.mem_map.mpr ⟨g, hg, rfl⟩
    have hdata : (g.toPoly a.size).totalDegree ≤ 2 ∧ RawCertificate.AvoidPrefix a.records g := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨RawCertificate.meanRadius_degree a p.R, RawCertificate.avoidPrefix_meanRadius a p.R⟩
      · exact ⟨RawCertificate.gramRadius_degree a, RawCertificate.avoidPrefix_gramRadius a⟩
    apply readCertificateMoments_local h.normalization _ _ (hdata.1.trans hD)
      (a.rename_auxiliary hdata.2).symm
    rw [hs]
    exact h.auxiliaryIneq f hf

private theorem readEquations {q : ℕ} {p : CertificateProgramParams}
    {Z : Fin q → ℕ → ℕ → ℚ} {data : ℕ → ℕ → ℚ}
    {k T : ℚ} {θ : Vec q} {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (h : ScoreCertificate (rawCertificateSystem p Z) (fun i j => data i j) k T θ L)
    (ht : 2 ≤ p.layout.order) (hDt : p.layout.order ≤ p.degree)
    {g : RawPoly}
    (hg : g ∈ RawCertificate.booleanEquations p.layout ++ RawCertificate.agreementEquations p.layout data ++
      RawCertificate.momentEquations p.layout p.inliers p.momentUpper p.momentGramScale ++
      RawCertificate.covarianceEquations p.layout p.inliers p.covarianceUpper) :
    (evalAffineBlock (p.localBlock (p.nu * T) g).2 (readCertificateMoments p L)).PosSemidef ∧
      (evalAffineBlock (p.localBlock (p.nu * T) (RawCertificate.scale (-1) g)).2
        (readCertificateMoments p L)).PosSemidef := by
  let a := p.layout
  have hd2 : 2 ≤ p.degree := ht.trans hDt
  have hs : ((p.nu * T : ℚ) : ℝ) = (rawCertificateSystem p Z).ν * (T : ℝ) := by
    change _ = (p.nu : ℝ) * (T : ℝ)
    norm_cast
  rcases List.mem_append.mp hg with hg | hc
  · rcases List.mem_append.mp hg with hg | hm
    · rcases List.mem_append.mp hg with hb | ha
      · have hd := (RawCertificate.booleanEquation_degree a g hb).trans hd2
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        let j : Fin a.records := ⟨i, List.mem_range.mp hi⟩
        refine rawCorresponding hd h.normalization
          (f := MvPolynomial.X (.inl j) ^ 2 - MvPolynomial.X (.inl j)) ?_ ?_
        · rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_pow, rawWeight j, map_sub, map_pow]
        · rw [hs]
          exact h.boolean j
      · have hd := (RawCertificate.agreementEquation_degree a data g ha).trans hd2
        obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        let i' : Fin a.records := ⟨i, List.mem_range.mp hi⟩
        let j' : Fin a.dimension := ⟨j, List.mem_range.mp hj⟩
        apply rawCorresponding hd h.normalization (RawCertificate.agreement_toPoly a data i' j')
        rw [hs]
        exact h.agreement i' j'
    · let f := a.forgetSelection (g.toPoly a.size)
      have hf : f ∈ (rawCertificateSystem p Z).eqs :=
        List.mem_map.mpr ⟨g, List.mem_append_left _ hm, rfl⟩
      have hd := (scoreMomentEquations_degree_le a _ _ _ ht g hm).trans hDt
      apply rawCorresponding hd h.normalization
        (a.rename_auxiliary (RawCertificate.avoidPrefix_momentEquation a _ _ _ hm)).symm
      rw [hs]
      exact h.auxiliaryEq f hf
  · let f := a.forgetSelection (g.toPoly a.size)
    have hf : f ∈ (rawCertificateSystem p Z).eqs :=
      List.mem_map.mpr ⟨g, List.mem_append_right _ hc, rfl⟩
    have hd := (RawCertificate.covarianceEquation_degree a _ _ g hc).trans hd2
    apply rawCorresponding hd h.normalization
      (a.rename_auxiliary (RawCertificate.avoidPrefix_covarianceEquation a _ _ hc)).symm
    rw [hs]
    exact h.auxiliaryEq f hf

set_option maxHeartbeats 1600000 in
/-- A semantic certificate yields a feasible vector in the executable basis. -/
theorem ScoreCertificate.rawFeasible {q : ℕ} {p : CertificateProgramParams}
    {Z : Fin q → ℕ → ℕ → ℚ} {data : ℕ → ℕ → ℚ}
    {k T : ℚ} {query : Vec q} {θ : Option (QPoint q)}
    {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (h : ScoreCertificate (rawCertificateSystem p Z) (fun i j => data i j) k T query L)
    (hquery : ∀ v, θ = some v → query = ofRat v)
    (ht : 2 ≤ p.layout.order) (hDt : p.layout.order ≤ p.degree)
    (hM : 0 < p.momentRadius + p.nu * T) (hS : 0 < 1 + p.nu * T)
    (hR : 0 < 2 * p.R ^ 2 - p.eta / 4 + p.nu * T) (hθ : 0 < p.eta + p.nu * T) :
    CertificateFeasibleAt p data Z k T θ (readCertificateMoments p L) := by
  let a := p.layout
  let y := readCertificateMoments p L
  let c := p.nu * T
  let b := (1 + p.inliers - k) * c
  let r := p.momentRadius + c
  let R := 2 * p.R ^ 2 - p.eta / 4 + c
  have hD : 2 ≤ p.degree := ht.trans hDt
  have hD' : 1 ≤ p.degree := by omega
  have hc : (c : ℝ) = (rawCertificateSystem p Z).ν * (T : ℝ) := by
    change ((p.nu * T : ℚ) : ℝ) = (p.nu : ℝ) * (T : ℝ)
    norm_cast
  have hb : (b : ℝ) = (1 + (rawCertificateSystem p Z).inliers - (k : ℝ)) *
      ((rawCertificateSystem p Z).ν * (T : ℝ)) := by
    change (((1 + p.inliers - k) * (p.nu * T) : ℚ) : ℝ) = _
    push_cast
    rfl
  have readWeight (i : Fin a.records) := readCertificateMoments_weight p L h.normalization hD' i
  have readSketch := readCertificateMoments_sketch p Z L h.normalization hD
  have readCoord (i : Fin q) : ((rawAffine a.size p.degree (rawSketch a Z i)).constant : ℝ) +
      ∑ j, ((rawAffine a.size p.degree (rawSketch a Z i)).linear j : ℝ) * y j =
      (rawCertificateSystem p Z).sketch L i := by
    have hx := rawAffine_value (rawSketch a Z i) y
    change _ = certificateSketch p Z y i at hx
    rw [readSketch] at hx
    exact hx
  intro A hm
  unfold certificateBlocks at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨g, hg, rfl⟩) |
    ⟨g, hg, rfl | rfl⟩) | hpr
  · apply readCertificateMoments_local h.normalization _ _ (f := 1)
    · simp [RawCertificate.toPoly_constant]
    · rw [RawCertificate.toPoly_constant, map_one]
      norm_num
    · rw [hc]
      exact h.positive
  · refine readCertificateMoments_local h.normalization _ _ ?_
        (f := selectionSum a.records a.Auxiliary - C (k : ℝ)) ?_ ?_
    · rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant]
      have hh := totalDegree_sub ((RawCertificate.weightSum a).toPoly a.size) (C (k : ℝ))
      rw [totalDegree_C] at hh
      exact hh.trans ((max_eq_left (Nat.zero_le _)).le.trans
        ((RawCertificate.weightSum_degree a).trans hD'))
    · rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant,
        RawCertificate.weightSum_toPoly, map_sub, rename_C]
    · rw [hb]
      exact h.cardinalLower
  · refine readCertificateMoments_local h.normalization _ _ ?_
        (f := C (p.inliers : ℝ) - selectionSum a.records a.Auxiliary) ?_ ?_
    · rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant]
      have hh := totalDegree_sub (C (p.inliers : ℝ)) ((RawCertificate.weightSum a).toPoly a.size)
      rw [totalDegree_C] at hh
      exact hh.trans ((max_eq_right (Nat.zero_le _)).le.trans
        ((RawCertificate.weightSum_degree a).trans hD'))
    · rw [RawCertificate.toPoly_sub, RawCertificate.toPoly_constant,
        RawCertificate.weightSum_toPoly, map_sub, rename_C]
    · rw [hb]
      exact h.cardinalUpper
  · refine readArrow _ _ _ y (fun i : Fin a.records => L (X (.inl i))) hS ?_ ?_
    · intro i
      exact (rawAffine_value _ y).trans (readWeight i)
    · have hs := h.spread
      change _ ≤ (16 + (p.nu : ℝ)) * (T : ℝ) * (1 + (p.nu : ℝ) * (T : ℝ)) at hs
      exact_mod_cast hs
  · refine readArrow r r _ y (Fin.cases 1 y) hM ?_ ?_
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.cases_succ, Rat.cast_zero, zero_add]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, one_pow, ← pow_two]
      exact readCertificateMoments_ball h
  · refine readArrow R R _ y (fun i => (rawCertificateSystem p Z).sketch L i) hR readCoord ?_
    have hr := h.radius
    change _ ≤ 2 * (p.R : ℝ) ^ 2 - (p.eta : ℝ) / 4 + (p.nu : ℝ) * (T : ℝ) at hr
    have hr' : ‖(rawCertificateSystem p Z).sketch L‖ ≤ (R : ℝ) := by exact_mod_cast hr
    rw [← pow_two, ← EuclideanSpace.real_norm_sq_eq]
    exact (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hR.le)).2 hr'
  · exact readInequality h hD (by simpa only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] using hg)
  · exact (readEquations h ht hDt (by simpa only [List.mem_append] using hg)).1
  · exact (readEquations h ht hDt (by simpa only [List.mem_append] using hg)).2
  · cases hθ' : θ with
    | none => simp [hθ'] at hpr
    | some v =>
      rw [hθ'] at hpr
      obtain rfl := List.mem_singleton.mp hpr
      let b' := p.eta + c
      refine readArrow b' b' _ y (fun i => (rawCertificateSystem p Z).sketch L i - (v i : ℝ)) hθ ?_ ?_
      · intro i
        change (((rawAffine a.size p.degree (rawSketch a Z i)).constant + -v i : ℚ) : ℝ) +
          (∑ j, ((rawAffine a.size p.degree (rawSketch a Z i)).linear j : ℝ) * y j) =
          (rawCertificateSystem p Z).sketch L i - (v i : ℝ)
        rw [Rat.cast_add, Rat.cast_neg, add_right_comm, readCoord i, sub_eq_add_neg]
      · have hp := h.proximity
        rw [hquery v hθ'] at hp
        change _ ≤ (p.eta : ℝ) + (p.nu : ℝ) * (T : ℝ) at hp
        have hp' : ‖(rawCertificateSystem p Z).sketch L - ofRat v‖ ≤ (b' : ℝ) := by exact_mod_cast hp
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hθ.le)).2 hp'
        rw [EuclideanSpace.real_norm_sq_eq, pow_two] at hsq
        exact hsq

end ListDecoding
