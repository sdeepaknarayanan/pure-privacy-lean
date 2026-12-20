module

public import ListDecoding.LocalCertificateSolver
public import ListDecoding.SchurArrow

/-!
# Soundness of the executable certificate threshold test
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Matrix Finset

namespace ListDecoding

theorem rawAffine_value {n D : ℕ} (g : RawPoly) (y : Fin (momentDimension n D) → ℝ) :
    ((rawAffine n D g).constant : ℝ) +
        ∑ r, ((rawAffine n D g).linear r : ℝ) * y r =
      normalizedMomentMap n D y (g.toPoly n) := by
  have hz : Mono.toFinsupp n (List.replicate n 0) = 0 := by
    ext i
    simp
  have hc := SoS.Solver.Poly.coeff_toPoly (n := n) g
    (m := List.replicate n 0) (by simp)
  rw [hz] at hc
  have hl (r : Fin (momentDimension n D)) := SoS.Solver.Poly.coeff_toPoly (n := n) g
      (m := (momentExponents n D)[r.val])
      (Mono.mem_all.mp (List.mem_filter.mp (List.getElem_mem r.isLt)).1).1
  simp only [rawAffine, normalizedMomentMap, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, MvPolynomial.lcoeff_apply, hc, hl, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm _ _)]

/-- Every affine row selected by the executable test satisfies the requested form bound. -/
theorem solveCertificateAt_row {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ →
      Correct P η γ (solve (P, η, γ)))
    (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (level threshold accuracy : ℚ) (θ : Option (QPoint q))
    (hR : 0 ≤ p.momentRadius + p.nu * threshold) (hT : 0 < p.nu * accuracy)
    {y : Fin p.moments → ℚ} (hy : solveCertificateAt solve p X Z level threshold accuracy θ = some y)
    {A : SizedBlock p.moments} (hm : A ∈ certificateBlocks p X Z level threshold θ)
    (x : Fin A.1 → ℝ) :
    -((p.nu * accuracy : ℚ) * ∑ j, (x j) ^ 2) ≤
      x ⬝ᵥ ((evalAffineBlock A.2 (fun i => (y i : ℝ))) *ᵥ x) :=
  solveAffineBlocks_mem_sound solve hsolve _ _ _ hR hT hy hm x

/-- A raw polynomial in a selected local row has the exact returned moment functional
with the additive solver defect included. -/
theorem solveCertificateAt_local {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ →
      Correct P η γ (solve (P, η, γ)))
    (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (level threshold accuracy slack : ℚ) (θ : Option (QPoint q))
    (hR : 0 ≤ p.momentRadius + p.nu * threshold) (hT : 0 < p.nu * accuracy)
    {y : Fin p.moments → ℚ} (hy : solveCertificateAt solve p X Z level threshold accuracy θ = some y)
    (g : RawPoly) (hm : p.localBlock slack g ∈ certificateBlocks p X Z level threshold θ) :
    LocalCertificate (normalizedMomentMap p.layout.size p.degree (fun i => (y i : ℝ))) p.degree
      (g.toPoly p.layout.size) ((slack : ℝ) + ((p.nu * accuracy : ℚ) : ℝ)) := by
  apply localizingProgram_lower
  exact fun x => solveCertificateAt_row solve hsolve p X Z level threshold accuracy θ hR hT hy hm x

/-- The exact affine feasible set of the rational certificate program. -/
def CertificateFeasibleAt {q : ℕ} (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ)
    (Z : Fin q → ℕ → ℕ → ℚ) (level threshold : ℚ) (θ : Option (QPoint q))
    (y : Fin p.moments → ℝ) : Prop :=
  ∀ A ∈ certificateBlocks p X Z level threshold θ, (evalAffineBlock A.2 y).PosSemidef

private theorem evalLocalizing_form (n D : ℕ) (g : RawPoly) (slack : ℚ)
    (y : Fin (momentDimension n D) → ℝ) (x : Fin (testDimension n D g) → ℝ) :
    x ⬝ᵥ ((evalAffineBlock (localizingProgram n D g slack) y) *ᵥ x) =
      x ⬝ᵥ ((localizingMatrix
        (fun j => Mono.toFinsupp n (testExponent n D g j))
        (normalizedMomentMap n D y) (g.toPoly n)) *ᵥ x) + (slack : ℝ) * ∑ j, x j ^ 2 := by
  have he :
      evalAffineBlock (localizingProgram n D g slack) y =
        localizingMatrix (fun j => Mono.toFinsupp n (testExponent n D g j))
          (normalizedMomentMap n D y) (g.toPoly n) + (slack : ℝ) • 1 :=
    localizingProgram_correct n D g slack y
  rw [he, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul]
  simp [smul_eq_mul, dotProduct, pow_two]

private theorem evalLocalizing_psd_raise (n D : ℕ) (g : RawPoly) (slack slack' : ℚ)
    (δ : ℝ) (y : Fin (momentDimension n D) → ℝ)
    (hle : (slack : ℝ) + δ ≤ slack')
    (h : ∀ x : Fin (testDimension n D g) → ℝ,
      -(δ * ∑ j, x j ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock (localizingProgram n D g slack) y) *ᵥ x)) :
    (evalAffineBlock (localizingProgram n D g slack') y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    have he := localizingProgram_correct n D g slack' y
    change evalAffineBlock (localizingProgram n D g slack') y = _ at he
    rw [he]
    ext i j
    simp [localizingMatrix, Matrix.one_apply, eq_comm, mul_comm]
  · intro x
    have hx := h x
    rw [star_trivial, evalLocalizing_form]
    rw [evalLocalizing_form] at hx
    have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (testDimension n D g))))
      fun i _ => sq_nonneg (x i)
    linarith [mul_le_mul_of_nonneg_right hle hsum]

private theorem evalArrow_psd_raise {n q : ℕ} (head body head' body' : ℚ)
    (v : Fin q → AffineScalar n) (δ : ℝ) (y : Fin n → ℝ)
    (hh : (head : ℝ) + δ ≤ head') (hb : (body : ℝ) + δ ≤ body')
    (h : ∀ x : Fin (q + 1) → ℝ,
      -(δ * ∑ j, x j ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock (arrowBlock head body v) y) *ᵥ x)) :
    (evalAffineBlock (arrowBlock head' body' v) y).PosSemidef := by
  rw [evalAffineBlock_arrow, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact arrowMatrix_symm _ _ _
  · intro x
    have hx := h x
    rw [evalAffineBlock_arrow, arrowMatrix_form, Fin.sum_univ_succ] at hx
    rw [star_trivial, arrowMatrix_form]
    have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin q))) fun i _ => sq_nonneg (x i.succ)
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (x 0)), mul_le_mul_of_nonneg_right hb hsum]

/-- Exact feasibility is sufficient for the call to return the moment vector. -/
theorem solveCertificateAt_complete {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ →
      Correct P η γ (solve (P, η, γ)))
    (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (level threshold accuracy : ℚ) (θ : Option (QPoint q))
    (hR : 0 ≤ p.momentRadius + p.nu * threshold) (hT : 0 < p.nu * accuracy)
    (y : Fin p.moments → ℝ) (hy : ∑ i, (y i) ^ 2 ≤ ((p.momentRadius + p.nu * threshold : ℚ) : ℝ) ^ 2)
    (h : CertificateFeasibleAt p X Z level threshold θ y) :
    (solveCertificateAt solve p X Z level threshold accuracy θ).isSome :=
  solveAffineBlocks_complete solve hsolve _ _ _ hR hT (by simp [certificateBlocks]) y hy h

/-- Raising the threshold absorbs the accepted solver residual in every row. -/
theorem solveCertificateAt_feasible {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ →
      Correct P η γ (solve (P, η, γ)))
    (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (level threshold accuracy : ℚ) (θ : Option (QPoint q))
    (hk : level ≤ p.inliers) (hR : 0 ≤ p.momentRadius + p.nu * threshold)
    (hT : 0 < p.nu * accuracy) (ha : 0 < accuracy)
    {y : Fin p.moments → ℚ} (hy : solveCertificateAt solve p X Z level threshold accuracy θ = some y) :
    CertificateFeasibleAt p X Z level (threshold + accuracy) θ (fun i => (y i : ℝ)) := by
  let s := p.nu * threshold
  let s' := p.nu * (threshold + accuracy)
  let δ : ℝ := ((p.nu * accuracy : ℚ) : ℝ)
  let b := p.layout
  have hs : (s : ℝ) + δ = (s' : ℝ) := by dsimp [s, s', δ]; push_cast; ring
  have hs_cast : (s : ℝ) + δ = (p.nu : ℝ) * ((threshold : ℝ) + (accuracy : ℝ)) := by
    rw [hs]
    dsimp [s']
    push_cast
    rfl
  have ha' : (0 : ℝ) ≤ accuracy := by exact_mod_cast ha.le
  have hd : 0 ≤ δ := by dsimp [δ]; exact_mod_cast hT.le
  have hcard : (((1 + p.inliers - level) * s : ℚ) : ℝ) + δ ≤
      (((1 + p.inliers - level) * s' : ℚ) : ℝ) := by
    push_cast
    rw [← hs]
    have hk' : (level : ℝ) ≤ p.inliers := by exact_mod_cast hk
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hk')]
  have localRow (old new : ℚ) (g : RawPoly)
      (hle : (old : ℝ) + δ ≤ new)
      (hA : p.localBlock old g ∈ certificateBlocks p X Z level threshold θ) :
      (evalAffineBlock (p.localBlock new g).2 (fun i => (y i : ℝ))).PosSemidef :=
    evalLocalizing_psd_raise b.size p.degree g old new δ (fun i => (y i : ℝ)) hle
      (fun x => solveCertificateAt_row solve hsolve p X Z level threshold accuracy θ hR hT hy hA x)
  have arrowRow {l : ℕ} (head body head' body' : ℚ) (v : Fin l → AffineScalar p.moments)
      (hh : (head : ℝ) + δ ≤ head') (hb : (body : ℝ) + δ ≤ body')
      (hA : (⟨l + 1, arrowBlock head body v⟩ : SizedBlock p.moments) ∈
        certificateBlocks p X Z level threshold θ) :
      (evalAffineBlock (arrowBlock head' body' v) (fun i => (y i : ℝ))).PosSemidef :=
    evalArrow_psd_raise head body head' body' v δ (fun i => (y i : ℝ)) hh hb
      (fun x => solveCertificateAt_row solve hsolve p X Z level threshold accuracy θ hR hT hy hA x)
  intro A hm
  unfold certificateBlocks at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨g, hg, rfl⟩) |
    ⟨g, hg, rfl | rfl⟩) | hpr
  · exact localRow s s' _ hs.le (by simp [certificateBlocks, s])
  · exact localRow _ _ _ hcard (by simp [certificateBlocks, s])
  · exact localRow _ _ _ hcard (by simp [certificateBlocks, s])
  · refine arrowRow ((16 + p.nu) * threshold) (1 + s) _ _ _ ?_ ?_ ?_
    rotate_right
    · simp only [certificateBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · dsimp [δ]
      push_cast
      nlinarith only [ha']
    · push_cast
      linarith only [hs_cast]
  · refine arrowRow (p.momentRadius + s) (p.momentRadius + s) _ _ _ ?_ ?_
      (by simp [certificateBlocks, s]) <;> push_cast <;> linarith only [hs_cast]
  · refine arrowRow (2 * p.R ^ 2 - p.eta / 4 + s) (2 * p.R ^ 2 - p.eta / 4 + s) _ _ _ ?_ ?_
      (by simp [certificateBlocks, s]) <;> push_cast <;> linarith only [hs_cast]
  · apply localRow s s' _ hs.le
    simp only [certificateBlocks, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨g, by simpa using hg, rfl⟩))
  · apply localRow s s' _ hs.le
    simp only [certificateBlocks, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨g, hg, by simp [s]⟩)
  · apply localRow s s' _ hs.le
    simp only [certificateBlocks, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨g, hg, by simp [s]⟩)
  · cases θ with
    | none => simp at hpr
    | some θ =>
      simp only [List.mem_singleton] at hpr
      subst A
      refine arrowRow (p.eta + s) (p.eta + s) _ _ _ ?_ ?_
        (by simp [certificateBlocks, s]) <;> push_cast <;> linarith only [hs_cast]

end ListDecoding
