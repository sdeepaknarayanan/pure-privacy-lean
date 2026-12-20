module

public import ListDecoding.CertificateTestSound

/-!
# The moment and sketch bounds of a feasible affine certificate
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Matrix Finset

namespace ListDecoding

noncomputable def certificateSketch {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (y : Fin p.moments → ℝ) : Vec q :=
  WithLp.toLp 2 (fun i => normalizedMomentMap p.layout.size p.degree y
    ((rawSketch p.layout Z i).toPoly p.layout.size))

private theorem certificateSketch_coordinate {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (y : Fin p.moments → ℝ) (i : Fin q) :
    certificateSketch p Z y i = ((rawAffine p.layout.size p.degree (rawSketch p.layout Z i)).constant : ℝ) +
      ∑ r, ((rawAffine p.layout.size p.degree (rawSketch p.layout Z i)).linear r : ℝ) * y r :=
  (rawAffine_value _ y).symm

theorem CertificateFeasibleAt.sketch_norm {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {level threshold : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z level threshold θ y)
    (hstrict : 0 < 2 * p.R ^ 2 - p.eta / 4 + p.nu * threshold) :
    ‖certificateSketch p Z y‖ ≤ ((2 * p.R ^ 2 - p.eta / 4 + p.nu * threshold : ℚ) : ℝ) := by
  let radius := 2 * p.R ^ 2 - p.eta / 4 + p.nu * threshold
  let v := fun i => rawAffine p.layout.size p.degree (rawSketch p.layout Z i)
  let A : SizedBlock p.moments := ⟨q + 1, arrowBlock radius radius v⟩
  have hA : A ∈ certificateBlocks p X Z level threshold θ := by
    simp only [A, certificateBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  have hPSD := h A hA
  change (evalAffineBlock (arrowBlock radius radius v) y).PosSemidef at hPSD
  rw [evalAffineBlock_arrow radius radius v y] at hPSD
  have hpos : 0 < (radius : ℝ) := by exact_mod_cast hstrict
  have hqf := (arrowMatrix_psd_iff _ _ _ hpos).mp hPSD
  apply (sq_le_sq₀ (norm_nonneg _) hpos.le).mp
  rw [EuclideanSpace.real_norm_sq_eq, pow_two]
  simp_rw [certificateSketch_coordinate]
  exact hqf

/-- The constant and nonconstant monomials all appear in the moment arrow row. -/
theorem CertificateFeasibleAt.moment_norm {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {level threshold : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z level threshold θ y)
    (hstrict : 0 < p.momentRadius + p.nu * threshold) :
    1 + ∑ i, (y i) ^ 2 ≤ ((p.momentRadius + p.nu * threshold : ℚ) : ℝ) ^ 2 := by
  let r := p.momentRadius + p.nu * threshold
  let v : Fin (p.moments + 1) → AffineScalar p.moments := Fin.cases ⟨1, 0⟩
    (fun i => ⟨0, fun j => if i = j then 1 else 0⟩)
  let A : SizedBlock p.moments := ⟨p.moments + 2, arrowBlock r r v⟩
  have hA : A ∈ certificateBlocks p X Z level threshold θ := by
    simp only [A, certificateBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hPSD := h A hA
  change (evalAffineBlock (arrowBlock r r v) y).PosSemidef at hPSD
  rw [evalAffineBlock_arrow r r v y] at hPSD
  have hpos : 0 < (r : ℝ) := by exact_mod_cast hstrict
  have hqf := (arrowMatrix_psd_iff _ _ _ hpos).mp hPSD
  have hread (i : Fin (p.moments + 1)) : ((v i).constant : ℝ) +
      (∑ j, ((v i).linear j : ℝ) * y j) = Fin.cases 1 y i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [v]
    · simp only [v, Fin.cases_succ, Rat.cast_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
  simp only [hread, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, one_pow] at hqf
  simpa only [pow_two] using hqf

/-- The spread local row gives exactly the squared bound for selection moments. -/
theorem CertificateFeasibleAt.spread_bound {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {level threshold : ℚ} {θ : Option (QPoint q)}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z level threshold θ y)
    (hstrict : 0 < 1 + p.nu * threshold) :
    (∑ i : Fin p.layout.records, (normalizedMomentMap p.layout.size p.degree y
      ((RawCertificate.indeterminate p.layout.size i.val).toPoly p.layout.size)) ^ 2) ≤
      (((16 + p.nu) * threshold : ℚ) : ℝ) * ((1 + p.nu * threshold : ℚ) : ℝ) := by
  let a := p.layout
  let v (i : Fin a.records) := rawAffine a.size p.degree (RawCertificate.indeterminate a.size i.val)
  let A : SizedBlock p.moments := ⟨a.records + 1, arrowBlock ((16 + p.nu) * threshold)
    (1 + p.nu * threshold) v⟩
  have hA : A ∈ certificateBlocks p X Z level threshold θ := by
    simp only [A, certificateBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hPSD := h A hA
  change (evalAffineBlock (arrowBlock ((16 + p.nu) * threshold) (1 + p.nu * threshold) v) y).PosSemidef
    at hPSD
  rw [evalAffineBlock_arrow ((16 + p.nu) * threshold) (1 + p.nu * threshold) v y] at hPSD
  have hpos : 0 < ((1 + p.nu * threshold : ℚ) : ℝ) := by exact_mod_cast hstrict
  have hqf := (arrowMatrix_psd_iff _ _ _ hpos).mp hPSD
  have hread (i : Fin a.records) := rawAffine_value (RawCertificate.indeterminate a.size i.val) y
  refine le_trans (le_of_eq ?_) hqf
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a : ℝ => a ^ 2) (hread i).symm

/-- The selected proximity row bounds the distance to the rational query. -/
theorem CertificateFeasibleAt.proximity_bound {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {level threshold : ℚ} {θ : QPoint q}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z level threshold (some θ) y)
    (hstrict : 0 < p.eta + p.nu * threshold) :
    ‖certificateSketch p Z y - ofRat θ‖ ≤ ((p.eta + p.nu * threshold : ℚ) : ℝ) := by
  let radius := p.eta + p.nu * threshold
  let v := fun i => (rawAffine p.layout.size p.degree (rawSketch p.layout Z i)).shift (-θ i)
  let A : SizedBlock p.moments := ⟨q + 1, arrowBlock radius radius v⟩
  have hA : A ∈ certificateBlocks p X Z level threshold (some θ) := by
    apply List.mem_append_right
    simp [A, radius, v]
  have hPSD := h A hA
  change (evalAffineBlock (arrowBlock radius radius v) y).PosSemidef at hPSD
  rw [evalAffineBlock_arrow radius radius v y] at hPSD
  have hpos : 0 < (radius : ℝ) := by exact_mod_cast hstrict
  have hqf := (arrowMatrix_psd_iff _ _ _ hpos).mp hPSD
  apply (sq_le_sq₀ (norm_nonneg _) hpos.le).mp
  rw [EuclideanSpace.real_norm_sq_eq, pow_two]
  simp only [PiLp.sub_apply, certificateSketch_coordinate, show ∀ i, ofRat θ i = (θ i : ℝ) from fun _ => rfl]
  simpa only [v, AffineScalar.shift, Rat.cast_add, Rat.cast_neg, sub_eq_add_neg, add_right_comm] using hqf

theorem CertificateFeasibleAt.withoutProximity {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {level threshold : ℚ} {θ : QPoint q} {y : Fin p.moments → ℝ}
    (h : CertificateFeasibleAt p X Z level threshold (some θ) y) :
    CertificateFeasibleAt p X Z level threshold none y := by
  intro A hA
  apply h A
  simp only [certificateBlocks, List.append_nil] at hA
  exact List.mem_append_left _ hA

/-- A certificate without proximity is feasible for every point in its sketch ball. -/
theorem CertificateFeasibleAt.withProximity {q : ℕ} {p : CertificateProgramParams} {X : ℕ → ℕ → ℚ}
    {Z : Fin q → ℕ → ℕ → ℚ} {level threshold : ℚ} {θ : QPoint q} {y : Fin p.moments → ℝ}
    (h : CertificateFeasibleAt p X Z level threshold none y)
    (hstrict : 0 < p.eta + p.nu * threshold)
    (hθ : ‖certificateSketch p Z y - ofRat θ‖ ≤ ((p.eta + p.nu * threshold : ℚ) : ℝ)) :
    CertificateFeasibleAt p X Z level threshold (some θ) y := by
  intro A hA
  unfold certificateBlocks at hA
  rcases List.mem_append.mp hA with hA | hA
  · apply h A
    simpa only [certificateBlocks, List.append_nil] using hA
  · obtain rfl := List.mem_singleton.mp hA
    dsimp only
    let radius := p.eta + p.nu * threshold
    let v := fun i => (rawAffine p.layout.size p.degree (rawSketch p.layout Z i)).shift (-θ i)
    change (evalAffineBlock (arrowBlock radius radius v) y).PosSemidef
    rw [evalAffineBlock_arrow radius radius v y]
    dsimp only [v, radius]
    simp only [AffineScalar.shift, Rat.cast_add, Rat.cast_neg]
    have hpos : 0 < ((p.eta + p.nu * threshold : ℚ) : ℝ) := by exact_mod_cast hstrict
    rw [Rat.cast_add] at hpos
    apply (arrowMatrix_psd_iff _ _ _ hpos).mpr
    rw [Rat.cast_add] at hθ
    have hs := (sq_le_sq₀ (norm_nonneg _) hpos.le).mpr hθ
    rw [EuclideanSpace.real_norm_sq_eq, pow_two] at hs
    simp only [PiLp.sub_apply, certificateSketch_coordinate, show ∀ i, ofRat θ i = (θ i : ℝ) from fun _ => rfl] at hs
    simpa only [sub_eq_add_neg, add_right_comm] using hs

end ListDecoding
