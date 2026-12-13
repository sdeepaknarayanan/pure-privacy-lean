import SparseMean.Profile
import SparseMean.Crossing

/-!
# Private radius selection (Lemma 10.13, `lem:sparse-radius`)

* `coarseMass_le`, `fineMass_le`: each crossing run is `ε/4`-private (Lemma 10.12 with the
  sensitivity bound of Lemma 10.11).
* `radius_select`: the utility statement of Lemma 10.13, under the two slack conditions
  `τ_coarse ≤ n/128` and `τ_fine ≤ η n / 2` that the proof derives from (10.12).
* `lemma10_13` (in `SparseMean/RadiusPaper.lean`): the utility statement with the sample-size
  condition (10.12).
-/

open scoped BigOperators

noncomputable section

namespace SparseMean

variable {F : CertFamily} {n d m : ℕ}

theorem coarseGrid_nonneg (k j : ℕ) : 0 ≤ coarseGrid k j := by
  unfold coarseGrid; positivity

theorem delta0_nonneg {Crob η : ℝ} (hC : 0 ≤ Crob) (hη : 0 ≤ η) : 0 ≤ delta0 Crob η :=
  mul_nonneg hC (psi_nonneg (by linarith))

theorem fineGrid_nonneg (k : ℕ) {δ0 : ℝ} (hδ : 0 ≤ δ0) (Lc : ℝ) (j : ℕ) :
    0 ≤ fineGrid k δ0 Lc j := by
  unfold fineGrid
  have : 0 ≤ (j : ℝ) * Real.sqrt k * δ0 := by positivity
  linarith [le_max_left 0 (Lc - Real.sqrt k)]

/-- Privacy of the coarse run: its masses change by at most a factor `e^{ε/4}`. -/
theorem coarseMass_le {k : ℕ} {R η ε : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X X' : Fin n → Vec d}
    (hXX : Neighbor X X') (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (j : Fin (coarseJ R + 1)) :
    coarseMass F k R η ε A X j ≤ Real.exp (ε / 4) * coarseMass F k R η ε A X' j := by
  unfold coarseMass
  have h := expMass_le_exp_mul (lam := ε / 4 / 2) (by positivity)
    (s := fun i : Fin (coarseJ R + 1) =>
      crossScore (fun i => (profile F k R η A X (coarseGrid k i) : ℝ)) (n / 32) i)
    (s' := fun i : Fin (coarseJ R + 1) =>
      crossScore (fun i => (profile F k R η A X' (coarseGrid k i) : ℝ)) (n / 32) i)
    (fun j => crossScore_lip (fun i => profile_abs_sub_le hXX hη hη8 hR
      (coarseGrid_nonneg k i)) _ _) j
  rwa [show 2 * (ε / 4 / 2) = ε / 4 by ring] at h

/-- Privacy of the fine run (for every fixed coarse index `j₁`). -/
theorem fineMass_le {k : ℕ} {R η ε Crob : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X X' : Fin n → Vec d}
    (hXX : Neighbor X X') (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hC : 0 ≤ Crob) (j₁ : ℕ) (j : Fin (fineJ Crob η + 1)) :
    fineMass F k R η ε Crob A X j₁ j ≤ Real.exp (ε / 4) * fineMass F k R η ε Crob A X' j₁ j := by
  unfold fineMass
  have h := expMass_le_exp_mul (lam := ε / 4 / 2) (by positivity)
    (s := fun i : Fin (fineJ Crob η + 1) =>
      crossScore (fun i => (profile F k R η A X
        (fineGrid k (delta0 Crob η) (coarseGrid k j₁) i) : ℝ)) (2 * η * n) i)
    (s' := fun i : Fin (fineJ Crob η + 1) =>
      crossScore (fun i => (profile F k R η A X'
        (fineGrid k (delta0 Crob η) (coarseGrid k j₁) i) : ℝ)) (2 * η * n) i)
    (fun j => crossScore_lip (fun i => profile_abs_sub_le hXX hη hη8 hR
      (fineGrid_nonneg k (delta0_nonneg hC hη.le) _ i)) _ _) j
  rwa [show 2 * (ε / 4 / 2) = ε / 4 by ring] at h

theorem coarseMass_nonneg (k : ℕ) (R η ε : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (j) :
    0 ≤ coarseMass F k R η ε A X j := expMass_nonneg _ _ _

theorem fineMass_nonneg (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (j₁ : ℕ) (j) : 0 ≤ fineMass F k R η ε Crob A X j₁ j := expMass_nonneg _ _ _

theorem sum_coarseMass (k : ℕ) (R η ε : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) :
    ∑ j, coarseMass F k R η ε A X j = 1 := sum_expMass _ _

theorem sum_fineMass (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (j₁ : ℕ) : ∑ j, fineMass F k R η ε Crob A X j₁ j = 1 := sum_expMass _ _

/-- The conclusion of Lemma 10.13 for a radius `L`. -/
def RadiusGood (F : CertFamily) {n d m : ℕ} (k : ℕ) (R η Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m)
    (μs : Vec d) (X : Fin n → Vec d) (L : ℝ) : Prop :=
  (profile F k R η A X L : ℝ) ≤ 5 / 2 * η * n ∧ L ≤ l1Norm μs + Real.sqrt k * delta0 Crob η

open Classical in
/-- The utility statement of **Lemma 10.13** (`lem:sparse-radius`), under the slack conditions
`τ_coarse ≤ n/128` and `τ_fine ≤ η n/2` of its proof. Here `τ = (log(J+1) + log(2/β))/(ε/8)`
for each run (privacy `ε/4`, failure probability `β/2`). The bad pairs `(ĵ₁, ĵ₂)` have total
probability at most `β`. -/
theorem radius_select {k : ℕ} (hk : 1 ≤ k) {R η ε β Crob : ℝ} {A : Vec d →ₗ[ℝ] Vec m}
    {μs : Vec d} {X : Fin n → Vec d} (hR : 0 ≤ R) (hη : 0 < η) (hη64 : η ≤ 1 / 64)
    (hε : 0 < ε) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) (hC : 0 < Crob)
    (hsound : SoundConclusions F k R η Crob A μs X) (hμ : IsSparse k μs) (hμR : ‖μs‖ ≤ R)
    (hτc : (Real.log ((coarseJ R : ℝ) + 1) + Real.log (1 / (β / 2))) / (ε / 4 / 2) ≤ n / 128)
    (hτf : (Real.log ((fineJ Crob η : ℝ) + 1) + Real.log (1 / (β / 2))) / (ε / 4 / 2) ≤
      η * n / 2) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1) =>
        ¬ RadiusGood F k R η Crob A μs X (radiusOf k Crob η q.1 q.2)),
      coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2 ≤ β := by
  classical
  have hη8 : η ≤ 1 / 8 := by linarith
  have hη1 : η ≤ 1 := by linarith
  set δ0 := delta0 Crob η with hδ0
  set C0 := constC0 Crob with hC0
  set Ls := l1Norm μs with hLs
  have hδ0pos : 0 < δ0 := mul_pos hC (psi_pos (by linarith) (by linarith))
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hLs0 : 0 ≤ Ls := l1Norm_nonneg _
  -- positivity of `n`
  have hlogβ : 0 < Real.log (1 / (β / 2)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have hn : (0 : ℝ) < n := by
    have h1 : 0 < (Real.log ((coarseJ R : ℝ) + 1) + Real.log (1 / (β / 2))) / (ε / 4 / 2) := by
      have : 0 ≤ Real.log ((coarseJ R : ℝ) + 1) := Real.log_nonneg (by linarith [
        (Nat.cast_nonneg (coarseJ R) : (0 : ℝ) ≤ coarseJ R)])
      positivity
    linarith
  set τc := (Real.log ((coarseJ R : ℝ) + 1) + Real.log (1 / (β / 2))) / (ε / 4 / 2)
  set τf := (Real.log ((fineJ Crob η : ℝ) + 1) + Real.log (1 / (β / 2))) / (ε / 4 / 2)
  set fc : ℕ → ℝ := fun i => (profile F k R η A X (coarseGrid k i) : ℝ) with hfc
  set Γc : Fin (coarseJ R + 1) → ℝ := fun i => crossScore fc (n / 32) i
  set bad1 : Fin (coarseJ R + 1) → Prop := fun j => τc < Γc j
  -- coarse tail
  have hLsR : Ls ≤ coarseGrid k (coarseJ R) := by
    calc Ls ≤ Real.sqrt k * ‖μs‖ := l1Norm_le_sqrt_mul_norm hμ
      _ ≤ Real.sqrt k * R := mul_le_mul_of_nonneg_left hμR hsk.le
      _ ≤ coarseGrid k (coarseJ R) := by
        unfold coarseGrid coarseJ
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Nat.le_ceil R) hsk.le
  have hfcJ : fc (coarseJ R) ≤ n / 32 := by
    have := profile_le_eta hsound hη hη1 hLsR
    simp only [hfc]
    nlinarith
  obtain ⟨j0, hj0⟩ := crossScore_exists_zero (J := coarseJ R) hfcJ
  have htail1 : ∑ j ∈ Finset.univ.filter bad1, coarseMass F k R η ε A X j ≤ β / 2 := by
    have := expMass_tail (s := Γc) (lam := ε / 4 / 2) (by positivity) (j0 := j0) hj0
      (β := β / 2) (by positivity)
    exact this
  -- the good coarse indices
  have hgood1 : ∀ j1 : Fin (coarseJ R + 1), ¬ bad1 j1 →
      max 0 (coarseGrid k j1 - Real.sqrt k) ≤ Ls ∧
      Ls ≤ coarseGrid k j1 + C0 * Real.sqrt k := by
    intro j1 hj1
    have hΓ : Γc j1 ≤ τc := not_lt.1 hj1
    obtain ⟨hup, hlow⟩ := crossScore_le_imp hΓ
    have hτc' : τc ≤ n / 128 := hτc
    constructor
    · refine max_le hLs0 ?_
      by_cases hj : 1 ≤ (j1 : ℕ)
      · have h1 := hlow hj
        by_contra hcon
        push Not at hcon
        have hgrid : coarseGrid k ((j1 : ℕ) - 1) = coarseGrid k j1 - Real.sqrt k := by
          unfold coarseGrid
          rw [Nat.cast_sub hj]; ring
        have := profile_le_eta hsound hη hη1 (L := coarseGrid k ((j1 : ℕ) - 1))
          (by rw [hgrid]; exact hcon.le)
        have : fc ((j1 : ℕ) - 1) ≤ η * n := this
        nlinarith
      · have : (j1 : ℕ) = 0 := by omega
        simp only [coarseGrid, this, Nat.cast_zero, zero_mul, zero_sub]
        linarith
    · obtain ⟨hle, x, hx1, hx2⟩ := profile_spec X hη hη8 hR (coarseGrid_nonneg k j1)
        (F := F) (A := A) (k := k)
      set T := ⌊3 * (n : ℝ) / 64⌋₊
      have hfle : profile F k R η A X (coarseGrid k j1) ≤ T := by
        apply Nat.le_floor
        have : fc j1 ≤ n / 32 + τc := hup
        simp only [hfc] at this
        linarith
      have hTn : T ≤ n := Nat.floor_le_of_le (by linarith)
      have hTr : (T : ℝ) ≤ 3 * n / 64 := Nat.floor_le (by positivity)
      have hρ : η + T / n ≤ 1 / 16 := by
        have : (T : ℝ) / n ≤ 3 / 64 := by rw [div_le_iff₀ hn]; linarith
        linarith
      have hxT := F.mono k R η A X _ _ hfle hx1
      have hsn := hsound.2 T hTn (by linarith) x hxT
      have hψ : psi (η + T / n) ≤ psi (1 / 16) :=
        psi_mono (by positivity) hρ (by norm_num)
      have hl1 := l1_le_of_sparseNorm hμ x (k := k)
      have hx2' : l1Norm x ≤ coarseGrid k j1 := hx2
      have : Real.sqrt k * sparseNorm k (x - μs) ≤ C0 * Real.sqrt k := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hsn.trans (mul_le_mul_of_nonneg_left hψ hC.le)) hsk.le
      linarith
  -- fine run
  have hfine : ∀ j1 : Fin (coarseJ R + 1), ¬ bad1 j1 →
      (∑ j ∈ Finset.univ.filter (fun j : Fin (fineJ Crob η + 1) => τf < crossScore
          (fun i => (profile F k R η A X (fineGrid k δ0 (coarseGrid k j1) i) : ℝ)) (2 * η * n) j),
          fineMass F k R η ε Crob A X j1 j ≤ β / 2) ∧
      ∀ j2 : Fin (fineJ Crob η + 1), ¬ τf < crossScore
          (fun i => (profile F k R η A X (fineGrid k δ0 (coarseGrid k j1) i) : ℝ)) (2 * η * n) j2 →
        RadiusGood F k R η Crob A μs X (radiusOf k Crob η j1 j2) := by
    intro j1 hj1
    obtain ⟨hLm, hLp⟩ := hgood1 j1 hj1
    set f2 : ℕ → ℝ := fun i => (profile F k R η A X (fineGrid k δ0 (coarseGrid k j1) i) : ℝ)
      with hf2
    have hJf : Ls ≤ fineGrid k δ0 (coarseGrid k j1) (fineJ Crob η) := by
      unfold fineGrid fineJ
      have hceil : (1 + C0) / δ0 ≤ ⌈(1 + C0) / δ0⌉₊ := Nat.le_ceil _
      have h1 : ((1 + C0) / δ0 + 1) * Real.sqrt k * δ0 ≤
          ((⌈(1 + C0) / δ0⌉₊ + 1 : ℕ) : ℝ) * Real.sqrt k * δ0 := by
        push_cast
        gcongr
      have h2 : ((1 + C0) / δ0 + 1) * Real.sqrt k * δ0 =
          (1 + C0) * Real.sqrt k + Real.sqrt k * δ0 := by
        field_simp
      have h3 := le_max_right 0 (coarseGrid k j1 - Real.sqrt k)
      have : 0 ≤ Real.sqrt k * δ0 := by positivity
      rw [hC0] at hLp h2 h1
      simp only [hδ0] at h1 h2 ⊢
      linarith
    have hf2J : f2 (fineJ Crob η) ≤ 2 * η * n := by
      have := profile_le_eta hsound hη hη1 hJf
      simp only [hf2]
      nlinarith
    obtain ⟨j0', hj0'⟩ := crossScore_exists_zero (J := fineJ Crob η) hf2J
    refine ⟨?_, ?_⟩
    · exact expMass_tail (lam := ε / 4 / 2) (by positivity) (j0 := j0') hj0' (β := β / 2)
        (by positivity)
    · intro j2 hj2
      have hΓ := not_lt.1 hj2
      obtain ⟨hup, hlow⟩ := crossScore_le_imp hΓ
      have hτf' : τf ≤ η * n / 2 := hτf
      refine ⟨?_, ?_⟩
      · have : f2 j2 ≤ 2 * η * n + τf := hup
        simp only [hf2] at this
        unfold radiusOf
        linarith
      · unfold radiusOf
        by_cases hj : 1 ≤ (j2 : ℕ)
        · have h1 := hlow hj
          have hlt : fineGrid k δ0 (coarseGrid k j1) ((j2 : ℕ) - 1) < Ls := by
            by_contra hcon
            push Not at hcon
            have := profile_le_eta hsound hη hη1 hcon
            have : f2 ((j2 : ℕ) - 1) ≤ η * n := this
            have hηn : 0 < η * n := by positivity
            linarith
          have hstep : fineGrid k δ0 (coarseGrid k j1) j2 =
              fineGrid k δ0 (coarseGrid k j1) ((j2 : ℕ) - 1) + Real.sqrt k * δ0 := by
            unfold fineGrid
            rw [Nat.cast_sub hj]; ring
          rw [hstep]; linarith
        · have : (j2 : ℕ) = 0 := by omega
          simp only [fineGrid, this, Nat.cast_zero, zero_mul, add_zero]
          have : 0 ≤ Real.sqrt k * δ0 := by positivity
          linarith
  -- assemble
  have hsplit : ∀ j1 : Fin (coarseJ R + 1),
      ∑ j2 : Fin (fineJ Crob η + 1),
          (if ¬ RadiusGood F k R η Crob A μs X (radiusOf k Crob η j1 j2) then
            coarseMass F k R η ε A X j1 * fineMass F k R η ε Crob A X j1 j2 else 0) ≤
        (if bad1 j1 then coarseMass F k R η ε A X j1 else 0) +
          coarseMass F k R η ε A X j1 * (β / 2) := by
    intro j1
    have hp1 := coarseMass_nonneg (F := F) k R η ε A X j1
    by_cases hb : bad1 j1
    · simp only [hb, ↓reduceIte]
      calc ∑ j2 : Fin (fineJ Crob η + 1), (if ¬ RadiusGood F k R η Crob A μs X
              (radiusOf k Crob η j1 j2) then coarseMass F k R η ε A X j1 *
                fineMass F k R η ε Crob A X j1 j2 else 0)
          ≤ ∑ j2, coarseMass F k R η ε A X j1 * fineMass F k R η ε Crob A X j1 j2 :=
            Finset.sum_le_sum fun j2 _ => by
              split_ifs
              · exact mul_nonneg hp1 (fineMass_nonneg k R η ε Crob A X _ _)
              · exact le_rfl
        _ = coarseMass F k R η ε A X j1 := by rw [← Finset.mul_sum, sum_fineMass, mul_one]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · simp only [hb, ↓reduceIte, zero_add]
      obtain ⟨htail2, hgood2⟩ := hfine j1 hb
      calc ∑ j2 : Fin (fineJ Crob η + 1), (if ¬ RadiusGood F k R η Crob A μs X
              (radiusOf k Crob η j1 j2) then coarseMass F k R η ε A X j1 *
                fineMass F k R η ε Crob A X j1 j2 else 0)
          ≤ ∑ j2 ∈ Finset.univ.filter (fun j : Fin (fineJ Crob η + 1) => τf < crossScore
              (fun i => (profile F k R η A X (fineGrid k δ0 (coarseGrid k j1) i) : ℝ))
                (2 * η * n) j),
              coarseMass F k R η ε A X j1 * fineMass F k R η ε Crob A X j1 j2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun j2 _ => ?_
            by_cases hg : RadiusGood F k R η Crob A μs X (radiusOf k Crob η j1 j2)
            · simp only [hg, not_true_eq_false, ↓reduceIte]
              split_ifs
              · exact mul_nonneg hp1 (fineMass_nonneg k R η ε Crob A X _ _)
              · exact le_rfl
            · have hb2 : τf < crossScore (fun i => (profile F k R η A X
                  (fineGrid k δ0 (coarseGrid k j1) i) : ℝ)) (2 * η * n) j2 := by
                by_contra h; exact hg (hgood2 j2 h)
              simp only [hg, not_false_eq_true, ↓reduceIte, hb2, le_refl]
        _ = coarseMass F k R η ε A X j1 * ∑ j2 ∈ Finset.univ.filter
              (fun j : Fin (fineJ Crob η + 1) => τf < crossScore
                (fun i => (profile F k R η A X (fineGrid k δ0 (coarseGrid k j1) i) : ℝ))
                (2 * η * n) j), fineMass F k R η ε Crob A X j1 j2 := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left htail2 hp1
  calc ∑ q ∈ Finset.univ.filter (fun q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1) =>
          ¬ RadiusGood F k R η Crob A μs X (radiusOf k Crob η q.1 q.2)),
        coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2
      = ∑ j1 : Fin (coarseJ R + 1), ∑ j2 : Fin (fineJ Crob η + 1),
          (if ¬ RadiusGood F k R η Crob A μs X (radiusOf k Crob η j1 j2) then
            coarseMass F k R η ε A X j1 * fineMass F k R η ε Crob A X j1 j2 else 0) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
    _ ≤ ∑ j1 : Fin (coarseJ R + 1), ((if bad1 j1 then coarseMass F k R η ε A X j1 else 0) +
          coarseMass F k R η ε A X j1 * (β / 2)) := Finset.sum_le_sum fun j1 _ => hsplit j1
    _ = ∑ j1 ∈ Finset.univ.filter bad1, coarseMass F k R η ε A X j1 + β / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_coarseMass, one_mul,
          Finset.sum_filter]
    _ ≤ β / 2 + β / 2 := by linarith
    _ = β := by ring

end SparseMean
