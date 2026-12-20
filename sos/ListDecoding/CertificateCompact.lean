module

public import ListDecoding.CertificateScoreOracles

/-!
# Attainment of the finite certificate deficit
-/

@[expose] public section

open SoS MvPolynomial Finset

namespace ListDecoding

theorem rawCertificateEvaluation_read (p : CertificateProgramParams)
    (L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ)
    (hL : L 1 = 1) (g : SelectionPoly p.layout.records p.layout.Auxiliary)
    (hg : g.totalDegree ≤ p.degree) :
    rawCertificateEvaluation p (readCertificateMoments p L) g = L g := by
  change normalizedMomentMap p.layout.size p.degree (readCertificateMoments p L)
    (rename p.layout.selectionEquiv g) = L g
  rw [readCertificateMoments_eq p L hL _ ((totalDegree_rename_le _ _).trans hg), rename_rename]
  simp

private theorem localCertificate_congr_of_eval {σ : Type*}
    {L L' : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g : MvPolynomial σ ℝ} {s : ℝ}
    (he : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ D → L' f = L f)
    (h : LocalCertificate L D g s) : LocalCertificate L' D g s := by
  intro f hf
  have hm := totalDegree_mul g (f ^ 2)
  have hp := totalDegree_pow f 2
  rw [he _ (by omega)]
  exact h f hf

private theorem equalityCertificate_congr_of_eval {σ : Type*}
    {L L' : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g : MvPolynomial σ ℝ} {s : ℝ}
    (he : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ D → L' f = L f)
    (h : EqualityCertificate L D g s) : EqualityCertificate L' D g s :=
  ⟨localCertificate_congr_of_eval he h.1, localCertificate_congr_of_eval he h.2⟩

theorem ScoreCertificate.readMoments {q : ℕ} {p : CertificateProgramParams}
    {X : QData p.layout.records p.layout.dimension} {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℝ}
    {θ : Vec q} {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (h : ScoreCertificate (rawCertificateSystem p Z) X k T θ L) (hD : 2 ≤ p.degree) :
    ScoreCertificate (rawCertificateSystem p Z) X k T θ
      (rawCertificateEvaluation p (readCertificateMoments p L)) := by
  let S := rawCertificateSystem p Z
  let y := readCertificateMoments p L
  let L' := rawCertificateEvaluation p y
  have he (f : SelectionPoly p.layout.records p.layout.Auxiliary) (hf : f.totalDegree ≤ S.degree) :
      L' f = L f := rawCertificateEvaluation_read p L h.normalization f hf
  have hsk : S.sketch L' = S.sketch L := by
    calc
      _ = certificateSketch p Z y := by
        ext i
        exact rawCertificateEvaluation_sketch p Z y i
      _ = _ := readCertificateMoments_sketch p Z L h.normalization hD
  refine ⟨rawCertificateEvaluation_one p y, ?_, localCertificate_congr_of_eval he h.positive,
    fun i => localCertificate_congr_of_eval he (h.weightLower i),
    fun i => localCertificate_congr_of_eval he (h.weightUpper i),
    fun i => equalityCertificate_congr_of_eval he (h.boolean i),
    fun i j => equalityCertificate_congr_of_eval he (h.agreement i j),
    fun f hf => localCertificate_congr_of_eval he (h.auxiliaryIneq f hf),
    fun f hf => equalityCertificate_congr_of_eval he (h.auxiliaryEq f hf),
    localCertificate_congr_of_eval he h.cardinalLower, localCertificate_congr_of_eval he h.cardinalUpper,
    ?_, ?_, ?_⟩
  · rw [rawCertificateEvaluation_momentBound, ← readCertificateMoments_norm p Z L h.normalization]
    exact h.momentBound
  · have hw (i : Fin p.layout.records) : L' (MvPolynomial.X (Sum.inl i)) = L (MvPolynomial.X (Sum.inl i)) :=
      he _ ((totalDegree_X _).le.trans (by exact (show 1 ≤ p.degree by omega)))
    change (∑ i : Fin p.layout.records, L' (MvPolynomial.X (Sum.inl i)) ^ 2) ≤ _
    simp_rw [hw]
    exact h.spread
  · rw [hsk]
    exact h.proximity
  · rw [hsk]
    exact h.radius

theorem continuous_rawCertificateEvaluation (p : CertificateProgramParams)
    (f : SelectionPoly p.layout.records p.layout.Auxiliary) :
    Continuous (fun y : Fin p.moments → ℝ => rawCertificateEvaluation p y f) := by
  let g := rename p.layout.selectionEquiv f
  change Continuous (fun y : Fin p.moments → ℝ => normalizedMomentMap p.layout.size p.degree y g)
  simp only [normalizedMomentMap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    MvPolynomial.lcoeff_apply, smul_eq_mul]
  fun_prop

private theorem isClosed_all {U : Type*} {I : Sort*} [TopologicalSpace U] {f : I → U → Prop}
    (h : ∀ i, IsClosed {x | f i x}) : IsClosed {x | ∀ i, f i x} := by
  rw [show {x | ∀ i, f i x} = ⋂ i, {x | f i x} by ext x; simp]
  exact isClosed_iInter h

theorem continuous_rawCertificateSketch {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) :
    Continuous (fun y : Fin p.moments → ℝ => (rawCertificateSystem p Z).sketch (rawCertificateEvaluation p y)) := by
  change Continuous (fun y : Fin p.moments → ℝ => WithLp.toLp 2
    (fun i : Fin q => rawCertificateEvaluation p y
      (rename Sum.inr ((rawCertificateSystem p Z).sketchCoordinates i))))
  exact (PiLp.continuous_toLp _ _).comp
    (continuous_pi fun _ => continuous_rawCertificateEvaluation p _)

private theorem isClosed_localCertificate {U σ : Type*} [TopologicalSpace U]
    (L : U → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ) (s : U → ℝ)
    (hL : ∀ g, Continuous (fun u => L u g)) (hs : Continuous s) (g : MvPolynomial σ ℝ) :
    IsClosed {x | LocalCertificate (L x) D g (s x)} := by
  have hEq : {x | LocalCertificate (L x) D g (s x)} =
      ⋂ f : MvPolynomial σ ℝ, ⋂ _ : g.totalDegree + 2 * f.totalDegree ≤ D,
        {x | -(s x * coeffNorm f ^ 2) ≤ L x (g * f ^ 2)} := by
    ext u
    simp [LocalCertificate]
  rw [hEq]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le ((hs.mul continuous_const).neg) (hL (g * f ^ 2))

set_option maxHeartbeats 1800000 in
theorem isClosed_scoreCertificate {n d q : ℕ} {ι : Type} {U : Type*} [TopologicalSpace U]
    (S : CertificateSystem n d q ι) (X : QData n d) (k : ℝ)
    (T : U → ℝ) (quo : U → Vec q) (L : U → SelectionPoly n ι →ₗ[ℝ] ℝ)
    (hT : Continuous T) (hquo : Continuous quo) (hL : ∀ g, Continuous (fun x => L x g))
    (hsk : Continuous (fun x => S.sketch (L x))) :
    IsClosed {x | ScoreCertificate S X k (T x) (quo x) (L x)} := by
  let s := fun x => S.ν * T x
  let b := fun x => (1 + S.inliers - k) * s x
  have hs : Continuous s := continuous_const.mul hT
  have hb : Continuous b := continuous_const.mul hs
  have hc (g : SelectionPoly n ι) : IsClosed {x | LocalCertificate (L x) S.degree g (s x)} :=
    isClosed_localCertificate L S.degree s hL hs g
  have he (g : SelectionPoly n ι) : IsClosed {x | EqualityCertificate (L x) S.degree g (s x)} :=
    (hc g).inter (hc (-g))
  have hcard (g : SelectionPoly n ι) : IsClosed {x | LocalCertificate (L x) S.degree g (b x)} :=
    isClosed_localCertificate L S.degree b hL hb g
  have c1 : IsClosed {x | L x 1 = 1} := isClosed_eq (hL 1) continuous_const
  have c2 : IsClosed {x | (∑ a ∈ S.momentIndices, L x (monomial a 1) ^ 2) ≤
      (S.momentRadius + s x) ^ 2} :=
    isClosed_le (continuous_finsetSum S.momentIndices (fun i _ => (hL (monomial i 1)).pow 2))
      ((continuous_const.add hs).pow 2)
  have c3 := hc 1
  have c4 : IsClosed {x | ∀ i : Fin n,
      LocalCertificate (L x) S.degree (MvPolynomial.X (.inl i)) (s x)} :=
    by
      apply isClosed_all
      intro i
      exact hc (MvPolynomial.X (.inl i))
  have c5 : IsClosed {x | ∀ i : Fin n,
      LocalCertificate (L x) S.degree (1 - MvPolynomial.X (.inl i)) (s x)} :=
    by
      apply isClosed_all
      intro i
      exact hc _
  have c6 : IsClosed {x | ∀ i : Fin n,
      EqualityCertificate (L x) S.degree (MvPolynomial.X (.inl i) ^ 2 - MvPolynomial.X (.inl i)) (s x)} :=
    by
      apply isClosed_all
      intro i
      exact he _
  have c7 : IsClosed {x | ∀ i j, EqualityCertificate (L x) S.degree (agreementRow S.Y X i j) (s x)} :=
    by
      apply isClosed_all
      intro i
      apply isClosed_all
      intro j
      exact he (agreementRow S.Y X i j)
  have c8 : IsClosed {x | ∀ f ∈ S.ineq, LocalCertificate (L x) S.degree (rename Sum.inr f) (s x)} :=
    by
      apply isClosed_all
      intro f
      by_cases hf : f ∈ S.ineq
      · simpa [hf] using hc (rename Sum.inr f)
      · simp [hf]
  have c9 : IsClosed {x | ∀ f ∈ S.eqs, EqualityCertificate (L x) S.degree (rename Sum.inr f) (s x)} :=
    by
      apply isClosed_all
      intro f
      by_cases hf : f ∈ S.eqs
      · simpa [hf] using he (rename Sum.inr f)
      · simp [hf]
  have c10 := hcard (selectionSum n ι - C k)
  have c11 := hcard (C S.inliers - selectionSum n ι)
  have c12 : IsClosed {x | (∑ i : Fin n, L x (MvPolynomial.X (.inl i)) ^ 2) ≤
      (16 + S.ν) * T x * (1 + s x)} :=
    isClosed_le (continuous_finsetSum Finset.univ (fun i : Fin n => fun _ => (hL (MvPolynomial.X (.inl i))).pow 2))
      ((continuous_const.mul hT).mul (continuous_const.add hs))
  have c13 : IsClosed {x | ‖S.sketch (L x) - quo x‖ ≤ S.η + s x} :=
    isClosed_le ((hsk.sub hquo).norm) (continuous_const.add hs)
  have c14 : IsClosed {x | ‖S.sketch (L x)‖ ≤ 2 * S.R ^ 2 - S.η / 4 + s x} :=
    isClosed_le hsk.norm (continuous_const.add hs)
  change IsClosed {x | ScoreCertificate S X k (T x) (quo x) (L x)}
  apply closure_subset_iff_isClosed.mp
  intro x hx
  have atLimit {P : U → Prop} (hP : IsClosed {u | P u})
      (h : ∀ u, ScoreCertificate S X k (T u) (quo u) (L u) → P u) : P x :=
    (hP.closure_subset_iff.mpr (show {u | ScoreCertificate S X k (T u) (quo u) (L u)} ⊆
      {u | P u} from fun u hu => h u hu)) hx
  refine ⟨atLimit c1 (fun _ h => h.normalization),
    atLimit c2 (fun _ h => h.momentBound),
    atLimit c3 (fun _ h => h.positive),
    atLimit c4 (fun _ h => h.weightLower),
    atLimit c5 (fun _ h => h.weightUpper),
    atLimit c6 (fun _ h => h.boolean),
    atLimit c7 (fun _ h => h.agreement),
    atLimit c8 (fun _ h => h.auxiliaryIneq),
    atLimit c9 (fun _ h => h.auxiliaryEq),
    atLimit c10 (fun _ h => h.cardinalLower),
    atLimit c11 (fun _ h => h.cardinalUpper),
    atLimit c12 (fun _ h => h.spread),
    atLimit c13 (fun _ h => h.proximity),
    atLimit c14 (fun _ h => h.radius)⟩

/-- The thresholds with feasible bounded moments form a compact set once the cap is added.
A query is either fixed, or the sketch of the candidate certificate itself. -/
theorem compact_certificateThresholds {q : ℕ} (p : CertificateProgramParams)
    (X : QData p.layout.records p.layout.dimension) (Z : Fin q → ℕ → ℕ → ℚ)
    (k cap : ℝ) (hD : 2 ≤ p.degree) (hcap : 0 ≤ cap)
    (hν : 0 ≤ (p.nu : ℝ)) (hM : 0 ≤ (p.momentRadius : ℝ))
    (query : Vec q → Vec q) (hq : Continuous query) :
    IsCompact (feasibleThresholds cap (fun T => ∃ L,
      ScoreCertificate (rawCertificateSystem p Z) X k T
        (query ((rawCertificateSystem p Z).sketch L)) L)) := by
  let S := rawCertificateSystem p Z
  let C := ℝ × (Fin p.moments → ℝ)
  let L (u : C) := rawCertificateEvaluation p u.2
  let A : Set C := {u | u.1 ∈ Set.Icc 0 cap ∧
     ScoreCertificate S X k u.1 (query (S.sketch (L u))) (L u)}
  have hA : IsClosed A := by
    have hs := (continuous_rawCertificateSketch p Z).comp
      (continuous_snd : Continuous (Prod.snd : C → Fin p.moments → ℝ))
    change IsClosed ((Prod.fst : C → ℝ) ⁻¹' Set.Icc 0 cap ∩
      {u : C | ScoreCertificate S X k u.1 (query (S.sketch (L u))) (L u)})
    refine (isClosed_Icc.preimage (continuous_fst : Continuous (Prod.fst : C → ℝ))).inter ?_
    exact isClosed_scoreCertificate S X k Prod.fst (fun u : C => query (S.sketch (L u))) L
      continuous_fst (hq.comp hs) (fun g => (continuous_rawCertificateEvaluation p g).comp continuous_snd)
      hs
  let bound := (p.momentRadius : ℝ) + (p.nu : ℝ) * cap
  have hAc : IsCompact A := by
    have hbox : IsCompact (Set.Icc ((0 : ℝ), fun _ : Fin p.moments => -bound)
        (cap, fun _ : Fin p.moments => bound)) := isCompact_Icc
    refine hbox.of_isClosed_subset hA ?_
    intro u hu
    obtain ⟨hT, hL⟩ := hu
    have hm := hL.momentBound
    change (∑ a ∈ (rawCertificateSystem p Z).momentIndices, rawCertificateEvaluation p u.2 (monomial a 1) ^ 2) ≤ _ at hm
    rw [rawCertificateEvaluation_momentBound] at hm
    change 1 + ∑ r, u.2 r ^ 2 ≤ ((p.momentRadius : ℝ) + (p.nu : ℝ) * u.1) ^ 2 at hm
    have hsmall : 0 ≤ (p.momentRadius : ℝ) + (p.nu : ℝ) * u.1 :=
      add_nonneg hM (mul_nonneg hν hT.1)
    have hle : (p.momentRadius : ℝ) + (p.nu : ℝ) * u.1 ≤ bound :=
      add_le_add_right (mul_le_mul_of_nonneg_left hT.2 hν) _
    have hcoord (j : Fin p.moments) : -bound ≤ u.2 j ∧ u.2 j ≤ bound := by
      have hh : u.2 j ^ 2 ≤ ∑ i, u.2 i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have hb : 0 ≤ bound := hsmall.trans hle
      have hsq : (u.2 j) ^ 2 ≤ bound ^ 2 := by
        have he := pow_le_pow_left₀ hsmall hle 2
        linarith only [hh, hm, he]
      apply abs_le.mp
      apply (sq_le_sq₀ (abs_nonneg _) hb).mp
      rwa [sq_abs]
    exact ⟨⟨hT.1, fun j => (hcoord j).1⟩, ⟨hT.2, fun j => (hcoord j).2⟩⟩
  let F := fun T => ∃ L, ScoreCertificate S X k T (query (S.sketch L)) L
  have hEq : feasibleThresholds cap F = insert cap (Prod.fst '' A) := by
    ext τ
    constructor
    · rintro (rfl | ⟨h₀, h₁, Λ, hΛ⟩)
      · exact Set.mem_insert _ _
      · let y := readCertificateMoments p Λ
        have hR := hΛ.readMoments hD
        have hsk : S.sketch (rawCertificateEvaluation p y) = S.sketch Λ := by
          calc
            _ = certificateSketch p Z y := by
              ext i
              exact rawCertificateEvaluation_sketch p Z y i
            _ = _ := readCertificateMoments_sketch p Z Λ hΛ.normalization hD
        exact Set.mem_insert_of_mem _ ⟨(τ, y), ⟨⟨h₀, h₁⟩, hsk.symm ▸ hR⟩, rfl⟩
    · intro ht
      rcases Set.mem_insert_iff.mp ht with rfl | ⟨⟨r, y⟩, ⟨⟨h₀, h₁⟩, h⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h₀, h₁, _, h⟩
  change IsCompact (feasibleThresholds cap F)
  rw [hEq]
  exact (hAc.image continuous_fst).insert _

theorem cappedDeficit_attained {q : ℕ} (p : CertificateProgramParams)
    (X : QData p.layout.records p.layout.dimension) (Z : Fin q → ℕ → ℕ → ℚ)
    (k cap : ℝ) (hD : 2 ≤ p.degree) (hcap : 0 ≤ cap)
    (hν : 0 ≤ (p.nu : ℝ)) (hM : 0 ≤ (p.momentRadius : ℝ))
    (query : Vec q → Vec q) (hq : Continuous query) :
    let S := rawCertificateSystem p Z
    let F := fun T => ∃ L, ScoreCertificate S X k T (query (S.sketch L)) L
    let σ := cappedDeficit cap F
    σ = cap ∨ F σ := by
  intro S F σ
  let A := feasibleThresholds cap F
  have hc : IsCompact A := compact_certificateThresholds p X Z k cap hD hcap hν hM query hq
  have hcapMem : cap ∈ A := Or.inl rfl
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn ⟨cap, hcapMem⟩ continuous_id.continuousOn
  have hzmin : ∀ x ∈ A, z ≤ x := isMinOn_iff.mp hmin
  have hEq : sInf A = z := le_antisymm (csInf_le ⟨z, hzmin⟩ hz) (le_csInf ⟨z, hz⟩ hzmin)
  change sInf A = cap ∨ F (sInf A)
  rw [hEq]
  rcases hz with h | ⟨_, _, h⟩
  · exact Or.inl h
  · exact Or.inr h

end ListDecoding
