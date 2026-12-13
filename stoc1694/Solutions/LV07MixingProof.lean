import Solutions.MixingKernelSplit
import Solutions.MixingProfile
import Solutions.SConductanceBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PurePrivacy1694.Cited

variable {n : ℕ}

private abbrev Purifies (π : Measure (E n)) :=
  ∀ (σ : Measure (E n)) [IsProbabilityMeasure σ] (f : E n → ℝ), Measurable f →
    (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    ∃ A : Set (E n), MeasurableSet A ∧ π.real A = ∫ x, f x ∂π ∧ (∫ x, f x ∂σ) ≤ σ.real A

private lemma abs_purify (π σ : Measure (E n)) [IsProbabilityMeasure π] [IsProbabilityMeasure σ]
    (pur : Purifies π) {f : E n → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∃ A : Set (E n), MeasurableSet A ∧ π.real A = ∫ x, f x ∂π ∧
      |(∫ x, f x ∂σ) - ∫ x, f x ∂π| ≤ |σ.real A - π.real A| := by
  by_cases h : (∫ x, f x ∂π) ≤ ∫ x, f x ∂σ
  · obtain ⟨A, hA, he, hh⟩ := pur σ f hf hf0 hf1
    refine ⟨A, hA, he, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h), he]
    exact (sub_le_sub_right hh _).trans (le_abs_self _)
  · let g := fun x => 1 - f x
    have hg0 (x) : 0 ≤ g x := sub_nonneg.mpr (hf1 x)
    have hg1 (x) : g x ≤ 1 := sub_le_self _ (hf0 x)
    have hg (μ : Measure (E n)) [IsProbabilityMeasure μ] :
        (∫ x, g x ∂μ) = 1 - ∫ x, f x ∂μ := by
      dsimp only [g]
      rw [integral_sub (integrable_const _) (mixing_unit_integrable μ hf hf0 hf1)]
      simp
    obtain ⟨B, hB, he, hh⟩ := pur σ g (measurable_const.sub hf) hg0 hg1
    rw [hg] at he hh
    refine ⟨Bᶜ, hB.compl, ?_, ?_⟩
    · rw [probReal_compl_eq_one_sub hB, he]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), probReal_compl_eq_one_sub hB,
        probReal_compl_eq_one_sub hB]
      exact (by linarith : -((∫ x, f x ∂σ) - ∫ x, f x ∂π) ≤
        -((1-σ.real B)-(1-π.real B))).trans (neg_le_abs _)

/-- The contraction factor for symmetric displacements of a square root. -/
private lemma sqrtPair_contraction (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    (Real.sqrt (1 - 2*b) + Real.sqrt (1 + 2*b)) / 2 ≤ 1 - b^2/2 := by
  let u := Real.sqrt (1 - 2*b)
  let v := Real.sqrt (1 + 2*b)
  have hu : u^2 = 1 - 2*b := Real.sq_sqrt (by linarith)
  have hv : v^2 = 1 + 2*b := Real.sq_sqrt (by linarith)
  have hb2 : b^2 ≤ 1/4 := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
  have huv_sq : (u*v)^2 = 1 - 4*b^2 := by rw [mul_pow, hu, hv]; ring
  have huv : u*v ≤ 1 - 2*b^2 := by
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith [sq_nonneg (b^2)]
  change (u+v)/2 ≤ 1 - b^2/2
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith [sq_nonneg (b^2)]

private noncomputable def radius (s t : ℝ) := Real.sqrt (min t (1-t) - s)

private lemma radius_shift {s t φ : ℝ} (h : s ≤ min t (1-t)) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1/2) :
    (radius s (t-2*(φ*(min t (1-t)-s))) + radius s (t+2*(φ*(min t (1-t)-s)))) / 2 ≤
      radius s t * (1-φ^2/2) := by
  let r := min t (1-t) - s
  have hr : 0 ≤ r := sub_nonneg.mpr h
  let a := φ*r
  have hshift : radius s (t-2*a) + radius s (t+2*a) ≤
      Real.sqrt (r-2*a) + Real.sqrt (r+2*a) := by
    by_cases ht : t ≤ 1-t
    · apply add_le_add <;> apply Real.sqrt_le_sqrt
      · have hh := min_le_left (t-2*a) (1-(t-2*a))
        dsimp only [r]; rw [min_eq_left ht]; linarith
      · have hh := min_le_left (t+2*a) (1-(t+2*a))
        dsimp only [r]; rw [min_eq_left ht]; linarith
    · rw [add_comm (Real.sqrt (r-2*a))]
      apply add_le_add <;> apply Real.sqrt_le_sqrt
      · have hh := min_le_right (t-2*a) (1-(t-2*a))
        dsimp only [r]; rw [min_eq_right (le_of_not_ge ht)]; linarith
      · have hh := min_le_right (t+2*a) (1-(t+2*a))
        dsimp only [r]; rw [min_eq_right (le_of_not_ge ht)]; linarith
  apply (div_le_div_of_nonneg_right hshift (by norm_num : (0:ℝ) ≤ 2)).trans
  change (Real.sqrt (r-2*a) + Real.sqrt (r+2*a))/2 ≤ Real.sqrt r * (1-φ^2/2)
  have hminus : r-2*a = r*(1-2*φ) := by dsimp only [a]; ring
  have hplus : r+2*a = r*(1+2*φ) := by dsimp only [a]; ring
  rw [hminus, hplus, Real.sqrt_mul hr, Real.sqrt_mul hr]
  calc _ = Real.sqrt r * ((Real.sqrt (1-2*φ) + Real.sqrt (1+2*φ))/2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left
            (sqrtPair_contraction φ hφ hφ1) (Real.sqrt_nonneg _)

private lemma small_error_le (π σ : Measure (E n)) [IsProbabilityMeasure π] [IsProbabilityMeasure σ]
    {s : ℝ} {A : Set (E n)} (hA : MeasurableSet A) (hAs : π.real A ≤ s) :
    |σ.real A - π.real A| ≤ startError σ π s := by
  apply le_ciSup (f := fun B : {B : Set (E n) // MeasurableSet B ∧ (π B).toReal ≤ s} =>
    |(σ B.1).toReal - (π B.1).toReal|) _ ⟨A,hA,hAs⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨B,rfl⟩
  change |σ.real B.1 - π.real B.1| ≤ 1
  rw [abs_le]
  have h1 : σ.real B.1 ≤ 1 := measureReal_le_one
  have h2 : π.real B.1 ≤ 1 := measureReal_le_one
  constructor <;> linarith [measureReal_nonneg (μ := π) (s := B.1),
    measureReal_nonneg (μ := σ) (s := B.1)]

private lemma initial_profile (π σ : Measure (E n)) [IsProbabilityMeasure π] [IsProbabilityMeasure σ]
    (pur : Purifies π) {s : ℝ} (hs : 0 < s) (S : Set (E n)) (hS : MeasurableSet S) :
    |σ.real S - π.real S| ≤ startError σ π s + startError σ π s / s * radius s (π.real S) := by
  let H := startError σ π s
  have hH : 0 ≤ H := (abs_nonneg _).trans (small_error_le π σ MeasurableSet.empty (by simpa using hs.le))
  have half_profile (A : Set (E n)) (hA : MeasurableSet A) :
      |σ.real A - π.real A| ≤ H + H/s * Real.sqrt (π.real A - s) := by
    by_cases hAs : π.real A ≤ s
    · exact (small_error_le π σ hA hAs).trans (le_add_of_nonneg_right (by positivity))
    have hpos : 0 < π.real A := hs.trans (lt_of_not_ge hAs)
    let k := s / π.real A
    have hk0 : 0 ≤ k := div_nonneg hs.le hpos.le
    have hk1 : k ≤ 1 := (div_le_one hpos).mpr (le_of_not_ge hAs)
    let f : E n → ℝ := A.indicator (fun _ => k)
    have hf : Measurable f := measurable_const.indicator hA
    have hf0 (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => hk0) _
    have hf1 (x) : f x ≤ 1 := by by_cases hx : x ∈ A <;> simp [f, hx, hk1]
    have hfμ (μ : Measure (E n)) : (∫ x, f x ∂μ) = μ.real A * k := by
      rw [show (∫ x, f x ∂μ) = μ.real A • k from integral_indicator_const k hA]
      rfl
    have hkπ : π.real A * k = s := by dsimp [k]; field_simp
    obtain ⟨B, hB, hmass, hdisc⟩ := abs_purify π σ pur hf hf0 hf1
    rw [hfμ, hkπ] at hmass
    have hh := hdisc.trans (small_error_le π σ hB hmass.le)
    rw [hfμ, hfμ, ← sub_mul, abs_mul, abs_of_nonneg hk0] at hh
    change |σ.real A - π.real A| * (s / π.real A) ≤ H at hh
    have hx : |σ.real A - π.real A| * s ≤ H * π.real A := by
      rw [← mul_div_assoc] at hh
      exact (div_le_iff₀ hpos).mp hh
    have hlin : |σ.real A - π.real A| ≤ H/s * π.real A := by
      calc _ ≤ (H * π.real A)/s := (le_div_iff₀ hs).2 hx
           _ = _ := by ring
    have ht0 : 0 ≤ π.real A - s := sub_nonneg.mpr (le_of_not_ge hAs)
    have ht1 : π.real A - s ≤ 1 := by linarith [measureReal_le_one (μ := π) (s := A)]
    have hroot : π.real A - s ≤ Real.sqrt (π.real A - s) :=
      Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)])
    calc _ ≤ H/s * π.real A := hlin
         _ = H + H/s * (π.real A - s) := by field_simp; ring
         _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hroot (div_nonneg hH hs.le)) _
  by_cases hleft : π.real S ≤ 1-π.real S
  · simpa [radius, min_eq_left hleft, H] using half_profile S hS
  · have hc := half_profile Sᶜ hS.compl
    rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at hc
    have he : 1 - σ.real S - (1 - π.real S) = -(σ.real S - π.real S) := by ring
    rw [he, abs_neg] at hc
    simpa [radius, min_eq_right (le_of_not_ge hleft), H] using hc

private lemma s_cut_bound (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (π : Measure (E n)) [IsProbabilityMeasure π] (hstat : π.bind P = π)
    (s : ℝ) (A : Set (E n)) (hA : MeasurableSet A) (hs : s < min (π.real A) (1-π.real A)) :
    sConductance P π s * (min (π.real A) (1-π.real A) - s) ≤ ergodicFlow P π A := by
  have hside {B : Set (E n)} (hB : MeasurableSet B) (hsB : s < π.real B) (hhalf : π.real B ≤ 1/2) :
      sConductance P π s * (π.real B - s) ≤ ergodicFlow P π B := by
    apply (le_div_iff₀ (sub_pos.mpr hsB)).mp
    unfold sConductance
    have hbdd : BddBelow (Set.range fun C : {C : Set (E n) // MeasurableSet C ∧
        s < (π C).toReal ∧ (π C).toReal ≤ 1/2} =>
          ergodicFlow P π C.1 / ((π C.1).toReal - s)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨C,rfl⟩
      exact div_nonneg (integral_nonneg (fun _ => ENNReal.toReal_nonneg))
        (sub_nonneg.mpr C.2.2.1.le)
    exact ciInf_le hbdd ⟨B,hB,hsB,hhalf⟩
  by_cases h : π.real A ≤ 1-π.real A
  · rw [min_eq_left h] at hs ⊢
    exact hside hA hs (by linarith)
  · rw [min_eq_right (le_of_not_ge h)] at hs ⊢
    have hc := probReal_compl_eq_one_sub (μ := π) hA
    have hh := hside hA.compl (by rw [hc]; exact hs) (by rw [hc]; linarith)
    rwa [hc, mixing_flow_compl P π hstat hA] at hh

private lemma mixing_induction (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (π σ₀ : Measure (E n)) [IsProbabilityMeasure π] [IsProbabilityMeasure σ₀]
    (hstat : π.bind P = π) (hlazy : ∀ x, (1/2 : ℝ≥0∞) ≤ P x {x})
    (pur : Purifies π) {s : ℝ} (hs : 0 < s)
    (hφ : 0 ≤ sConductance P π s) (hφ1 : sConductance P π s ≤ 1/2)
    (A : Set (E n)) (hA : MeasurableSet A) (m : ℕ) :
    |(stepLaw P σ₀ m).real A - π.real A| ≤
      startError σ₀ π s + startError σ₀ π s/s * (1-(sConductance P π s)^2/2)^m := by
  let H := startError σ₀ π s
  let φ := sConductance P π s
  let q := 1 - φ^2/2
  let curve := fun (k : ℕ) (t : ℝ) => H + (H/s*q^k) * radius s t
  have hH : 0 ≤ H := (abs_nonneg _).trans (small_error_le π σ₀ MeasurableSet.empty (by simpa using hs.le))
  have hq : 0 ≤ q := by dsimp only [q, φ]; nlinarith [mul_nonneg hφ (sub_nonneg.mpr hφ1)]
  have hC (k : ℕ) : 0 ≤ H/s*q^k := mul_nonneg (div_nonneg hH hs.le) (pow_nonneg hq k)
  have ihAll (k : ℕ) : ∀ S : Set (E n), MeasurableSet S →
      |(stepLaw P σ₀ k).real S - π.real S| ≤ curve k (π.real S) := by
    induction k with
    | zero =>
      intro S hS
      simpa [stepLaw, curve, H] using initial_profile π σ₀ pur hs S hS
    | succ k ih =>
      intro S hS
      let σ := stepLaw P σ₀ k
      let _ : IsProbabilityMeasure σ := mixing_step_probability P σ₀ k
      have ht (f : E n → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
          |(∫ x, f x ∂σ) - ∫ x, f x ∂π| ≤ curve k (∫ x, f x ∂π) := by
        obtain ⟨B,hB,he,hh⟩ := abs_purify π σ pur hf hf0 hf1
        exact hh.trans (he ▸ ih B hB)
      rw [mixing_step_succ]
      change |(σ.bind P).real S - π.real S| ≤ _
      let t := π.real S
      let r := min t (1-t) - s
      by_cases hr : r ≤ 0
      · have hflow0 : 0 ≤ ergodicFlow P π S := integral_nonneg (fun _ => ENNReal.toReal_nonneg)
        have hh := mixing_cut_step P π σ hstat hlazy (curve k) ht S hS 0 le_rfl hflow0
        have hz : radius s (π.real S) = 0 := Real.sqrt_eq_zero_of_nonpos hr
        simp [curve, hz] at hh ⊢
        linarith
      · have hrpos : 0 < r := lt_of_not_ge hr
        have hmid : s < min t (1-t) := sub_pos.mp hrpos
        let a := φ*r
        have ha0 : 0 ≤ a := mul_nonneg hφ hrpos.le
        have ha : a ≤ ergodicFlow P π S := s_cut_bound P π hstat s S hS hmid
        have he := mixing_cut_step P π σ hstat hlazy (curve k) ht S hS a ha0 ha
        have hz : (radius s (t-2*a) + radius s (t+2*a))/2 ≤ radius s t * q :=
          radius_shift hmid.le hφ hφ1
        have hz' := mul_le_mul_of_nonneg_left hz (hC k)
        change |(σ.bind P).real S - π.real S| ≤
          (H + (H/s*q^k)*radius s (t-2*a) + (H+(H/s*q^k)*radius s (t+2*a)))/2 at he
        change |(σ.bind P).real S - π.real S| ≤ H + (H/s*q^(k+1))*radius s t
        rw [pow_succ]
        linarith
  have h := ihAll m A hA
  have hrad : radius s (π.real A) ≤ 1 :=
    Real.sqrt_le_one.mpr (by have := min_le_left (π.real A) (1-π.real A)
                             linarith [measureReal_le_one (μ := π) (s := A)])
  exact h.trans (add_le_add_right (mul_le_of_le_one_right (hC m) hrad) _)

end PurePrivacy1694.Cited

namespace PurePrivacy1694

/-- The restricted Lovász–Vempala mixing estimate, for every initial probability
law and every measurable event. Stationarity alone supplies the cut-flow symmetry. -/
theorem lv07Mixing : Cited.LV07Mixing := by
  intro n P π σ₀ hP hπ hσ hnull hstat _hrev hlazy s hs hs1 A hA m
  obtain ⟨hφ, hφ1⟩ := Cited.mixing_sConductance_bounds P π hstat hlazy hs hs1
  refine Cited.mixing_induction P π σ₀ hstat hlazy ?_ hs hφ hφ1 A hA m
  intro σ hσ' f hf hf0 hf1
  exact Cited.mixing_purify π σ (fun _ hB _ hc0 hc1 => Cited.atomless_split π hB hc0 hc1)
    hf hf0 hf1

end PurePrivacy1694
