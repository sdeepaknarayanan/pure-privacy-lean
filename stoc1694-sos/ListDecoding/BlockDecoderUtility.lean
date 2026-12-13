module

public import ListDecoding.RadialProjection
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Block decoder utility from the three numerical decoder estimates. -/

@[expose] public section

namespace ListDecoding

open scoped BigOperators ENNReal
open MeasureTheory

noncomputable section

/-- The good retained indices for the decoder's threshold test. -/
def decoderGoodIndices {ι : Type*} (J : Finset ι) (distance : ι → ℝ) (r : ℝ) : Finset ι := by
  classical exact J.filter fun i => distance i ≤ r

/-- The ideal decoder sampling law with the exact rational weights on retained indices. -/
def decoderWeightLaw {ι : Type*} (J : Finset ι) (v : ι → ℚ)
    (hv : ∀ i ∈ J, 0 ≤ v i) (hW : 0 < ∑ i ∈ J, v i) : PMF ι := by
  classical
  let W : ℝ := ∑ i ∈ J, (v i : ℝ)
  have hW' : 0 < W := by dsimp [W]; exact_mod_cast hW
  refine PMF.ofFinset (fun i => if i ∈ J then ENNReal.ofReal ((v i : ℝ) / W) else 0) J ?_ ?_
  · have hcast (i : ι) (hi : i ∈ J) : (0 : ℝ) ≤ (v i : ℝ) := by exact_mod_cast hv i hi
    rw [Finset.sum_ite_mem, Finset.inter_self,
      ← ENNReal.ofReal_sum_of_nonneg (fun i hi => div_nonneg (hcast i hi) hW'.le),
      ← Finset.sum_div, div_self hW'.ne', ENNReal.ofReal_one]
  · intro i hi
    simp [hi]

theorem decoderWeightLaw_apply_of_mem {ι : Type*} {J : Finset ι} {v : ι → ℚ}
    (hv : ∀ i ∈ J, 0 ≤ v i) (hW : 0 < ∑ i ∈ J, v i) {i : ι} (hi : i ∈ J) :
    decoderWeightLaw J v hv hW i = ENNReal.ofReal ((v i : ℝ) / (∑ j ∈ J, (v j : ℝ))) := by
  classical
  simp [decoderWeightLaw, hi]

theorem decoderWeightLaw_apply_of_notMem {ι : Type*} {J : Finset ι} {v : ι → ℚ}
    (hv : ∀ i ∈ J, 0 ≤ v i) (hW : 0 < ∑ i ∈ J, v i) {i : ι} (hi : i ∉ J) :
    decoderWeightLaw J v hv hW i = 0 := by
  classical
  simp [decoderWeightLaw, hi]

open scoped Classical in
theorem decoderWeightLaw_event {ι : Type*} {J : Finset ι} {v : ι → ℚ}
    (hv : ∀ i ∈ J, 0 ≤ v i) (hW : 0 < ∑ i ∈ J, v i) (F : Set ι) :
    ((decoderWeightLaw J v hv hW).toOuterMeasure F).toReal =
      (∑ i ∈ (J.filter fun i => i ∈ F), (v i : ℝ)) / (∑ i ∈ J, (v i : ℝ)) := by
  classical
  let P := decoderWeightLaw J v hv hW
  let G := J.filter fun i => i ∈ F
  let W : ℝ := ∑ i ∈ J, (v i : ℝ)
  have hW' : 0 < W := by dsimp [W]; exact_mod_cast hW
  have hs : P.support ⊆ (J : Set ι) := by
    intro i hi
    by_contra hj
    exact (PMF.mem_support_iff _ _).mp hi (decoderWeightLaw_apply_of_notMem hv hW hj)
  have he : P.toOuterMeasure F = P.toOuterMeasure (G : Set ι) := by
    apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
    ext i
    simp only [Set.mem_inter_iff, Finset.mem_coe, G, Finset.mem_filter]
    exact ⟨fun ⟨hi, hp⟩ => ⟨⟨hs hp, hi⟩, hp⟩, fun ⟨⟨_, hi⟩, hp⟩ => ⟨hi, hp⟩⟩
  change (P.toOuterMeasure F).toReal = (∑ i ∈ G, (v i : ℝ)) / W
  rw [he, PMF.toOuterMeasure_apply_finset]
  have hpoint (i : ι) (hi : i ∈ G) : P i = ENNReal.ofReal ((v i : ℝ) / W) :=
    decoderWeightLaw_apply_of_mem hv hW (Finset.mem_filter.mp hi).1
  have hp (i : ι) (hi : i ∈ G) : 0 ≤ (v i : ℝ) / W := by
    apply div_nonneg _ hW'.le
    exact_mod_cast hv i (Finset.mem_filter.mp hi).1
  rw [Finset.sum_congr rfl hpoint, ← ENNReal.ofReal_sum_of_nonneg hp,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hp), ← Finset.sum_div]

private theorem decoder_radius_pow {t : ℕ} (ht : 2 ≤ t) {a K : ℝ} (ha : 0 < a) :
    (4 * K * a ^ (-(1 : ℝ) / (t : ℝ))) ^ t = (4 * K) ^ t / a := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  rw [mul_pow, ← Real.rpow_natCast (a ^ (-(1 : ℝ) / (t : ℝ))) t,
    ← Real.rpow_mul ha.le, div_mul_cancel₀ _ ht0, Real.rpow_neg_one, div_eq_mul_inv]

private theorem decoder_error_le {n : ℕ} (hn : 0 < n) {B a k E : ℝ}
    (hB : (n : ℝ) ≤ B) (ha : 1 / (n : ℝ) ≤ a) (hk : 1 ≤ k)
    (hE : E ≤ 1 / (100 * B ^ 2)) : E ≤ a * k / 100 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hBp : (0 : ℝ) < B := by linarith
  have hBn : (n : ℝ) ≤ B ^ 2 := by nlinarith only [hn', hB, mul_nonneg (by linarith : 0 ≤ B - 1) hBp.le]
  have ha' : 0 ≤ a := (by positivity : 0 ≤ 1 / (n : ℝ)).trans ha
  calc
    E ≤ 1 / (100 * B ^ 2) := hE
    _ ≤ 1 / (100 * (n : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith only [hBn])
    _ = (1 / (n : ℝ)) / 100 := by ring
    _ ≤ a / 100 := div_le_div_of_nonneg_right ha (by positivity)
    _ ≤ a * k / 100 := div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg ha' (sub_nonneg.mpr hk)])
      (by positivity)

/-- The first numerical estimate already ensures a positive total retained weight. -/
theorem decoder_retained_sum_pos {ι : Type*} {n : ℕ} (hn : 0 < n) {a k B E : ℝ}
    (ha₁ : a ≤ 1) (han : 1 / (n : ℝ) ≤ a) (hk : 1 ≤ k) (hB : (n : ℝ) ≤ B)
    (hE : E ≤ 1 / (100 * B ^ 2)) (J : Finset ι) (v : ι → ℚ)
    (hW : |(∑ i ∈ J, (v i : ℝ)) - k| ≤ E) : 0 < ∑ i ∈ J, v i := by
  have hE' := decoder_error_le hn hB han hk hE
  have hak : a * k ≤ k := by simpa using mul_le_mul_of_nonneg_right ha₁ (by linarith : 0 ≤ k)
  have hW' : 0 < ∑ i ∈ J, (v i : ℝ) := by
    linarith only [(abs_le.mp hW).1, hE', hak, hk]
  exact_mod_cast hW'

/-- The three numerical estimates give more than seventy percent of the block
inlier fraction as the ideal success probability. This is its unnormalized form. -/
theorem decoder_goodWeight_gt {ι : Type*} [DecidableEq ι] {n t : ℕ} (hn : 0 < n) (ht : 2 ≤ t)
    {a k K B E : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (han : 1 / (n : ℝ) ≤ a)
    (hk : 1 ≤ k) (hK : 1 ≤ K) (hB : (n : ℝ) ≤ B) (hE : E ≤ 1 / (100 * B ^ 2))
    (I J : Finset ι) (v : ι → ℚ) (r : ι → ℝ) (hv : ∀ i ∈ J, 0 ≤ v i)
    (hr : ∀ i ∈ I ∩ J, 0 ≤ r i)
    (hW : |(∑ i ∈ J, (v i : ℝ)) - k| ≤ E)
    (hIn : a * k - E ≤ ∑ i ∈ I ∩ J, (v i : ℝ))
    (hMom : (∑ i ∈ I ∩ J, (v i : ℝ) * r i ^ t) ≤ (2 * K) ^ t * k + E) :
    (7 / 10 : ℝ) * a * (∑ i ∈ J, (v i : ℝ)) <
      ∑ i ∈ decoderGoodIndices J r (4 * K * a ^ (-(1 : ℝ) / (t : ℝ))), (v i : ℝ) := by
  classical
  let H := I ∩ J
  let D := 4 * K * a ^ (-(1 : ℝ) / (t : ℝ))
  let good := decoderGoodIndices H r D
  let bad := H.filter fun i => ¬ r i ≤ D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE₀ : 0 ≤ E := (abs_nonneg _).trans hW
  have hvH (i : ι) (hi : i ∈ H) : (0 : ℝ) ≤ (v i : ℝ) := by
    exact_mod_cast hv i (Finset.mem_inter.mp hi).2
  have hsplt : (∑ i ∈ good, (v i : ℝ)) + (∑ i ∈ bad, (v i : ℝ)) =
      ∑ i ∈ H, (v i : ℝ) := Finset.sum_filter_add_sum_filter_not H (fun i => r i ≤ D) (fun i => (v i : ℝ))
  have hbad_raw : (∑ i ∈ bad, (v i : ℝ)) * D ^ t ≤ (2 * K) ^ t * k + E := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ bad, (v i : ℝ) * r i ^ t := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hiH, hir⟩ := Finset.mem_filter.mp hi
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD (lt_of_not_ge hir).le _)
          (hvH i hiH)
      _ ≤ ∑ i ∈ H, (v i : ℝ) * r i ^ t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i hi _
        exact mul_nonneg (hvH i hi) (pow_nonneg (hr i hi) _)
      _ ≤ _ := hMom
  let L := (4 * K) ^ t
  have hL : 0 < L := by dsimp [L]; positivity
  have hL₁ : 1 ≤ L := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 4 * K)
  have hQ : (2 * K) ^ t ≤ L / 4 := by
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ t := by
      calc
        (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) ht
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hfac : (4 * K) ^ t = (2 : ℝ) ^ t * (2 * K) ^ t := by
      rw [← mul_pow]
      ring_nf
    change (2 * K) ^ t * 4 ≤ (4 * K) ^ t
    rw [hfac, mul_comm ((2 * K) ^ t) 4]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hbad : (∑ i ∈ bad, (v i : ℝ)) ≤ a * k / 4 + E := by
    have hscale : D ^ t = L / a := decoder_radius_pow ht ha
    rw [hscale] at hbad_raw
    have h1 := mul_le_mul_of_nonneg_right hbad_raw ha.le
    rw [mul_assoc, div_mul_cancel₀ _ ha.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ a * k by positivity)
    have h3 := mul_le_mul_of_nonneg_right (ha₁.trans hL₁) hE₀
    apply le_of_mul_le_mul_right _ hL
    nlinarith only [h1, h2, h3]
  have hGoodSub : good ⊆ decoderGoodIndices J r D := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiH, hir⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hiH).2, hir⟩
  have hGoodSum : (∑ i ∈ good, (v i : ℝ)) ≤
      ∑ i ∈ decoderGoodIndices J r D, (v i : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hGoodSub
    intro i hi _
    exact_mod_cast hv i (Finset.mem_filter.mp hi).1
  have hnear : (3 / 4 : ℝ) * a * k - 2 * E ≤
      ∑ i ∈ decoderGoodIndices J r D, (v i : ℝ) := by
    linarith only [hGoodSum, hbad, hsplt, show a * k - E ≤ ∑ i ∈ H, (v i : ℝ) from hIn]
  have hWupper : (∑ i ∈ J, (v i : ℝ)) ≤ k + E := by linarith [(abs_le.mp hW).2]
  have hWmul := mul_le_mul_of_nonneg_left hWupper
    (show 0 ≤ (7 / 10 : ℝ) * a by positivity)
  have hE' := decoder_error_le hn hB han hk hE
  have haE : a * E ≤ E := by simpa using mul_le_mul_of_nonneg_right ha₁ hE₀
  have hak : 0 < a * k := by positivity
  nlinarith only [hnear, hWmul, hE', haE, hak]

/-- Direct Markov bound for the ideal draw under the exact rational weights. -/
theorem decoder_ideal_success_gt {ι : Type*} [DecidableEq ι] {n t : ℕ}
    (hn : 0 < n) (ht : 2 ≤ t) {a k K B E : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (han : 1 / (n : ℝ) ≤ a) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hB : (n : ℝ) ≤ B) (hE : E ≤ 1 / (100 * B ^ 2))
    (I J : Finset ι) (v : ι → ℚ) (r : ι → ℝ) (hv : ∀ i ∈ J, 0 ≤ v i)
    (htotal : 0 < ∑ i ∈ J, v i) (hr : ∀ i ∈ I ∩ J, 0 ≤ r i)
    (hW : |(∑ i ∈ J, (v i : ℝ)) - k| ≤ E)
    (hIn : a * k - E ≤ ∑ i ∈ I ∩ J, (v i : ℝ))
    (hMom : (∑ i ∈ I ∩ J, (v i : ℝ) * r i ^ t) ≤ (2 * K) ^ t * k + E) :
    (7 / 10 : ℝ) * a < ((decoderWeightLaw J v hv htotal).toOuterMeasure
        {i | r i ≤ 4 * K * a ^ (-(1 : ℝ) / (t : ℝ))}).toReal := by
  rw [decoderWeightLaw_event]
  have hpos : 0 < ∑ i ∈ J, (v i : ℝ) := by exact_mod_cast htotal
  apply (lt_div_iff₀ hpos).2
  exact decoder_goodWeight_gt hn ht ha ha₁ han hk hK hB hE I J v r hv hr hW hIn hMom

private theorem one_div_degree_bounds {t : ℕ} (ht : 2 ≤ t) :
    0 ≤ (1 : ℝ) / (t : ℝ) ∧ (1 : ℝ) / (t : ℝ) ≤ 1 / 2 := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  exact ⟨by positivity, (div_le_iff₀ htpos).2 (by linarith)⟩

theorem decoder_momentScale_ge_one {t : ℕ} (ht : 2 ≤ t) {M : ℝ} (hM : 1 ≤ M) :
    1 ≤ 2 * (3 : ℝ) ^ (1 / (t : ℝ)) * M := by
  have hthree : 1 ≤ (3 : ℝ) ^ (1 / (t : ℝ)) :=
    Real.one_le_rpow (by norm_num) (one_div_degree_bounds ht).1
  calc
    1 ≤ 2 * (1 : ℝ) * 1 := by norm_num
    _ ≤ _ := by gcongr

/-- The ideal decoder radius around the block mean and its displacement from the
projected true mean give the exact (8sqrt{24}+sqrt 3) bound. -/
theorem decoder_raw_distance_le {d t : ℕ} (ht : 2 ≤ t) {a α M : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (ha : α / 8 ≤ a) (hM : 0 ≤ M)
    {c μ θ : Vec d}
    (hc : ‖c - μ‖ ≤ 4 * (2 * (3 : ℝ) ^ (1 / (t : ℝ)) * M) *
      a ^ (-(1 : ℝ) / (t : ℝ)))
    (hμ : ‖μ - θ‖ ≤ (3 : ℝ) ^ (1 / (t : ℝ)) * M) :
    ‖c - θ‖ ≤ (8 * Real.sqrt 24 + Real.sqrt 3) * (M * α ^ (-(1 : ℝ) / (t : ℝ))) := by
  let q := (1 : ℝ) / (t : ℝ)
  obtain ⟨hq0, hq1⟩ := one_div_degree_bounds ht
  change 0 ≤ q at hq0
  change q ≤ 1 / 2 at hq1
  have hneg : -(1 : ℝ) / (t : ℝ) = -q := neg_div _ _
  rw [hneg] at hc ⊢
  change ‖c - μ‖ ≤ 4 * (2 * (3 : ℝ) ^ q * M) * a ^ (-q) at hc
  change ‖μ - θ‖ ≤ (3 : ℝ) ^ q * M at hμ
  have hsplit : (α / 8) ^ (-q) = α ^ (-q) * (8 : ℝ) ^ q := by
    rw [Real.div_rpow hα.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
      div_inv_eq_mul]
  have h24 : (24 : ℝ) ^ q = (3 : ℝ) ^ q * (8 : ℝ) ^ q := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  have hratio := Real.rpow_le_rpow_of_nonpos (show 0 < α / 8 by positivity) ha
    (neg_nonpos.mpr hq0)
  have hq24 : (24 : ℝ) ^ q ≤ Real.sqrt 24 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
  have hq3 : (3 : ℝ) ^ q ≤ Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
  have hαq : 1 ≤ α ^ (-q) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos hα hα₁ (neg_nonpos.mpr hq0)
  have hM' : M ≤ M * α ^ (-q) := by simpa using mul_le_mul_of_nonneg_left hαq hM
  have hcenter : (3 : ℝ) ^ q * M ≤ Real.sqrt 3 * (M * α ^ (-q)) :=
    (mul_le_mul_of_nonneg_right hq3 hM).trans
      (mul_le_mul_of_nonneg_left hM' (Real.sqrt_nonneg _))
  calc
    ‖c - θ‖ ≤ ‖c - μ‖ + ‖μ - θ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * (2 * (3 : ℝ) ^ q * M) * a ^ (-q) + (3 : ℝ) ^ q * M :=
      add_le_add hc hμ
    _ ≤ 4 * (2 * (3 : ℝ) ^ q * M) * (α / 8) ^ (-q) + (3 : ℝ) ^ q * M := by
      gcongr
    _ = 8 * (24 : ℝ) ^ q * (M * α ^ (-q)) + (3 : ℝ) ^ q * M := by
      rw [hsplit, h24]
      ring
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_right hq24 (show 0 ≤ M * α ^ (-q) by positivity)
      nlinarith only [hs, hcenter]

private theorem decoder_sqrt_bound : 8 * Real.sqrt 24 + Real.sqrt 3 ≤ (10231 / 250 : ℝ) := by
  have h24 : Real.sqrt 24 ≤ (244949 / 50000 : ℝ) := by
    calc
      _ ≤ Real.sqrt ((244949 / 50000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := Real.sqrt_sq (by norm_num)
  have h3 : Real.sqrt 3 ≤ (17321 / 10000 : ℝ) := by
    calc
      _ ≤ Real.sqrt ((17321 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := Real.sqrt_sq (by norm_num)
  linarith only [h24, h3]

/-- The public decoder tolerance (2^{-n-20}) is within the numerical error margin. -/
theorem decoder_tauNum_le (n : ℕ) : (1 : ℝ) / (2 : ℝ) ^ (n + 20) ≤ 1 / 1000 := by
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 1000)
  calc
    (1000 : ℝ) ≤ 2 ^ (20 : ℕ) := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-- After the executable radial projection, a successful draw is within the advertised radius. -/
theorem decoder_projected_distance_le {d t : ℕ} (ht : 2 ≤ t) {a α M : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (ha : α / 8 ≤ a) (hM : 1 ≤ M)
    {R τ : ℚ} (hR : 0 ≤ R) (hτ : 0 < τ) (hτ' : (τ : ℝ) ≤ 1 / 1000)
    {c : QPoint d} {μ θ : Vec d} (hθ : ‖θ‖ ≤ (R : ℝ))
    (hc : ‖ofRat c - μ‖ ≤ 4 * (2 * (3 : ℝ) ^ (1 / (t : ℝ)) * M) *
      a ^ (-(1 : ℝ) / (t : ℝ)))
    (hμ : ‖μ - θ‖ ≤ (3 : ℝ) ^ (1 / (t : ℝ)) * M) :
    ‖ofRat (rationalRadialProjection R τ c) - θ‖ ≤ 41 * M * α ^ (-(1 : ℝ) / (t : ℝ)) := by
  let Z := M * α ^ (-(1 : ℝ) / (t : ℝ))
  have hq : -(1 : ℝ) / (t : ℝ) ≤ 0 := by rw [neg_div]; exact neg_nonpos.mpr (one_div_degree_bounds ht).1
  have hαq : 1 ≤ α ^ (-(1 : ℝ) / (t : ℝ)) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hα hα₁ hq
  have hZ : 1 ≤ Z := by
    dsimp [Z]
    simpa only [one_mul] using mul_le_mul hM hαq (by norm_num) (by linarith : 0 ≤ M)
  have hraw := decoder_raw_distance_le ht hα hα₁ ha (by linarith : 0 ≤ M) hc hμ
  have hproj := rationalRadialProjection_dist_le hR hτ c hθ
  have hslack := mul_le_mul_of_nonneg_right decoder_sqrt_bound (show 0 ≤ Z by linarith)
  change ‖ofRat (rationalRadialProjection R τ c) - θ‖ ≤ _
  calc
    _ ≤ ‖ofRat c - θ‖ + (τ : ℝ) := hproj
    _ ≤ (8 * Real.sqrt 24 + Real.sqrt 3) * Z + (τ : ℝ) := add_le_add hraw le_rfl
    _ ≤ (10231 / 250 : ℝ) * Z + (1 / 1000 : ℝ) := add_le_add hslack hτ'
    _ ≤ 41 * Z := by linarith only [hZ]
    _ = _ := by dsimp [Z]; ring

/-- The advertised number of draws guarantees (Sage 10). -/
theorem decoder_draw_count_enough {α a : ℝ} (hα : 0 < α) (ha : α / 8 ≤ a)
    {S : ℕ} (hS : 80 / α ≤ (S : ℝ)) : (10 : ℝ) ≤ (S : ℝ) * a := by
  calc
    (10 : ℝ) = (80 / α) * (α / 8) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul hS ha (by positivity) (by positivity)

private theorem exp_neg_decoder_lt : Real.exp (-(49 / 10 : ℝ)) < 1 / 125 := by
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_div_iff_of_pos_left (by norm_num) (Real.exp_pos _) (by norm_num)).2
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 10) 10)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

/-- The chance of missing on every ideal draw is bounded by the paper's exponential estimate. -/
theorem decoder_ideal_miss_pow_le {a P : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {S : ℕ} (hSa : (10 : ℝ) ≤ (S : ℝ) * a) (hP : (7 / 10 : ℝ) * a ≤ P) (hP₁ : P ≤ 1) :
    (1 - P) ^ S ≤ Real.exp (-(49 / 10 : ℝ)) := by
  have hscale : (49 / 100 : ℝ) * a ≤ P := by linarith only [hP, ha]
  calc
    (1 - P) ^ S ≤ (1 - (49 / 100 : ℝ) * a) ^ S :=
      pow_le_pow_left₀ (sub_nonneg.mpr hP₁) (sub_le_sub_left hscale _) _
    _ ≤ (Real.exp (-((49 / 100 : ℝ) * a))) ^ S :=
      pow_le_pow_left₀ (by linarith only [ha₁]) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp ((S : ℝ) * (-((49 / 100 : ℝ) * a))) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-(49 / 10 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hSa])

/-- Even after adding the full finite-categorical error, the miss chance is below one percent. -/
theorem decoder_miss_after_tau_lt {a P τ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {S : ℕ} (hSa : (10 : ℝ) ≤ (S : ℝ) * a) (hP : (7 / 10 : ℝ) * a ≤ P) (hP₁ : P ≤ 1)
    (hτ : τ ≤ 1 / 1000) :
    (1 - P) ^ S + τ < (1 / 100 : ℝ) := by
  have h := decoder_ideal_miss_pow_le ha ha₁ hSa hP hP₁
  linarith only [h, hτ, exp_neg_decoder_lt]

/-- Specialization to the public tolerance (2^{-n-20}). -/
theorem decoder_miss_after_tauNum_lt (n : ℕ) {a P : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {S : ℕ} (hSa : (10 : ℝ) ≤ (S : ℝ) * a) (hP : (7 / 10 : ℝ) * a ≤ P) (hP₁ : P ≤ 1) :
    (1 - P) ^ S + 1 / (2 : ℝ) ^ (n + 20) < (1 / 100 : ℝ) :=
  decoder_miss_after_tau_lt ha ha₁ hSa hP hP₁ (decoder_tauNum_le n)

/-- Independent draws in their original order. -/
def decoderDrawsLaw {ι : Type*} (P : PMF ι) : ℕ → PMF (List ι)
  | 0 => PMF.pure []
  | s + 1 => P.bind fun i => (decoderDrawsLaw P s).map (List.cons i)

theorem decoderDrawsLaw_map {ι κ : Type*} (P : PMF ι) (f : ι → κ) (S : ℕ) :
    (decoderDrawsLaw P S).map (List.map f) = decoderDrawsLaw (P.map f) S := by
  induction S with
  | zero => simp [decoderDrawsLaw]
  | succ s ih =>
    rw [decoderDrawsLaw, PMF.map_bind, decoderDrawsLaw, PMF.bind_map]
    congr 1 with i
    simp only [Function.comp_apply, ← ih, PMF.map_comp]
    rfl

theorem decoderDrawsLaw_all {ι : Type*} (P : PMF ι) (G : Set ι) (S : ℕ) :
    (decoderDrawsLaw P S).toOuterMeasure {L | ∀ i ∈ L, i ∈ G} =
      (P.toOuterMeasure G) ^ S := by
  classical
  induction S with
  | zero => simp [decoderDrawsLaw, PMF.toOuterMeasure_pure_apply]
  | succ s ih =>
    rw [decoderDrawsLaw, PMF.toOuterMeasure_bind_apply, pow_succ', PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hi : i ∈ G
    · have he : (List.cons i) ⁻¹' {L | ∀ j ∈ L, j ∈ G} = {L | ∀ j ∈ L, j ∈ G} := by
        ext L
        simp [hi]
      rw [he]
      simp only [PMF.toOuterMeasure_apply] at ih
      rw [PMF.toOuterMeasure_apply, ih, Set.indicator_of_mem hi]
    · have he : (List.cons i) ⁻¹' {L | ∀ j ∈ L, j ∈ G} = ∅ := by
        ext L
        simp [hi]
      rw [he, measure_empty, Set.indicator_of_notMem hi, mul_zero, zero_mul]

/-- The effect of per-draw approximation accumulates by at most the number of draws. -/
theorem decoderDrawsLaw_close {ι : Type*} {P Q : PMF ι} {δ : ℝ≥0∞}
    (h : Cslib.Probability.CloseTo Q P δ) (S : ℕ) :
    Cslib.Probability.CloseTo (decoderDrawsLaw Q S) (decoderDrawsLaw P S) ((S : ℝ≥0∞) * δ) := by
  induction S with
  | zero => simpa only [decoderDrawsLaw, Nat.cast_zero, zero_mul] using
      Cslib.Probability.CloseTo.refl (PMF.pure ([] : List ι))
  | succ s ih =>
    rw [decoderDrawsLaw, decoderDrawsLaw, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact h.bind fun i _ => ih.map (List.cons i)

/-- Independent finite categorical draws miss with probability less than one percent
when each draw has the indicated distance from the exact rational-weight law. -/
theorem decoderDrawsLaw_miss_lt {ι : Type*} {P Q : PMF ι} (G : Set ι)
    {a τ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {S : ℕ}
    (hSa : (10 : ℝ) ≤ (S : ℝ) * a)
    (hP : (7 / 10 : ℝ) * a ≤ (P.toOuterMeasure G).toReal) (hτ₀ : 0 ≤ τ)
    (hτ : τ ≤ 1 / 1000)
    (hclose : Cslib.Probability.CloseTo Q P (ENNReal.ofReal (τ / (S : ℝ)))) :
    ((decoderDrawsLaw Q S).toOuterMeasure {L | ∀ i ∈ L, i ∉ G}).toReal < (1 / 100 : ℝ) := by
  let miss : Set (List ι) := {L | ∀ i ∈ L, i ∉ G}
  have hs : (0 : ℝ) < S := by
    by_contra! hs
    linarith [mul_nonpos_of_nonpos_of_nonneg hs ha.le]
  have hδ : (S : ℝ≥0∞) * ENNReal.ofReal (τ / (S : ℝ)) = ENNReal.ofReal τ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hs.le, mul_comm,
      div_mul_cancel₀ _ hs.ne']
  have hbetween := decoderDrawsLaw_close hclose S
  rw [hδ] at hbetween
  have hprob := hbetween.abs_toReal_sub_le hτ₀ miss
  have hp₁ := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P G
  have hcomp : (P.toOuterMeasure Gᶜ).toReal = 1 - (P.toOuterMeasure G).toReal := by
    linarith only [hp₁]
  have hyp : ((decoderDrawsLaw P S).toOuterMeasure miss).toReal =
      (1 - (P.toOuterMeasure G).toReal) ^ S := by
    change ((decoderDrawsLaw P S).toOuterMeasure {L | ∀ i ∈ L, i ∈ Gᶜ}).toReal = _
    rw [decoderDrawsLaw_all, ENNReal.toReal_pow, hcomp]
  have hP₁ : (P.toOuterMeasure G).toReal ≤ 1 := by
    linarith only [hp₁, ENNReal.toReal_nonneg (a := P.toOuterMeasure Gᶜ)]
  have hnum := decoder_miss_after_tau_lt ha ha₁ hSa hP hP₁ hτ
  change ((decoderDrawsLaw Q S).toOuterMeasure miss).toReal < _
  linarith only [(abs_le.mp hprob).2, hyp, hnum]

/-- The finite categorical lower envelope gives the required per-draw probability error. -/
theorem decoder_draw_close_of_exp_lower {ι : Type*} {P Q : PMF ι} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, Real.exp (-δ) * (P i).toReal ≤ (Q i).toReal) :
    Cslib.Probability.CloseTo Q P (ENNReal.ofReal δ) := by
  apply Cslib.Probability.CloseTo.of_le_apply hδ
  intro i
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-δ)) * P i :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg δ)) zero_le
    _ = ENNReal.ofReal (Real.exp (-δ) * (P i).toReal) := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (P.apply_ne_top i)]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal (Q.apply_ne_top i)]
      exact ENNReal.ofReal_le_ofReal (h i)

/-- Mapping the draws to candidates preserves the miss bound when each good index is a hit. -/
theorem decoderDrawsLaw_hits_failure_lt {ι : Type*} {d : ℕ} {P Q : PMF ι} (G : Set ι)
    {a τ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {S : ℕ}
    (hSa : (10 : ℝ) ≤ (S : ℝ) * a)
    (hP : (7 / 10 : ℝ) * a ≤ (P.toOuterMeasure G).toReal) (hτ₀ : 0 ≤ τ)
    (hτ : τ ≤ 1 / 1000)
    (hclose : Cslib.Probability.CloseTo Q P (ENNReal.ofReal (τ / (S : ℝ))))
    (chosen : ι → QPoint d) (θ : Vec d) (Δ : ℝ)
    (hchosen : ∀ i ∈ G, ‖ofRat (chosen i) - θ‖ ≤ Δ) :
    (((decoderDrawsLaw Q S).map (List.map fun i => List.ofFn (chosen i))).toOuterMeasure
      {Y | ¬ Hits Y θ Δ}).toReal < (1 / 100 : ℝ) := by
  rw [PMF.toOuterMeasure_map_apply]
  refine lt_of_le_of_lt (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_)
    (decoderDrawsLaw_miss_lt G ha ha₁ hSa hP hτ₀ hτ hclose)
  apply measure_mono
  intro L hL i hi hGi
  exact hL ⟨List.ofFn (chosen i), List.mem_map_of_mem hi, chosen i, rfl, hchosen i hGi⟩

end

end ListDecoding
