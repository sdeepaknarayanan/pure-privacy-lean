module

public import ListDecoding.DecoderMomentAverage
public import ListDecoding.DecoderTriangle
public import ListDecoding.DecoderRawMoment
public import ListDecoding.DecoderGramTrace
public import ListDecoding.DecoderNormPower

/-! The approximate nonprivate moment argument on the block's actual rows. -/

@[expose] public section

namespace ListDecoding

open SoS SoS.Solver MvPolynomial Finset RawCertificate
open scoped BigOperators

noncomputable section

def decoderBlockData (a : Layout) (observations : ℕ → ℕ → ℚ) : Data a.records a.dimension :=
  fun i => WithLp.toLp 2 fun j => (observations i j : ℝ)

def decoderBlockWeight (a : Layout) (i : Fin a.records) : MvPolynomial (Fin a.size) ℝ :=
  X ⟨i.val, a.weight_lt_size i.isLt⟩

def decoderBlockCenteredCoordinate (a : Layout) (μ : Vec a.dimension) (j : Fin a.dimension) :
    MvPolynomial (Fin a.size) ℝ :=
  X ⟨a.mean j, a.mean_lt_size j.isLt⟩ - C (μ j)

def decoderCleanDirection (a : Layout) (observations : ℕ → ℕ → ℚ) (μ : Vec a.dimension)
    (i : Fin a.records) : MvPolynomial (Fin a.size) ℝ :=
  ∑ j : Fin a.dimension, C ((observations i j : ℝ) - μ j) * decoderBlockCenteredCoordinate a μ j

/-- The paper's record and center bounds control all polynomials in the block
moment transfer. The enlarged coordinate bound also accommodates retained candidates. -/
theorem decoder_block_polynomial_coeff_bounds (a : Layout) (observations : ℕ → ℕ → ℚ)
    (μ : Vec a.dimension) {R Bv : ℝ} (hv : 1 + R ≤ Bv)
    (hμ : ∀ j, |μ j| ≤ R)
    (hdata : ∀ (i : Fin a.records) (j : Fin a.dimension), |(observations i j : ℝ)| ≤ R) :
    (∀ j, coeffNorm1 (decoderBlockCenteredCoordinate a μ j) ≤ Bv) ∧
    (∀ i : Fin a.records,
      coeffNorm1 (blockDirectionValue a observations i (decoderBlockCenteredCoordinate a μ)) ≤
        2 * (a.dimension : ℝ) * Bv ^ 2) ∧
    (∀ i : Fin a.records, coeffNorm1 (decoderCleanDirection a observations μ i) ≤
        2 * (a.dimension : ℝ) * Bv ^ 2) := by
  have hcenter (j : Fin a.dimension) : coeffNorm1 (decoderBlockCenteredCoordinate a μ j) ≤ Bv := by
    unfold decoderBlockCenteredCoordinate
    refine (coeffNorm1_sub_le _ _).trans ?_
    rw [coeffNorm1_X, coeffNorm1_C]
    linarith only [hμ j, hv]
  refine ⟨hcenter, ?_, ?_⟩
  · intro i
    unfold blockDirectionValue
    have h (j : Fin a.dimension) (_ : j ∈ Finset.univ) :
        coeffNorm1 ((C (observations i j : ℝ) - X ⟨a.mean j, a.mean_lt_size j.isLt⟩) *
          decoderBlockCenteredCoordinate a μ j) ≤ Bv ^ 2 := by
      rw [pow_two]
      apply coeffNorm1_mul_le_of_le _ (hcenter j)
      refine (coeffNorm1_sub_le _ _).trans ?_
      rw [coeffNorm1_C, coeffNorm1_X]
      linarith only [hdata i j, hv]
    have hs := coeffNorm1_sum_le_card_mul _ _ h
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    exact hs.trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) a.dimension) (sq_nonneg Bv)])
  · intro i
    unfold decoderCleanDirection
    have h (j : Fin a.dimension) (_ : j ∈ Finset.univ) :
        coeffNorm1 (C ((observations i j : ℝ) - μ j) *
          decoderBlockCenteredCoordinate a μ j) ≤ 2 * Bv ^ 2 := by
      have hb : coeffNorm1 (C ((observations i j : ℝ) - μ j) : MvPolynomial (Fin a.size) ℝ) ≤ 2 * Bv := by
        rw [coeffNorm1_C]
        exact (abs_sub _ _).trans (by linarith only [hdata i j, hμ j, hv])
      exact (coeffNorm1_mul_le_of_le hb (hcenter j)).trans_eq (by ring)
    have hs := coeffNorm1_sum_le_card_mul _ _ h
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    exact hs.trans_eq (by ring)

/-- The accepted numerical rows have defect at most `h²+h⁴`, which is
dominated by the square of the enlarged precision `2h`. -/
theorem decoder_local_of_outer_slack {σ : Type*} {D : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {g : MvPolynomial σ ℝ} {h : ℝ}
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hg : LocalCertificate L D g (h ^ 2 + (h ^ 2) ^ 2)) :
    LocalCertificate L D g ((2 * h) ^ 2) := by
  have hs : h ^ 2 ≤ 1 := by nlinarith only [hh, hh', mul_nonneg hh (show 0 ≤ 1 - h by linarith)]
  have hδ : h ^ 2 + (h ^ 2) ^ 2 ≤ (2 * h) ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg h) (show 0 ≤ 1 - h ^ 2 by linarith)]
  intro p hp
  exact (neg_le_neg (mul_le_mul_of_nonneg_right hδ (sq_nonneg (coeffNorm p)))).trans (hg p hp)

def decoderBlockMomentBias (a : Layout) (I : Finset (Fin a.records))
    (k : ℕ) (gramScale Bv Bψ : ℝ) : ℝ :=
  let s := k + 1
  let t := 2 * s
  let M := (a.directionBasis.length : ℝ)
  let N := ((homogeneousExponents a.dimension a.order).toFinset.card : ℝ)
  let Boutside := 25 * Bψ ^ t
  let Echosen := 2 * (M * gramScale * (M * Bv ^ s) ^ 2) + N * (Bv ^ (2 * t) + 1)
  25 * (2 : ℝ) ^ (4 * s) * Bψ ^ t + (2 : ℝ) ^ (2 * k + 1) *
    ((((Finset.univ : Finset (Fin a.records)) \ I).card : ℝ) / I.card * Boutside +
      Boutside + Echosen)

/-- The full error coefficient in the block's approximate quadratic moment bound. -/
def decoderBlockSquareBias (a : Layout) (I : Finset (Fin a.records))
    (k : ℕ) (bound gramScale Bv Bψ : ℝ) : ℝ :=
  let s := k + 1
  decoderBlockMomentBias a I k gramScale Bv Bψ +
    (2 : ℝ) ^ (2 * k + 1) * (2 * (((a.dimension : ℝ) + 1) ^ s * Bv ^ (2 * s)) *
      (bound * (((a.dimension + 2 * s : ℕ) : ℝ) ^ s)))

private theorem decoder_block_weight_degree (a : Layout) (i : Fin a.records) :
    (decoderBlockWeight a i).totalDegree ≤ 1 := by
  simp [decoderBlockWeight]

private theorem decoder_block_weight_coeff (a : Layout) (i : Fin a.records) :
    coeffNorm1 (decoderBlockWeight a i) ≤ 1 := by
  simp [decoderBlockWeight]

private theorem decoder_block_centered_degree (a : Layout) (μ : Vec a.dimension)
    (j : Fin a.dimension) : (decoderBlockCenteredCoordinate a μ j).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)

private theorem decoder_block_clean_degree (a : Layout) (observations : ℕ → ℕ → ℚ)
    (μ : Vec a.dimension) (i : Fin a.records) :
    (decoderCleanDirection a observations μ i).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ =>
    (totalDegree_C_mul_le _ _).trans (decoder_block_centered_degree a μ j)

private theorem decoder_block_chosen_degree (a : Layout) (observations : ℕ → ℕ → ℚ)
    (μ : Vec a.dimension) (i : Fin a.records) :
    (blockDirectionValue a observations i (decoderBlockCenteredCoordinate a μ)).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro j _
  have hh : (C (observations i j : ℝ) - X ⟨a.mean j, a.mean_lt_size j.isLt⟩ :
      MvPolynomial (Fin a.size) ℝ).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add hh (decoder_block_centered_degree a μ j))

private theorem decoder_block_direction_split (a : Layout) (observations : ℕ → ℕ → ℚ)
    (μ : Vec a.dimension) (i : Fin a.records) :
    -blockDirectionValue a observations i (decoderBlockCenteredCoordinate a μ) +
        decoderCleanDirection a observations μ i =
      ∑ j : Fin a.dimension, decoderBlockCenteredCoordinate a μ j ^ 2 := by
  rw [blockDirectionValue, decoderCleanDirection, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [decoderBlockCenteredCoordinate, map_sub]
  ring

private theorem decoder_clean_gap_substitute (a : Layout) (observations : ℕ → ℕ → ℚ)
    (μ : Vec a.dimension) (I : Finset (Fin a.records)) (s : ℕ) (K : ℝ) :
    aeval (decoderBlockCenteredCoordinate a μ)
      (C K * normPower a.dimension (2 * s) - empiricalMoment (decoderBlockData a observations) I μ (2 * s)) =
      C K * (∑ j : Fin a.dimension, decoderBlockCenteredCoordinate a μ j ^ 2) ^ s -
        C ((I.card : ℝ)⁻¹) * ∑ i ∈ I, decoderCleanDirection a observations μ i ^ (2 * s) := by
  rw [normPower, show 2 * s / 2 = s by omega, empiricalMoment]
  simp only [direction, map_sub, map_mul, map_pow, map_sum, aeval_X, aeval_C, algebraMap_eq,
    decoderCleanDirection]
  have hcoord (i : Fin a.records) (j : Fin a.dimension) :
      (decoderBlockData a observations i - μ) j = (observations i j : ℝ) - μ j := rfl
  simp only [hcoord, map_sub]

/-- The quadratic estimate for the approximate moment of the actual inliers
on the block's raw solver rows. -/
theorem decoder_block_np_square_bound (a : Layout) (observations : ℕ → ℕ → ℚ)
    (μ : Vec a.dimension) (I : Finset (Fin a.records)) (k D : ℕ) (bound gramScale : ℚ)
    {L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ} {δ Bv Bψ : ℝ}
    (hI : I.Nonempty) (horder : a.order = 2 * (k + 1))
    (hcert : MomentBound (decoderBlockData a observations) I μ a.order bound)
    (hδ : 0 ≤ δ) (hbound : 0 ≤ bound) (hGram : 0 ≤ gramScale)
    (hBv : 1 ≤ Bv)
    (hv : ∀ j, coeffNorm1 (decoderBlockCenteredCoordinate a μ j) ≤ Bv)
    (hf : ∀ i : Fin a.records,
      coeffNorm1 (blockDirectionValue a observations i (decoderBlockCenteredCoordinate a μ)) ≤ Bψ)
    (hg : ∀ i : Fin a.records, coeffNorm1 (decoderCleanDirection a observations μ i) ≤ Bψ)
    (hD : 4 + 4 * (k + 1) ≤ D)
    (hpos : LocalCertificate L D 1 δ)
    (hbool : ∀ i : Fin a.records, LocalCertificate L D ((decoderBlockWeight a i) ^ 2 - decoderBlockWeight a i) δ)
    (hbool' : ∀ i : Fin a.records, LocalCertificate L D (-((decoderBlockWeight a i) ^ 2 - decoderBlockWeight a i)) δ)
    (hrows : ∀ g ∈ blockMomentEquationsRaw a I.card bound gramScale observations,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ ∧
        (g.toPoly a.size).totalDegree + 2 * (a.order + 1) ≤ D) :
    let s := k + 1
    let x := decoderBlockCenteredCoordinate a μ
    let P := (∑ j : Fin a.dimension, x j ^ 2) ^ s
    let H := decoderInlierWeight I (decoderBlockWeight a) * P
    L (H ^ 2) ≤ ((2 : ℝ) ^ a.order * bound) * L H +
      δ * decoderBlockSquareBias a I k bound gramScale Bv Bψ := by
  let s := k + 1
  let x := decoderBlockCenteredCoordinate a μ
  let w := decoderBlockWeight a
  let P := (∑ j : Fin a.dimension, x j ^ 2) ^ s
  let f := fun i : Fin a.records => blockDirectionValue a observations i x
  let g := decoderCleanDirection a observations μ
  let c := (2 : ℝ) ^ (2 * k + 1)
  let err := 25 * δ * Bψ ^ (2 * s)
  let Etri := 25 * δ * (2 : ℝ) ^ (4 * s) * Bψ ^ (2 * s)
  let Ec := 2 * δ * ((a.directionBasis.length : ℝ) * gramScale *
    ((a.directionBasis.length : ℝ) * Bv ^ s) ^ 2) +
    δ * ((homogeneousExponents a.dimension a.order).toFinset.card : ℝ) * (Bv ^ (2 * (2 * s)) + 1)
  let Eg := 2 * δ * (((a.dimension : ℝ) + 1) ^ s * Bv ^ (2 * s)) *
    ((bound : ℝ) * (((a.dimension + 2 * s : ℕ) : ℝ) ^ s))
  have heven : Even a.order := ⟨s, by simpa [s, two_mul] using horder⟩
  have hbound' : (0 : ℝ) ≤ bound := by exact_mod_cast hbound
  have hw (i : Fin a.records) := decoder_block_weight_degree a i
  have hw₁ (i : Fin a.records) := decoder_block_weight_coeff a i
  have hlin (r : ℝ) (p : MvPolynomial (Fin a.size) ℝ) : L (C r * p) = r * L p := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hlin' (r : ℝ) (p : MvPolynomial (Fin a.size) ℝ) (j : Fin a.records) :
      L (w j * (C r * p)) = r * L (w j * p) := by
    rw [mul_left_comm (w j) (C r), hlin]
  have hlinSum (S : Finset (Fin a.records)) (q : Fin a.records → MvPolynomial (Fin a.size) ℝ)
      (j : Fin a.records) : L (w j * (∑ i ∈ S, q i)) = ∑ i ∈ S, L (w j * q i) := by
    rw [Finset.mul_sum, map_sum]
  have hallDegree (i : Fin a.records) : (f i).totalDegree ≤ 2 ∧ (g i).totalDegree ≤ 2 :=
    ⟨decoder_block_chosen_degree a observations μ i, (decoder_block_clean_degree a observations μ i).trans (by decide)⟩
  let loc (u v : MvPolynomial (Fin a.size) ℝ) : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => L (u * v * p)
      map_add' := fun p q => by rw [mul_add, map_add]
      map_smul' := fun r p => by rw [mul_smul_comm, map_smul]; rfl }
  have htriangle (j i : Fin a.records) :
      L (w j * w i * P ^ 2) ≤ c *
        (L (w j * w i * f i ^ (2 * s)) + L (w j * w i * g i ^ (2 * s))) + Etri := by
    have hL := decoder_approximate_triangle (loc (w j) (w i)) (-f i) (g i) k 2
      (by simpa only [totalDegree_neg] using (hallDegree i).1) (hallDegree i).2
      (by simpa only [coeffNorm1_neg] using hf i) (hg i) (by positivity : 0 ≤ 25 * δ)
      (fun p hd => decoder_local_bool_product_sq_lower hδ hpos (hbool j) (hbool' j)
        (hbool i) (hbool' i) (hw j) (hw i) ((hw₁ j).trans (by norm_num))
        ((hw₁ i).trans (by norm_num)) (by omega))
    have hsplit : (-f i + g i) ^ (2 * k + 2) = P ^ 2 := by
      rw [decoder_block_direction_split a observations μ i]
      dsimp only [P, s]
      rw [← pow_mul]
      congr 1
      omega
    have he : Even (2 * k + 2) := ⟨s, by dsimp [s]; omega⟩
    rw [hsplit, he.neg_pow] at hL
    simpa only [loc, LinearMap.coe_mk, AddHom.coe_mk, Etri, c, s, show 2 * (k + 1) = 2 * k + 2 by omega]
      using hL
  have houtside (j i : Fin a.records) : -err ≤ L (w j * w i * f i ^ (2 * s)) := by
    have hd := totalDegree_pow_le_of_le s (hallDegree i).1
    have hL := decoder_local_bool_product_sq_lower (p := f i ^ s) hδ hpos (hbool j) (hbool' j)
      (hbool i) (hbool' i) (hw j) (hw i) ((hw₁ j).trans (by norm_num))
      ((hw₁ i).trans (by norm_num)) (by omega)
    have hn := pow_le_pow_left₀ (coeffNorm1_nonneg _) (coeffNorm1_pow_le_of_le (hf i) s) 2
    rw [← pow_mul, mul_comm s 2] at hL hn
    exact (neg_le_neg (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 25 * δ))).trans hL
  have hdrop (j i : Fin a.records) : -err ≤ L (w j * (1 - w i) * g i ^ (2 * s)) := by
    have hd := totalDegree_pow_le_of_le s (hallDegree i).2
    have heq : (1 - w i) ^ 2 - (1 - w i) = w i ^ 2 - w i := by ring
    have hC : LocalCertificate L D ((1 - w i) ^ 2 - (1 - w i)) δ := heq ▸ hbool i
    have hC' : LocalCertificate L D (-((1 - w i) ^ 2 - (1 - w i))) δ := heq ▸ hbool' i
    have hd' : (1 - w i).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simpa using hw i)
    have hn' := coeffNorm1_one_sub_X_le (⟨i.val, a.weight_lt_size i.isLt⟩ : Fin a.size)
    have hL := decoder_local_bool_product_sq_lower (p := g i ^ s) hδ hpos (hbool j) (hbool' j)
      hC hC' (hw j) hd' ((hw₁ j).trans (by norm_num)) hn' (by omega)
    have hn := pow_le_pow_left₀ (coeffNorm1_nonneg _) (coeffNorm1_pow_le_of_le (hg i) s) 2
    rw [← pow_mul, mul_comm s 2] at hL hn
    exact (neg_le_neg (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 25 * δ))).trans hL
  have hchosen (j : Fin a.records) :
      (I.card : ℝ)⁻¹ * (∑ i : Fin a.records, L (w j * w i * f i ^ (2 * s))) ≤
        (bound : ℝ) * L (w j * P) + Ec := by
    have h := blockChosenMomentGap_local_lower a I.card D bound gramScale observations heven x
      L (w j) hδ hGram hpos (hbool j) (hbool' j) (hw j) (hw₁ j)
      (decoder_block_centered_degree a μ) hv (by omega) hrows
    have hord : a.order = 2 * s := horder
    have hhalf : a.order / 2 = s := by omega
    have hinv : (((1 / (I.card : ℚ) : ℚ) : ℝ)) = (I.card : ℝ)⁻¹ := by
      push_cast
      rw [one_div]
    have hgap : blockChosenMomentGap a I.card bound observations x =
        C (bound : ℝ) * P - C ((I.card : ℝ)⁻¹) * ∑ i : Fin a.records, w i * f i ^ (2 * s) := by
      rw [blockChosenMomentGap, hhalf, hord, hinv]
      rfl
    rw [hgap, mul_sub, map_sub, hlin', hlin', hlinSum] at h
    have herr : (2 * δ * ((a.directionBasis.length : ℝ) * gramScale *
      ((a.directionBasis.length : ℝ) * Bv ^ (a.order / 2)) ^ 2) +
      δ * ((homogeneousExponents a.dimension a.order).toFinset.card : ℝ) *
        (Bv ^ (2 * a.order) + 1)) = Ec := by
      rw [hhalf]
      dsimp only [Ec]
      rw [show 2 * a.order = 2 * (2 * s) by omega]
    rw [herr] at h
    simp only [mul_assoc] at h ⊢
    linarith only [h]
  have hclean (j : Fin a.records) :
      (I.card : ℝ)⁻¹ * (∑ i ∈ I, L (w j * g i ^ (2 * s))) ≤ (bound : ℝ) * L (w j * P) + Eg := by
    have hcert' : MomentBound (decoderBlockData a observations) I μ (2 * s) bound := by simpa only [horder] using hcert
    have h := decoder_cleanMoment_local_lower hbound' hδ hBv hcert' x
      (decoder_block_centered_degree a μ) hv L (w j) hpos (hbool j) (hbool' j) (hw j) (hw₁ j) (by omega)
    rw [decoder_clean_gap_substitute a observations μ I s, mul_sub, map_sub] at h
    rw [hlin', hlin', hlinSum] at h
    change -Eg ≤ (bound : ℝ) * L (w j * P) - (I.card : ℝ)⁻¹ * ∑ i ∈ I, L (w j * g i ^ (2 * s)) at h
    linarith only [h]
  have h := decoder_np_product_bound L I Finset.univ w (fun i => f i ^ (2 * s))
    (fun i => g i ^ (2 * s)) P hI (Finset.subset_univ _) (by positivity : 0 ≤ c)
    (fun j _ i _ => htriangle j i) (fun j _ i _ => houtside j i) (fun j _ i _ => hdrop j i)
    (fun j _ => hchosen j) (fun j _ => hclean j)
  have hc : 2 * c = (2 : ℝ) ^ a.order := by
    dsimp [c]
    rw [← pow_succ', horder]
    congr 1
  have herr : Etri + c * (((((Finset.univ : Finset (Fin a.records)) \ I).card : ℝ) / I.card) * err + err + Ec + Eg) =
      δ * (decoderBlockMomentBias a I k gramScale Bv Bψ +
        (2 : ℝ) ^ (2 * k + 1) * (2 * (((a.dimension : ℝ) + 1) ^ s * Bv ^ (2 * s)) *
          ((bound : ℝ) * (((a.dimension + 2 * s : ℕ) : ℝ) ^ s)))) := by
    dsimp [Etri, c, s, err, Ec, Eg, decoderBlockMomentBias]
    ring
  rw [hc, add_assoc, herr] at h
  exact h

/-- The explicit retained numerator error after local Boolean and vector Jensen transfer. -/
def decoderBlockRetainedBias (d k : ℕ) (Bv : ℝ) : ℝ :=
  let s := k + 1
  8 * (s : ℝ) ^ 2 * (max 2 (d : ℝ) * Bv) ^ (2 * s) +
    (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ s * (max 2 (d : ℝ) * Bv) ^ (2 * s) +
    2 * (d : ℝ) ^ s * Bv ^ (2 * s)

/-- The third A.80 decoder estimate, with an explicit combined numerical error.
The local row error is the square of the public retention precision. -/
theorem decoder_block_third_estimate (a : Layout) (observations : ℕ → ℕ → ℚ)
    (μ : Vec a.dimension) (I J : Finset (Fin a.records)) (k D : ℕ) (bound gramScale : ℚ)
    {L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ} {h Bv Bψ : ℝ}
    (hI : I.Nonempty) (horder : a.order = 2 * (k + 1))
    (hcert : MomentBound (decoderBlockData a observations) I μ a.order bound)
    (hL : L 1 = 1) (hh : 0 ≤ h) (hh' : h ≤ 1 / 2)
    (hbound : 0 ≤ bound) (hGram : 0 ≤ gramScale) (hBv : 1 ≤ Bv)
    (hv : ∀ j, coeffNorm1 (decoderBlockCenteredCoordinate a μ j) ≤ Bv)
    (hf : ∀ i : Fin a.records,
      coeffNorm1 (blockDirectionValue a observations i (decoderBlockCenteredCoordinate a μ)) ≤ Bψ)
    (hg : ∀ i : Fin a.records, coeffNorm1 (decoderCleanDirection a observations μ i) ≤ Bψ)
    (hD : 4 + 4 * (k + 1) ≤ D)
    (hpos : LocalCertificate L D 1 (h ^ 2))
    (hbool : ∀ i : Fin a.records, LocalCertificate L D ((decoderBlockWeight a i) ^ 2 - decoderBlockWeight a i) (h ^ 2))
    (hbool' : ∀ i : Fin a.records, LocalCertificate L D (-((decoderBlockWeight a i) ^ 2 - decoderBlockWeight a i)) (h ^ 2))
    (hrows : ∀ g ∈ blockMomentEquationsRaw a I.card bound gramScale observations,
      LocalCertificate L D (g.toPoly a.size) (h ^ 2) ∧
      LocalCertificate L D (-(g.toPoly a.size)) (h ^ 2) ∧
        (g.toPoly a.size).totalDegree + 2 * (a.order + 1) ≤ D)
    (hret : ∀ i ∈ J, 0 < L (decoderBlockWeight a i) ∧
      ‖decoderConditionedError L (decoderBlockWeight a i) (decoderBlockCenteredCoordinate a μ)‖ ≤
        max 2 (a.dimension : ℝ) * Bv) :
    let s := k + 1
    let x := decoderBlockCenteredCoordinate a μ
    let w := decoderBlockWeight a
    let K := (2 : ℝ) ^ a.order * bound
    let Bp := ((a.dimension : ℝ) * Bv ^ 2) ^ s
    let E := decoderBlockSquareBias a I k bound gramScale Bv Bψ
    (∑ i ∈ I ∩ J, L (w i) * ‖decoderConditionedError L (w i) x‖ ^ a.order) ≤ (I.card : ℝ) * K +
      (I.card : ℝ) * h * (4 * K + Real.sqrt (2 * (E + 2 * Bp ^ 2))) +
      ((I ∩ J).card : ℝ) * h ^ 2 * decoderBlockRetainedBias a.dimension k Bv +
      ((I \ (I ∩ J)).card : ℝ) * (2 * h ^ 2 * (a.dimension : ℝ) ^ s * Bv ^ (2 * s)) := by
  let s := k + 1
  let x := decoderBlockCenteredCoordinate a μ
  let w := decoderBlockWeight a
  let K := (2 : ℝ) ^ a.order * bound
  let P := (∑ j : Fin a.dimension, x j ^ 2) ^ s
  let U := decoderInlierWeight I w
  let H := U * P
  let Bp := ((a.dimension : ℝ) * Bv ^ 2) ^ s
  let E := decoderBlockSquareBias a I k bound gramScale Bv Bψ
  let Eret := decoderBlockRetainedBias a.dimension k Bv
  let Edrop := 2 * h ^ 2 * (a.dimension : ℝ) ^ s * Bv ^ (2 * s)
  let Enp := h * (4 * K + Real.sqrt (2 * (E + 2 * Bp ^ 2)))
  have hK : 0 ≤ K := by
    have : (0 : ℝ) ≤ bound := by exact_mod_cast hbound
    dsimp only [K]
    positivity
  have hE : 0 ≤ E := by
    have : (0 : ℝ) ≤ gramScale := by exact_mod_cast hGram
    have : (0 : ℝ) ≤ bound := by exact_mod_cast hbound
    have hψ : 0 ≤ Bψ := (coeffNorm1_nonneg _).trans (hf (hI.choose))
    dsimp only [E, decoderBlockSquareBias, decoderBlockMomentBias, s]
    positivity
  have hxdeg (j : Fin a.dimension) := decoder_block_centered_degree a μ j
  have hUdeg : U.totalDegree ≤ 1 := by
    refine (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun i _ => ?_)
    exact decoder_block_weight_degree a i
  have hPdeg : P.totalDegree ≤ 2 * s := by
    have hV : (∑ j : Fin a.dimension, x j ^ 2).totalDegree ≤ 2 :=
      totalDegree_finsetSum_le fun j _ => totalDegree_pow_le_of_le 2 (hxdeg j)
    simpa only [Nat.mul_comm] using totalDegree_pow_le_of_le s hV
  have hHdeg : 2 * H.totalDegree ≤ D := by
    have hh := totalDegree_mul U P
    change 2 * (U * P).totalDegree ≤ D
    omega
  have hU₁ : coeffNorm1 U ≤ 1 := by
    change coeffNorm1 (C ((I.card : ℝ)⁻¹) * ∑ i ∈ I, w i) ≤ 1
    have hIcard : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
    rw [coeffNorm1_C_mul, abs_of_nonneg (inv_nonneg.mpr hIcard.le)]
    calc
      _ ≤ (I.card : ℝ)⁻¹ * ((I.card : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left (coeffNorm1_sum_le_card_mul _ _ fun i _ => decoder_block_weight_coeff a i)
          (inv_nonneg.mpr hIcard.le)
      _ = _ := by rw [mul_one, inv_mul_cancel₀ hIcard.ne']
  have hP₁ : coeffNorm1 P ≤ Bp := by
    apply coeffNorm1_pow_le_of_le
    have hn (j : Fin a.dimension) (_ : j ∈ Finset.univ) := coeffNorm1_pow_le_of_le (hv j) 2
    simpa only [Finset.card_univ, Fintype.card_fin] using coeffNorm1_sum_le_card_mul _ _ hn
  have hHb : coeffNorm1 H ≤ Bp := by
    simpa only [one_mul] using coeffNorm1_mul_le_of_le hU₁ hP₁
  have hprod := decoder_block_np_square_bound a observations μ I k D bound gramScale
    hI horder hcert (sq_nonneg h) hbound hGram hBv hv hf hg hD hpos hbool hbool' hrows
  have hmean₀ := decoder_np_mean_bound_sq_precision hL hh hh' hpos H hHdeg hK hE hprod
  have hmean : L H ≤ K + Enp := by
    refine hmean₀.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hh) K)
    apply add_le_add_right
    apply Real.sqrt_le_sqrt
    have hs := pow_le_pow_left₀ (coeffNorm1_nonneg _) hHb 2
    linarith only [hs]
  have hu (i : Fin a.records) (hi : i ∈ I ∩ J) :
      L (w i) * ‖decoderConditionedError L (w i) x‖ ^ a.order ≤ L (w i * P) + h ^ 2 * Eret := by
    obtain ⟨hp, hr⟩ := hret i (Finset.mem_inter.mp hi).2
    have hu := decoder_retained_norm_numerator (w i) x k (sq_nonneg h) (by linarith only [hBv]) hp
      hpos (hbool i) (hbool' i) (decoder_block_weight_degree a i) (decoder_block_weight_coeff a i)
      hxdeg hv hr (by omega)
    rw [horder]
    change _ ≤ _ + h ^ 2 * Eret
    dsimp only [Eret, s, decoderBlockRetainedBias]
    simp only [show 2 * (k + 1) = 2 * k + 2 by omega] at *
    nlinarith only [hu]
  have hd (i : Fin a.records) (_ : i ∈ I \ (I ∩ J)) : -Edrop ≤ L (w i * P) := by
    let F := decoderSelectedFunctional L (w i)
    have hF : ∀ p : MvPolynomial (Fin a.size) ℝ, p.totalDegree ≤ s →
        -(2 * h ^ 2 * coeffNorm1 p ^ 2) ≤ F (p ^ 2) := by
      intro p hp
      exact decoder_local_bool_sq_lower (sq_nonneg h) hpos (hbool i) (hbool' i)
        (decoder_block_weight_degree a i) (decoder_block_weight_coeff a i) (by omega)
    have hd := decoder_square_mul_norm_power_lower F Finset.univ x (e := 2 * h ^ 2)
      (by positivity) (fun j _ => hxdeg j) (fun j _ => hv j) hF s 1 (by simp)
    simp only [one_pow, one_mul, coeffNorm1_one, Finset.card_univ, Fintype.card_fin, mul_one] at hd
    exact hd
  have hsum := decoder_retained_numerator_sum_le L I J w P
    (fun i => L (w i) * ‖decoderConditionedError L (w i) x‖ ^ a.order) hI hmean hu hd
  change _ ≤ (I.card : ℝ) * K + (I.card : ℝ) * h * (4 * K + Real.sqrt (2 * (E + 2 * Bp ^ 2))) +
      _ + _
  dsimp only [Enp, Edrop, Eret, w, x, s] at hsum
  simpa only [mul_assoc] using hsum

end

end ListDecoding
