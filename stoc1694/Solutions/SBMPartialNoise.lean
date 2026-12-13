import Solutions.SBMPartialCited
import Solutions.KSSBMTools
import Solutions.KSSDPExistence
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

/-!
# Uniform noise for private partial recovery in the SBM

Lemma `sha:lem:concentration` and its proof in
`sections/sbm_high_accuracy/deferred_proofs.tex`. Concentration for a fixed
pair of signs is obtained from the SBM Bernstein bound already in the library.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.SBMPartial

variable {n : ℕ}

/-- The feasible matrices are symmetric positive semidefinite with unit diagonal. -/
def elliptope (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, X i i = 1}

theorem elliptope_nonempty (n : ℕ) : (elliptope n).Nonempty :=
  ⟨1, Matrix.PosSemidef.one, by simp⟩

theorem elliptope_abs_entry {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ elliptope n) (i j : Fin n) : |X i j| ≤ 1 :=
  PurePrivacy1694KSScoreSensitivity.abs_entry_le_diagonal_cap X hX.1 1
    (fun k => (hX.2 k).le) i j

theorem elliptope_compact (n : ℕ) : IsCompact (elliptope n) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ _ : Fin n => (-1 : ℝ))
    (fun _ _ : Fin n => (1 : ℝ)))).of_isClosed_subset
  · apply KS1694SDPExistence.isClosed_posSemidef.inter
    let diagSet (i : Fin n) : Set (Matrix (Fin n) (Fin n) ℝ) := {X | X i i = 1}
    have hclosed : IsClosed (⋂ i : Fin n, diagSet i) :=
      isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    have heq : (fun X : Matrix (Fin n) (Fin n) ℝ => ∀ i, X i i = 1) =
        ⋂ i : Fin n, diagSet i := by
      apply Set.ext
      intro X
      change (∀ i, X i i = 1) ↔ X ∈ ⋂ i : Fin n, diagSet i
      simp only [Set.mem_iInter, diagSet, Set.mem_ofPred_eq]
    exact heq.symm ▸ hclosed
  · intro X hX
    exact ⟨fun i j => (abs_le.mp (elliptope_abs_entry hX i j)).1,
      fun i j => (abs_le.mp (elliptope_abs_entry hX i j)).2⟩

/-- The numeric adjacency entry indexed by an unordered pair. -/
def edgeValue (G : Graph n) (e : Edge n) : ℝ := if G e then 1 else 0

/-- The actual edge mean is the probability parameter of its Bernoulli marginal. -/
theorem integral_edgeValue (d γ : ℝ) (x : Label n) (e : Edge n) :
    (∫ G, edgeValue G e ∂sbmMeasure d γ x) = (edgeProb d γ x e : ℝ) := by
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have hm : MeasurePreserving (Function.eval e) (sbmMeasure d γ x)
      (bernoulliMeasure true false (edgeProb d γ x e)) :=
    measurePreserving_eval (fun e' => bernoulliMeasure true false (edgeProb d γ x e')) e
  have hmap := integral_map (μ := sbmMeasure d γ x) hm.measurable.aemeasurable
    (measurable_of_finite f).aestronglyMeasurable
  change (∫ G, f (G e) ∂sbmMeasure d γ x) = _
  rw [← hmap, hm.map_eq, integral_bernoulliMeasure]
  simp [f]

/-- The clipped definition agrees with the displayed SBM model on its domain. -/
theorem edgeProb_eq_formula (hn : 0 < n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) (e : Edge n) :
    (edgeProb d γ x e : ℝ) = d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : sign (x e.val.1) * sign (x e.val.2) = 1 ∨
      sign (x e.val.1) * sign (x e.val.2) = -1 := by
    cases x e.val.1 <;> cases x e.val.2 <;> simp [sign]
  have hfactor : 0 ≤ 1 + γ * sign (x e.val.1) * sign (x e.val.2) ∧
      1 + γ * sign (x e.val.1) * sign (x e.val.2) ≤ 1 + γ := by
    rw [mul_assoc]
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith [hγ.1, hγ.2]
  change max 0 (min 1 (d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)))) = _
  have hup : d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)) ≤ 1 := calc
    _ ≤ d / n * (1 + γ) := mul_le_mul_of_nonneg_left hfactor.2 (div_pos hd hnR).le
    _ ≤ 1 := by rw [div_mul_eq_mul_div]; exact (div_le_one hnR).mpr hsize
  rw [min_eq_right hup, max_eq_right (mul_nonneg (div_pos hd hnR).le hfactor.1)]

/-- Centered adjacency on unordered edges. -/
noncomputable def edgeNoise (d γ : ℝ) (x : Label n) (G : Graph n) (e : Edge n) : ℝ :=
  edgeValue G e - (edgeProb d γ x e : ℝ)

/-- The coefficient of an unordered edge in the bilinear form for two signs. -/
def signCoefficient (s t : Label n) (e : Edge n) : ℝ :=
  sign (s e.val.1) * sign (t e.val.2) + sign (s e.val.2) * sign (t e.val.1)

private theorem abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

private theorem abs_signCoefficient (s t : Label n) (e : Edge n) :
    |signCoefficient s t e| ≤ 2 := by
  unfold signCoefficient
  apply (abs_add_le _ _).trans
  norm_num [abs_mul, abs_sign]

private noncomputable def signScore (s t : Label n) (G : Graph n) : ℝ :=
  ∑ e : Edge n, edgeValue G e * signCoefficient s t e

/-- Centered cut bilinear form for a fixed pair of sign vectors. -/
noncomputable def signNoise (d γ : ℝ) (x s t : Label n) (G : Graph n) : ℝ :=
  ∑ e : Edge n, edgeNoise d γ x G e * signCoefficient s t e

private theorem signNoise_eq_sub_integral (d γ : ℝ) (x s t : Label n) (G : Graph n) :
    signNoise d γ x s t G =
      signScore s t G - (∫ H, signScore s t H ∂sbmMeasure d γ x) := by
  unfold signNoise signScore edgeNoise
  rw [integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite), ← Finset.sum_sub_distrib]
  simp_rw [integral_mul_const, integral_edgeValue, sub_mul]

private theorem signScore_sensitivity (s t : Label n) (G H : Graph n)
    (hGH : EdgeAdjacent G H) : |signScore s t G - signScore s t H| ≤ 2 := by
  classical
  obtain ⟨e, -, he⟩ := hGH
  unfold signScore
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · rw [← sub_mul, abs_mul]
    have hbit : |edgeValue G e - edgeValue H e| ≤ 1 := by
      cases hg : G e <;> cases hh : H e <;> norm_num [edgeValue, hg, hh]
    exact (mul_le_mul_of_nonneg_right hbit (abs_nonneg _)).trans
      (by simpa using abs_signCoefficient s t e)
  · intro e' _ hne
    simp [edgeValue, he e' hne]
  · simp

/-- Sign-pair threshold used in the paper's Bernstein calculation. -/
noncomputable def signThreshold (n : ℕ) (d : ℝ) : ℝ :=
  n * (2 * Real.sqrt (6 * d) + 4)

private theorem bernstein_exponent (hn : 0 < n) {d : ℝ} (hd : 0 < d) :
    -(n : ℝ) * signThreshold n d ^ 2 /
        (2 * (d * (2 * (n : ℝ)) ^ 2 + (2 * (n : ℝ)) * signThreshold n d / 3)) ≤
      -3 * n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < signThreshold n d := by unfold signThreshold; positivity
  have hden : 0 < 2 * (d * (2 * (n : ℝ)) ^ 2 +
      (2 * (n : ℝ)) * signThreshold n d / 3) := by positivity
  apply (div_le_iff₀ hden).2
  have hs := Real.sq_sqrt (show 0 ≤ 6 * d by positivity)
  have hkey : -(n : ℝ) * signThreshold n d ^ 2 -
      (-3 * n) * (2 * (d * (2 * (n : ℝ)) ^ 2 +
        (2 * (n : ℝ)) * signThreshold n d / 3)) =
        -(8 * (n : ℝ) ^ 3) * Real.sqrt (6 * d) := by
    unfold signThreshold
    linear_combination (-(4 * (n : ℝ) ^ 3)) * hs
  have hnonpos : -(8 * (n : ℝ) ^ 3) * Real.sqrt (6 * d) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.sqrt_nonneg _)
  linarith

private theorem signNoise_tail (hn : 0 < n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x s t : Label n) (hsize : d * (1 + γ) ≤ n) :
    (sbmMeasure d γ x).real {G | signThreshold n d ≤ |signNoise d γ x s t G|} ≤
      2 * Real.exp (-3 * n) := by
  let μ := sbmMeasure d γ x
  let f := signScore s t
  let u := signThreshold n d
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hΛ : 0 < 2 * (n : ℝ) := by positivity
  have hu : 0 < u := by dsimp [u, signThreshold]; positivity
  have hf : ∀ G H : Graph n, EdgeAdjacent G H → |f G - f H| ≤ (2 * (n : ℝ)) / n := by
    rw [mul_div_cancel_right₀ _ hnR.ne']
    exact signScore_sensitivity s t
  have hexp := Real.exp_le_exp.mpr (bernstein_exponent hn hd)
  have hlow := (KSCert.sbm_lower_tail hn hd hγ x hsize f hΛ hu hf).trans hexp
  have hupp := (KSCert.sbm_upper_tail hn hd hγ x hsize f hΛ hu hf).trans hexp
  let lo : Set (Graph n) := {G | f G ≤ (∫ H, f H ∂μ) - u}
  let hi : Set (Graph n) := {G | (∫ H, f H ∂μ) + u ≤ f G}
  have hsubset : {G | u ≤ |signNoise d γ x s t G|} ⊆ lo ∪ hi := by
    intro G hG
    simp only [Set.mem_ofPred_eq, signNoise_eq_sub_integral] at hG
    rcases le_abs.mp hG with h | h
    · exact Or.inr (by dsimp [hi, f, μ]; linarith)
    · exact Or.inl (by dsimp [lo, f, μ]; linarith)
  calc
    _ ≤ μ.real (lo ∪ hi) := measureReal_mono hsubset
    _ ≤ μ.real lo + μ.real hi := measureReal_union_le lo hi
    _ ≤ _ := by dsimp [lo, hi, μ, u]; linarith

/-- The Bernstein/union-bound event is simultaneous over both sign vectors. -/
theorem simultaneous_signNoise (hn : 0 < n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) :
    1 - 2 * Real.exp (-(3 - Real.log 4) * n) ≤
      eventProb (sbmLaw d γ x) {G | ∀ s t, |signNoise d γ x s t G| ≤ signThreshold n d} := by
  classical
  let μ := sbmMeasure d γ x
  let bad : Label n × Label n → Set (Graph n) :=
    fun p => {G | signThreshold n d < |signNoise d γ x p.1 p.2 G|}
  have hp (p : Label n × Label n) : μ.real (bad p) ≤ 2 * Real.exp (-3 * n) :=
    (measureReal_mono (show bad p ⊆ {G | signThreshold n d ≤
      |signNoise d γ x p.1 p.2 G|} from by
        intro G hG
        exact le_of_lt (show signThreshold n d < |signNoise d γ x p.1 p.2 G| from hG))).trans
      (signNoise_tail hn hd hγ x p.1 p.2 hsize)
  have hcard : Fintype.card (Label n × Label n) = 4 ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
    norm_num
  have hpow : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hbad : μ.real (⋃ p, bad p) ≤ 2 * Real.exp (-(3 - Real.log 4) * n) := calc
    _ ≤ ∑ p, μ.real (bad p) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : Label n × Label n, 2 * Real.exp (-3 * n) := Finset.sum_le_sum fun p _ => hp p
    _ = (4 : ℝ) ^ n * (2 * Real.exp (-3 * n)) := by
      simp [hcard, nsmul_eq_mul]
    _ = _ := by
      rw [hpow]
      calc
        _ = 2 * (Real.exp ((n : ℝ) * Real.log 4) * Real.exp (-3 * n)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hset : {G | ∀ s t, |signNoise d γ x s t G| ≤ signThreshold n d} =
      (⋃ p, bad p)ᶜ := by
    ext G
    simp [bad, Prod.forall, not_lt]
  rw [KSCert.eventProb_sbmLaw, hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  linarith

/-- Centered adjacency extended symmetrically with zero diagonal. -/
noncomputable def noiseMatrix (d γ : ℝ) (x : Label n) (G : Graph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if h : i < j then edgeNoise d γ x G ⟨(i, j), h⟩
    else if h : j < i then edgeNoise d γ x G ⟨(j, i), h⟩ else 0

@[simp] theorem noiseMatrix_diag (d γ : ℝ) (x : Label n) (G : Graph n) (i : Fin n) :
    noiseMatrix d γ x G i i = 0 := by simp [noiseMatrix]

theorem noiseMatrix_flip (d γ : ℝ) (x : Label n) (G : Graph n) (i j : Fin n) :
    noiseMatrix d γ x G j i = noiseMatrix d γ x G i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [noiseMatrix, h, not_lt_of_ge h.le]
  · rfl
  · simp [noiseMatrix, h, not_lt_of_ge h.le]

@[simp] theorem noiseMatrix_edge (d γ : ℝ) (x : Label n) (G : Graph n) (e : Edge n) :
    noiseMatrix d γ x G e.val.1 e.val.2 = edgeNoise d γ x G e := by
  simp [noiseMatrix, e.property]

/-- Decompose a sum with zero diagonal into the two orientations of each edge. -/
theorem sum_of_zero_diagonal (f : Fin n → Fin n → ℝ) (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ e : Edge n, (f e.val.1 e.val.2 + f e.val.2 e.val.1) := by
  classical
  let upper : Fin n × Fin n → Prop := fun p => p.1 < p.2
  let lower : Fin n × Fin n → Prop := fun p => p.2 < p.1
  let f' : Fin n × Fin n → ℝ := fun p => f p.1 p.2
  let swap : Edge n ≃ {p : Fin n × Fin n // lower p} :=
    (Equiv.prodComm (Fin n) (Fin n)).subtypeEquiv (fun _ => Iff.rfl)
  have hsub : Finset.univ.filter lower ⊆ Finset.univ.filter (fun p => ¬ upper p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lower, upper] at hp ⊢
    exact not_lt_of_ge hp.le
  have hzero : (∑ p ∈ Finset.univ.filter lower, f' p) =
      ∑ p ∈ Finset.univ.filter (fun p => ¬ upper p), f' p := by
    apply Finset.sum_subset hsub
    intro p hp hnp
    have h₁ : ¬ p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h₂ : ¬ p.2 < p.1 := fun hp => hnp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    dsimp [f']
    rw [le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁), hdiag]
  have hswap : (∑ p : {p : Fin n × Fin n // lower p}, f' p.val) =
      ∑ e : Edge n, f e.val.2 e.val.1 := by
    symm
    exact Fintype.sum_equiv swap _ _ (fun _ => rfl)
  calc
    _ = ∑ p : Fin n × Fin n, f' p := (Fintype.sum_prod_type _).symm
    _ = (∑ p ∈ Finset.univ.filter upper, f' p) +
        ∑ p ∈ Finset.univ.filter (fun p => ¬ upper p), f' p :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ = _ := by
      rw [← hzero, ← Finset.sum_subtype_eq_sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      simp only [Finset.subtype_univ]
      rw [hswap, Finset.sum_add_distrib]

/-- The unordered edge score is the upper-triangular pairing from the paper. -/
noncomputable def noiseScore (d γ : ℝ) (x : Label n) (G : Graph n)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ e : Edge n, edgeNoise d γ x G e * X e.val.1 e.val.2

/-- The maximum absolute noise score over the elliptope. -/
noncomputable def noiseSup (d γ : ℝ) (x : Label n) (G : Graph n) : ℝ :=
  sSup ((fun X => |noiseScore d γ x G X|) '' elliptope n)

theorem noiseSup_is_max (d γ : ℝ) (x : Label n) (G : Graph n) :
    ∃ X ∈ elliptope n, noiseSup d γ x G = |noiseScore d γ x G X| ∧
      ∀ Y ∈ elliptope n, |noiseScore d γ x G Y| ≤ noiseSup d γ x G := by
  have hcont : Continuous (fun X => |noiseScore d γ x G X|) := by
    unfold noiseScore
    fun_prop
  obtain ⟨X, hX, hmax⟩ := (elliptope_compact n).exists_isMaxOn
    (elliptope_nonempty n) hcont.continuousOn
  have hupper : ∀ y ∈ (fun X => |noiseScore d γ x G X|) '' elliptope n,
      y ≤ |noiseScore d γ x G X| := by
    rintro _ ⟨Y, hY, rfl⟩
    exact hmax hY
  have hmem : |noiseScore d γ x G X| ∈ (fun X => |noiseScore d γ x G X|) '' elliptope n :=
    ⟨X, hX, rfl⟩
  have hle : noiseSup d γ x G ≤ |noiseScore d γ x G X| := csSup_le ⟨_, hmem⟩ hupper
  have hge : |noiseScore d γ x G X| ≤ noiseSup d γ x G := le_csSup ⟨_, hupper⟩ hmem
  exact ⟨X, hX, le_antisymm hle hge, fun Y hY => (hmax hY).trans hge⟩

private theorem grothendieckConstant_le :
    Real.pi / (2 * Real.log (1 + Real.sqrt 2)) ≤ 9 / 5 := by
  have hs : (141 / 100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hlog := Real.sum_range_le_log_div (x := 141 / 341) (by norm_num) (by norm_num) 3
  rw [show ((1 + 141 / 341) / (1 - 141 / 341) : ℝ) = 241 / 100 by norm_num] at hlog
  norm_num [Finset.sum_range_succ] at hlog
  have hm := Real.log_le_log (show (0 : ℝ) < (241 / 100) by norm_num)
    (show (241 / 100 : ℝ) ≤ 1 + Real.sqrt 2 by linarith)
  have hlog' : (7 / 8 : ℝ) ≤ Real.log (1 + Real.sqrt 2) := by linarith
  have hpos : (0 : ℝ) < 2 * Real.log (1 + Real.sqrt 2) := by linarith
  apply (div_le_iff₀ hpos).mpr
  linarith [Real.pi_lt_d2]

private theorem gram_of_elliptope {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, ‖u i‖ ≤ 1) ∧
      ∀ i j, X i j = inner ℝ (u i) (u j) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.1.nonneg
  let u (i : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k => B k i)
  have hgram (i j) : X i j = inner ℝ (u i) (u j) := by
    rw [hB, Matrix.star_eq_conjTranspose]
    simp [u, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, dotProduct, mul_comm]
  refine ⟨u, ?_, hgram⟩
  intro i
  have hi := hgram i i
  rw [hX.2 i, real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (u i)]

private theorem noiseSup_of_signNoise (hGroth : Cited.RealGrothendieck) (hn : 0 < n)
    {d γ : ℝ} (hd : 0 < d) (x : Label n) (G : Graph n)
    (hcut : ∀ s t, |signNoise d γ x s t G| ≤ signThreshold n d) :
    noiseSup d γ x G ≤ (9 / 5) * n * (Real.sqrt (6 * d) + 2) := by
  let W := noiseMatrix d γ x G
  obtain ⟨X, hX, hmax, -⟩ := noiseSup_is_max d γ x G
  obtain ⟨u, hu, hgram⟩ := gram_of_elliptope hX
  have hsym (i j) : X j i = X i j := by simpa using hX.1.isHermitian.apply i j
  have hcut' (s t : Label n) :
      |∑ i, ∑ j, W i j * sign (s i) * sign (t j)| ≤ signThreshold n d := by
    have hsplit := sum_of_zero_diagonal
      (fun i j => W i j * sign (s i) * sign (t j)) (by intro i; simp [W])
    rw [hsplit]
    convert hcut s t using 2
    unfold signNoise signCoefficient
    apply Finset.sum_congr rfl
    intro e _
    dsimp [W]
    rw [noiseMatrix_flip d γ x G e.val.1 e.val.2, noiseMatrix_edge]
    ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hthreshold : 0 ≤ signThreshold n d := by unfold signThreshold; positivity
  have h := hGroth n n n W _ hn hn hthreshold hcut' u u hu hu
  simp_rw [← hgram] at h
  have hsum : (∑ i, ∑ j, W i j * X i j) = 2 * noiseScore d γ x G X := by
    rw [sum_of_zero_diagonal (fun i j => W i j * X i j) (by intro i; simp [W])]
    unfold noiseScore
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [W]
    rw [noiseMatrix_flip d γ x G e.val.1 e.val.2, noiseMatrix_edge, hsym]
    ring
  rw [hsum, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right grothendieckConstant_le hthreshold)
  rw [hmax]
  unfold signThreshold at h'
  nlinarith only [h']

/-- The paper's uniform elliptope noise bound (Lemma 7.4). -/
theorem uniformNoise (hGroth : Cited.RealGrothendieck) (hn : 0 < n) {d γ : ℝ}
    (hd : 0 < d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) :
    1 - 2 * Real.exp (-(3 - Real.log 4) * n) ≤
      eventProb (sbmLaw d γ x)
        {G | noiseSup d γ x G ≤ (9 / 5) * n * (Real.sqrt (6 * d) + 2)} := by
  refine (simultaneous_signNoise hn hd hγ x hsize).trans ?_
  simp only [KSCert.eventProb_sbmLaw]
  exact measureReal_mono fun G hG => noiseSup_of_signNoise hGroth hn hd x G hG

/-- The uniform noise bound in the form used by the recovery proof. -/
theorem uniformNoise_simple (hGroth : Cited.RealGrothendieck) (hn : 2 ≤ n) {d γ : ℝ}
    (hd : 1 ≤ d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) :
    1 - Real.exp (-(n : ℝ)) ≤
      eventProb (sbmLaw d γ x) {G | noiseSup d γ x G ≤ 9 * n * Real.sqrt d} := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hprob : 2 * Real.exp (-(3 - Real.log 4) * n) ≤ Real.exp (-(n : ℝ)) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
      (show (0 : ℝ) ≤ 3 / 2 - Real.log 4 by linarith)]
  have hd0 : 0 < d := by linarith
  have hn0 : 0 < n := by omega
  have hs6 : Real.sqrt 6 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs1 : 1 ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by simpa using hd)
  have hsize' : (9 / 5 : ℝ) * n * (Real.sqrt (6 * d) + 2) ≤ 9 * n * Real.sqrt d := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have h : Real.sqrt 6 * Real.sqrt d + 2 ≤ 5 * Real.sqrt d := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs6) (Real.sqrt_nonneg d)]
    calc
      _ ≤ (9 / 5 : ℝ) * n * (5 * Real.sqrt d) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  apply (sub_le_sub_left hprob 1).trans ((uniformNoise hGroth hn0 hd0 hγ x hsize).trans ?_)
  simp only [KSCert.eventProb_sbmLaw]
  exact measureReal_mono fun _ h => h.trans hsize'

end PurePrivacy1694.SBMPartial
