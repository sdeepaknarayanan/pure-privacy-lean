module

public import ListDecoding.Statement
public import Mathlib.Data.Finset.Preimage

/-! The data-independent prefix truncation and scaling in Theorems 11.6 and 11.7. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial Finset SoS
open scoped ENNReal

noncomputable section

/-- The exact inlier count selected after truncating to `n'` records. -/
def preprocessedCount (α : ℚ) (n' : ℕ) : ℕ := ⌊3 * α * (n' : ℚ) / 4⌋₊

/-- The resulting effective inlier fraction. -/
def preprocessedAlpha (α : ℚ) (n' : ℕ) : ℚ := (preprocessedCount α n' : ℚ) / n'

/-- Halve each record in the publicly specified prefix. -/
def halfPrefix {n n' d : ℕ} (h : n' ≤ n) (X : Data n d) : Data n' d :=
  fun i => (1 / 2 : ℝ) • X (Fin.castLE h i)

/-- Rational implementation of the same recordwise preprocessing. -/
def halfQPrefix {n n' d : ℕ} (h : n' ≤ n) (X : QData n d) : QData n' d :=
  fun i j => X (Fin.castLE h i) j / 2

theorem ofRat_halfQPrefix {n n' d : ℕ} (h : n' ≤ n) (X : QData n d) :
    (fun i => ofRat (halfQPrefix h X i)) = halfPrefix h (fun i => ofRat (X i)) := by
  funext i
  apply PiLp.ext
  intro j
  change ((X (Fin.castLE h i) j / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) * (X (Fin.castLE h i) j : ℝ)
  push_cast
  ring

theorem preprocessedAlpha_mul {α : ℚ} {n' : ℕ} (hn' : 0 < n') :
    (preprocessedAlpha α n' : ℝ) * n' = (preprocessedCount α n' : ℝ) := by
  rw [preprocessedAlpha, Rat.cast_div]
  push_cast
  exact div_mul_cancel₀ _ (by exact_mod_cast hn'.ne')

theorem inlierCount_preprocessedAlpha {α : ℚ} {n' : ℕ} (hn' : 0 < n') :
    inlierCount (preprocessedAlpha α n') n' = preprocessedCount α n' := by
  have hn : (n' : ℚ) ≠ 0 := by exact_mod_cast hn'.ne'
  rw [inlierCount, preprocessedAlpha, div_mul_cancel₀ _ hn, Nat.floor_natCast]

/-- The floor and truncation lose at most the public factors used in the main proof. -/
theorem preprocessedCount_bounds {n n' : ℕ} (hle : n' ≤ n)
    (hretain : (7 : ℝ) * n / 8 ≤ n') {α : ℚ} (hα : 0 < α)
    (hmin : (16 : ℝ) ≤ (α : ℝ) * n) :
    0 < n' ∧ (19 / 32 : ℝ) * (α : ℝ) * n ≤ preprocessedCount α n' ∧
      (preprocessedCount α n' : ℝ) ≤ (3 / 4 : ℝ) * (α : ℝ) * n' ∧
      (α : ℝ) / 2 ≤ (preprocessedAlpha α n' : ℝ) := by
  have hα' : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hα'.le h]
  have hn' : 0 < (n' : ℝ) := by linarith
  have hn'nat : 0 < n' := by exact_mod_cast hn'
  let q : ℚ := 3 * α * (n' : ℚ) / 4
  have hq : (q : ℝ) = 3 / 4 * (α : ℝ) * (n' : ℝ) := by
    dsimp [q]
    push_cast
    ring
  have hfloor : (preprocessedCount α n' : ℝ) ≤ (q : ℝ) := by
    change ((⌊q⌋₊ : ℕ) : ℝ) ≤ (q : ℝ)
    exact_mod_cast Nat.floor_le (show 0 ≤ q by dsimp [q]; positivity)
  have hfloor' : (q : ℝ) < (preprocessedCount α n' : ℝ) + 1 := by
    change (q : ℝ) < ((⌊q⌋₊ : ℕ) : ℝ) + 1
    exact_mod_cast Nat.lt_floor_add_one q
  have hretain' := mul_le_mul_of_nonneg_left hretain hα'.le
  have hlower : (19 / 32 : ℝ) * (α : ℝ) * n ≤ preprocessedCount α n' := by
    rw [hq] at hfloor'
    nlinarith only [hfloor', hretain', hmin]
  have hle' : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  have hshort := mul_le_mul_of_nonneg_left hle' hα'.le
  refine ⟨hn'nat, hlower, hq ▸ hfloor, ?_⟩
  apply (le_of_mul_le_mul_right ?_ hn')
  rw [preprocessedAlpha_mul hn'nat]
  nlinarith only [hlower, hshort, hmin]

private theorem prefixInliers {n n' m : ℕ} (h : n' ≤ n) {I : Finset (Fin n)}
    (hm : m + (n - n') ≤ I.card) :
    ∃ J : Finset (Fin n'), J.card = m ∧ J.map (Fin.castLEEmb h) ⊆ I := by
  let e := Fin.castLEEmb h
  let retained := (univ : Finset (Fin n')).map e
  have hp : retained.card = n' := by simp [retained]
  have hdiscard : (I \ retained).card ≤ n - n' := by
    calc
      _ ≤ (univ \ retained).card :=
        card_le_card (sdiff_subset_sdiff_left retained (subset_univ _))
      _ = _ := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hp]
  have hsplit := card_sdiff_add_card_inter I retained
  have hrem : m ≤ (I ∩ retained).card := by omega
  obtain ⟨K, hK, hcard⟩ := exists_subset_card_eq hrem
  have hK' : K ⊆ (univ : Finset (Fin n')).map e := hK.trans (inter_subset_right)
  obtain ⟨J, _, hJ⟩ := subset_map_iff.mp hK'
  refine ⟨J, ?_, ?_⟩
  · rw [hJ, card_map] at hcard
    exact hcard
  · rw [← hJ]
    exact hK.trans inter_subset_left

private theorem normPower_degree {d s : ℕ} : (normPower d s).totalDegree ≤ s := by
  have hsum : (∑ j : Fin d, (X j : Poly d) ^ 2).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro j _
    simp
  unfold normPower
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hsum).trans (by omega))

private theorem empiricalMoment_degree {n d s : ℕ} (X : Data n d) (I : Finset (Fin n))
    (μ : Vec d) : (empiricalMoment X I μ s).totalDegree ≤ s := by
  have hdirection (x : Vec d) : (direction x).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  have hsum : (∑ i ∈ I, direction (X i - μ) ^ s).totalDegree ≤ s := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hdirection _)).trans (by simp))
  unfold empiricalMoment
  exact (totalDegree_mul _ _).trans (by simpa using hsum)

private theorem direction_half {d : ℕ} (x : Vec d) :
    direction ((1 / 2 : ℝ) • x) = C (1 / 2 : ℝ) * direction x := by
  simp only [direction, PiLp.smul_apply, smul_eq_mul, C_mul, mul_assoc, mul_sum]

/-- Dropping records deletes only squares, and halving absorbs the resulting change
in normalization whenever the new averaging set has at least half as many records. -/
theorem momentBound_halfPrefix {n n' d s : ℕ} {h : n' ≤ n} {X : Data n d}
    {I : Finset (Fin n)} {J : Finset (Fin n')} {μ : Vec d} {B : ℝ}
    (hsubset : J.map (Fin.castLEEmb h) ⊆ I) (hJ : J.Nonempty)
    (hsize : I.card ≤ 2 * J.card) (hs : 2 ≤ s) (heven : Even s) (hB : 0 ≤ B)
    (hcert : MomentBound X I μ s B) :
    MomentBound (halfPrefix h X) J ((1 / 2 : ℝ) • μ) s B := by
  let e := Fin.castLEEmb h
  let N := normPower d s
  let F := fun i => direction (X i - μ) ^ s
  let k : ℝ := (J.card : ℝ)⁻¹ * (1 / 2 : ℝ) ^ s
  let ρ : ℝ := (I.card : ℝ) * k
  have hk : 0 ≤ k := by positivity
  have hρ : 0 ≤ ρ := mul_nonneg (Nat.cast_nonneg _) hk
  have hI : I.Nonempty := hJ.map.mono hsubset
  have hIc : (I.card : ℝ) ≠ 0 := by exact_mod_cast hI.card_ne_zero
  have hJc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hhalf : (1 / 2 : ℝ) ^ s ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ s by omega)).trans_eq
      (pow_one _)
  have hle : ρ ≤ 1 := by
    have hsize' : (I.card : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast hsize
    calc
      ρ ≤ (2 * (J.card : ℝ)) * k := mul_le_mul_of_nonneg_right hsize' hk
      _ = 2 * (1 / 2 : ℝ) ^ s := by dsimp [k]; field_simp
      _ ≤ 1 := by linarith
  have hnew : empiricalMoment (halfPrefix h X) J ((1 / 2 : ℝ) • μ) s =
      C k * ∑ i ∈ J.map e, F i := by
    rw [Finset.sum_map]
    simp only [empiricalMoment, halfPrefix, ← smul_sub, direction_half, mul_pow, ← C_pow,
      ← mul_sum, ← mul_assoc, ← C_mul, k, F, e, Fin.coe_castLEEmb]
  have hold : C ρ * empiricalMoment X I μ s = C k * ∑ i ∈ I, F i := by
    simp only [empiricalMoment, ← mul_assoc, ← C_mul]
    have hc : ρ * (I.card : ℝ)⁻¹ = k := by dsimp [ρ]; field_simp
    rw [hc]
  have hsplit : (∑ i ∈ I \ J.map e, F i) + (∑ i ∈ J.map e, F i) = ∑ i ∈ I, F i :=
    Finset.sum_sdiff hsubset
  obtain ⟨q, Z, hproof⟩ := hcert
  have hbase := isSumSq_C_mul hρ hproof.isSumSq_of_empty
  have hdiscard : IsSumSq (C k * ∑ i ∈ I \ J.map e, F i) := by
    apply isSumSq_C_mul hk
    apply IsSumSq.sum
    intro i _
    obtain ⟨a, ha⟩ := heven
    simp only [F, ha, ← two_mul, pow_mul, mul_comm (2 : ℕ) a]
    exact IsSumSq.sq _
  have hslack : IsSumSq (C ((1 - ρ) * B) * N) :=
    isSumSq_C_mul (mul_nonneg (sub_nonneg.mpr hle) hB)
      ((IsSumSq.sum_sq Finset.univ (fun j : Fin d => (MvPolynomial.X j : Poly d))).pow _)
  have htarget : IsSumSq (C B * normPower d s -
      empiricalMoment (halfPrefix h X) J ((1 / 2 : ℝ) • μ) s) := by
    have hcomb := (hbase.add hdiscard).add hslack
    change IsSumSq ((C ρ * (C B * N - empiricalMoment X I μ s) +
      C k * ∑ i ∈ I \ J.map e, F i) + C ((1 - ρ) * B) * N) at hcomb
    rw [mul_sub, hold, ← hsplit] at hcomb
    rw [hnew]
    change IsSumSq (C B * N - C k * ∑ i ∈ J.map e, F i)
    convert hcomb using 1
    simp only [map_mul, map_sub, map_one, sub_mul]
    ring
  refine ⟨0, SoS.coeffNorm1 _, SoS.Derives.of_isSumSq _ htarget ?_ le_rfl⟩
  refine (totalDegree_sub _ _).trans (max_le ?_ (empiricalMoment_degree _ _ _))
  exact (totalDegree_C_mul_le _ _).trans normPower_degree

/-- Both contamination models survive public truncation and recordwise halving. -/
theorem inputMoments_halfPrefix {n n' d t : ℕ} {α : ℚ} {model : Model}
    {X : Data n d} {μ : Vec d} (hle : n' ≤ n) (hα : 0 < α)
    (ht : 2 ≤ t) (htEven : Even t)
    (hcount : (inlierCount α n : ℝ) = (α : ℝ) * n)
    (hmin : (16 : ℝ) ≤ (α : ℝ) * n)
    (hretain : (7 : ℝ) * n / 8 ≤ n')
    (hlose : (n : ℝ) - n' ≤ (α : ℝ) * n / 8)
    (hmom : InputMoments model (inlierCount α n) t X μ) :
    InputMoments model (inlierCount (preprocessedAlpha α n') n') t
      (halfPrefix hle X) ((1 / 2 : ℝ) • μ) := by
  obtain ⟨hn', hlower, hupper, _⟩ := preprocessedCount_bounds hle hretain hα hmin
  rw [inlierCount_preprocessedAlpha hn']
  let m := inlierCount α n
  let m' := preprocessedCount α n'
  have hm' : 0 < m' := by
    have : 0 < (m' : ℝ) := by change 0 < (preprocessedCount α n' : ℝ); nlinarith
    exact_mod_cast this
  have hα' : 0 < (α : ℝ) := by exact_mod_cast hα
  have hle' : (n' : ℝ) ≤ n := by exact_mod_cast hle
  have hmretain : m' + (n - n') ≤ m := by
    have hmono := mul_le_mul_of_nonneg_left hle' hα'.le
    have hold : (m : ℝ) = (α : ℝ) * n := hcount
    have hnew : (m' : ℝ) ≤ (3 / 4 : ℝ) * (α : ℝ) * n' := hupper
    have hh : (m' : ℝ) + ((n - n' : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_sub hle, hold]
      nlinarith only [hnew, hmono, hlose, hmin]
    exact_mod_cast hh
  have hmsize : m ≤ 2 * m' := by
    have hlower' : (19 / 32 : ℝ) * (α : ℝ) * n ≤ (m' : ℝ) := hlower
    have hold : (m : ℝ) = (α : ℝ) * n := hcount
    have h : (m : ℝ) ≤ 2 * (m' : ℝ) := by nlinarith only [hlower', hold, hmin]
    exact_mod_cast h
  have horder {s : ℕ} (hs : s ∈ ({2, t} : Finset ℕ)) : 2 ≤ s ∧ Even s := by
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨le_rfl, by decide⟩
    · exact ⟨ht, htEven⟩
  cases model
  · change AdditiveMoments m t X μ at hmom
    change AdditiveMoments m' t (halfPrefix hle X) _
    obtain ⟨I, hI, hcert⟩ := hmom
    obtain ⟨J, hJ, hsubset⟩ := prefixInliers hle (hI ▸ hmretain)
    refine ⟨J, hJ, fun s hs => momentBound_halfPrefix hsubset ?_ ?_
      (horder hs).1 (horder hs).2 (by positivity) (hcert s hs)⟩
    · exact card_pos.mp (hJ ▸ hm')
    · rw [hI, hJ]
      exact hmsize
  · change StrongMoments m t X μ at hmom
    change StrongMoments m' t (halfPrefix hle X) _
    obtain ⟨Y, ⟨I, hI, hagree⟩, hcert⟩ := hmom
    obtain ⟨J, hJ, hsubset⟩ := prefixInliers hle (hmretain.trans hI)
    refine ⟨halfPrefix hle Y, ⟨J, hJ.ge, ?_⟩, ?_⟩
    · intro i hi
      exact congrArg ((1 / 2 : ℝ) • ·)
        (hagree _ (hsubset (mem_map_of_mem (Fin.castLEEmb hle) hi)))
    · intro s hs
      refine momentBound_halfPrefix (subset_univ _) ?_ ?_
        (horder hs).1 (horder hs).2 (by positivity) (hcert s hs)
      · apply card_pos.mp
        rwa [card_univ, Fintype.card_fin]
      · simp only [card_univ, Fintype.card_fin]
        have h : (n : ℝ) ≤ 2 * (n' : ℝ) := by linarith [show (0 : ℝ) ≤ n by positivity]
        exact_mod_cast h

/-- The rational tape-level records satisfy the same two-model moment reduction. -/
theorem inputMoments_halfQPrefix {n n' d t : ℕ} {α : ℚ} {model : Model}
    {X : QData n d} {μ : Vec d} (hle : n' ≤ n) (hα : 0 < α)
    (ht : 2 ≤ t) (htEven : Even t)
    (hcount : (inlierCount α n : ℝ) = (α : ℝ) * n)
    (hmin : (16 : ℝ) ≤ (α : ℝ) * n)
    (hretain : (7 : ℝ) * n / 8 ≤ n')
    (hlose : (n : ℝ) - n' ≤ (α : ℝ) * n / 8)
    (hmom : InputMoments model (inlierCount α n) t (fun i => ofRat (X i)) μ) :
    InputMoments model (inlierCount (preprocessedAlpha α n') n') t
      (fun i => ofRat (halfQPrefix hle X i)) ((1 / 2 : ℝ) • μ) := by
  rw [ofRat_halfQPrefix]
  exact inputMoments_halfPrefix hle hα ht htEven hcount hmin hretain hlose hmom

/-- The truncated dataset has valid public parameters at the effective fraction. -/
theorem preprocessed_valid {p : Parameters} {n n' d : ℕ} (hp : p.Valid n d 2)
    (hle : n' ≤ n) (hretain : (7 : ℝ) * n / 8 ≤ n')
    (hmin : (16 : ℝ) ≤ (p.α : ℝ) * n) :
    ({p with α := preprocessedAlpha p.α n'} : Parameters).Valid n' d 1 := by
  rcases hp with ⟨_, hd, ht, htEven, hα, hα₁, hε, hε₁, hβ, hβ₁, hR, _⟩
  obtain ⟨hn', _, hupper, hlower⟩ := preprocessedCount_bounds hle hretain hα hmin
  have hα' : (0 : ℝ) < (p.α : ℝ) := by exact_mod_cast hα
  have hα₁' : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have hn'R : (0 : ℝ) < n' := by exact_mod_cast hn'
  have hpos : 0 < preprocessedAlpha p.α n' := by
    have : (0 : ℝ) < (preprocessedAlpha p.α n' : ℝ) := by linarith
    exact_mod_cast this
  have hone : preprocessedAlpha p.α n' ≤ 1 := by
    have : (preprocessedAlpha p.α n' : ℝ) ≤ 1 := by
      apply le_of_mul_le_mul_right _ hn'R
      rw [preprocessedAlpha_mul hn', one_mul]
      nlinarith only [hupper, mul_le_mul_of_nonneg_right hα₁' hn'R.le, hn'R]
    exact_mod_cast this
  refine ⟨hn', hd, ht, htEven, hpos, hone, hε, hε₁, hβ, hβ₁,
    (by norm_num : (1 : ℚ) ≤ 2).trans hR, ?_⟩
  change (inlierCount (preprocessedAlpha p.α n') n' : ℝ) =
    (preprocessedAlpha p.α n' : ℝ) * n'
  rw [inlierCount_preprocessedAlpha hn', preprocessedAlpha_mul hn']

/-- The retained shape satisfies the block condition with the effective fraction. -/
theorem preprocessed_blockShape {p : Parameters} {n n' T : ℕ} (hα : 0 < p.α)
    (hle : n' ≤ n) (hretain : (7 : ℝ) * n / 8 ≤ n')
    (hmin : (16 : ℝ) ≤ (p.α : ℝ) * n)
    (hT : 0 < T) (hdiv : T ∣ n') (hupper : (T : ℝ) ≤ (p.α : ℝ) * n / 8) :
    BlockShape ({p with α := preprocessedAlpha p.α n'} : Parameters) n' T := by
  obtain ⟨hn', hlower, _, _⟩ := preprocessedCount_bounds hle hretain hα hmin
  refine ⟨hT, hdiv, ?_⟩
  change (T : ℝ) ≤ (preprocessedAlpha p.α n' : ℝ) * n' / 4
  rw [preprocessedAlpha_mul hn']
  nlinarith only [hlower, hupper, hmin]

/-- Preprocessing takes a replacement to an equal or adjacent preprocessed dataset. -/
theorem halfQPrefix_replacement {n n' d : ℕ} (hle : n' ≤ n) {X Y : QData n d}
    (h : Replacement X Y) :
    halfQPrefix hle X = halfQPrefix hle Y ∨ Replacement (halfQPrefix hle X) (halfQPrefix hle Y) := by
  obtain ⟨j, _, hsame⟩ := h
  have hagree (i : Fin n') (hi : Fin.castLE hle i ≠ j) :
      halfQPrefix hle X i = halfQPrefix hle Y i := by
    exact congrArg (fun x : QPoint d => fun k => x k / 2) (hsame _ hi)
  by_cases hj : j.val < n'
  · let i : Fin n' := ⟨j.val, hj⟩
    have hi : Fin.castLE hle i = j := Fin.ext rfl
    have hother (i' : Fin n') (hii : i' ≠ i) :
        halfQPrefix hle X i' = halfQPrefix hle Y i' := by
      apply hagree
      exact fun h' => hii ((Fin.castLEEmb hle).injective (h'.trans hi.symm))
    by_cases heq : halfQPrefix hle X i = halfQPrefix hle Y i
    · left
      funext i'
      by_cases h' : i' = i
      · simpa only [h'] using heq
      · exact hother i' h'
    · exact Or.inr ⟨i, heq, hother⟩
  · left
    funext i
    apply hagree
    intro he
    exact hj (Fin.val_eq_of_eq he ▸ i.isLt)

/-- Double every output coordinate to restore the original measurement scale. -/
def doubleOutput (L : Output) : Output := L.map (List.map (fun x : ℚ => 2 * x))

theorem outputSize_doubleOutput {d : ℕ} {cap cap' : ℝ} {L : Output}
    (h : OutputSize d cap L) (hle : cap ≤ cap') : OutputSize d cap' (doubleOutput L) := by
  refine ⟨by simpa [doubleOutput] using h.1.trans hle, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  simpa using h.2 x hx

private theorem ofRat_double {d : ℕ} (v : QPoint d) :
    ofRat (fun j => 2 * v j) = (2 : ℝ) • ofRat v := by
  apply PiLp.ext
  intro j
  change ((2 * v j : ℚ) : ℝ) = (2 : ℝ) * (v j : ℝ)
  push_cast
  rfl

theorem hits_doubleOutput {d : ℕ} {μ : Vec d} {err : ℝ} {L : Output}
    (h : Hits L ((1 / 2 : ℝ) • μ) err) : Hits (doubleOutput L) μ (2 * err) := by
  obtain ⟨y, hy, v, rfl, hv⟩ := h
  let w : QPoint d := fun j => 2 * v j
  refine ⟨List.ofFn w, ?_, w, rfl, ?_⟩
  · exact List.mem_map.mpr ⟨List.ofFn v, hy, by simp [w, List.map_ofFn, Function.comp_def]⟩
  · have heq : (2 : ℝ) • (ofRat v - (1 / 2 : ℝ) • μ) = ofRat w - μ := by
      rw [smul_sub, smul_smul, ofRat_double]
      norm_num
    rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

theorem mainCap_of_effectiveAlpha {α α' : ℝ} (hα : 0 < α) (hle : α / 2 ≤ α') :
    162 / α' ≤ 324 / α := by
  have hα₂ : 0 < α / 2 := by positivity
  calc
    _ ≤ 162 / (α / 2) := div_le_div_of_nonneg_left (by norm_num) hα₂ hle
    _ = _ := by ring

/-- Halving the center preserves the original public norm bound. -/
theorem halfCenter_norm_le {d : ℕ} {μ : Vec d} {R : ℝ} (hμ : ‖μ‖ ≤ R) :
    ‖(1 / 2 : ℝ) • μ‖ ≤ R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [norm_nonneg μ]

/-- The factor-two output rescaling yields the advertised model-specific error constants. -/
theorem mainError_of_effectiveAlpha {model : Model} {t : ℕ} {α α' : ℝ}
    (hα : 0 < α) (ht : 2 ≤ t) (hle : α / 2 ≤ α') :
    2 * (91 * errorFactor model t α') ≤ mainErrorConstant model * errorFactor model t α := by
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hαhalf : 0 < α / 2 := by positivity
  have haux (k e c : ℝ) (hk : 0 ≤ k) (he : k / (t : ℝ) ≤ e)
      (hc : 182 * (2 : ℝ) ^ e ≤ c) :
      2 * (91 * (Real.sqrt t * α' ^ (-k / (t : ℝ)))) ≤
        c * (Real.sqrt t * α ^ (-k / (t : ℝ))) := by
    have hn : -k / (t : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) htpos.le
    have hb := Real.rpow_le_rpow_of_nonpos hαhalf hle hn
    have hf : (α / 2) ^ (-k / (t : ℝ)) =
        α ^ (-k / (t : ℝ)) * (2 : ℝ) ^ (k / (t : ℝ)) := by
      rw [Real.div_rpow hα.le (by norm_num)]
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
    rw [hf] at hb
    have hpow : (2 : ℝ) ^ (k / (t : ℝ)) ≤ (2 : ℝ) ^ e :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    have hsqrt : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
    have hpowα : 0 ≤ α ^ (-k / (t : ℝ)) := Real.rpow_nonneg hα.le _
    calc
      _ ≤ 2 * (91 * (Real.sqrt t * (α ^ (-k / (t : ℝ)) * (2 : ℝ) ^ (k / (t : ℝ))))) := by
        gcongr
      _ = (182 * (2 : ℝ) ^ (k / (t : ℝ))) * (Real.sqrt t * α ^ (-k / (t : ℝ))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hsqrt hpowα)
        exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hc
  cases model
  · have he : (1 : ℝ) / t ≤ 1 / 2 := by
      rw [div_le_iff₀ htpos]
      linarith
    have hsqrt : Real.sqrt (2 : ℝ) ≤ (129 : ℝ) / 91 := by
      calc
        _ ≤ Real.sqrt (((129 : ℝ) / 91) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = _ := Real.sqrt_sq (by norm_num)
    have hc : (182 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 258 := by
      rw [← Real.sqrt_eq_rpow]
      linarith
    simpa [mainErrorConstant, errorFactor] using haux 1 (1 / 2) 258 (by norm_num) he hc
  · have he : (2 : ℝ) / t ≤ 1 := by
      rw [div_le_iff₀ htpos, one_mul]
      exact htr
    have hc : (182 : ℝ) * (2 : ℝ) ^ (1 : ℝ) ≤ 364 := by norm_num
    simpa [mainErrorConstant, errorFactor] using
      haux 2 1 364 (by norm_num) he hc

/-- Truncating to the largest multiple of the block count loses fewer than one block. -/
theorem mainTruncation_bounds {n T : ℕ} {α : ℝ} (hT : 0 < T) (hα : α ≤ 1)
    (hbound : (T : ℝ) ≤ α * n / 8) :
    let n' := T * (n / T)
    n' ≤ n ∧ (7 : ℝ) * n / 8 ≤ n' ∧ (n : ℝ) - n' ≤ α * n / 8 ∧ T ∣ n' := by
  intro n'
  have hadd : n' + n % T = n := Nat.div_add_mod n T
  have hle : n' ≤ n := by omega
  have hadd' : (n' : ℝ) + ((n % T : ℕ) : ℝ) = n := by exact_mod_cast hadd
  have hrem : ((n % T : ℕ) : ℝ) < T := by exact_mod_cast Nat.mod_lt n hT
  have hmul := mul_le_mul_of_nonneg_right hα (show (0 : ℝ) ≤ n by positivity)
  exact ⟨hle, by linarith, by linarith, ⟨n / T, rfl⟩⟩

/-- The precise ratios between original and retained averaging counts in the two models. -/
theorem preprocessed_moment_ratios {n n' : ℕ} (hle : n' ≤ n)
    (hretain : (7 : ℝ) * n / 8 ≤ n') {α : ℚ} (hα : 0 < α)
    (hmin : (16 : ℝ) ≤ (α : ℝ) * n) :
    (α : ℝ) * n / (preprocessedCount α n' : ℝ) ≤ 32 / 19 ∧
      (n : ℝ) / (n' : ℝ) ≤ 8 / 7 := by
  obtain ⟨hn', hlower, _, _⟩ := preprocessedCount_bounds hle hretain hα hmin
  have hm' : (0 : ℝ) < preprocessedCount α n' := by nlinarith only [hlower, hmin]
  have hn'R : (0 : ℝ) < n' := by exact_mod_cast hn'
  constructor
  · rw [div_le_iff₀ hm']
    linarith only [hlower]
  · rw [div_le_iff₀ hn'R]
    linarith only [hretain]

/-- Preprocess the records, run the fixed-size kernel, and restore the output scale. -/
def preprocessedLaw {n n' d : ℕ} (hle : n' ≤ n) (P : QData n' d → PMF Output)
    (X : QData n d) : PMF Output := (P (halfQPrefix hle X)).map doubleOutput

/-- Preprocessing and output scaling preserve privacy and give the main list cap. -/
theorem preprocessedLaw_privateLists {n n' d : ℕ} {α α' ε : ℝ}
    (hle : n' ≤ n) (hα : 0 < α) (hα' : α / 2 ≤ α') (hε : 0 ≤ ε)
    {P : QData n' d → PMF Output} (hP : PrivateLists P d ε (162 / α')) :
    PrivateLists (preprocessedLaw hle P) d ε (324 / α) := by
  have hpre : Cslib.Privacy.DifferentiallyPrivate Replacement
      (fun X : QData n d => P (halfQPrefix hle X)) ε 0 := by
    intro X Y hAdj E
    rcases halfQPrefix_replacement hle hAdj with hxy | hxy
    · change (P (halfQPrefix hle X)).toOuterMeasure E ≤
        ENNReal.ofReal (Real.exp ε) * (P (halfQPrefix hle Y)).toOuterMeasure E + 0
      rw [hxy, add_zero]
      have hfactor : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hε)
      calc
        _ = 1 * (P (halfQPrefix hle Y)).toOuterMeasure E := (one_mul _).symm
        _ ≤ _ := by gcongr
    · exact hP.1 hxy E
  refine ⟨hpre.map doubleOutput, ?_⟩
  intro X L hL
  have hL' : L ∈ ((P (halfQPrefix hle X)).map doubleOutput).support := hL
  obtain ⟨L₀, hL₀, rfl⟩ := (PMF.mem_support_map_iff doubleOutput _ L).mp hL'
  exact outputSize_doubleOutput (hP.2 _ L₀ hL₀) (mainCap_of_effectiveAlpha hα hα')

/-- The precise algorithm's utility bound transfers to the main error radius. -/
theorem preprocessedLaw_failure_le {n n' d t : ℕ} {model : Model}
    {α α' β : ℝ} {μ : Vec d} {X : QData n d} {P : QData n' d → PMF Output}
    (hle : n' ≤ n) (hα : 0 < α) (hα' : α / 2 ≤ α') (ht : 2 ≤ t)
    (hP : (P (halfQPrefix hle X)).toOuterMeasure
      {L | ¬ Hits L ((1 / 2 : ℝ) • μ) (91 * errorFactor model t α')} ≤ ENNReal.ofReal β) :
    (preprocessedLaw hle P X).toOuterMeasure
      {L | ¬ Hits L μ (mainErrorConstant model * errorFactor model t α)} ≤ ENNReal.ofReal β := by
  rw [preprocessedLaw, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono (μ := (P (halfQPrefix hle X)).toOuterMeasure) ?_).trans hP
  intro L hL hgood
  apply hL
  obtain ⟨y, hy, v, hv, hdist⟩ := hits_doubleOutput hgood
  exact ⟨y, hy, v, hv, hdist.trans (mainError_of_effectiveAlpha hα ht hα')⟩

end

end ListDecoding
