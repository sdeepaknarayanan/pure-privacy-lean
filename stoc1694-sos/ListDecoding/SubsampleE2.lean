module

public import ListDecoding.SubsampleSelection
public import ListDecoding.PartitionLaw
public import CslibFrontier.Probability.StatisticalDistance.Event
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ListDecoding

open Cslib.Probability.PMF

noncomputable section

/-- The block contains the requested number of points with both certificates and the mean bound. -/
def CertifiedBlock {n r : ℕ} (Z : Data n r) (μ : Vec r) (k : ℕ) (M : ℝ) (s : ℕ)
    (B : List (Fin n)) : Prop :=
  ∃ G : Finset (Fin n), G ⊆ B.toFinset ∧ G.card = s ∧
    MomentBound Z G μ (2 * k) (3 * M ^ (2 * k)) ∧
    ‖Cited.subsetMean Z G - μ‖ ≤ (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M ∧
    MomentBound Z G (Cited.subsetMean Z G) (2 * k)
      ((2 * (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M) ^ (2 * k))

/-- Event E2 for the slices of the actual permutation, viewed as lists of original indices. -/
def SubsampleE2 {n r : ℕ} (Z : Data n r) (μ : Vec r) (k : ℕ) (M : ℝ) (s T : ℕ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ B ∈ partitionSlices T (n / T) (List.ofFn π), CertifiedBlock Z μ k M s B

private theorem selected_subset_block {A : Type*} [DecidableEq A] (B : List A)
    (J : Finset A) (s : ℕ) (π : Equiv.Perm A) :
    permutedTrimmedSubset B J s π ⊆ (B.map π).toFinset := by
  intro x hx
  have hh : x ∈ permutedTrimmedList B J π :=
    List.mem_of_mem_take (List.mem_toFinset.mp hx)
  exact List.mem_toFinset.mpr (List.mem_filter.mp hh).1

private theorem uniform_restriction_event_le {A : Type*} [Fintype A] [Nonempty A]
    (S : Finset A) (hS : S.Nonempty) (E : Set A) :
    (uniformOfFintype A).toOuterMeasure (E ∩ (S : Set A)) ≤
      (uniformOfFinset S hS).toOuterMeasure E := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
  apply Finset.sum_le_sum
  intro a _
  by_cases hs : a ∈ S
  · by_cases he : a ∈ E
    · simp only [Set.indicator_of_mem (Set.mem_inter he hs), Set.indicator_of_mem he,
        uniformOfFintype_apply, uniformOfFinset_apply, hs, ite_true]
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Finset.card_le_univ S)
    · simp [he]
  · simp [hs]

/-- Under a uniform permutation, the failure event of one preassigned block is bounded
by the two tails for its survivor count and tensor second moment. -/
theorem certifiedBlock_failure_uniform (hMat : Cited.MatrixSamplingWithoutReplacement)
    {n r k s : ℕ} (hn : 0 < n) (hr : 0 < r) (hk : 0 < k) (hs : 0 < s)
    {B : List (Fin n)} (hUnique : B.Nodup) (hBPos : 0 < B.length)
    {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    (hsize : (s : ℝ) ≤ α * (B.length : ℝ) / 2)
    (Z : Data n r) (μ : Vec r) (J : Finset (Fin n))
    (hJlo : (99 / 100 : ℝ) * α * (n : ℝ) ≤ J.card)
    (hJhi : (J.card : ℝ) ≤ α * (n : ℝ))
    (hNorm : ∀ i ∈ J, ‖subsampleTensorOuter k (Z i - μ)‖ ≤
      100 * (r : ℝ) ^ k * M ^ (2 * k))
    (hCert : MomentBound Z J μ (2 * k) ((100 / 99 : ℝ) * M ^ (2 * k))) :
    (uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {π | ¬ CertifiedBlock Z μ k M s (B.map π)} ≤
        ENNReal.ofReal (2 * Real.exp (-(B.length : ℝ) * α / 48)) +
          ENNReal.ofReal (2 * (r : ℝ) ^ k *
            Real.exp (-(s : ℝ) / (80000 * (subsampleFactor (2 * k) r : ℝ)))) := by
  classical
  let count (π : Equiv.Perm (Fin n)) := (permutedTrimmedList B J π).length
  let P (c : ℕ) : Prop := α * (B.length : ℝ) / 2 ≤ (c : ℝ)
  let S := (univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ P (count π))
  let BadCount : Set (Equiv.Perm (Fin n)) := {π | (count π : ℝ) < α * (B.length : ℝ) / 2}
  let BadMatrix : Set (Equiv.Perm (Fin n)) := {π | M ^ (2 * k) <
    ‖subsampleTensorMean k Z (permutedTrimmedSubset B J s π) μ - subsampleTensorMean k Z J μ‖}
  let Q := uniformOfFintype (Equiv.Perm (Fin n))
  have hsCount (c : ℕ) (hc : P c) : s ≤ c := by
    exact_mod_cast (show (s : ℝ) ≤ c from hsize.trans hc)
  have hCount : Q.toOuterMeasure BadCount ≤
      ENNReal.ofReal (2 * Real.exp (-(B.length : ℝ) * α / 48)) :=
    permutedTrimmedList_lowerTail hMat hn hUnique hBPos J hα hJlo hJhi
  have hGap : Q.toOuterMeasure (BadMatrix ∩ (S : Set (Equiv.Perm (Fin n)))) ≤
      ENNReal.ofReal (2 * (r : ℝ) ^ k *
        Real.exp (-(s : ℝ) / (80000 * (subsampleFactor (2 * k) r : ℝ)))) := by
    by_cases hS : S.Nonempty
    · have hS' := hS
      obtain ⟨π, hπ⟩ := hS'
      have hp : P (count π) := (mem_filter.mp hπ).2
      have hSpace : (J.powersetCard s).Nonempty := by
        refine ⟨permutedTrimmedSubset B J s π, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · exact permutedTrimmedSubset_subset B J s π
        · exact permutedTrimmedSubset_card hUnique J s π (hsCount _ hp)
      have hLaw := permutedTrimmedSubset_uniform_on_counts hUnique J P hsCount hSpace hS
      have hTail := trimmedSubset_matrix_tail hMat hr hk hs Z μ J hSpace
        (pow_pos hM _) hNorm hCert
      rw [← hLaw, PMF.toOuterMeasure_map_apply] at hTail
      exact (uniform_restriction_event_le S hS BadMatrix).trans hTail
    · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [hz]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hCount hGap))
  intro π hBad
  by_cases hp : P (count π)
  · have hmem : π ∈ S := mem_filter.mpr ⟨mem_univ _, hp⟩
    apply Or.inr
    refine ⟨?_, hmem⟩
    change M ^ (2 * k) <
      ‖subsampleTensorMean k Z (permutedTrimmedSubset B J s π) μ - subsampleTensorMean k Z J μ‖
    apply lt_of_not_ge
    intro hClose
    let G := permutedTrimmedSubset B J s π
    have hCard : G.card = s := permutedTrimmedSubset_card hUnique J s π (hsCount _ hp)
    have hG : G.Nonempty := Finset.card_pos.mp (hCard.symm ▸ hs)
    have hCerts := subsample_certificates_of_tensorConcentration hG hk hM.le hCert hClose
    exact hBad ⟨G, selected_subset_block B J s π, hCard, hCerts⟩
  · exact Or.inl (lt_of_not_ge hp)


/-- The exact number of certified points sought in a block, computed on public rationals. -/
def subsampleGoodCount (p : Parameters) (n T : ℕ) : ℕ :=
  ⌊p.α * (n : ℚ) / (4 * (T : ℚ))⌋₊

private theorem subsampleFactor_mono_rank (t : ℕ) : Monotone (subsampleFactor t) := by
  intro r R h
  unfold subsampleFactor
  split
  · exact h
  · exact Nat.pow_le_pow_left h _

private theorem tensorIndexSize_le_subsampleFactor {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    r ^ k ≤ subsampleFactor (2 * k) r := by
  unfold subsampleFactor
  split
  · have : k = 1 := by omega
    simp [this]
  · exact Nat.pow_le_pow_right hr (by omega)

private theorem e2_exp_budget {n T : ℕ} (hn : 0 < n) (hT : 0 < T) (hTn : T ≤ n)
    {β z y : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (hz : z ≤ n) (hy : 3 * Real.log (3 * (n : ℝ) / β) ≤ y) :
    2 * z * Real.exp (-y) ≤ β / (16 * (T : ℝ)) := by
  let x := 3 * (n : ℝ) / β
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hTnR : (T : ℝ) ≤ n := by exact_mod_cast hTn
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx6 : 6 * (n : ℝ) ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hβ).2
    have hh := mul_le_mul_of_nonneg_left hβhalf (show 0 ≤ 6 * (n : ℝ) by positivity)
    linarith
  have hx6' : (6 : ℝ) ≤ x := by linarith
  have hsq : (32 / 3 : ℝ) * n ≤ x ^ 2 := by
    have hh := mul_le_mul hx6 hx6' (by norm_num : (0 : ℝ) ≤ 6) hx0.le
    nlinarith only [hh, hn0]
  have hcube : (32 * (n : ℝ) * (T : ℝ)) / β ≤ x ^ 3 := calc
    _ ≤ (32 * (n : ℝ) * (n : ℝ)) / β :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTnR (by positivity)) hβ.le
    _ = ((32 / 3 : ℝ) * n) * x := by dsimp only [x]; ring
    _ ≤ x ^ 2 * x := mul_le_mul_of_nonneg_right hsq hx0.le
    _ = _ := by ring
  have hExp : Real.exp (-(3 * Real.log x)) = (x ^ 3)⁻¹ := by
    rw [show -(3 * Real.log x) = -Real.log (x ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_neg, Real.exp_log (pow_pos hx0 _)]
  calc
    _ ≤ 2 * (n : ℝ) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (by positivity)
    _ ≤ 2 * (n : ℝ) * Real.exp (-(3 * Real.log x)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hy)) (by positivity)
    _ = 2 * (n : ℝ) / x ^ 3 := by rw [hExp, div_eq_mul_inv]
    _ ≤ 2 * (n : ℝ) / ((32 * (n : ℝ) * (T : ℝ)) / β) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
    _ = _ := by field_simp; ring

/-- Explicit frozen sample-size constant for the two E2 failure contributions of a block. -/
theorem preciseSamples_subsample_budget {p : Parameters} {n d T r k : ℕ}
    {C_RIP c_RIP C : ℝ} (hC : 1920000 ≤ C) (hp : p.Valid n d 1)
    (hShape : BlockShape p n T) (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    (hr : 0 < r) (hk : 0 < k) (ht : p.t = 2 * k) (hRank : r ≤ rank p.model p.α p.t) :
    let b := n / T
    let s := subsampleGoodCount p n T
    0 < b ∧ 0 < s ∧ (s : ℝ) ≤ (p.α : ℝ) * b / 2 ∧
      ENNReal.ofReal (2 * Real.exp (-(b : ℝ) * (p.α : ℝ) / 48)) ≤
        ENNReal.ofReal ((p.β : ℝ) / (16 * (T : ℝ))) ∧
      ENNReal.ofReal (2 * (r : ℝ) ^ k *
        Real.exp (-(s : ℝ) / (80000 * (subsampleFactor (2 * k) r : ℝ)))) ≤
        ENNReal.ofReal ((p.β : ℝ) / (16 * (T : ℝ))) := by
  intro b s
  obtain ⟨hT, hdiv, _⟩ := hShape
  let α : ℝ := p.α
  let β : ℝ := p.β
  let D := subsampleFactor (2 * k) r
  let D' := subsampleFactor p.t (rank p.model p.α p.t)
  let L := Real.log (3 * (n : ℝ) / β)
  have hN := hp.1
  have hTn : T ≤ n := Nat.le_of_dvd hN hdiv
  have hb_eq : T * b = n := Nat.mul_div_cancel' hdiv
  have hbPos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hb_eq
    exact hN.ne' hb_eq.symm
  have hbR_eq : (T : ℝ) * (b : ℝ) = n := by exact_mod_cast hb_eq
  have hbDiv : (b : ℝ) = (n : ℝ) / T := by
    apply (eq_div_iff (show (T : ℝ) ≠ 0 by exact_mod_cast hT.ne')).mpr
    linarith only [hbR_eq]
  have hα : 0 < α := by dsimp [α]; exact_mod_cast hp.2.2.2.2.1
  have hα1 : α ≤ 1 := by dsimp [α]; exact_mod_cast hp.2.2.2.2.2.1
  have hβ : 0 < β := by dsimp [β]; exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hβhalf : β ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hp.2.2.2.2.2.2.2.2.2.1
    push_cast at h
    exact h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hL : 1 ≤ L := by
    have hArgs : (4 : ℝ) ≤ 3 * (n : ℝ) / β := by
      apply (le_div_iff₀ hβ).2
      linarith
    have h4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9]
    exact h4.trans (Real.log_le_log (by norm_num) hArgs)
  have hD1 : 1 ≤ (D : ℝ) := by
    have hh : 1 ≤ D :=
      (Nat.one_le_pow _ _ (by omega)).trans (tensorIndexSize_le_subsampleFactor hr hk)
    exact_mod_cast hh
  have hDle : (D : ℝ) ≤ D' := by
    change (subsampleFactor (2 * k) r : ℝ) ≤ subsampleFactor p.t (rank p.model p.α p.t)
    rw [← ht]
    exact_mod_cast subsampleFactor_mono_rank p.t hRank
  have hSamples' : C * (D' : ℝ) / α * L ≤ (b : ℝ) := by
    rw [hbDiv]
    exact hSamples.2.2
  have hRate : 1920000 * (D : ℝ) / α * L ≤ (b : ℝ) := by
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul hC hDle (Nat.cast_nonneg _) (by linarith)) hα.le)
      (by linarith)).trans hSamples'
  have hMass : 1920000 * (D : ℝ) * L ≤ α * b := calc
    _ = (1920000 * (D : ℝ) / α * L) * α := by field_simp
    _ ≤ (b : ℝ) * α := mul_le_mul_of_nonneg_right hRate hα.le
    _ = _ := mul_comm _ _
  have hBmass : (4 : ℝ) ≤ α * b := calc
    _ ≤ (1920000 : ℝ) * 1 * 1 := by norm_num
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left hD1 (by norm_num)) hL (by norm_num) (by positivity)
    _ ≤ _ := hMass
  have hbN : (b : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n T
  have hDN : (D : ℝ) ≤ n := calc
    _ = (1 : ℝ) * D * 1 := by ring
    _ ≤ 1920000 * (D : ℝ) * L := by
      apply mul_le_mul _ hL (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    _ ≤ _ := hMass
    _ ≤ (b : ℝ) := by simpa using mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg b)
    _ ≤ _ := hbN
  have hrPow : (r : ℝ) ^ k ≤ n := by
    have hh : (r : ℝ) ^ k ≤ D := by exact_mod_cast tensorIndexSize_le_subsampleFactor hr hk
    exact hh.trans hDN
  have hsFloor : s = ⌊α * (b : ℝ) / 4⌋₊ := by
    dsimp only [s, subsampleGoodCount]
    rw [← Int.floor_toNat, ← Int.floor_toNat, ← Rat.floor_cast (α := ℝ)]
    push_cast
    congr 2
    rw [hbDiv]
    ring
  have hFge : (1 : ℝ) ≤ α * b / 4 := by linarith
  have hsPos : 0 < s := hsFloor.symm ▸ (Nat.floor_pos.mpr hFge)
  have hsPosR : (1 : ℝ) ≤ s := by exact_mod_cast hsPos
  have hsSmall : (s : ℝ) ≤ α * b / 4 := hsFloor.symm ▸ Nat.floor_le (by positivity)
  have hsLarge : α * b / 8 ≤ (s : ℝ) := by
    have hh := Nat.lt_floor_add_one (α * b / 4)
    rw [← hsFloor] at hh
    linarith
  have hCountExp : 3 * L ≤ (b : ℝ) * α / 48 := by
    apply (le_div_iff₀ (show (0 : ℝ) < 48 by norm_num)).2
    have hN : (144 : ℝ) ≤ 1920000 * D := by
      have hh := mul_le_mul_of_nonneg_left hD1 (show (0 : ℝ) ≤ 1920000 by norm_num)
      linarith
    have hh := mul_le_mul_of_nonneg_right hN (show 0 ≤ L by linarith)
    nlinarith only [hh, hMass]
  have hMatrixExp : 3 * L ≤ (s : ℝ) / (80000 * (D : ℝ)) := by
    apply (le_div_iff₀ (show 0 < 80000 * (D : ℝ) by positivity)).2
    nlinarith only [hMass, hsLarge]
  refine ⟨hbPos, hsPos, ?_, ?_, ?_⟩
  · linarith
  · apply ENNReal.ofReal_le_ofReal
    simpa only [mul_one, neg_div, neg_mul] using e2_exp_budget hN hT hTn hβ hβhalf hn1 hCountExp
  · apply ENNReal.ofReal_le_ofReal
    simpa only [neg_div] using e2_exp_budget hN hT hTn hβ hβhalf hrPow hMatrixExp


private theorem partitionSlices_map_e2 {A B : Type} (f : A → B)
    (T b : ℕ) (l : List A) :
    partitionSlices T b (l.map f) = (partitionSlices T b l).map (List.map f) := by
  induction T generalizing l with
  | zero => rfl
  | succ T ih =>
    simp only [partitionSlices, List.map_cons, ← List.map_take, ← List.map_drop, ih]

private theorem partitionSlices_nodup_e2 {A : Type} {T b : ℕ} {l block : List A}
    (hl : l.Nodup) (hBlock : block ∈ partitionSlices T b l) : block.Nodup := by
  induction T generalizing l with
  | zero => simp [partitionSlices] at hBlock
  | succ T ih =>
    rw [partitionSlices, List.mem_cons] at hBlock
    obtain rfl | hBlock := hBlock
    · exact hl.take
    · exact ih hl.drop hBlock

/-- Every uniform-permutation block has the required inlier set, except on mass at most `β/8`.
The remaining probability in the E2 budget covers finite random-key sorting. -/
theorem subsampleE2_uniform (hMat : Cited.MatrixSamplingWithoutReplacement)
    {p : Parameters} {n d T r k : ℕ} {C_RIP c_RIP C : ℝ}
    (hC : 1920000 ≤ C) (hp : p.Valid n d 1)
    (hShape : BlockShape p n T) (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    (hr : 0 < r) (ht : p.t = 2 * k) (hRank : r ≤ rank p.model p.α p.t)
    (Z : Data n r) (μ : Vec r) (I : Finset (Fin n))
    (hIcount : I.card = inlierCount p.α n) {M : ℝ} (hM : 0 < M)
    (hMoment : MomentBound Z I μ (2 * k) (M ^ (2 * k))) :
    (uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {π | ¬ SubsampleE2 Z μ k M (subsampleGoodCount p n T) T π} ≤
        ENNReal.ofReal ((p.β : ℝ) / 8) := by
  classical
  let b := n / T
  let s := subsampleGoodCount p n T
  let β : ℝ := p.β
  let α : ℝ := p.α
  let q := uniformOfFintype (Equiv.Perm (Fin n))
  let blocks := partitionSlices T b (List.ofFn (fun i : Fin n ↦ i))
  have ht2 := hp.2.2.1
  have hk : 0 < k := by omega
  have hn := hp.1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : 0 < T := hShape.1
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hα : 0 < α := by dsimp [α]; exact_mod_cast hp.2.2.2.2.1
  have hβ : 0 < β := by dsimp [β]; exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hIcountR : (I.card : ℝ) = α * n := by
    rw [hIcount]
    exact hp.2.2.2.2.2.2.2.2.2.2.2
  have hIposR : (0 : ℝ) < I.card := by rw [hIcountR]; positivity
  have hI : I.Nonempty := Finset.card_pos.mp (by exact_mod_cast hIposR)
  let J := subsampleTrim k Z I μ (M ^ (2 * k))
  obtain ⟨hJI, hJlo, hNorm, hCert⟩ := subsampleTrim_properties hI hr hk (pow_pos hM _) hMoment
  have hJlo' : (99 / 100 : ℝ) * α * (n : ℝ) ≤ J.card := by
    rw [hIcountR] at hJlo
    linarith only [hJlo]
  have hJhi : (J.card : ℝ) ≤ α * (n : ℝ) := by
    rw [← hIcountR]
    exact_mod_cast card_le_card hJI
  obtain ⟨hb, hs, hsSize, hTailCount, hTailMatrix⟩ :=
    preciseSamples_subsample_budget hC hp hShape hSamples hr hk ht hRank
  have hLen : blocks.length = T := partitionSlices_length _ _ _
  have hTot : T * b = n := Nat.mul_div_cancel' hShape.2.1
  have hBlocks (j : Fin blocks.length) : (blocks.get j).length = b ∧ (blocks.get j).Nodup := by
    refine ⟨partitionSlices_length_of_mem ?_ (List.get_mem _ _), ?_⟩
    · simp [hTot]
    · exact partitionSlices_nodup_e2 (List.nodup_ofFn_ofInjective (fun _ _ h ↦ h))
        (List.get_mem _ _)
  let bad (j : Fin blocks.length) : Set (Equiv.Perm (Fin n)) :=
    {π | ¬ CertifiedBlock Z μ k M s ((blocks.get j).map π)}
  have hEach (j : Fin blocks.length) :
      q.toOuterMeasure (bad j) ≤ ENNReal.ofReal (β / (16 * (T : ℝ))) +
        ENNReal.ofReal (β / (16 * (T : ℝ))) := by
    obtain ⟨hLength, hUnique⟩ := hBlocks j
    have hPos : 0 < (blocks.get j).length := hLength.symm ▸ hb
    have hSize : (s : ℝ) ≤ α * ((blocks.get j).length : ℝ) / 2 := by
      rw [hLength]
      exact hsSize
    have h := certifiedBlock_failure_uniform hMat hn hr hk hs hUnique hPos hα hM hSize
      Z μ J hJlo' hJhi hNorm hCert
    rw [hLength] at h
    exact h.trans (add_le_add hTailCount hTailMatrix)
  have hSplit (π : Equiv.Perm (Fin n)) :
      partitionSlices T b (List.ofFn π) = blocks.map (List.map π) := by
    rw [← partitionSlices_map_e2]
    simp [List.map_ofFn, Function.comp_def]
  have hSub : {π | ¬ SubsampleE2 Z μ k M s T π} ⊆ ⋃ j, bad j := by
    intro π hBad
    by_contra hNot
    apply hBad
    intro B hB
    change B ∈ partitionSlices T b (List.ofFn π) at hB
    rw [hSplit] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hB₀
    by_contra hFail
    exact hNot (Set.mem_iUnion.mpr ⟨j, hFail⟩)
  change q.toOuterMeasure {π | ¬ SubsampleE2 Z μ k M s T π} ≤ ENNReal.ofReal (β / 8)
  refine (measure_mono hSub).trans ((measure_iUnion_le bad).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _j : Fin blocks.length,
        (ENNReal.ofReal (β / (16 * (T : ℝ))) + ENNReal.ofReal (β / (16 * (T : ℝ)))) :=
      Finset.sum_le_sum fun j _ ↦ hEach j
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, hLen, nsmul_eq_mul]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show (T : ℝ≥0∞) = ENNReal.ofReal (T : ℝ) by simp,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
      congr 1
      field_simp
      norm_num

/-- Event E2 holds for the implemented finite sorted-key partition within its original
`β/4` failure budget. -/
theorem subsampleE2_sorted_keys (hMat : Cited.MatrixSamplingWithoutReplacement)
    {p : Parameters} {n d T r k : ℕ} {C_RIP c_RIP C : ℝ}
    (hC : 1920000 ≤ C) (hp : p.Valid n d 1)
    (hShape : BlockShape p n T) (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    (hr : 0 < r) (ht : p.t = 2 * k) (hRank : r ≤ rank p.model p.α p.t)
    (Z : Data n r) (μ : Vec r) (I : Finset (Fin n))
    (hIcount : I.card = inlierCount p.α n) {M : ℝ} (hM : 0 < M)
    (hMoment : MomentBound Z I μ (2 * k) (M ^ (2 * k))) :
    let width := partitionKeyWidth n p.β
    (uniformOfFintype (Fin (n * width) → Bool)).toOuterMeasure
      {bits | ¬ SubsampleE2 Z μ k M (subsampleGoodCount p n T) T
        (keyPermutation (tapeKeys bits))} ≤
        ENNReal.ofReal ((p.β : ℝ) / 4) := by
  intro width
  let P := uniformOfFintype (Fin (n * width) → Bool)
  let f (bits : Fin (n * width) → Bool) := keyPermutation (tapeKeys bits)
  let Q := uniformOfFintype (Equiv.Perm (Fin n))
  let bad : Set (Equiv.Perm (Fin n)) :=
    {π | ¬ SubsampleE2 Z μ k M (subsampleGoodCount p n T) T π}
  have hβ : (0 : ℝ) < p.β := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1
  have hClose : dist (P.map f) Q ≤ (p.β : ℝ) / 16 :=
    randomKeyTapePermutation_dist_le n p.β hp.2.2.2.2.2.2.2.2.1
  have hUniform : Q.toOuterMeasure bad ≤ ENNReal.ofReal ((p.β : ℝ) / 8) :=
    subsampleE2_uniform hMat hC hp hShape hSamples hr ht hRank Z μ I hIcount hM hMoment
  have hTV := (abs_le.mp
    (Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist (P.map f) Q bad)).2
  have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUniform
  rw [ENNReal.toReal_ofReal (by positivity)] at hU
  have hfin : (P.map f).toOuterMeasure bad ≠ ⊤ := by
    have hOne : (P.map f).toOuterMeasure bad ≤ (P.map f).toOuterMeasure Set.univ :=
      (P.map f).toOuterMeasure.mono (Set.subset_univ bad)
    have hU1 : (P.map f).toOuterMeasure Set.univ = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    rw [hU1] at hOne
    exact ne_of_lt (hOne.trans_lt ENNReal.one_lt_top)
  change P.toOuterMeasure (f ⁻¹' bad) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, ← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by linarith)


/-- The certified subset can be reindexed by the local indices used by the block decoder. -/
theorem CertifiedBlock.local_certificate {n r k s : ℕ} {Z : Data n r} {μ : Vec r} {M : ℝ}
    {B : List (Fin n)} (h : CertifiedBlock Z μ k M s B) (hB : B.Nodup) :
    let Y : Data B.length r := fun i ↦ Z (B.get i)
    ∃ G : Finset (Fin B.length), G.card = s ∧
      MomentBound Y G μ (2 * k) (3 * M ^ (2 * k)) ∧
      ‖Cited.subsetMean Y G - μ‖ ≤ (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M ∧
      MomentBound Y G (Cited.subsetMean Y G) (2 * k)
        ((2 * (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M) ^ (2 * k)) := by
  intro Y
  obtain ⟨G, hSub, hCard, hMoment, hShift, hRecent⟩ := h
  let f : Fin B.length ↪ Fin n := ⟨B.get, hB.injective_get⟩
  let K : Finset (Fin B.length) := univ.filter (fun i ↦ f i ∈ G)
  have hMap : K.map f = G := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      exact (mem_filter.mp hi).2
    · intro ha
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (hSub ha))
      have hiG : f i ∈ G := by
        change B.get i ∈ G
        rwa [hi]
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hiG⟩, hi⟩
  have hCard' : K.card = s := by rw [← card_map f, hMap, hCard]
  have hMean : Cited.subsetMean Y K = Cited.subsetMean Z G := by
    rw [← hMap]
    simp only [Cited.subsetMean, card_map, sum_map]
    rfl
  have hEmp (v : Vec r) : empiricalMoment Y K v (2 * k) = empiricalMoment Z G v (2 * k) := by
    rw [← hMap]
    simp only [empiricalMoment, card_map, sum_map]
    rfl
  refine ⟨K, hCard', ?_, ?_, ?_⟩
  · unfold MomentBound at hMoment ⊢
    rwa [hEmp]
  · rwa [hMean]
  · unfold MomentBound at hRecent ⊢
    rwa [hEmp, hMean]

/-- The indexed blocks in the E2 event give precisely the record lists read by the machine. -/
theorem partitionRecords_eq_keySlices {n d T width : ℕ} (X : QData n d)
    (bits : Fin (n * width) → Bool) :
    partitionRecords d T width (List.ofFn (fun i ↦ List.ofFn (X i))) (List.ofFn bits) =
      (partitionSlices T (n / T) (List.ofFn (keyPermutation (tapeKeys bits)))).map
        (List.map (fun i ↦ List.ofFn (X i))) := by
  have hRead (i : Fin n) :
      (List.ofFn (fun j ↦ List.ofFn (X j))).getD i.val (List.replicate d 0) =
        List.ofFn (X i) := by
    let raw := List.ofFn (fun j ↦ List.ofFn (X j))
    have hi : i.val < raw.length := by simp [raw]
    change raw.getD i.val (List.replicate d 0) = _
    rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp [raw]
  simp only [partitionRecords, List.length_ofFn, randomKeyOrder_eq_keyPermutation,
    partitionSlices_map_e2, List.map_map, Function.comp_def, hRead]

end

end ListDecoding
