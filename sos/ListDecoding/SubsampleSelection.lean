module

public import ListDecoding.SubsampleConcentration

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ListDecoding

noncomputable section

private theorem finite_uniform_map_apply_real {A B : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] (S : Finset A) (hS : S.Nonempty) (f : A → B) (b : B) :
    (((Cslib.Probability.PMF.uniformOfFinset S hS).map f) b).toReal =
      ((S.filter (fun a ↦ f a = b)).card : ℝ) * (S.card : ℝ)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · calc
      _ = ∑ a, if a ∈ S ∧ f a = b then (S.card : ℝ)⁻¹ else 0 := by
        refine sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ S <;> by_cases hb : f a = b <;>
          simp [ha, hb, Ne.symm, Cslib.Probability.PMF.uniformOfFinset_apply]
      _ = _ := by
        have hFilter : (univ : Finset A).filter (fun a ↦ a ∈ S ∧ f a = b) =
            S.filter (fun a ↦ f a = b) := by ext a; simp
        rw [← sum_filter, hFilter, sum_const, nsmul_eq_mul]
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · simp

private theorem finite_uniform_map_of_equal_fibers {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : Finset A) (hS : S.Nonempty)
    (R : Finset B) (hR : R.Nonempty) (f : A → B)
    (hRange : ∀ a ∈ S, f a ∈ R)
    (hFiber : ∀ b ∈ R, ∀ c ∈ R,
      (S.filter (fun a ↦ f a = b)).card = (S.filter (fun a ↦ f a = c)).card) :
    (Cslib.Probability.PMF.uniformOfFinset S hS).map f =
      Cslib.Probability.PMF.uniformOfFinset R hR := by
  classical
  let P := (Cslib.Probability.PMF.uniformOfFinset S hS).map f
  obtain ⟨b, hb⟩ := hR
  let q := (P b).toReal
  have hmem (c : B) (hc : c ∈ R) : (P c).toReal = q := by
    dsimp [P, q]
    rw [finite_uniform_map_apply_real, finite_uniform_map_apply_real, hFiber c hc b hb]
  have hnot (c : B) (hc : c ∉ R) : (P c).toReal = 0 := by
    dsimp [P]
    rw [finite_uniform_map_apply_real]
    have hz : S.filter (fun a ↦ f a = c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hsa, rfl⟩ := mem_filter.mp ha
      exact hc (hRange a hsa)
    simp [hz]
  have hpoint (c : B) : (P c).toReal = if c ∈ R then q else 0 := by
    split_ifs with hc
    · exact hmem c hc
    · exact hnot c hc
  have hprob := P.tsum_coe
  rw [tsum_fintype] at hprob
  have htotal : (R.card : ℝ) * q = 1 := by
    calc
      _ = ∑ c ∈ R, q := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ c, if c ∈ R then q else 0 := by simp
      _ = ∑ c, (P c).toReal := by simp_rw [hpoint]
      _ = 1 := by rw [← ENNReal.toReal_sum (fun c _ ↦ P.apply_ne_top c), hprob, ENNReal.toReal_one]
  have hRc : (R.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨b, hb⟩).ne'
  have hq : q = (R.card : ℝ)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hRc).mpr
    simpa only [mul_comm] using htotal
  have hRa : R.Nonempty := ⟨b, hb⟩
  ext c
  apply (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top c)
    ((Cslib.Probability.PMF.uniformOfFinset R hRa).apply_ne_top c)).mp
  rw [hpoint, hq, Cslib.Probability.PMF.uniformOfFinset_apply R hRa c]
  by_cases hc : c ∈ R <;> simp [hc]

private theorem perm_membership_of_card_eq {A : Type*} [Fintype A] [DecidableEq A]
    (G H : Finset A) (hCard : G.card = H.card) :
    ∃ τ : Equiv.Perm A, ∀ a, τ a ∈ H ↔ a ∈ G := by
  let G' : Set A := G
  let H' : Set A := H
  have heq : Fintype.card G' = Fintype.card H' := by
    change Fintype.card G = Fintype.card H
    simpa using hCard
  have heq' : Fintype.card (G'ᶜ : Set A) = Fintype.card (H'ᶜ : Set A) := by
    change Fintype.card {a : A // ¬ a ∈ G'} = Fintype.card {a : A // ¬ a ∈ H'}
    rw [Fintype.card_subtype_compl (· ∈ G'), Fintype.card_subtype_compl (· ∈ H'), heq]
  let f : G' ≃ H' := Fintype.equivOfCardEq heq
  let g : (G'ᶜ : Set A) ≃ (H'ᶜ : Set A) := Fintype.equivOfCardEq heq'
  let τ := (Equiv.Set.sumCompl G').symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.Set.sumCompl H'))
  refine ⟨τ, fun a ↦ ?_⟩
  by_cases ha : a ∈ G'
  · have he : τ a = (f ⟨a, ha⟩ : A) := by
      simp [τ, Equiv.Set.sumCompl_symm_apply_of_mem ha]
    exact iff_of_true (he.symm ▸ (f ⟨a, ha⟩).property) ha
  · have he : τ a = (g ⟨a, ha⟩ : A) := by
      simp [τ, Equiv.Set.sumCompl_symm_apply_of_notMem ha]
    exact iff_of_false (he.symm ▸ (g ⟨a, ha⟩).property) ha

private def relabelPermutation {A : Type*} (τ : Equiv.Perm A) : Equiv.Perm (Equiv.Perm A) where
  toFun π := π.trans τ
  invFun π := π.trans τ.symm
  left_inv π := by ext a; simp
  right_inv π := by ext a; simp

private theorem perm_map_of_mem {A : Type*} [DecidableEq A] {G H : Finset A}
    {τ : Equiv.Perm A} (hτ : ∀ a, τ a ∈ H ↔ a ∈ G) :
    G.map τ.toEmbedding = H := by
  ext a
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    exact (hτ x).mpr hx
  · intro ha
    exact mem_map.mpr ⟨τ.symm a, (hτ _).mp (by simpa using ha), by simp⟩

private theorem card_filter_eq_of_relabel {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (f : A → B) (b c : B) (e : Equiv.Perm A)
    (h : ∀ a, (a ∈ S ∧ f a = b) ↔ (e a ∈ S ∧ f (e a) = c)) :
    (S.filter (fun a ↦ f a = b)).card = (S.filter (fun a ↦ f a = c)).card := by
  have heq : (S.filter (fun a ↦ f a = b)).map e.toEmbedding = S.filter (fun a ↦ f a = c) := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply, h]
    exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx,
      fun ha ↦ ⟨e.symm a, by simpa using ha, by simp⟩⟩
  rw [← heq, Finset.card_map]

/-- Relabeling fixed block positions by a permutation produces their unordered labels. -/
def permutedBlock {A : Type*} [DecidableEq A] (B : Finset A) (π : Equiv.Perm A) : Finset A :=
  B.map π.toEmbedding

/-- A uniform permutation sends a fixed block of positions to a uniform subset of its size. -/
theorem permutedBlock_uniform {A : Type*} [Fintype A] [DecidableEq A]
    (B : Finset A) (hSpace : ((univ : Finset A).powersetCard B.card).Nonempty) :
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm A)).map (permutedBlock B) =
      Cslib.Probability.PMF.uniformOfFinset _ hSpace := by
  classical
  change (Cslib.Probability.PMF.uniformOfFinset (univ : Finset (Equiv.Perm A)) univ_nonempty).map
    (permutedBlock B) = _
  apply finite_uniform_map_of_equal_fibers
  · intro π _
    exact mem_powersetCard.mpr ⟨subset_univ _, card_map _⟩
  intro G hG H hH
  have hCard := (mem_powersetCard.mp hG).2.trans (mem_powersetCard.mp hH).2.symm
  obtain ⟨τ, hτ⟩ := perm_membership_of_card_eq G H hCard
  have hmap := perm_map_of_mem hτ
  apply card_filter_eq_of_relabel _ _ _ _ (relabelPermutation τ)
  intro π
  simp only [mem_univ, true_and]
  change B.map π.toEmbedding = G ↔ B.map (π.toEmbedding.trans τ.toEmbedding) = H
  rw [← hmap, ← Finset.map_map, Finset.map_inj]


private theorem perm_membership_of_card_eq_in {A : Type*} [Fintype A] [DecidableEq A]
    (J G H : Finset A) (hG : G ⊆ J) (hH : H ⊆ J) (hCard : G.card = H.card) :
    ∃ τ : Equiv.Perm A,
      (∀ a, τ a ∈ J ↔ a ∈ J) ∧
      (∀ a, τ a ∈ H ↔ a ∈ G) := by
  let lift (Z : Finset A) : Finset J := univ.filter (fun a : J ↦ (a : A) ∈ Z)
  let embed : J ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  have hlift (Z : Finset A) (hZ : Z ⊆ J) : (lift Z).card = Z.card := by
    have hmap : (lift Z).map embed = Z := by
      ext a
      simp only [Finset.mem_map, lift, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨b, hb, he⟩
        change (b : A) = a at he
        rwa [he] at hb
      · intro ha
        exact ⟨⟨a, hZ ha⟩, ha, rfl⟩
    exact (card_map embed).symm.trans (congrArg Finset.card hmap)
  have hsize := (hlift G hG).trans (hCard.trans (hlift H hH).symm)
  obtain ⟨e, he⟩ := perm_membership_of_card_eq (lift G) (lift H) hsize
  let τ : Equiv.Perm A := Equiv.Perm.ofSubtype e
  have hApply (a : A) (ha : a ∈ J) : τ a = (e ⟨a, ha⟩ : A) :=
    Equiv.Perm.ofSubtype_apply_of_mem e ha
  have hNot (a : A) (ha : a ∉ J) : τ a = a :=
    Equiv.Perm.ofSubtype_apply_of_not_mem e ha
  refine ⟨τ, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ J
    · rw [hApply a ha]
      exact iff_of_true (e ⟨a, ha⟩).property ha
    · rw [hNot a ha]
  · intro a
    by_cases ha : a ∈ J
    · rw [hApply a ha]
      simpa [lift] using he ⟨a, ha⟩
    · rw [hNot a ha]
      exact iff_of_false (fun h ↦ ha (hH h)) (fun h ↦ ha (hG h))

/-- The ordered labels of a block that survive the inlier filter. -/
def permutedTrimmedList {A : Type*} [DecidableEq A] (B : List A) (J : Finset A)
    (π : Equiv.Perm A) : List A :=
  (B.map π).filter (fun a ↦ decide (a ∈ J))

/-- The analysis-only sample uses the first surviving labels according to the permutation. -/
def permutedTrimmedSubset {A : Type*} [DecidableEq A] (B : List A) (J : Finset A)
    (s : ℕ) (π : Equiv.Perm A) : Finset A :=
  ((permutedTrimmedList B J π).take s).toFinset

private theorem permutedTrimmedList_relabel {A : Type*} [DecidableEq A]
    (B : List A) (J : Finset A) (π τ : Equiv.Perm A)
    (hτ : ∀ a, τ a ∈ J ↔ a ∈ J) :
    permutedTrimmedList B J (π.trans τ) = (permutedTrimmedList B J π).map τ := by
  unfold permutedTrimmedList
  change (B.map (τ ∘ π)).filter (fun a ↦ decide (a ∈ J)) =
    ((B.map π).filter (fun a ↦ decide (a ∈ J))).map τ
  rw [← List.map_map, List.filter_map]
  congr 1
  congr 1
  funext a
  simp [hτ]

private theorem permutedTrimmedSubset_relabel {A : Type*} [DecidableEq A]
    (B : List A) (J : Finset A) (s : ℕ) (π τ : Equiv.Perm A)
    (hτ : ∀ a, τ a ∈ J ↔ a ∈ J) :
    permutedTrimmedSubset B J s (π.trans τ) = (permutedTrimmedSubset B J s π).map τ.toEmbedding := by
  unfold permutedTrimmedSubset
  rw [permutedTrimmedList_relabel B J π τ hτ, ← List.map_take, List.toFinset_map, Finset.map_eq_image]
  rfl

theorem permutedTrimmedSubset_subset {A : Type*} [DecidableEq A]
    (B : List A) (J : Finset A) (s : ℕ) (π : Equiv.Perm A) :
    permutedTrimmedSubset B J s π ⊆ J := by
  intro a ha
  have hmem : a ∈ permutedTrimmedList B J π :=
    List.mem_of_mem_take (List.mem_toFinset.mp ha)
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem permutedTrimmedSubset_card {A : Type*} [DecidableEq A]
    {B : List A} (hB : B.Nodup) (J : Finset A) (s : ℕ) (π : Equiv.Perm A)
    (hs : s ≤ (permutedTrimmedList B J π).length) :
    (permutedTrimmedSubset B J s π).card = s := by
  have htr : (permutedTrimmedList B J π).Nodup :=
    (hB.map π.injective).filter _
  rw [permutedTrimmedSubset, List.toFinset_card_of_nodup htr.take,
    List.length_take, min_eq_left hs]

/-- Conditioning on any test of the survivor count preserves uniform selection
when the test guarantees at least the requested number of survivors. -/
theorem permutedTrimmedSubset_uniform_on_counts {A : Type*} [Fintype A] [DecidableEq A]
    {B : List A} (hB : B.Nodup) (J : Finset A) {s : ℕ} (P : ℕ → Prop)
    [DecidablePred P] (hs : ∀ c, P c → s ≤ c)
    (hSpace : (J.powersetCard s).Nonempty)
    (hCond : ((univ : Finset (Equiv.Perm A)).filter
      (fun π ↦ P (permutedTrimmedList B J π).length)).Nonempty) :
    (Cslib.Probability.PMF.uniformOfFinset _ hCond).map (permutedTrimmedSubset B J s) =
      Cslib.Probability.PMF.uniformOfFinset _ hSpace := by
  apply finite_uniform_map_of_equal_fibers
  · intro π hπ
    have hcount := (mem_filter.mp hπ).2
    exact mem_powersetCard.mpr ⟨permutedTrimmedSubset_subset B J s π,
      permutedTrimmedSubset_card hB J s π (hs _ hcount)⟩
  intro G hG H hH
  obtain ⟨hGJ, hg⟩ := mem_powersetCard.mp hG
  obtain ⟨hHJ, hh⟩ := mem_powersetCard.mp hH
  obtain ⟨τ, hτ, hτ'⟩ := perm_membership_of_card_eq_in J G H hGJ hHJ (hg.trans hh.symm)
  have hmap := perm_map_of_mem hτ'
  apply card_filter_eq_of_relabel _ _ _ _ (relabelPermutation τ)
  intro π
  simp only [mem_filter, mem_univ, true_and]
  change P (permutedTrimmedList B J π).length ∧ permutedTrimmedSubset B J s π = G ↔
    P (permutedTrimmedList B J (π.trans τ)).length ∧ permutedTrimmedSubset B J s (π.trans τ) = H
  rw [permutedTrimmedList_relabel B J π τ hτ, List.length_map,
    permutedTrimmedSubset_relabel B J s π τ hτ, ← hmap, Finset.map_inj]

/-- Conditionally on a fixed number of surviving inliers, the first selected inliers
form a uniformly random subset of the entire trimmed population. -/
theorem permutedTrimmedSubset_uniform_conditional {A : Type*} [Fintype A] [DecidableEq A]
    {B : List A} (hB : B.Nodup) (J : Finset A) {s c : ℕ} (hs : s ≤ c)
    (hSpace : (J.powersetCard s).Nonempty)
    (hCond : ((univ : Finset (Equiv.Perm A)).filter
      (fun π ↦ (permutedTrimmedList B J π).length = c)).Nonempty) :
    (Cslib.Probability.PMF.uniformOfFinset _ hCond).map (permutedTrimmedSubset B J s) =
      Cslib.Probability.PMF.uniformOfFinset _ hSpace :=
  permutedTrimmedSubset_uniform_on_counts hB J (· = c) (fun _ h ↦ h ▸ hs) hSpace hCond


private theorem uniform_map_embedding {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (S : Finset A) (hS : S.Nonempty) (e : A ↪ B) :
    (Cslib.Probability.PMF.uniformOfFinset S hS).map e =
      Cslib.Probability.PMF.uniformOfFinset (S.map e) hS.map := by
  apply finite_uniform_map_of_equal_fibers
  · exact fun a ha ↦ mem_map.mpr ⟨a, ha, rfl⟩
  intro b hb c hc
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
  obtain ⟨a', ha', rfl⟩ := mem_map.mp hc
  have hfilter (j : A) (hj : j ∈ S) :
      S.filter (fun i ↦ e i = e j) = {j} := by
    ext x
    simp only [mem_filter, e.injective.eq_iff, mem_singleton]
    exact ⟨And.right, fun h ↦ ⟨h.symm ▸ hj, h⟩⟩
  rw [hfilter a ha, hfilter a' ha', card_singleton, card_singleton]

private theorem finite_uniform_congr {A : Type*} {S T : Finset A} (h : S = T)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    Cslib.Probability.PMF.uniformOfFinset S hS = Cslib.Probability.PMF.uniformOfFinset T hT := by
  subst T
  rfl

/-- Uniform sampling from the actual trimmed index set has the same concentration bound
as sampling after relabeling that finite population. -/
theorem trimmedSubset_matrix_tail (hMat : Cited.MatrixSamplingWithoutReplacement)
    {N d k s : ℕ} (hd : 0 < d) (hk : 0 < k) (hs : 0 < s)
    (X : Data N d) (μ : Vec d) (J : Finset (Fin N)) (hSpace : (J.powersetCard s).Nonempty)
    {B : ℝ} (hB : 0 < B)
    (hNorm : ∀ i ∈ J, ‖subsampleTensorOuter k (X i - μ)‖ ≤ 100 * (d : ℝ) ^ k * B)
    (hCert : MomentBound X J μ (2 * k) ((100 / 99 : ℝ) * B)) :
    (Cslib.Probability.PMF.uniformOfFinset _ hSpace).toOuterMeasure
      {G | B < ‖subsampleTensorMean k X G μ - subsampleTensorMean k X J μ‖} ≤
        ENNReal.ofReal (2 * (d : ℝ) ^ k *
          Real.exp (-(s : ℝ) / (80000 * (subsampleFactor (2 * k) d : ℝ)))) := by
  let e : Fin J.card ≃ J := (J.equivFinOfCardEq rfl).symm
  let f : Fin J.card ↪ Fin N := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let Y : Data J.card d := fun i ↦ X (f i)
  have hJ : (univ : Finset (Fin J.card)).map f = J := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact (e j).property
    · intro hi
      exact mem_map.mpr ⟨e.symm ⟨i, hi⟩, mem_univ _, by simp [f]⟩
  have hSpaceEq : ((univ : Finset (Fin J.card)).powersetCard s).map
      (Finset.mapEmbedding f).toEmbedding = J.powersetCard s := by
    rw [← Finset.powersetCard_map, hJ]
  have hSpace' : ((univ : Finset (Fin J.card)).powersetCard s).Nonempty := by
    apply Finset.map_nonempty.mp
    rw [hSpaceEq]
    exact hSpace
  have hEmp (G : Finset (Fin J.card)) :
      empiricalMoment Y G μ (2 * k) = empiricalMoment X (G.map f) μ (2 * k) := by
    simp [empiricalMoment, Y, Finset.sum_map]
  have hCertY : MomentBound Y univ μ (2 * k) ((100 / 99 : ℝ) * B) := by
    unfold MomentBound at hCert ⊢
    rw [hEmp, hJ]
    exact hCert
  have hMean (G : Finset (Fin J.card)) : subsampleTensorMean k Y G μ =
      subsampleTensorMean k X (G.map f) μ := by
    simp [subsampleTensorMean, Y, Finset.sum_map]
  have hY (i : Fin J.card) : ‖subsampleTensorOuter k (Y i - μ)‖ ≤ 100 * (d : ℝ) ^ k * B :=
    hNorm (f i) (e i).property
  have h := trimmedTensor_sampling_tail hMat hd hk hSpace' hs Y μ hB hY hCertY
  have hLaw := uniform_map_embedding _ hSpace' (Finset.mapEmbedding f).toEmbedding
  have hLaw' : (Cslib.Probability.PMF.uniformOfFinset _ hSpace').map (Finset.map f) =
      Cslib.Probability.PMF.uniformOfFinset _ hSpace := by
    exact hLaw.trans (finite_uniform_congr hSpaceEq _ _)
  rw [← hLaw', PMF.toOuterMeasure_map_apply]
  simp only [hMean, hJ] at h
  exact h

/-- The selected inliers obey matrix concentration under the exact conditional permutation law. -/
theorem permutedTrimmedSubset_conditional_matrix_tail (hMat : Cited.MatrixSamplingWithoutReplacement)
    {N d k s c : ℕ} (hd : 0 < d) (hk : 0 < k) (hs : 0 < s)
    {B : List (Fin N)} (hUnique : B.Nodup) (hsc : s ≤ c)
    (X : Data N d) (μ : Vec d) (J : Finset (Fin N)) (hSpace : (J.powersetCard s).Nonempty)
    (hCond : ((univ : Finset (Equiv.Perm (Fin N))).filter
      (fun π ↦ (permutedTrimmedList B J π).length = c)).Nonempty)
    {b : ℝ} (hb : 0 < b)
    (hNorm : ∀ i ∈ J, ‖subsampleTensorOuter k (X i - μ)‖ ≤ 100 * (d : ℝ) ^ k * b)
    (hCert : MomentBound X J μ (2 * k) ((100 / 99 : ℝ) * b)) :
    (Cslib.Probability.PMF.uniformOfFinset _ hCond).toOuterMeasure
      {π | b < ‖subsampleTensorMean k X (permutedTrimmedSubset B J s π) μ -
        subsampleTensorMean k X J μ‖} ≤
        ENNReal.ofReal (2 * (d : ℝ) ^ k *
          Real.exp (-(s : ℝ) / (80000 * (subsampleFactor (2 * k) d : ℝ)))) := by
  have hLaw := permutedTrimmedSubset_uniform_conditional hUnique J hsc hSpace hCond
  have hTail := trimmedSubset_matrix_tail hMat hd hk hs X μ J hSpace hb hNorm hCert
  rw [← hLaw, PMF.toOuterMeasure_map_apply] at hTail
  exact hTail


/-- The number of selected labels is the size of the block's intersection with the trimmed set. -/
theorem permutedTrimmedList_length_eq {A : Type*} [DecidableEq A]
    {B : List A} (hB : B.Nodup) (J : Finset A) (π : Equiv.Perm A) :
    (permutedTrimmedList B J π).length = (permutedBlock B.toFinset π ∩ J).card := by
  have hd : (permutedTrimmedList B J π).Nodup := (hB.map π.injective).filter _
  have hSet : (permutedTrimmedList B J π).toFinset = permutedBlock B.toFinset π ∩ J := by
    rw [permutedTrimmedList, List.toFinset_filter, List.toFinset_map, permutedBlock, Finset.map_eq_image]
    ext a
    simp
  rw [← hSet, List.toFinset_card_of_nodup hd]

/-- The retained-inlier count lower-tail estimate under a uniform permutation. -/
theorem permutedTrimmedList_lowerTail (hMat : Cited.MatrixSamplingWithoutReplacement)
    {N : ℕ} (hN : 0 < N) {B : List (Fin N)} (hB : B.Nodup) (hPos : 0 < B.length)
    (J : Finset (Fin N)) {α : ℝ} (hα : 0 < α)
    (hJlo : (99 / 100 : ℝ) * α * (N : ℝ) ≤ J.card)
    (hJhi : (J.card : ℝ) ≤ α * (N : ℝ)) :
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).toOuterMeasure
        {π | ((permutedTrimmedList B J π).length : ℝ) < α * (B.length : ℝ) / 2} ≤
      ENNReal.ofReal (2 * Real.exp (-(B.length : ℝ) * α / 48)) := by
  have hSpace : ((univ : Finset (Fin N)).powersetCard B.toFinset.card).Nonempty :=
    ⟨B.toFinset, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  have hc := List.toFinset_card_of_nodup hB
  have hPos' : 0 < B.toFinset.card := hc.symm ▸ hPos
  have h := subsample_count_lowerTail hMat hN hPos' hSpace J hα hJlo hJhi
  rw [← permutedBlock_uniform B.toFinset hSpace, PMF.toOuterMeasure_map_apply, hc] at h
  convert h using 2
  ext π
  rw [Set.mem_preimage]
  change ((permutedTrimmedList B J π).length : ℝ) < α * (B.length : ℝ) / 2 ↔
    ((permutedBlock B.toFinset π ∩ J).card : ℝ) <
      α * ((permutedBlock B.toFinset π).card : ℝ) / 2
  rw [permutedTrimmedList_length_eq hB, permutedBlock, Finset.card_map, hc]

/-- On each nonempty conditional permutation class the selected inliers satisfy all three
conclusions of the Appendix A.7 version of Lemma 11.41 except with the stated matrix tail probability. -/
theorem permutedTrimmedSubset_conditional_certificates (hMat : Cited.MatrixSamplingWithoutReplacement)
    {N d k s c : ℕ} (hd : 0 < d) (hk : 0 < k) (hs : 0 < s)
    {B : List (Fin N)} (hUnique : B.Nodup) (hsc : s ≤ c)
    (X : Data N d) (μ : Vec d) (J : Finset (Fin N)) (hSpace : (J.powersetCard s).Nonempty)
    (hCond : ((univ : Finset (Equiv.Perm (Fin N))).filter
      (fun π ↦ (permutedTrimmedList B J π).length = c)).Nonempty)
    {M : ℝ} (hM : 0 < M)
    (hNorm : ∀ i ∈ J, ‖subsampleTensorOuter k (X i - μ)‖ ≤ 100 * (d : ℝ) ^ k * M ^ (2 * k))
    (hCert : MomentBound X J μ (2 * k) ((100 / 99 : ℝ) * M ^ (2 * k))) :
    (Cslib.Probability.PMF.uniformOfFinset _ hCond).toOuterMeasure
      {π | ¬ let G := permutedTrimmedSubset B J s π
             MomentBound X G μ (2 * k) (3 * M ^ (2 * k)) ∧
              ‖Cited.subsetMean X G - μ‖ ≤ (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M ∧
              MomentBound X G (Cited.subsetMean X G) (2 * k)
                ((2 * (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M) ^ (2 * k))} ≤
        ENNReal.ofReal (2 * (d : ℝ) ^ k *
          Real.exp (-(s : ℝ) / (80000 * (subsampleFactor (2 * k) d : ℝ)))) := by
  have hTail := permutedTrimmedSubset_conditional_matrix_tail hMat hd hk hs hUnique hsc
    X μ J hSpace hCond (pow_pos hM _) (by simpa only [mul_assoc] using hNorm) hCert
  refine (PMF.toOuterMeasure_mono _ ?_).trans hTail
  intro π hπ
  have hm := (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hCond π).mp hπ.2
  have hc : (permutedTrimmedList B J π).length = c := (mem_filter.mp hm).2
  have hGcard := permutedTrimmedSubset_card hUnique J s π (hc ▸ hsc)
  have hG : (permutedTrimmedSubset B J s π).Nonempty := Finset.card_pos.mp (hGcard.symm ▸ hs)
  change M ^ (2 * k) < ‖subsampleTensorMean k X (permutedTrimmedSubset B J s π) μ -
    subsampleTensorMean k X J μ‖
  apply lt_of_not_ge
  intro hConc
  exact hπ.1 (subsample_certificates_of_tensorConcentration hG hk hM.le hCert hConc)

end

end ListDecoding
