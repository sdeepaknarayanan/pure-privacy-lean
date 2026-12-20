module

public import ListDecoding.Partition
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.FinRange

/-! Collision probabilities and permutation laws for the finite random-key partition. -/

@[expose] public section

namespace ListDecoding

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF (uniformOfFintype)

private theorem uniformFinite_toReal {A : Type*} [Fintype A] [Nonempty A] (s : Set A) :
    ((uniformOfFintype A).toOuterMeasure s).toReal =
      (Set.ncard s : ℝ) / Fintype.card A := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hs : ∀ a, s.indicator (uniformOfFintype A) a =
      if a ∈ s then ((Fintype.card A : ℝ≥0∞)⁻¹) else 0 := by
    intro a
    simp [Set.indicator]
  simp_rw [hs]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  congr 1
  have hfilter : Finset.univ.filter (· ∈ s) = s.toFinset := by
    ext a
    rw [Finset.mem_filter, Set.mem_toFinset]
    simp
  rw [hfilter, Set.ncard_eq_toFinset_card']

private def collisionPairEquiv {n K : ℕ} {i j : Fin n} (h : i ≠ j) :
    { keys : Fin n → Fin K // keys i = keys j } ≃ ({p : Fin n // p ≠ j} → Fin K) where
  toFun keys p := keys.val p.val
  invFun f := ⟨fun p => if hp : p ≠ j then f ⟨p, hp⟩ else f ⟨i, h⟩, by simp [h]⟩
  left_inv keys := by
    ext p
    by_cases hp : p ≠ j
    · simp [hp]
    · have h' : p = j := by simpa using hp
      subst p
      simp [keys.property]
  right_inv f := by
    funext p
    simp [p.property]

private theorem collisionPair_card {n K : ℕ} {i j : Fin n} (h : i ≠ j) :
    (Finset.univ.filter fun keys : Fin n → Fin K => keys i = keys j).card = K ^ (n - 1) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (collisionPairEquiv h), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_subtype_compl]
  simp

/-- Among independent uniform keys, a tie is witnessed by some unordered pair of indices. -/
theorem keyCollision_card_le (n K : ℕ) :
    (Set.ncard {keys : Fin n → Fin K | ¬ Function.Injective keys}) ≤
      n.choose 2 * K ^ (n - 1) := by
  classical
  let pairs := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p => p.1 < p.2
  let tied := fun p : Fin n × Fin n =>
    Finset.univ.filter fun keys : Fin n → Fin K => keys p.1 = keys p.2
  have heq : {keys : Fin n → Fin K | ¬ Function.Injective keys}.toFinset = pairs.biUnion tied := by
    ext keys
    rw [Set.mem_toFinset]
    simp only [Set.mem_ofPred_eq, Finset.mem_biUnion, pairs, tied,
      Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Function.Injective]
    push Not
    constructor
    · rintro ⟨i, j, he, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, j), hlt, he⟩
      · exact ⟨(j, i), hgt, he.symm⟩
    · rintro ⟨⟨i, j⟩, hlt, he⟩
      exact ⟨i, j, he, hlt.ne⟩
  rw [Set.ncard_eq_toFinset_card', heq]
  calc
    (pairs.biUnion tied).card ≤ ∑ p ∈ pairs, (tied p).card := Finset.card_biUnion_le
    _ = n.choose 2 * K ^ (n - 1) := by
      have hconst : ∀ p ∈ pairs, (tied p).card = K ^ (n - 1) := by
        intro p hp
        exact collisionPair_card ((Finset.mem_filter.mp hp).2.ne)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      dsimp only [pairs]
      rw [Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]
      rfl

/-- The collision probability for a uniform array of keys. -/
theorem keyCollision_probability_le (n K : ℕ) [NeZero K] :
    ((uniformOfFintype (Fin n → Fin K)).toOuterMeasure
      {keys | ¬ Function.Injective keys}).toReal ≤ (n.choose 2 : ℝ) / K := by
  rw [uniformFinite_toReal, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  cases n with
  | zero => simp [Function.Injective]
  | succ n =>
    have hK : 0 < (K : ℝ) := by exact_mod_cast (NeZero.pos K)
    calc
      _ ≤ (((n + 1).choose 2 : ℝ) * (K : ℝ) ^ n) / ((K : ℝ) ^ (n + 1)) := by
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast keyCollision_card_le (n + 1) K)
          (by positivity)
      _ = _ := by rw [pow_succ]; field_simp

/-- The public key width makes the collision probability at most `β / 16`. -/
theorem partitionKeyCollision_le (n : ℕ) (β : ℚ) (hβ : 0 < β) :
    ((uniformOfFintype (Fin n → Fin (2 ^ partitionKeyWidth n β))).toOuterMeasure
      {keys | ¬ Function.Injective keys}).toReal ≤ (β : ℝ) / 16 := by
  refine (keyCollision_probability_le n _).trans ?_
  have hwn : (8 : ℚ) * (n : ℚ) ^ 2 / β ≤ ((2 ^ partitionKeyWidth n β : ℕ) : ℚ) := by
    unfold partitionKeyWidth
    have h := Nat.le_pow_clog (b := 2) (by decide) ⌈(8 : ℚ) * (n : ℚ) ^ (2 : ℕ) / β⌉₊
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hw : (8 : ℝ) * (n : ℝ) ^ 2 / (β : ℝ) ≤ (2 ^ partitionKeyWidth n β : ℕ) := by
    exact_mod_cast hwn
  have hβ' : 0 < (β : ℝ) := by exact_mod_cast hβ
  have hK : 0 < ((2 ^ partitionKeyWidth n β : ℕ) : ℝ) := by positivity
  have hchoose : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.choose_two_right, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hn : n * (n - 1) / 2 * 2 ≤ n ^ 2 :=
      (Nat.div_mul_le_self _ _).trans (by
        rw [pow_two]
        exact Nat.mul_le_mul_left n (Nat.sub_le n 1))
    exact_mod_cast hn
  rw [div_le_iff₀ hK]
  rw [div_le_iff₀ hβ'] at hw
  nlinarith

def keyBefore {n : ℕ} (keys : Fin n → ℕ) (i j : Fin n) : Bool :=
  decide (keys i < keys j ∨ (keys i = keys j ∧ i ≤ j))

def keyOrder {n : ℕ} (keys : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).mergeSort (keyBefore keys)

theorem keyOrder_perm {n : ℕ} (keys : Fin n → ℕ) :
    (keyOrder keys).Perm (List.finRange n) :=
  List.mergeSort_perm _ _

private theorem keyOrder_pairwise {n : ℕ} (keys : Fin n → ℕ) :
    (keyOrder keys).Pairwise (fun i j => keys i < keys j ∨ (keys i = keys j ∧ i ≤ j)) := by
  unfold keyOrder
  have h := List.pairwise_mergeSort
    (le := keyBefore keys)
    (by intro a b c; simp only [keyBefore, decide_eq_true_eq, Fin.le_def]; omega)
    (by intro a b; simp only [keyBefore, Bool.or_eq_true, decide_eq_true_eq, Fin.le_def]; omega)
    (List.finRange n)
  simpa only [keyBefore, decide_eq_true_eq] using h

theorem keyOrder_nodup {n : ℕ} (keys : Fin n → ℕ) : (keyOrder keys).Nodup :=
  (keyOrder_perm keys).nodup_iff.mpr (List.nodup_finRange n)

private theorem keyOrder_pairwise_lt {n : ℕ} {keys : Fin n → ℕ}
    (hd : Function.Injective keys) :
    (keyOrder keys).Pairwise (fun i j => keys i < keys j) := by
  have hn : (keyOrder keys).Pairwise (· ≠ ·) := keyOrder_nodup keys
  exact ((keyOrder_pairwise keys).and hn).imp fun ⟨hle, hne⟩ =>
    hle.elim id fun h => False.elim (hne (hd h.1))

private theorem keyOrder_relabel {n : ℕ} {keys : Fin n → ℕ} (hd : Function.Injective keys)
    (σ : Equiv.Perm (Fin n)) :
    keyOrder (keys ∘ σ.symm) = (keyOrder keys).map σ := by
  have hleft := keyOrder_pairwise_lt (hd.comp σ.symm.injective)
  have hright : ((keyOrder keys).map σ).Pairwise
      (fun i j => (keys ∘ σ.symm) i < (keys ∘ σ.symm) j) := by
    rw [List.pairwise_map]
    simpa using keyOrder_pairwise_lt hd
  have hperm := σ.map_finRange_perm
  have hp := (keyOrder_perm (keys ∘ σ.symm)).trans (((keyOrder_perm keys).map σ).trans hperm).symm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => False.elim (lt_asymm h h'))
    hleft hright hp

theorem keyOrder_length {n : ℕ} (keys : Fin n → ℕ) :
    (keyOrder keys).length = n :=
  (keyOrder_perm keys).length_eq.trans (List.length_finRange (n := n))

/-- The permutation obtained by sorting the keys, then breaking ties by index. -/
noncomputable def keyPermutation {n K : ℕ} (keys : Fin n → Fin K) :
    Equiv.Perm (Fin n) :=
  let values := fun i => (keys i).val
  let retrieve := fun i => (keyOrder values).get (Fin.cast (keyOrder_length values).symm i)
  Equiv.ofBijective retrieve
    ⟨(keyOrder_nodup values).injective_get.comp (Fin.cast_injective _), by
      intro i
      have hmem := (keyOrder_perm values).mem_iff.mpr (List.mem_finRange i)
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      refine ⟨Fin.cast (keyOrder_length values) j, ?_⟩
      simpa [retrieve] using hj⟩

private theorem ofFn_keyPermutation {n K : ℕ} (keys : Fin n → Fin K) :
    List.ofFn (keyPermutation keys) = keyOrder (fun i => (keys i).val) := by
  apply List.ext_getElem
  · simp [keyOrder_length]
  · intro i hi hi'
    simp [keyPermutation, List.get_eq_getElem]

private theorem keyPermutation_relabel {n K : ℕ} {keys : Fin n → Fin K}
    (hd : Function.Injective keys) (σ : Equiv.Perm (Fin n)) :
    keyPermutation (keys ∘ σ.symm) = (keyPermutation keys).trans σ := by
  apply Equiv.ext
  change ∀ i, keyPermutation (keys ∘ σ.symm) i = σ (keyPermutation keys i)
  apply congr_fun
  apply List.ofFn_injective
  change List.ofFn (keyPermutation (keys ∘ σ.symm)) =
    List.ofFn ((σ : Fin n → Fin n) ∘ keyPermutation keys)
  rw [ofFn_keyPermutation, ← List.map_ofFn, ofFn_keyPermutation]
  exact keyOrder_relabel (Fin.val_injective.comp hd) σ

private theorem pmf_sum_toReal {A : Type*} [Fintype A] (p : PMF A) :
    ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, h, ENNReal.toReal_one]

open scoped Classical in
private theorem pmf_map_toReal {A B : Type*} [Fintype A] (p : PMF A) (f : A → B) (b : B) :
    ((p.map f) b).toReal = ∑ a, if b = f a then (p a).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp_all
  · intro a _
    split_ifs
    · exact p.apply_ne_top a
    · simp

open scoped Classical in
private theorem pmf_event_toReal {A : Type*} [Fintype A] (p : PMF A) (s : Set A) :
    (p.toOuterMeasure s).toReal = ∑ a, if a ∈ s then (p a).toReal else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ s <;> simp [Set.indicator, h]
  · intro a _
    by_cases h : a ∈ s <;> simp [Set.indicator, h, p.apply_ne_top]

/-- Sorting independent uniform keys is uniform except for the mass of tied keys. -/
theorem keyPermutation_dist_le (n K : ℕ) [NeZero K] :
    dist ((uniformOfFintype (Fin n → Fin K)).map keyPermutation)
      (uniformOfFintype (Equiv.Perm (Fin n))) ≤
    ((uniformOfFintype (Fin n → Fin K)).toOuterMeasure
      {keys | ¬ Function.Injective keys}).toReal := by
  classical
  let p := uniformOfFintype (Fin n → Fin K)
  let q := uniformOfFintype (Equiv.Perm (Fin n))
  let good := fun π : Equiv.Perm (Fin n) =>
    ∑ keys, if Function.Injective keys ∧ keyPermutation keys = π then (p keys).toReal else 0
  let bad := (p.toOuterMeasure {keys | ¬ Function.Injective keys}).toReal
  have hbad : 0 ≤ bad := ENNReal.toReal_nonneg
  have hconst (π : Equiv.Perm (Fin n)) : good (Equiv.refl _) = good π := by
    apply Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ : Fin n => Fin K) π)
    intro keys
    change (if Function.Injective keys ∧ keyPermutation keys = Equiv.refl _ then
      (p keys).toReal else 0) =
      if Function.Injective (keys ∘ π.symm) ∧ keyPermutation (keys ∘ π.symm) = π then
        (p (keys ∘ π.symm)).toReal else 0
    have hinj : Function.Injective (keys ∘ π.symm) ↔ Function.Injective keys := by
      constructor
      · intro h a b hab
        exact π.injective (h (by simpa using hab : (keys ∘ π.symm) (π a) = (keys ∘ π.symm) (π b)))
      · exact fun h => h.comp π.symm.injective
    by_cases h : Function.Injective keys
    · have hπ : (keyPermutation keys).trans π = π ↔ keyPermutation keys = Equiv.refl _ := by
        constructor
        · intro hπ
          apply Equiv.ext
          intro i
          have hi := congrArg (fun σ : Equiv.Perm (Fin n) => σ i) hπ
          exact π.injective hi
        · intro hπ
          rw [hπ, Equiv.refl_trans]
      simp [hinj, h, keyPermutation_relabel h, hπ, p]
    · simp [hinj, h]
  have hgsum : (∑ π, good π) = 1 - bad := by
    apply eq_sub_of_add_eq
    dsimp only [good, bad]
    rw [Finset.sum_comm, pmf_event_toReal, ← Finset.sum_add_distrib, ← pmf_sum_toReal p]
    refine Finset.sum_congr rfl fun keys _ => ?_
    by_cases h : Function.Injective keys <;> simp [h, Finset.sum_ite_eq]
  have hgood (π : Equiv.Perm (Fin n)) :
      good π = (1 - bad) * (q π).toReal := by
    have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
    have he : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * good π = 1 - bad := by
      rw [← hgsum]
      calc
        _ = ∑ _ : Equiv.Perm (Fin n), good π := by simp
        _ = _ := Finset.sum_congr rfl fun σ _ => (hconst π).symm.trans (hconst σ)
    simp only [q, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    calc
      _ = (1 - bad) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
        (eq_div_iff hc).2 (by rwa [mul_comm])
      _ = _ := div_eq_mul_inv _ _
  have hle (π : Equiv.Perm (Fin n)) : good π ≤ ((p.map keyPermutation) π).toReal := by
    rw [pmf_map_toReal]
    refine Finset.sum_le_sum fun keys _ => ?_
    by_cases h : Function.Injective keys
    · by_cases he : π = keyPermutation keys
      · simp [h, he]
      · simp [h, he, Ne.symm he]
    · simp only [h, false_and, ite_false]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have hle' (π : Equiv.Perm (Fin n)) : good π ≤ (q π).toReal := by
    rw [hgood]
    nlinarith [mul_nonneg hbad (ENNReal.toReal_nonneg (a := q π))]
  change dist (p.map keyPermutation) q ≤ bad
  rw [Cslib.Probability.PMF.dist_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ∑ π, (((p.map keyPermutation) π).toReal + (q π).toReal - 2 * good π) := by
      refine Finset.sum_le_sum fun π _ => (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [hle π]
      · linarith [hle' π]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hgsum,
        pmf_sum_toReal, pmf_sum_toReal]
      ring

/-- At the paper's key width, the sorted ordering has TV error at most `β / 16`. -/
theorem partitionKeyPermutation_dist_le (n : ℕ) (β : ℚ) (hβ : 0 < β) :
    dist ((uniformOfFintype (Fin n → Fin (2 ^ partitionKeyWidth n β))).map keyPermutation)
      (uniformOfFintype (Equiv.Perm (Fin n))) ≤ (β : ℝ) / 16 :=
  (keyPermutation_dist_le n _).trans (partitionKeyCollision_le n β hβ)

/-- Read all non-overlapping key blocks from a tape of exactly the prescribed length. -/
def tapeKeys {n width : ℕ} (bits : Fin (n * width) → Bool) :
    Fin n → Fin (2 ^ width) :=
  fun i => ⟨Nat.ofBits (fun j => bits (finProdFinEquiv (i, j))), Nat.ofBits_lt_two_pow _⟩

/-- The fair bits and the array of independent uniform keys have a bijective encoding. -/
noncomputable def tapeKeysEquiv (n width : ℕ) :
    (Fin (n * width) → Bool) ≃ (Fin n → Fin (2 ^ width)) :=
  Equiv.ofBijective tapeKeys (by
    refine (Fintype.bijective_iff_injective_and_card tapeKeys).2 ⟨?_, ?_⟩
    · intro a b h
      funext k
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      have hkey := congrArg (fun keys : Fin n → Fin (2 ^ width) => (keys i).val.testBit j) h
      simpa [tapeKeys, Nat.testBit_ofBits, j.isLt] using hkey
    · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul, Nat.mul_comm width n])

private theorem tapeKeys_apply {n width : ℕ} (bits : Fin (n * width) → Bool) (i : Fin n) :
    (tapeKeys bits i).val = partitionKey width (List.ofFn bits) i := by
  change Nat.ofBits (fun j => bits (finProdFinEquiv (i, j))) =
    Nat.ofBits (fun j : Fin width => (List.ofFn bits).getD (i.val * width + j.val) false)
  congr 1
  funext j
  have hindex : i.val * width + j.val < (List.ofFn bits).length := by
    rw [List.length_ofFn]
    simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using
      (finProdFinEquiv (i, j)).isLt
  rw [List.getD, List.getElem?_eq_getElem hindex, Option.getD_some, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  dsimp [finProdFinEquiv]
  ac_rfl

private theorem keyOrder_tape {n width : ℕ} (bits : Fin (n * width) → Bool) :
    (keyOrder (fun i => (tapeKeys bits i).val)).map Fin.val =
      randomKeyOrder n width (List.ofFn bits) := by
  let key := partitionKey width (List.ofFn bits)
  let entry := fun i : Fin n => (key i.val, i.val)
  let before := fun a b : ℕ × ℕ => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
  let indexed := (List.range n).map fun i => (key i, i)
  have hentry : (List.finRange n).map entry = indexed := by
    apply List.ext_getElem
    · simp [indexed]
    · intro i hi hi'
      simp [entry, indexed]
  have hkey : (fun i : Fin n => (tapeKeys bits i).val) = fun i : Fin n => key i.val := by
    funext i
    exact tapeKeys_apply bits i
  rw [hkey]
  have hleft : ((keyOrder (fun i : Fin n => key i)).map entry).Pairwise before := by
    rw [List.pairwise_map]
    exact keyOrder_pairwise _
  have hright : (indexed.mergeSort fun a b => decide (before a b)).Pairwise before := by
    have h := List.pairwise_mergeSort
      (le := fun a b => decide (before a b))
      (by intro a b c; simp only [before, decide_eq_true_eq]; omega)
      (by intro a b; simp only [before, Bool.or_eq_true, decide_eq_true_eq]; omega)
      indexed
    simpa only [decide_eq_true_eq] using h
  have hp := (keyOrder_perm (fun i : Fin n => key i)).map entry
  rw [hentry] at hp
  have hperm := hp.trans (List.mergeSort_perm indexed (fun a b => decide (before a b))).symm
  have heq := List.Perm.eq_of_pairwise
    (fun (a b : ℕ × ℕ) _ _ hab hba => Prod.ext (by dsimp [before] at *; omega)
      (by dsimp [before] at *; omega)) hleft hright hperm
  simpa only [List.map_map, Function.comp_def, entry, randomKeyOrder] using
    congrArg (List.map Prod.snd) heq

/-- Drawing a uniform array of fair bits gives precisely the implemented index list. -/
theorem randomKeyOrder_eq_keyPermutation {n width : ℕ} (bits : Fin (n * width) → Bool) :
    randomKeyOrder n width (List.ofFn bits) =
      (List.ofFn (keyPermutation (tapeKeys bits))).map Fin.val := by
  rw [ofFn_keyPermutation, keyOrder_tape]

/-- The permutation of the implemented random-key partition is within `β / 16` TV
of a uniform permutation. -/
theorem randomKeyTapePermutation_dist_le (n : ℕ) (β : ℚ) (hβ : 0 < β) :
    let width := partitionKeyWidth n β
    dist ((uniformOfFintype (Fin (n * width) → Bool)).map (keyPermutation ∘ tapeKeys))
      (uniformOfFintype (Equiv.Perm (Fin n))) ≤ (β : ℝ) / 16 := by
  intro width
  have h := Cslib.Probability.PMF.uniformOfFintype_map_equiv (tapeKeysEquiv n width)
  have h' : (uniformOfFintype (Fin (n * width) → Bool)).map tapeKeys =
      uniformOfFintype (Fin n → Fin (2 ^ width)) := h
  rw [← PMF.map_comp, h']
  exact partitionKeyPermutation_dist_le n β hβ

end ListDecoding
