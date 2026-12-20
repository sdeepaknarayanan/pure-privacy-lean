module

public import ListDecoding.BlockRowsBitBounds
public import ListDecoding.FiniteParameters

/-! Uniform polynomial counts for the complete block request, including dimension one. -/

@[expose] public section

open ListDecoding.RawCertificate Finset

namespace ListDecoding

private theorem homogeneousExponents_length_le_one (q k : ℕ) (hq : q ≤ 1) :
    (homogeneousExponents q k).length ≤ 1 := by
  rw [← List.toFinset_card_of_nodup (direction_exponent_sets_nodup q k)]
  have hs : (homogeneousExponents q k).toFinset ⊆ {if q = 0 then [] else [k]} := by
    intro e he
    obtain ⟨hlen, hsum⟩ := mem_homogeneousExponents.mp (List.mem_toFinset.mp he)
    rw [Finset.mem_singleton]
    by_cases hz : q = 0
    · simp only [hz, ite_true]
      exact List.length_eq_zero_iff.mp (hlen.trans hz)
    · have ho : q = 1 := by omega
      rw [ite_eq_right hz]
      cases e with
      | nil => simp [ho] at hlen
      | cons x xs =>
        have hx : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons, ho] at hlen; omega)
        subst xs
        simpa using hsum
  exact (Finset.card_le_card hs).trans_eq (Finset.card_singleton _)

def blockPublicBase (n d t : ℕ) : ℕ := n + d ^ t + 1

theorem blockLayout_size_bound (a : Layout) (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (ht : 2 ≤ a.order)
    (ha : a.records ≤ n) (hq : a.dimension ≤ d) :
    let A := blockPublicBase n d a.order
    a.directionBasis.length ≤ A ∧ a.size + 1 ≤ A ^ 5 := by
  let A := blockPublicBase n d a.order
  have hA : 2 ≤ A := by unfold A blockPublicBase; omega
  have hDpow : d ≤ d ^ a.order := le_self_pow₀ (by omega) (by omega)
  have hD : d ≤ A := hDpow.trans (by unfold A blockPublicBase; omega)
  have hN : n ≤ A := by unfold A blockPublicBase; omega
  have hBasis : a.directionBasis.length ≤ A := by
    by_cases h : d ≤ 1
    · exact (homogeneousExponents_length_le_one _ _ (hq.trans h)).trans (by omega)
    · have hqBase : a.dimension + 1 ≤ d ^ 2 := by
        have hd' : 2 ≤ d := by omega
        have h2 := Nat.mul_le_mul_right d hd'
        have hd2 : d + 1 ≤ 2 * d := by omega
        rw [pow_two]
        exact (Nat.add_le_add_right hq 1).trans (hd2.trans h2)
      calc
        _ ≤ (a.dimension + 1) ^ (a.order / 2) := homogeneousExponents_length_le _ _
        _ ≤ (d ^ 2) ^ (a.order / 2) := Nat.pow_le_pow_left hqBase _
        _ = d ^ (2 * (a.order / 2)) := (pow_mul _ _ _).symm
        _ ≤ d ^ a.order := Nat.pow_le_pow_right hd (by omega)
        _ ≤ A := by unfold A blockPublicBase; omega
  refine ⟨hBasis, ?_⟩
  have hm : a.records ≤ A := ha.trans hN
  have hq' : a.dimension ≤ A := hq.trans hD
  have hSize : a.size + 1 ≤ A + A * A + A + A ^ 2 + A ^ 2 + 1 := by
    unfold Layout.size Layout.covarianceStart Layout.gramStart Layout.mean
    gcongr
  have hA2 : A ≤ A ^ 2 := le_self_pow₀ (by omega) (by decide)
  calc
    _ ≤ 6 * A ^ 2 := by nlinarith only [hSize, hA, hA2]
    _ ≤ A ^ 3 * A ^ 2 := Nat.mul_le_mul_right _ (by
      have h := Nat.pow_le_pow_left hA 3
      exact (by decide : 6 ≤ (2 : ℕ)^3).trans h)
    _ = _ := by rw [← pow_add]

theorem blockFixedRawTermBound_le_public (a : Layout) (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (ht : 2 ≤ a.order)
    (ha : a.records ≤ n) (hq : a.dimension ≤ d) :
    let A := blockPublicBase n d a.order
    blockFixedRawTermBound a ≤ A ^ (6 * a.order) := by
  let A := blockPublicBase n d a.order
  have hA : 2 ≤ A := by unfold A blockPublicBase; omega
  have hAp : 0 < A := by omega
  obtain ⟨hBasis, hSize⟩ := blockLayout_size_bound a n d hn hd ht ha hq
  change a.directionBasis.length ≤ A at hBasis
  change a.size + 1 ≤ A ^ 5 at hSize
  have hN : a.records ≤ A := ha.trans (by unfold A blockPublicBase; omega)
  have hdA : d ^ a.order ≤ A := by unfold A blockPublicBase; omega
  have hD : a.dimension ≤ A := (hq.trans (le_self_pow₀ (by omega) (by omega))).trans hdA
  have hA2 : A ≤ A ^ 2 := le_self_pow₀ (by omega) (by decide)
  have hx : a.directionBasis.length ^ 2 + 1 ≤ A ^ 3 := by
    have hs := Nat.pow_le_pow_left hBasis 2
    rw [pow_succ]
    nlinarith only [hs, Nat.mul_le_mul_left (A ^ 2) hA, Nat.one_le_pow 2 A (by omega)]
  have hFirst := Nat.mul_le_mul hSize hx
  rw [← pow_add] at hFirst
  have hRec : a.records + 2 ≤ A ^ 2 := by
    have hs := Nat.mul_le_mul_right A hA
    rw [← pow_two] at hs
    omega
  have hNorm : a.dimension ^ (a.order / 2) ≤ A :=
    (Nat.pow_le_pow_left hq _).trans ((Nat.pow_le_pow_right hd (Nat.div_le_self _ _)).trans hdA)
  have hDim : 2 * a.dimension ≤ A ^ 2 := by
    calc
      _ ≤ 2 * A := Nat.mul_le_mul_left _ hD
      _ ≤ A * A := Nat.mul_le_mul_right _ hA
      _ = _ := (pow_two _).symm
  have hRecord : a.records * (2 * a.dimension) ^ a.order ≤ A ^ (2 * a.order + 1) := by
    calc
      _ ≤ A * (A ^ 2) ^ a.order := Nat.mul_le_mul hN (Nat.pow_le_pow_left hDim _)
      _ = _ := by rw [← pow_mul, pow_succ]; exact Nat.mul_comm _ _
  have hGram := Nat.pow_le_pow_left hBasis 3
  have hPow (k : ℕ) (hk : k ≤ 4 * a.order) : A ^ k ≤ A ^ (4 * a.order) := Nat.pow_le_pow_right hAp hk
  have hAll : blockFixedRawTermBound a ≤ 5 * A ^ (4 * a.order) := by
    have hh1 := hFirst.trans (hPow 8 (by omega))
    have hh2 := hRec.trans (hPow 2 (by omega))
    have hh3 := hNorm.trans (by simpa only [pow_one] using hPow 1 (by omega))
    have hh4 := hRecord.trans (hPow _ (by omega))
    have hh5 := hGram.trans (hPow _ (by omega))
    unfold blockFixedRawTermBound blockMomentRawTermBound
    omega
  calc
    _ ≤ A ^ 3 * A ^ (4 * a.order) := hAll.trans (Nat.mul_le_mul_right _
      ((by decide : 5 ≤ (2 : ℕ)^3).trans (Nat.pow_le_pow_left hA _)))
    _ = A ^ (3 + 4 * a.order) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hAp (by omega)

end ListDecoding
