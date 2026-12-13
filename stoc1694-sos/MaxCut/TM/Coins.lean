module

public import MaxCut.TM.Pad

@[expose] public section

/-!
# The number of coins

`coins_bound`: there is an absolute exponent `Ec` such that for every `c` with `e > 0`,
`coinsFn c.par m ≤ K (m + 1)^Ec` for some `K`. The parameter tuple is computed by one
polynomial-time function (`parT_polyTime`), and with the cap `(KM + KA)(n + 1)^8` it is the tuple
of `c.par n` (`M_le_poly`, `atom_le_poly`).
-/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace MaxCut.TM

theorem coinsT_le (p : PT) : coinsT p ≤ (encPT p).length := by
  unfold coinsT
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

theorem coinsOf_le_poly : ∃ Ec : ℕ, 1 ≤ Ec ∧ ∀ c : Const, 0 < c.e → ∃ K : ℕ, ∀ n : ℕ,
    coinsOf (c.par n) n ≤ K * (n + 1) ^ Ec := by
  obtain ⟨cp, dp, hp⟩ := parT_polyTime.polyBounded_length.exists_le
  refine ⟨8 * dp + 1, by omega, fun c _ ↦ ?_⟩
  set A := 2 * (2 * (encCT (ctOf c)).length + 1) + 3 + (KM c + KA c)
  refine ⟨cp * (A + 1) ^ dp, fun n ↦ ?_⟩
  set L := (KM c + KA c) * (n + 1) ^ 8
  have hM : c.M n ≤ L := (M_le_poly c n).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hA : ⌈2 * (c.lam * c.Wq n)⌉₊ ≤ L :=
    (atom_le_poly c n).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have heq := parT_eq c n L hM hA
  have h1 := hp ((ctOf c, n), L)
  have h2 : coinsOf (c.par n) n ≤ (encPT (parT (ctOf c) n L)).length := by
    rw [heq, ← coinsT_ptOf]; exact coinsT_le _
  have h3 : (encPI ((ctOf c, n), L)).length + 1 ≤ (A + 1) * (n + 1) ^ 8 := by
    have e1 : (encPI ((ctOf c, n), L)).length = 2 * (encCN (ctOf c, n)).length + 1 + L := by
      rw [Turing.MultiTapeTM.length_encPair (enc₁ := encCN) (enc₂ := encUnary)]
      simp [encUnary_apply]
    have e2 : (encCN (ctOf c, n)).length = 2 * (encCT (ctOf c)).length + 1 + n := by
      rw [Turing.MultiTapeTM.length_encPair (enc₁ := encCT) (enc₂ := encUnary)]
      simp [encUnary_apply]
    rw [e1, e2]
    set X := (encCT (ctOf c)).length
    set P := (n + 1) ^ 8
    have h8 : n + 1 ≤ P := Nat.le_self_pow (by norm_num) _
    have h1' : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have e3 : (A + 1) * P = (2 * (2 * X + 1) + 4) * P + (KM c + KA c) * P := by simp only [A]; ring
    have hL : L = (KM c + KA c) * P := rfl
    have hY : (2 * (2 * X + 1) + 4) * P = (4 * X + 4) * P + 2 * P := by ring
    have h4 : 4 * X + 4 ≤ (4 * X + 4) * P := Nat.le_mul_of_pos_right _ h1'
    rw [e3, hY, hL]
    omega
  calc coinsOf (c.par n) n ≤ cp * ((encPI ((ctOf c, n), L)).length + 1) ^ dp := h2.trans h1
    _ ≤ cp * ((A + 1) * (n + 1) ^ 8) ^ dp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
    _ = cp * (A + 1) ^ dp * (n + 1) ^ (8 * dp) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ cp * (A + 1) ^ dp * (n + 1) ^ (8 * dp + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))

/-- **The number of coins is polynomial**, with an absolute exponent. -/
theorem coins_bound : ∃ Ec : ℕ, 1 ≤ Ec ∧ ∀ c : Const, 0 < c.e → ∃ K : ℕ, ∀ m : ℕ,
    coinsFn c.par m ≤ K * (m + 1) ^ Ec := by
  obtain ⟨Ec, hEc, h⟩ := coinsOf_le_poly
  refine ⟨Ec, hEc, fun c he ↦ ?_⟩
  obtain ⟨K, hK⟩ := h c he
  refine ⟨K, fun m ↦ ?_⟩
  unfold coinsFn
  refine Finset.sup_le fun n hn ↦ (hK n).trans ?_
  have : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end MaxCut.TM
