module

public import ListDecoding.FinitePreciseRuntime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-!
# One uniform unary pad preserving the stated bit-bound exponents
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

def publicPadExponent (K a b n d t len inverseBeta : ℕ) : ℕ :=
  (K + 1).size + a * t * ((n + 1).size + t * (d - 1).size) +
    b * (len + 1).size + b * (inverseBeta + 1).size

theorem publicPad_base_bounds {n d t : ℕ} (hd : 0 < d) :
    let H := n + d ^ t + 1
    H ≤ 2 ^ ((n + 1).size + t * (d - 1).size) ∧
      2 ^ ((n + 1).size + t * (d - 1).size) ≤ H ^ 4 := by
  intro H
  have hdn : d ≤ 2 ^ (d - 1).size := by
    have h := Nat.lt_size_self (d - 1)
    omega
  have hdu : 2 ^ (d - 1).size ≤ d ^ 2 := by
    by_cases h : d = 1
    · subst d
      decide
    · have hd' : 0 < d - 1 := by omega
      exact (two_pow_size_le_two_mul hd').trans (by
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) (by omega))
  have hdt : 1 ≤ d ^ t := Nat.one_le_pow _ _ hd
  have hn : n + 2 ≤ 2 ^ (n + 1).size := Nat.lt_size_self (n + 1)
  have hnu : 2 ^ (n + 1).size ≤ 2 * (n + 1) := two_pow_size_le_two_mul (by omega)
  have hH : 2 ≤ H := by dsimp only [H]; omega
  have hnH : n + 1 ≤ H := by dsimp only [H]; omega
  have hdH : d ^ t ≤ H := by dsimp only [H]; omega
  rw [pow_add, Nat.mul_comm t, pow_mul]
  constructor
  · calc
      H = (n + 1) + d ^ t := by dsimp only [H]; omega
      _ ≤ (n + 1) * d ^ t + d ^ t :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega : 0 < d ^ t)) _
      _ = (n + 2) * d ^ t := by ring
      _ ≤ _ := Nat.mul_le_mul hn (Nat.pow_le_pow_left hdn t)
  · calc
      _ ≤ (2 * (n + 1)) * (d ^ 2) ^ t := Nat.mul_le_mul hnu (Nat.pow_le_pow_left hdu t)
      _ = (2 * (n + 1)) * (d ^ t) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 t]
      _ ≤ H ^ 2 * H ^ 2 := Nat.mul_le_mul
        (by rw [pow_two]; exact Nat.mul_le_mul hH hnH) (Nat.pow_le_pow_left hdH 2)
      _ = _ := by ring

private theorem publicPad_expand (K a b n d t ell invB : ℕ) :
    2 ^ publicPadExponent K a b n d t ell invB =
      2 ^ (K + 1).size *
      (2 ^ ((n + 1).size + t * (d - 1).size)) ^ (a * t) *
      (2 ^ (ell + 1).size) ^ b * (2 ^ (invB + 1).size) ^ b := by
  simp only [publicPadExponent, pow_add, ← pow_mul]
  rw [Nat.mul_comm (a * t), Nat.mul_comm b (ell + 1).size, Nat.mul_comm b (invB + 1).size,
    ← pow_add (2 : ℕ) (n + 1).size (t * (d - 1).size), ← pow_mul]

theorem publicPad_dominates_bound {K a b n d t ell : ℕ} (hd : 0 < d) (β : ℚ) :
    bitBound K a b n d t β ell ≤
      2 ^ publicPadExponent K a b n d t ell ⌈(1 : ℚ) / β⌉₊ := by
  obtain ⟨h, _⟩ := publicPad_base_bounds (n := n) (t := t) hd
  have hK := (Nat.lt_size_self (K + 1)).le
  have hL := (Nat.lt_size_self (ell + 1)).le
  have hβ := (Nat.lt_size_self (⌈(1 : ℚ) / β⌉₊ + 1)).le
  rw [publicPad_expand, bitBound]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left h _)) (Nat.pow_le_pow_left hL _)) (Nat.pow_le_pow_left hβ _)

theorem publicPad_within_bound {K a b n d t ell : ℕ} (hd : 0 < d) (β : ℚ) :
    2 ^ publicPadExponent K a b n d t ell ⌈(1 : ℚ) / β⌉₊ ≤
      bitBound (2 * (K + 1) * 2 ^ (2 * b)) (4 * a) b n d t β ell := by
  obtain ⟨_, h⟩ := publicPad_base_bounds (n := n) (t := t) hd
  have hK := two_pow_size_le_two_mul (show 0 < K + 1 by omega)
  have hL := two_pow_size_le_two_mul (show 0 < ell + 1 by omega)
  have hβ := two_pow_size_le_two_mul (show 0 < ⌈(1 : ℚ) / β⌉₊ + 1 by omega)
  rw [publicPad_expand, bitBound]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK
    (Nat.pow_le_pow_left h _)) (Nat.pow_le_pow_left hL _)) (Nat.pow_le_pow_left hβ _)).trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, show 4 * a * t = 4 * (a * t) by ring]
  have h2 : (2 : ℕ) ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
  rw [h2]
  ring

private theorem binaryPad_cost_le {L e T V C₁ C₂ d₁ d₂ D : ℕ}
    (hT : T ≤ C₁ * (L + 1) ^ d₁)
    (hV : V ≤ C₂ * (2 * L + 1 + 2 ^ e + 1) ^ d₂)
    (h₁ : d₁ ≤ D) (h₂ : d₂ ≤ D) (hD : 2 ≤ D) :
    L + (T + e + (e + 1) * 2 ^ e) + V ≤
      (4 + C₁ + C₂ * 4 ^ D) * (2 ^ e * (L + 1)) ^ D := by
  let P := (2 : ℕ) ^ e * (L + 1)
  let U := P ^ D
  have hL : L + 1 ≤ P := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e)
  have he : 2 ^ e ≤ P := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  have h₀ : 1 ≤ P := (Nat.one_le_two_pow : 1 ≤ 2 ^ e).trans he
  have hP : P ≤ U := Nat.le_self_pow (by omega) _
  have he' : e + 1 ≤ P := (Nat.lt_two_pow_self : e < 2 ^ e).trans_le he
  have hpad : 2 * L + 1 + 2 ^ e + 1 ≤ 4 * P := by omega
  have hT' : T ≤ C₁ * U :=
    hT.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hL d₁).trans
      (Nat.pow_le_pow_right h₀ h₁)))
  have hV' : V ≤ C₂ * 4 ^ D * U := by
    rw [Nat.mul_assoc, ← mul_pow]
    exact hV.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hpad d₂).trans
      (Nat.pow_le_pow_right (by omega) h₂)))
  have hx : (e + 1) * 2 ^ e ≤ U := (Nat.mul_le_mul he' he).trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right h₀ hD)
  change _ ≤ (4 + C₁ + C₂ * 4 ^ D) * U
  have hE : e ≤ U := (Nat.le_succ e).trans (he'.trans hP)
  have hL' : L ≤ U := (Nat.le_succ L).trans (hL.trans hP)
  calc
    _ ≤ U + (C₁ * U + U + U) + C₂ * 4 ^ D * U := by omega
    _ ≤ _ := by
      have heq : (4 + C₁ + C₂ * 4 ^ D) * U =
          U + (C₁ * U + U + U) + C₂ * 4 ^ D * U + U := by ring
      rw [heq]
      exact Nat.le_add_right _ _

/-- Binary computation of the padding exponent suffices even when the numeric
moment order is exponentially larger than its encoding. -/
theorem exists_computableInO_binaryPad {A B : Type} {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {f : A × ℕ → B} {ν : A → ℕ}
    (hf : ComputableInPolyTime f (encPair encA encUnary) encB)
    (hν : ComputableInPolyTime ν encA encNat) :
    ∃ C D : ℕ, D > 0 ∧ ComputableInO (fun a => f (a, 2 ^ ν a)) encA encB
      (fun a => C * (2 ^ ν a * ((encA a).length + 1)) ^ D)
      (fun a => C * (2 ^ ν a * ((encA a).length + 1)) ^ D) := by
  obtain ⟨Tν, Sν, hTν, hSν, hνO⟩ := hν.exists_computableInO
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨Ct, dt, ht⟩ := hTν.exists_le
  obtain ⟨Cs, ds, hs⟩ := hSν.exists_le
  obtain ⟨Cft, dft, hft⟩ := hTf.exists_le
  obtain ⟨Cfs, dfs, hfs⟩ := hSf.exists_le
  have hνU := ComputableInO.natToUnary.comp hνO
  have hPad := (ComputableInO.of_eq (f := fun a : A => a) (encMid := encA) fun _ => rfl).prod
    (ComputableInO.unary_two_pow.comp hνU)
  have hComp := hfO.comp hPad
  let D := dt + ds + dft + dfs + 2
  have hD : 2 ≤ D := by dsimp only [D]; omega
  have hword (x : A) : (encPair encA encUnary (x, 2 ^ ν x)).length + 1 =
      2 * (encA x).length + 1 + 2 ^ ν x + 1 := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]
  refine ⟨(4 + Ct + Cft * 4 ^ D) + (4 + Cs + Cfs * 4 ^ D), D, by omega,
    hComp.mono_le (fun x => ?_) (fun x => ?_)⟩
  · have h := binaryPad_cost_le (ht x) (hword x ▸ hft (x, 2 ^ ν x))
      (by dsimp only [D]; omega) (by dsimp only [D]; omega) hD
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · have h := binaryPad_cost_le (hs x) (hword x ▸ hfs (x, 2 ^ ν x))
      (by dsimp only [D]; omega) (by dsimp only [D]; omega) hD
    have he : 2 ^ ν x ≤ (ν x + 1) * 2 ^ ν x := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine le_trans ?_ (h.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    dsimp only [Function.comp_apply]
    omega

end ListDecoding
