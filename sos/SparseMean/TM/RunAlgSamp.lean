import SparseMean.TM.HKMNHyp

/-!
# The black-box sampler as a total machine (running time of Theorem 10.1, part 1)

`HKMNScore.Concl` gives a sampler `S` that is computed only on inputs `((p, Y), r)` with exactly
`coins (p, Y)` coins (the subtype `CoinIn coins`), and a coin count `coins` computed within the same
bound `Bd (p, Y)`. This file turns them into a machine on **all** inputs `((p, Y), l)`:

  `sampT S coins ((p, Y), l) = S ((p, Y), padTake (coins (p, Y)) l)`,

where `padTake k l` is the first `k` coins of `l`, padded with `false` to length exactly `k`
(`length_padTake`), so the sampler always runs on an exact-length coin input. When `l` has at least
`k` coins, `padTake k l = l.take k` (`padTake_eq`).

`sampT_computableInO`: `sampT` is computed within `K (|((p, Y), l)| + Bd (p, Y) + 1)^E` time and
space, for `K, E` depending on nothing (the machine computes `coins (p, Y)` within `Bd`, converts it
to unary within `coins ≤ Bd`, cuts the coins in polynomial time, and runs `S` within `Bd`).
-/

open Turing.MultiTapeTM SparseMean.Bit

namespace SparseMean.TM

/-! ### Exact-length coin blocks -/

/-- The first `k` coins of `l`, padded with `false` to length exactly `k`. -/
def padTake (k : ℕ) (l : List Bool) : List Bool := (l ++ List.replicate k false).take k

theorem length_padTake (k : ℕ) (l : List Bool) : (padTake k l).length = k := by
  simp [padTake]

theorem padTake_eq {k : ℕ} {l : List Bool} (h : k ≤ l.length) : padTake k l = l.take k := by
  simp [padTake, List.take_append_of_le_length h]

theorem padTake_polyTime :
    ComputableInPolyTime (fun q : ℕ × List Bool => padTake q.1 q.2) (encPair encUnary encBits)
      encBits := by
  unfold padTake
  have hl : ComputableInPolyTime (fun q : ℕ × List Bool => q.2) (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hk : ComputableInPolyTime (fun q : ℕ × List Bool => q.1) (encPair encUnary encBits)
      encUnary := ComputableInPolyTime.fst _ _
  exact ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hl ((ComputableInPolyTime.bitsReplicate false).comp hk)) hk

/-! ### Bounds -/

theorem poly_mono {c e x y : ℕ} (h : x ≤ y) : c * (x + 1) ^ e ≤ c * (y + 1) ^ e :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem pow_bound {a c d u X C D : ℕ} (hX : 1 ≤ X) (ha : a ≤ c * (u + 1) ^ d)
    (hu : u + 1 ≤ 2 * X) (hc : c ≤ C) (hd : d ≤ D) : a ≤ C * 2 ^ D * X ^ D := by
  calc a ≤ c * (u + 1) ^ d := ha
    _ ≤ C * (2 * X) ^ D := Nat.mul_le_mul hc ((Nat.pow_le_pow_left hu _).trans
        (Nat.pow_le_pow_right (by omega) hd))
    _ = C * 2 ^ D * X ^ D := by rw [mul_pow, mul_assoc]

theorem le_self_pow' {X D : ℕ} (hX : 1 ≤ X) (hD : 1 ≤ D) : X ≤ X ^ D := by
  calc X = X ^ 1 := (pow_one X).symm
    _ ≤ X ^ D := Nat.pow_le_pow_right hX hD

theorem poly_mono' {c c' e e' x y : ℕ} (hc : c ≤ c') (he : e ≤ e') (h : x ≤ y) :
    c * (x + 1) ^ e ≤ c' * (y + 1) ^ e' :=
  Nat.mul_le_mul hc ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) he))

/-! ### The total sampler -/

section Samp

variable {P Rec : Type} (encP : P ↪ List Bool) (encR : Rec ↪ List Bool)

/-- The sampler's inputs `((p, Y), l)` with any coin string, in cslib-frontier's encodings. -/
abbrev encZ : (P × List Rec) × List Bool ↪ List Bool := encPair (encSIn encP encR) encBits

/-- **The total sampler**: `S` on the exact-length coin block `padTake (coins (p, Y)) l`. -/
def sampT (S : (P × List Rec) × List Bool → List ℚ) (coins : P × List Rec → ℕ)
    (z : (P × List Rec) × List Bool) : List ℚ :=
  S (z.1, padTake (coins z.1) z.2)

theorem sampT_eq (S : (P × List Rec) × List Bool → List ℚ) (coins : P × List Rec → ℕ)
    (x : P × List Rec) {l : List Bool} (h : coins x ≤ l.length) :
    sampT S coins (x, l) = S (x, l.take (coins x)) := by
  unfold sampT
  rw [padTake_eq h]

/-- **The total sampler runs within `K (|z| + Bd (p, Y) + 1)^E`**, from the `Concl`-shaped
certificates of `S` (on exact-length coin inputs, within `Bd`) and of `coins` (within `Bd`, and
`coins ≤ Bd`). -/
theorem sampT_computableInO (S : (P × List Rec) × List Bool → List ℚ) (coins : P × List Rec → ℕ)
    (Bd : P × List Rec → ℕ)
    (hle : ∀ x, coins x ≤ Bd x)
    (hS : ComputableInTimeAndSpace (fun a : HKMNScore.CoinIn coins => S a.1)
      ((Function.Embedding.subtype _).trans
        (Encoding.encPair (encSIn encP encR) Encoding.encBits))
      (Encoding.encList Encoding.encRat) (fun a => Bd a.1.1) (fun a => Bd a.1.1))
    (hc : ComputableInTimeAndSpace coins (encSIn encP encR) Encoding.encNat Bd Bd) :
    ∃ K E : ℕ, ComputableInO (sampT S coins) (encZ encP encR) (encList encRat)
      (fun z => K * ((encZ encP encR z).length + Bd z.1 + 1) ^ E)
      (fun z => K * ((encZ encP encR z).length + Bd z.1 + 1) ^ E) := by
  rw [stmt_encNat_eq] at hc
  have hcO : ComputableInO coins (encSIn encP encR) encNat Bd Bd :=
    ComputableInO.of_bounds hc 1 (fun _ => by omega) (fun _ => by omega)
      (fun x => by have := hc.length_le x; omega)
  have hu := ComputableInO.natToUnary.comp hcO
  have hq := (hu.comp (ComputableInO.fst (encSIn encP encR) encBits)).prod
    (ComputableInO.snd (encSIn encP encR) encBits)
  obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := padTake_polyTime.exists_computableInO
  have hpad := hpO.comp hq
  have hpair := (ComputableInO.fst (encSIn encP encR) encBits).prod hpad
  let g : (P × List Rec) × List Bool → HKMNScore.CoinIn coins := fun z =>
    ⟨(z.1, padTake (coins z.1) z.2), length_padTake _ _⟩
  have hg : ComputableInO g (encZ encP encR)
      ((Function.Embedding.subtype _).trans
        (Encoding.encPair (encSIn encP encR) Encoding.encBits)) _ _ :=
    hpair.of_enc_eq (fun z => rfl)
  have hS' : ComputableInTimeAndSpace (fun a : HKMNScore.CoinIn coins => S a.1)
      ((Function.Embedding.subtype _).trans
        (Encoding.encPair (encSIn encP encR) Encoding.encBits))
      (encList encRat) (fun a => Bd a.1.1) (fun a => Bd a.1.1) := by
    have e : Encoding.encList Encoding.encRat = encList encRat := by ext l; rfl
    rw [← e]; exact hS
  have hSO : ComputableInO (fun a : HKMNScore.CoinIn coins => S a.1)
      ((Function.Embedding.subtype _).trans
        (Encoding.encPair (encSIn encP encR) Encoding.encBits))
      (encList encRat) (fun a => Bd a.1.1) (fun a => Bd a.1.1) :=
    ComputableInO.of_bounds hS' 1 (fun _ => by omega) (fun _ => by omega)
      (fun a => by have := hS'.length_le a; omega)
  have hall := hSO.comp hg
  obtain ⟨ct, dt, ht⟩ := hTp.exists_le
  obtain ⟨cs, ds, hs⟩ := hSp.exists_le
  refine ⟨(ct + cs) * 2 ^ (dt + ds + 1) + 8, dt + ds + 1, ?_⟩
  have key : ∀ z : (P × List Rec) × List Bool,
      (encPair encUnary encBits (coins z.1, z.2)).length + 1 ≤
        2 * ((encZ encP encR z).length + Bd z.1 + 1) := by
    intro z
    have h1 := hle z.1
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have h2 : z.2.length ≤ (encZ encP encR z).length := by
      simp only [encZ, length_encPair, encBits_apply]; omega
    omega
  refine hall.mono 1 (fun z => ?_) (fun z => ?_)
  · set X := (encZ encP encR z).length + Bd z.1 + 1 with hX
    have hX1 : 1 ≤ X := by omega
    have h2 := pow_bound hX1 (ht (coins z.1, z.2)) (key z) (C := ct + cs) (D := dt + ds + 1)
      (by omega) (by omega)
    have hcz := hle z.1
    have hXp := le_self_pow' hX1 (show 1 ≤ dt + ds + 1 by omega)
    have hL : (encPair (encSIn encP encR) encBits z).length + Bd z.1 ≤ X := by
      show (encZ encP encR z).length + Bd z.1 ≤ X; omega
    simp only [Function.comp_apply]
    nlinarith
  · set X := (encZ encP encR z).length + Bd z.1 + 1 with hX
    have hX1 : 1 ≤ X := by omega
    have h2 := pow_bound hX1 (hs (coins z.1, z.2)) (key z) (C := ct + cs) (D := dt + ds + 1)
      (by omega) (by omega)
    have hcz := hle z.1
    have hXp := le_self_pow' hX1 (show 1 ≤ dt + ds + 1 by omega)
    have hL : (encPair (encSIn encP encR) encBits z).length + Bd z.1 ≤ X := by
      show (encZ encP encR z).length + Bd z.1 ≤ X; omega
    simp only [Function.comp_apply]
    nlinarith

end Samp

end SparseMean.TM
