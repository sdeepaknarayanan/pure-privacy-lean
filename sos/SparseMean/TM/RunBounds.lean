import SparseMean.Bit.Statement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Machine resources measured in the length of the record word

The compiler receives both the input word and its exact fair-coin tape. The
length-only polynomial bound on that tape allows the time and space bounds of
the compiled machine to be measured in the length of the record word alone.
-/

open Turing.MultiTapeTM

namespace SparseMean.TM

abbrev encCoinInput (coins : ℕ → ℕ) : Bit.CoinInput coins ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encPair Bit.encInst encBits)

theorem runsWithin_of_polyTime {A : Bit.Inst × List Bool → List ℚ} {coins : ℕ → ℕ}
    (hA : ComputableInPolyTime (fun z : Bit.CoinInput coins => A z.val) (encCoinInput coins) Bit.encOut)
    {kc ec : ℕ} (hcoins : ∀ m, coins m ≤ kc * (m + 1) ^ ec) :
    ∃ K D : ℕ, Bit.RunsWithin A coins K D := by
  obtain ⟨t, s, ht, hs, k, State, hf, M, hM⟩ := hA
  obtain ⟨kt, dt, ht⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨ks, ds, hs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  let e := ec + 1
  let D := e * (dt + ds + 1)
  let K := kc + kt * (kc + 2) ^ dt + ks * (kc + 2) ^ ds
  have he (m : ℕ) : m + 1 ≤ (m + 1) ^ e := Nat.le_self_pow (by unfold e; omega) _
  have he' (m : ℕ) : (m + 1) ^ ec ≤ (m + 1) ^ e :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  have hD (x : ℕ) (hx : x ≤ dt + ds + 1) : e * x ≤ D :=
    Nat.mul_le_mul_left _ hx
  have hword (z : Bit.CoinInput coins) :
      (encPair Bit.encInst encBits z.val).length + 1 ≤
        (kc + 2) * ((Bit.encInst z.val.1).length + 1) ^ e := by
    let m := (Bit.encInst z.val.1).length
    have hlen : (encPair Bit.encInst encBits z.val).length + 1 = 2 * (m + 1) + coins m := by
      rw [length_encPair, encBits_apply, z.property]
      unfold m
      omega
    rw [hlen]
    calc
      _ ≤ 2 * (m + 1) ^ e + kc * (m + 1) ^ e :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (he m))
          ((hcoins m).trans (Nat.mul_le_mul_left _ (he' m)))
      _ = _ := by ring
  have hCost (z : Bit.CoinInput coins) (j f : ℕ) (hj : j * (kc + 2) ^ f ≤ K)
      (hf : f ≤ dt + ds + 1) :
      j * ((encPair Bit.encInst encBits z.val).length + 1) ^ f ≤
        K * ((Bit.encInst z.val.1).length + 1) ^ D := by
    calc
      _ ≤ j * ((kc + 2) * ((Bit.encInst z.val.1).length + 1) ^ e) ^ f :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hword z) _)
      _ = (j * (kc + 2) ^ f) * ((Bit.encInst z.val.1).length + 1) ^ (e * f) := by
        rw [mul_pow, ← pow_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul hj (Nat.pow_le_pow_right (Nat.succ_pos _) (hD _ hf))
  have hEc : ec ≤ D := by
    exact (Nat.le_succ ec).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨K, D, fun m => (hcoins m).trans (Nat.mul_le_mul
    (by unfold K; omega) (Nat.pow_le_pow_right (Nat.succ_pos _) hEc)), k, State, hf, M, ?_⟩
  intro z
  have h := hM z
  change M.ComputesInTimeAndSpace (encPair Bit.encInst encBits z.val) (Bit.encOut (A z.val)) _ _
  exact ⟨h.1, h.2.1.mono ((ht _).trans (hCost z kt dt (by unfold K; omega) (by omega))),
    h.2.2.mono ((hs _).trans (hCost z ks ds (by unfold K; omega) (by omega)))⟩

end SparseMean.TM
