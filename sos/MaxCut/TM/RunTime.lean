module

public import MaxCut.TM.Coins
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow

@[expose] public section

/-!
# Running time for Theorem 9.1

`runsWithin_alg`: for a solver function computed within `timeBound C₀`, there are absolute
`Ec, D', Ep, C` such that for every `c` with `e > 0` the algorithm `alg solve c.par` with
`coinsFn c.par` coins satisfies `RunsWithin` with the exponent
`Ec (D' (C (c.D + 2) Ep + 1) + 1)`.

The machine: on a graph `x` with coins `r`, form `a = (ctOf c, ((n, adj), r))`, pad it with
`2^{νF a}` in unary, and run the uniform algorithm `UF` (padding lemma
`ComputableInPolyTime.exists_computableInO_pad`).
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver

namespace MaxCut.TM

theorem two_pow_size_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.size m ≤ 2 * m := by
  have h1 : 1 ≤ Nat.size m := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; omega
  have h2 : 2 ^ (Nat.size m - 1) ≤ m := by
    by_contra h
    have := Nat.size_le.2 (show m < 2 ^ (Nat.size m - 1) by omega)
    omega
  calc 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by
        rw [← pow_succ']; congr 1; omega
    _ ≤ 2 * m := Nat.mul_le_mul_left _ h2

theorem timeBound_mono {C C' : ℕ} (h : C ≤ C') (x : Input) : timeBound C x ≤ timeBound C' x := by
  unfold timeBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ h))
    (Nat.pow_le_pow_right (by omega) h)

/-- The coin inputs, encoded. -/
noncomputable abbrev encCI (coins : ℕ → ℕ) : CoinInput coins ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encPair encGraph encBits)

/-- The map to the uniform algorithm's inputs. -/
noncomputable def toU (c : Const) {coins : ℕ → ℕ} (a : CoinInput coins) : UIn :=
  (ctOf c, ((a.1.1.1, adjTable a.1.1), a.1.2))

theorem toU_computableInO (c : Const) (coins : ℕ → ℕ) :
    ComputableInO (toU c (coins := coins)) (encCI coins) encU
      (fun a ↦ (encCI coins a).length + (encCI coins a).length)
      (fun a ↦ (encCI coins a).length + (encCI coins a).length) :=
  (ComputableInO.const (ctOf c)).prod (ComputableInO.of_eq
    (f := fun a : CoinInput coins ↦ ((a.1.1.1, adjTable a.1.1), a.1.2))
    (encMid := encPair (encPair encNat encBits) encBits) fun _ ↦ rfl)

theorem length_encU_toU (c : Const) {coins : ℕ → ℕ} (a : CoinInput coins) :
    (encU (toU c a)).length = 2 * (encCT (ctOf c)).length + 1 + (encCI coins a).length := by
  rw [Turing.MultiTapeTM.length_encPair (enc₁ := encCT)]
  rfl

theorem length_encCI (coins : ℕ → ℕ) (a : CoinInput coins) :
    (encCI coins a).length = 2 * (encGraph a.1.1).length + 1 + coins (encGraph a.1.1).length := by
  show (encPair encGraph encBits a.1).length = _
  rw [Turing.MultiTapeTM.length_encPair, encBits_apply, a.2]

/-- The arithmetic of the final bound. -/
theorem final_arith (c₀ C' Kc Ec X D' α β m L Lu1 Tν : ℕ) (hEc : 1 ≤ Ec)
    (hL : L ≤ 2 * m + 1 + Kc * (m + 1) ^ Ec) (hLu1 : Lu1 = 2 * X + 1 + L + 1)
    (h2 : 2 ^ Tν ≤ 2 ^ α * (2 * Lu1) ^ β) :
    c₀ * (L + L + C' * 2 ^ Tν * Lu1 ^ D' + 1) ≤
      (Kc + c₀ * (2 * (Kc + 3) + C' * 2 ^ α * 2 ^ β * (2 * X + Kc + 5) ^ (β + D') + 1)) *
        (m + 1) ^ (Ec * (β + D' + 1)) := by
  set P := (m + 1) ^ Ec with hPdef
  set Q := (m + 1) ^ (Ec * (β + D' + 1)) with hQdef
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hmP : m + 1 ≤ P := Nat.le_self_pow (by omega) _
  have hPQ : P ≤ Q := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_mul_of_pos_right _ (by omega))
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hci : L ≤ (Kc + 3) * P := by
    have e : (Kc + 3) * P = Kc * P + 3 * P := by ring
    rw [e]; omega
  have hLu : Lu1 ≤ (2 * X + Kc + 5) * P := by
    have e : (2 * X + Kc + 5) * P = (2 * X + 2) * P + (Kc + 3) * P := by ring
    have : 2 * X + 2 ≤ (2 * X + 2) * P := Nat.le_mul_of_pos_right _ hP1
    rw [hLu1, e]; omega
  have hPow : Lu1 ^ (β + D') ≤ (2 * X + Kc + 5) ^ (β + D') * Q := by
    have hE : Ec * (β + D') ≤ Ec * (β + D' + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    calc Lu1 ^ (β + D') ≤ ((2 * X + Kc + 5) * P) ^ (β + D') := Nat.pow_le_pow_left hLu _
      _ = (2 * X + Kc + 5) ^ (β + D') * (m + 1) ^ (Ec * (β + D')) := by rw [mul_pow, hPdef, ← pow_mul]
      _ ≤ (2 * X + Kc + 5) ^ (β + D') * Q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m) hE)
  have hT : C' * 2 ^ Tν * Lu1 ^ D' ≤ C' * 2 ^ α * 2 ^ β * (2 * X + Kc + 5) ^ (β + D') * Q := by
    calc C' * 2 ^ Tν * Lu1 ^ D' ≤ C' * (2 ^ α * (2 * Lu1) ^ β) * Lu1 ^ D' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = C' * 2 ^ α * 2 ^ β * Lu1 ^ (β + D') := by rw [mul_pow, pow_add]; ring
      _ ≤ C' * 2 ^ α * 2 ^ β * ((2 * X + Kc + 5) ^ (β + D') * Q) := Nat.mul_le_mul_left _ hPow
      _ = _ := by ring
  have h1 : L + L ≤ 2 * (Kc + 3) * Q := by
    have := Nat.mul_le_mul_left (Kc + 3) hPQ
    have e : 2 * (Kc + 3) * Q = (Kc + 3) * Q + (Kc + 3) * Q := by ring
    rw [e]; omega
  generalize C' * 2 ^ α * 2 ^ β * (2 * X + Kc + 5) ^ (β + D') = Y at hT ⊢
  calc c₀ * (L + L + C' * 2 ^ Tν * Lu1 ^ D' + 1) ≤ c₀ * (2 * (Kc + 3) * Q + Y * Q + Q) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = c₀ * (2 * (Kc + 3) + Y + 1) * Q := by ring
    _ ≤ (Kc + c₀ * (2 * (Kc + 3) + Y + 1)) * Q := Nat.mul_le_mul_right _ (by omega)

theorem pow_split (D' C D sK Ep sL t2 L : ℕ) (hs : 2 ^ sL ≤ 2 * L) :
    2 ^ (D' * (C * D * (sK + Ep * sL) + t2)) ≤ 2 ^ (D' * (C * D * sK + t2)) * (2 * L) ^ (D' * (C * D * Ep)) := by
  have e : D' * (C * D * (sK + Ep * sL) + t2) = D' * (C * D * sK + t2) + sL * (D' * (C * D * Ep)) := by ring
  rw [e, pow_add, pow_mul 2 sL (D' * (C * D * Ep))]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

theorem exp_eq (Ec D' C Ep x : ℕ) : Ec * (D' * (C * x * Ep) + D' + 1) = Ec * (D' * (C * x * Ep + 1) + 1) := by
  ring

set_option maxHeartbeats 1000000 in
/-- **Running time for Theorem 9.1.** -/
theorem runsWithin_alg (solve : Input → Output) (C₀ : ℕ)
    (hs₀ : ComputableInTimeAndSpace solve encInput encOutput (timeBound C₀)
      (fun x ↦ timeBound C₀ x + (encInput x).length)) :
    ∃ Ec D' Ep C : ℕ, 1 ≤ Ec ∧ ∀ c : Const, 0 < c.e → ∃ K : ℕ,
      RunsWithin (alg solve c.par) (coinsFn c.par) K (Ec * (D' * (C * (c.D + 2) * Ep + 1) + 1)) := by
  set C := C₀ + 1
  have hs : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length) :=
    hs₀.mono (fun x ↦ timeBound_mono (by omega) x) (fun x ↦ by
      have := timeBound_mono (show C₀ ≤ C by omega) x; omega)
  have hsv₀ := padSolve_polyTime (by omega : 1 ≤ C) hs
  have hsv : ComputableInPolyTime (padSolve C solve) encIn' encOut' := by
    rw [encInput_eq', encOutput_eq'] at hsv₀; exact hsv₀
  obtain ⟨K₀, E₀, hK₀, hKE⟩ := gen_bound
  set Kp := K₀ * 17 ^ E₀
  set Ep := 2 * E₀
  obtain ⟨C', D', hO⟩ := ComputableInPolyTime.exists_computableInO_pad (UF_polyTime hsv) (νF_polyTime C Kp Ep)
  obtain ⟨Ec, hEc, hcoins⟩ := coins_bound
  refine ⟨Ec, D', Ep, C, hEc, fun c he ↦ ?_⟩
  obtain ⟨Kc, hKc⟩ := hcoins c he
  set Dfin := Ec * (D' * (C * (c.D + 2) * Ep + 1) + 1)
  -- the machine on coin inputs
  have hcomp := ComputableInO.comp hO (toU_computableInO c (coinsFn c.par))
  have hfun : ∀ a : CoinInput (coinsFn c.par),
      (fun a ↦ UF (padSolve C solve) a (2 ^ νF C Kp Ep a)) (toU c a) = alg solve c.par a.1 := by
    rintro ⟨⟨⟨n, G⟩, r⟩, hr⟩
    simp only [toU]
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      unfold UF alg
      have : nU (ctOf c, ((0, adjTable ⟨0, G⟩), r)) = 0 := nU_eq (ctOf c) ⟨0, G⟩ r
      rw [this]; simp
    · obtain ⟨hagree, hcap⟩ := solverAgrees_pad C solve hKE c he hn G r hr
      exact UF_eq solve (padSolve C solve) _ c he ⟨n, G⟩ r hr hagree hcap
  obtain ⟨c₀, hc₀, -⟩ := hcomp
  have hf : ((fun a ↦ UF (padSolve C solve) a (2 ^ νF C Kp Ep a)) ∘ toU c) =
      fun a : CoinInput (coinsFn c.par) ↦ alg solve c.par a.1 := funext hfun
  rw [hf] at hc₀
  refine ⟨Kc + c₀ * (2 * (Kc + 3) + C' * 2 ^ (D' * (C * (c.D + 2) * Nat.size Kp + 2 ^ c.t)) *
      2 ^ (D' * (C * (c.D + 2) * Ep)) * (2 * (encCT (ctOf c)).length + Kc + 5) ^
        (D' * (C * (c.D + 2) * Ep) + D') + 1), fun m ↦ ?_, ?_⟩
  · refine (hKc m).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) ?_))
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have key : ∀ a : CoinInput (coinsFn c.par),
        c₀ * ((encCI _ a).length + (encCI _ a).length +
          C' * 2 ^ (D' * νF C Kp Ep (toU c a)) * ((encU (toU c a)).length + 1) ^ D' + 1) ≤
        (Kc + c₀ * (2 * (Kc + 3) + C' * 2 ^ (D' * (C * (c.D + 2) * Nat.size Kp + 2 ^ c.t)) *
          2 ^ (D' * (C * (c.D + 2) * Ep)) * (2 * (encCT (ctOf c)).length + Kc + 5) ^
            (D' * (C * (c.D + 2) * Ep) + D') + 1)) *
        ((encGraph a.1.1).length + 1) ^ (Ec * (D' * (C * (c.D + 2) * Ep + 1) + 1)) := by
      intro a
      have hL : (encCI _ a).length ≤ 2 * (encGraph a.1.1).length + 1 +
          Kc * ((encGraph a.1.1).length + 1) ^ Ec := by
        rw [length_encCI]; have := hKc (encGraph a.1.1).length; omega
      have hLu1 : (encU (toU c a)).length + 1 = 2 * (encCT (ctOf c)).length + 1 + (encCI _ a).length + 1 := by
        rw [length_encU_toU]
      have hν : νF C Kp Ep (toU c a) = C * (c.D + 2) * (Nat.size Kp + Ep * Nat.size ((encU (toU c a)).length + 1)) +
          2 ^ c.t := rfl
      have hs : 2 ^ Nat.size ((encU (toU c a)).length + 1) ≤ 2 * ((encU (toU c a)).length + 1) :=
        two_pow_size_le (by omega)
      have h2 : 2 ^ (D' * νF C Kp Ep (toU c a)) ≤ 2 ^ (D' * (C * (c.D + 2) * Nat.size Kp + 2 ^ c.t)) *
          (2 * ((encU (toU c a)).length + 1)) ^ (D' * (C * (c.D + 2) * Ep)) := by
        rw [hν]
        exact pow_split D' C (c.D + 2) (Nat.size Kp) Ep _ (2 ^ c.t) _ hs
      have := final_arith c₀ C' Kc Ec (encCT (ctOf c)).length D' (D' * (C * (c.D + 2) * Nat.size Kp + 2 ^ c.t))
        (D' * (C * (c.D + 2) * Ep)) (encGraph a.1.1).length (encCI _ a).length
        ((encU (toU c a)).length + 1) (D' * νF C Kp Ep (toU c a)) hEc hL hLu1 h2
      rwa [exp_eq] at this
    exact hc₀.mono key key

end MaxCut.TM
