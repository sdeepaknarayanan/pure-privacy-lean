import SparseMean.TM.EncCst
import SparseMean.TM.ProblemsCertPad
import SparseMean.TM.ProblemsCertRead
import SparseMean.TM.StageSearch

/-!
# Tools for the time bounds of the deficit score (`HKMNScore.Hyp`)

* `exists_bound_of_polyTime`: a polynomial-time certificate gives the explicit bound
  `K (|x| + 1)^E` of `HKMNScore.Hyp` on time and space.
* **The solver on degree-8 problems** (`solve8`): `padSolve C solve` at the pad
  `(|x| + 2)^{10 C}`, computed from the input itself. It is computable in polynomial time
  (`solve8_polyTime`), and it is `solve` on every problem of degree `8` (`solve8_eq`), since
  `timeBound C x ≤ (|x| + 2)^{C (deg + 2)}` (`timeBound_le_pow'`). The deficit and profile programs
  have degree `8` (`defGen_degree`, `profGen_degree`).
* **The capped slack** `slackC ν_c κ n T = ν_c 2^{min(⌊κT⌋₊, κ n)} (1 + {κT})`. The slack
  `slackQ` has the factor `2^{⌊κT⌋}`, exponential in the bits of `T`; the capped one is computable
  in polynomial time with `κ, n` in unary (`slackC_polyTime'`), and equals `slackQ` for
  `T ∈ [0, n]` (`slackQ_eq_slackC`), where every search queries it.
* **The rational binary search** (`Deficit.bsearchLH`): `bloop` is an iteration
  (`bloop_eq_iterate`); after `i` halvings from `(0, n)` both ends are `n a / 2^i` with
  `a ≤ 2^i` (`iterate_dy`), of encoded length at most `3 (n + i) + 6`; hence
  `bsearchLH_polyTime`, for a polynomial-time test family, with `n` and the number of steps in
  unary. Two tests that agree on `[0, n]` give the same search (`bsearchLH_congr`), and the upper
  end is in `[0, n]` (`bsearchLH_snd_mem`).
* The rounded query as a list (`roundQL`, `roundQ_eq`, `roundQL_polyTime'`), with
  `Nat.clog 4 x = (Nat.clog 2 x + 1) / 2` (`clog_four_eq`); `gsQ_polyTime'`, `rabs_polyTime'`.
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Assembly

namespace SparseMean.TM

/-! ### From polynomial time to the bounds of `Hyp` -/

theorem exists_bound_of_polyTime {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : ComputableInPolyTime f encIn encOut) :
    ∃ K E : ℕ, ComputableInTimeAndSpace f encIn encOut
      (fun a => K * ((encIn a).length + 1) ^ E) (fun a => K * ((encIn a).length + 1) ^ E) := by
  obtain ⟨t, s, ht, hs, hc⟩ := h.exists_bounds
  obtain ⟨c₁, d₁, h₁⟩ := Cslib.polynomiallyBounded_iff_le.1 ht
  obtain ⟨c₂, d₂, h₂⟩ := Cslib.polynomiallyBounded_iff_le.1 hs
  refine ⟨c₁ + c₂, d₁ + d₂, hc.mono (fun a => ?_) (fun a => ?_)⟩
  · refine (h₁ _).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  · refine (h₂ _).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ### The solver on degree-8 problems -/

/-- The solver input's own pad `(|x| + 2)^{10 C}`. -/
def pad8 (C : ℕ) (x : Input) : ℕ := ((encInS x).length + 2) ^ (C * 10)

/-- The solver, cut off at the pad `pad8 C x`. -/
def solve8 (C : ℕ) (solve : Input → Output) (x : Input) : Output :=
  MaxCut.TM.padSolve C solve (pad8 C x, x)

theorem solve8_eq (C : ℕ) (solve : Input → Output) {x : Input} (h : x.1.2.1 = 8) :
    solve8 C solve x = solve x := by
  unfold solve8 MaxCut.TM.padSolve
  rw [ite_eq_left_iff.2 (fun h' => absurd ?_ h')]
  have := timeBound_le_pow' C x
  rw [h] at this
  exact this

theorem pad8_polyTime (C : ℕ) : ComputableInPolyTime (pad8 C) encInS encUnary := by
  unfold pad8
  have hl := ComputableInPolyTime.encoding_length encInS
  have h2 : ComputableInPolyTime (fun x : Input => (encInS x).length + 2) encInS encUnary :=
    ComputableInPolyTime.unary_add' hl (ComputableInPolyTime.const 2)
  exact (ComputableInPolyTime.unary_pow (C * 10)).comp h2

/-- **The cut-off solver is computable in polynomial time.** -/
theorem solve8_polyTime {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length)) :
    ComputableInPolyTime (solve8 C solve) encInS (encOption MaxCut.TM.encRP) := by
  have h := MaxCut.TM.padSolve_polyTime hC hs
  rw [MaxCut.TM.encOutput_eq', encInput_eq_encInS] at h
  exact h.comp ((pad8_polyTime C).prod ComputableInPolyTime.id')

@[fun_prop]
theorem solve8_polyTime' {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length))
    {α : Type} {input : α ↪ List Bool} {f : α → Input} (hf : ComputableInPolyTime f input encInS) :
    ComputableInPolyTime (fun a => solve8 C solve (f a)) input (encOption MaxCut.TM.encRP) :=
  (solve8_polyTime hC hs).comp hf

/-! ### The capped slack -/

/-- `ν_c 2^{min(⌊κT⌋₊, κ n)} (1 + {κT})`. -/
def slackC (nuc : ℚ) (κ n : ℕ) (T : ℚ) : ℚ :=
  nuc * ((2 : ℚ) ^ (min (κ * n) (⌊(κ : ℚ) * T⌋).toNat) * (1 + Int.fract ((κ : ℚ) * T)))

/-- **The capped slack is the slack on `[0, n]`.** -/
theorem slackQ_eq_slackC {d m : ℕ} (Q : QPar d m) (n : ℕ) {T : ℚ} (h0 : 0 ≤ T)
    (h1 : T ≤ n) : slackQ Q T = slackC Q.nuc Q.kappa n T := by
  unfold slackQ slackC
  have hf0 : 0 ≤ ⌊(Q.kappa : ℚ) * T⌋ := Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) h0)
  have hf1 : ⌊(Q.kappa : ℚ) * T⌋ ≤ ((Q.kappa * n : ℕ) : ℤ) := by
    have : (Q.kappa : ℚ) * T ≤ ((Q.kappa * n : ℕ) : ℚ) := by
      push_cast; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h := Int.floor_le_floor this
    rwa [Int.floor_natCast] at h
  have hmin : min (Q.kappa * n) (⌊(Q.kappa : ℚ) * T⌋).toNat = (⌊(Q.kappa : ℚ) * T⌋).toNat :=
    min_eq_right (by omega)
  rw [hmin]
  congr 2
  rw [← zpow_natCast, Int.toNat_of_nonneg hf0]

theorem slackC_polyTime :
    ComputableInPolyTime (fun p : ℚ × (ℕ × ℕ) × ℚ => slackC p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair encRat (encPair (encPair encUnary encUnary) encRat)) encRat := by
  unfold slackC Int.fract
  have hκ : ComputableInPolyTime (fun p : ℚ × (ℕ × ℕ) × ℚ => p.2.1.1)
      (encPair encRat (encPair (encPair encUnary encUnary) encRat)) encUnary := by polytime
  have hn : ComputableInPolyTime (fun p : ℚ × (ℕ × ℕ) × ℚ => p.2.1.2)
      (encPair encRat (encPair (encPair encUnary encUnary) encRat)) encUnary := by polytime
  have hx : ComputableInPolyTime (fun p : ℚ × (ℕ × ℕ) × ℚ => (p.2.1.1 : ℚ) * p.2.2)
      (encPair encRat (encPair (encPair encUnary encUnary) encRat)) encRat :=
    ComputableInPolyTime.rat_mul' (unaryCastQ_polyTime' hκ) (by polytime)
  have hfl := ComputableInPolyTime.rat_floor' hx
  have htn := ComputableInPolyTime.intBin_toNat.comp hfl
  have hmin : ComputableInPolyTime (fun p : ℚ × (ℕ × ℕ) × ℚ =>
      min (p.2.1.1 * p.2.1.2) (⌊(p.2.1.1 : ℚ) * p.2.2⌋).toNat)
      (encPair encRat (encPair (encPair encUnary encUnary) encRat)) encUnary :=
    ComputableInPolyTime.binary_min_unary.comp ((ComputableInPolyTime.unary_mul' hκ hn).prod htn)
  have hfq : ComputableInPolyTime (fun p : ℚ × (ℕ × ℕ) × ℚ => ((⌊(p.2.1.1 : ℚ) * p.2.2⌋ : ℤ) : ℚ))
      (encPair encRat (encPair (encPair encUnary encUnary) encRat)) encRat :=
    ComputableInPolyTime.rat_intCast.comp hfl
  have hpow : ComputableInPolyTime (fun p : ℚ × (ℕ × ℕ) × ℚ =>
      (2 : ℚ) ^ min (p.2.1.1 * p.2.1.2) (⌊(p.2.1.1 : ℚ) * p.2.2⌋).toNat)
      (encPair encRat (encPair (encPair encUnary encUnary) encRat)) encRat :=
    ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hmin
  have hfr := ComputableInPolyTime.rat_sub' hx hfq
  have h1 := ComputableInPolyTime.rat_add' (ComputableInPolyTime.const (1 : ℚ)) hfr
  exact ComputableInPolyTime.rat_mul' (by polytime) (ComputableInPolyTime.rat_mul' hpow h1)

@[fun_prop]
theorem slackC_polyTime' {α : Type} {input : α ↪ List Bool} {nuc T : α → ℚ} {κ n : α → ℕ}
    (h₁ : ComputableInPolyTime nuc input encRat) (h₂ : ComputableInPolyTime κ input encUnary)
    (h₃ : ComputableInPolyTime n input encUnary) (h₄ : ComputableInPolyTime T input encRat) :
    ComputableInPolyTime (fun a => slackC (nuc a) (κ a) (n a) (T a)) input encRat :=
  slackC_polyTime.comp (h₁.prod ((h₂.prod h₃).prod h₄))

/-! ### The rational binary search -/

theorem bloop_eq_iterate (t : ℚ → Bool) :
    ∀ (k : ℕ) (p : ℚ × ℚ), Deficit.bloop t k p = (Deficit.bstep t)^[k] p
  | 0, _ => rfl
  | k + 1, p => by
    rw [Function.iterate_succ_apply]
    exact bloop_eq_iterate t k _

/-- A dyadic multiple `n a / 2^i` of `n`, `a ≤ 2^i`. -/
def DyOK (n i : ℕ) (q : ℚ) : Prop := ∃ a : ℕ, a ≤ 2 ^ i ∧ q = (n : ℚ) * a / 2 ^ i

theorem dyOK_succ_left {n i : ℕ} {q : ℚ} (h : DyOK n i q) : DyOK n (i + 1) q := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨2 * a, by rw [pow_succ]; omega, ?_⟩
  rw [pow_succ]; push_cast; field_simp

theorem dyOK_mid {n i : ℕ} {q r : ℚ} (hq : DyOK n i q) (hr : DyOK n i r) :
    DyOK n (i + 1) ((q + r) / 2) := by
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨b, hb, rfl⟩ := hr
  refine ⟨a + b, by rw [pow_succ]; omega, ?_⟩
  rw [pow_succ]; push_cast; field_simp

theorem iterate_dy (t : ℚ → Bool) (n : ℕ) :
    ∀ i, DyOK n i ((Deficit.bstep t)^[i] (0, n)).1 ∧ DyOK n i ((Deficit.bstep t)^[i] (0, n)).2
  | 0 => ⟨⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩⟩
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := iterate_dy t n i
    unfold Deficit.bstep
    split_ifs
    · exact ⟨dyOK_succ_left h1, dyOK_mid h1 h2⟩
    · exact ⟨dyOK_mid h1 h2, dyOK_succ_left h2⟩

theorem ht_natDiv_le (x y : ℕ) (hy : 0 < y) : MaxCut.TM.ht ((x : ℚ) / y) ≤ x + y := by
  have e : ((x : ℚ) / y) = Rat.divInt x y := by
    rw [← Rat.intCast_div_eq_divInt]; push_cast; rfl
  rw [e]
  unfold MaxCut.TM.ht
  have hd : ((Rat.divInt x y).den : ℤ) ∣ (y : ℤ) := Rat.den_dvd x y
  have hd' : (Rat.divInt x y).den ≤ y := Nat.le_of_dvd hy (by exact_mod_cast hd)
  have hn : (Rat.divInt x y).num ∣ (x : ℤ) := Rat.num_dvd x (by exact_mod_cast hy.ne')
  have hn' : (Rat.divInt x y).num.natAbs ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0; simp
    · have := Int.natAbs_dvd_natAbs.2 hn
      simp only [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd h0 this
  omega

theorem length_encRat_dy {n i : ℕ} {q : ℚ} (h : DyOK n i q) :
    (encRat q).length ≤ 3 * (n + i) + 6 := by
  obtain ⟨a, ha, rfl⟩ := h
  have e : (n : ℚ) * a / 2 ^ i = ((n * a : ℕ) : ℚ) / ((2 ^ i : ℕ) : ℚ) := by push_cast; rfl
  rw [e]
  refine (MaxCut.TM.length_encRat_le_ht _).trans ?_
  have h1 := ht_natDiv_le (n * a) (2 ^ i) (Nat.two_pow_pos i)
  have h2 : n * a + 2 ^ i ≤ (n + 1) * 2 ^ i := by
    have := Nat.mul_le_mul_left n ha; rw [add_mul, one_mul]; omega
  have h3 : (n + 1) * 2 ^ i < 2 ^ (n + 1 + i) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (Nat.two_pow_pos i)
  have h4 : (MaxCut.TM.ht (((n * a : ℕ) : ℚ) / ((2 ^ i : ℕ) : ℚ))).size ≤ n + 1 + i :=
    Nat.size_le.2 (lt_of_le_of_lt (h1.trans h2) h3)
  omega

/-- The search on its argument tuple `(p, (n, steps))`. -/
def bLH {π : Type} (tF : π → ℚ → Bool) (y : π × ℕ × ℕ) : ℚ × ℚ :=
  Deficit.bsearchLH (tF y.1) y.2.1 y.2.2

section Search

variable {π : Type} {encP : π ↪ List Bool} {tF : π → ℚ → Bool}

/-- **The rational binary search with a polynomial-time test family**, with `n` and the number of
steps in unary. -/
theorem bLH_polyTime
    (ht : ComputableInPolyTime (fun q : π × ℚ => tF q.1 q.2) (encPair encP encRat) encBool) :
    ComputableInPolyTime (bLH tF) (encPair encP (encPair encUnary encUnary))
      (encPair encRat encRat) := by
  set E := encPair encP (encPair encUnary encUnary)
  have hmid : ComputableInPolyTime (fun p : π × (ℚ × ℚ) => (p.1, (p.2.1 + p.2.2) / 2))
      (encPair encP (encPair encRat encRat)) (encPair encP encRat) := by polytime
  have htm := ht.comp hmid
  have hstep : ComputableInPolyTime (fun p : π × (ℚ × ℚ) => Deficit.bstep (tF p.1) p.2)
      (encPair encP (encPair encRat encRat)) (encPair encRat encRat) := by
    have e : (fun p : π × (ℚ × ℚ) => Deficit.bstep (tF p.1) p.2) = fun p =>
        if tF p.1 ((p.2.1 + p.2.2) / 2) = true then (p.2.1, (p.2.1 + p.2.2) / 2)
        else ((p.2.1 + p.2.2) / 2, p.2.2) := by
      funext p; rfl
    rw [e]
    exact htm.ite' (by polytime) (by polytime)
  have hn : ComputableInPolyTime (fun y : π × ℕ × ℕ => y.2.1) E encUnary := by polytime
  have hnq : ComputableInPolyTime (fun y : π × ℕ × ℕ => (y.2.1 : ℚ)) E encRat :=
    unaryCastQ_polyTime' hn
  have hloop : ComputableInPolyTime
      (fun y : π × ℕ × ℕ => (Deficit.bstep (tF y.1))^[y.2.2] ((0 : ℚ), (y.2.1 : ℚ))) E
      (encPair encRat encRat) := by
    refine ComputableInPolyTime.iterateWith (encPar := encP) (par := fun y : π × ℕ × ℕ => y.1)
      (step := fun p s => Deficit.bstep (tF p) s) (count := fun y : π × ℕ × ℕ => y.2.2)
      (init := fun y : π × ℕ × ℕ => ((0 : ℚ), (y.2.1 : ℚ))) (by polytime) (by polytime)
      ((ComputableInPolyTime.const (0 : ℚ)).prod hnq) hstep
      (bound := fun y => 9 * (y.2.1 + y.2.2) + 19) ?_ ?_
    · refine PolyBounded.of_forall_le 28 1 fun y => ?_
      simp only [E, length_encPair, encUnary_apply, List.length_replicate, pow_one]
      omega
    · intro y i hi
      obtain ⟨h1, h2⟩ := iterate_dy (tF y.1) y.2.1 i
      have l1 := length_encRat_dy h1
      have l2 := length_encRat_dy h2
      simp only [length_encPair]
      have : i ≤ y.2.2 := hi
      nlinarith
  have hb := ht.comp ((ComputableInPolyTime.fst encP (encPair encUnary encUnary)).prod hnq)
  have hb0 := ht.comp ((ComputableInPolyTime.fst encP (encPair encUnary encUnary)).prod
    (ComputableInPolyTime.const (0 : ℚ)))
  have e : bLH tF = fun y : π × ℕ × ℕ =>
      if tF y.1 (y.2.1 : ℚ) = true then
        (if tF y.1 0 = true then ((0 : ℚ), (0 : ℚ))
          else (Deficit.bstep (tF y.1))^[y.2.2] ((0 : ℚ), (y.2.1 : ℚ)))
      else ((y.2.1 : ℚ), (y.2.1 : ℚ)) := by
    funext y
    unfold bLH Deficit.bsearchLH
    rw [bloop_eq_iterate]
  rw [e]
  exact hb.ite' (hb0.ite' (ComputableInPolyTime.const _) hloop) (hnq.prod hnq)

end Search

/-- The ends stay in `[0, n]`, in order. -/
theorem iterate_mem (t : ℚ → Bool) (n : ℕ) : ∀ i,
    0 ≤ ((Deficit.bstep t)^[i] (0, n)).1 ∧
      ((Deficit.bstep t)^[i] (0, n)).1 ≤ ((Deficit.bstep t)^[i] (0, n)).2 ∧
      ((Deficit.bstep t)^[i] (0, n)).2 ≤ n
  | 0 => ⟨le_rfl, Nat.cast_nonneg _, le_rfl⟩
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := iterate_mem t n i
    generalize (Deficit.bstep t)^[i] (0, (n : ℚ)) = s at h1 h2 h3 ⊢
    unfold Deficit.bstep
    split_ifs
    · exact ⟨h1, by simp only; linarith, by simp only; linarith⟩
    · exact ⟨by simp only; linarith, by simp only; linarith, h3⟩

theorem iterate_congr {t t' : ℚ → Bool} {n : ℕ} (h : ∀ T : ℚ, 0 ≤ T → T ≤ n → t T = t' T) :
    ∀ i, (Deficit.bstep t)^[i] (0, n) = (Deficit.bstep t')^[i] (0, n)
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← iterate_congr h i]
    obtain ⟨h1, h2, h3⟩ := iterate_mem t n i
    generalize (Deficit.bstep t)^[i] (0, (n : ℚ)) = s at h1 h2 h3 ⊢
    unfold Deficit.bstep
    rw [h _ (by linarith) (by linarith)]

/-- **Tests that agree on `[0, n]` give the same search.** -/
theorem bsearchLH_congr {t t' : ℚ → Bool} {n : ℕ} (h : ∀ T : ℚ, 0 ≤ T → T ≤ n → t T = t' T)
    (steps : ℕ) : Deficit.bsearchLH t n steps = Deficit.bsearchLH t' n steps := by
  unfold Deficit.bsearchLH
  rw [h n (Nat.cast_nonneg _) le_rfl, h 0 le_rfl (Nat.cast_nonneg _), bloop_eq_iterate,
    bloop_eq_iterate, iterate_congr h]

/-- The upper end of the search is in `[0, n]`. -/
theorem bsearchLH_snd_mem (t : ℚ → Bool) (n steps : ℕ) :
    0 ≤ (Deficit.bsearchLH t n steps).2 ∧ (Deficit.bsearchLH t n steps).2 ≤ n := by
  unfold Deficit.bsearchLH
  rw [bloop_eq_iterate]
  obtain ⟨h1, h2, h3⟩ := iterate_mem t n steps
  split_ifs
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · exact ⟨by linarith, h3⟩
  · exact ⟨Nat.cast_nonneg _, le_rfl⟩

/-! ### Rationals, the query rounding and the solver accuracy -/

section Rat

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop]
theorem rabs_polyTime' {f : α → ℚ} (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a => |f a|) input encRat := by
  simp only [abs_eq_max_neg]; polytime

theorem intCeil_eq (x : ℚ) : ⌈x⌉ = -⌊-x⌋ := by rw [Int.floor_neg]; ring

@[fun_prop]
theorem intCeil_polyTime' {f : α → ℚ} (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a => ⌈f a⌉) input encIntBin := by
  simp only [intCeil_eq]
  have h := ComputableInPolyTime.rat_floor' (ComputableInPolyTime.rat_neg' hf)
  exact ComputableInPolyTime.intBin_neg.comp h

theorem clog_four_eq (x : ℕ) : Nat.clog 4 x = (Nat.clog 2 x + 1) / 2 := by
  have key : ∀ k, Nat.clog 4 x ≤ k ↔ (Nat.clog 2 x + 1) / 2 ≤ k := by
    intro k
    rw [Nat.clog_le_iff_le_pow (by norm_num), show (4 : ℕ) ^ k = 2 ^ (2 * k) by
      rw [pow_mul]; norm_num, ← Nat.clog_le_iff_le_pow (by norm_num)]
    omega
  exact le_antisymm ((key _).2 le_rfl) (by have := (key (Nat.clog 4 x)).1 le_rfl; exact this)

theorem qExp_polyTime' {ν γ : α → ℚ} {m : α → ℕ} (hν : ComputableInPolyTime ν input encRat)
    (hγ : ComputableInPolyTime γ input encRat) (hm : ComputableInPolyTime m input encUnary) :
    ComputableInPolyTime (fun a => Bit.qExp (ν a) (γ a) (m a)) input encUnary := by
  unfold Bit.qExp
  simp only [clog_four_eq]
  have h1 : ComputableInPolyTime (fun a => ⌈(m a : ℚ) / (ν a * γ a) ^ 2⌉₊) input encNat :=
    MaxCut.TM.natCeil_polyTime' (by have := unaryCastQ_polyTime' hm; polytime)
  have h2 := ComputableInPolyTime.binary_clog_two.comp h1
  exact (ComputableInPolyTime.unary_div_const 2).comp
    (ComputableInPolyTime.unary_add' h2 (ComputableInPolyTime.const 1))

@[fun_prop]
theorem gammaQ_polyTime' {ν γ : α → ℚ} {m : α → ℕ} (hν : ComputableInPolyTime ν input encRat)
    (hγ : ComputableInPolyTime γ input encRat) (hm : ComputableInPolyTime m input encUnary) :
    ComputableInPolyTime (fun a => Bit.gammaQ (ν a) (γ a) (m a)) input encRat := by
  unfold Bit.gammaQ
  have := qExp_polyTime' hν hγ hm
  polytime

/-- The rounded query `[θ]_q` as a list of `m` rationals. -/
def roundQL (m : ℕ) (ν γ : ℚ) (θ : List ℚ) : List ℚ :=
  (List.range m).map fun i =>
    Bit.gammaQ ν γ m * ((⌈θ.getD i 0 / Bit.gammaQ ν γ m - 1 / 2⌉ : ℤ) : ℚ)

theorem roundQ_eq (m : ℕ) (ν γ : ℚ) (θ : List ℚ) (i : Fin m) :
    roundQ m ν γ θ i = (roundQL m ν γ θ).getD i 0 := by
  have h : ∀ f : ℕ → ℚ, ((List.range m).map f).getD i 0 = f i := fun f => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]; rfl
  unfold roundQL
  rw [h]
  rfl

@[fun_prop]
theorem roundQL_polyTime' {m : α → ℕ} {ν γ : α → ℚ} {θ : α → List ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hν : ComputableInPolyTime ν input encRat)
    (hγ : ComputableInPolyTime γ input encRat) (hθ : ComputableInPolyTime θ input (encList encRat)) :
    ComputableInPolyTime (fun a => roundQL (m a) (ν a) (γ a) (θ a)) input (encList encRat) := by
  unfold roundQL
  have hg : ComputableInPolyTime (fun q : α × ℕ => Bit.gammaQ (ν q.1) (γ q.1) (m q.1))
      (encPair input encUnary) encRat :=
    gammaQ_polyTime' (hν.comp (ComputableInPolyTime.fst _ _))
      (hγ.comp (ComputableInPolyTime.fst _ _)) (hm.comp (ComputableInPolyTime.fst _ _))
  have hθ' : ComputableInPolyTime (fun q : α × ℕ => θ q.1) (encPair input encUnary)
      (encList encRat) := hθ.comp (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun q : α × ℕ =>
      ⌈(θ q.1).getD q.2 0 / Bit.gammaQ (ν q.1) (γ q.1) (m q.1) - 1 / 2⌉) (encPair input encUnary)
      encIntBin := intCeil_polyTime' (by polytime)
  have hf : ComputableInPolyTime (fun q : α × ℕ => Bit.gammaQ (ν q.1) (γ q.1) (m q.1) *
      ((⌈(θ q.1).getD q.2 0 / Bit.gammaQ (ν q.1) (γ q.1) (m q.1) - 1 / 2⌉ : ℤ) : ℚ))
      (encPair input encUnary) encRat :=
    ComputableInPolyTime.rat_mul' hg (ComputableInPolyTime.rat_intCast.comp hc)
  exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' (by polytime)

@[fun_prop]
theorem deltaQ_polyTime' {κ : α → ℕ} {γ : α → ℚ} (hκ : ComputableInPolyTime κ input encUnary)
    (hγ : ComputableInPolyTime γ input encRat) :
    ComputableInPolyTime (fun a => deltaQ (κ a) (γ a)) input encRat := by
  unfold deltaQ
  have := unaryCastQ_polyTime' hκ
  polytime

/-- The evaluator's solver accuracy, from its fields. -/
theorem gsQ_eq {d m : ℕ} (Q : QPar d m) (γ : ℚ) :
    gsQ Q γ = min (Q.nuc * deltaQ Q.kappa γ / 2) ((Q.nur * deltaQ Q.kappa γ) ^ 2) := rfl

end Rat

end SparseMean.TM
