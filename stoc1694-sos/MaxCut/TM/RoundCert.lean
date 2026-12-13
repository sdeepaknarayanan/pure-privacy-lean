module

public import MaxCut.TM.Round
public import MaxCut.TM.WalkCert
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

/-!
# Polynomial-time certificates for the rounding

The family of `keysL n js` has `(n + 1) 2^{|js|}` members, and a conditioning step at most
multiplies the heights of the table's values to the fourth power. Both are polynomial once the
number of steps `h` satisfies `2^h ≤ N` for the unary pad `N`, which `capL N` ensures.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver

namespace MaxCut.TM

/-! ### Equality of bit strings -/

theorem bitsEq_polyTime : ComputableInPolyTime (fun p : List Bool × List Bool ↦ decide (p.1 = p.2))
    (encPair encBits encBits) encBool :=
  (ComputableInO.eq encBits).computableInPolyTime
    (.of_forall_le 1 2 fun p ↦ by simp only [length_encPair]; nlinarith) .self

@[fun_prop]
theorem bitsEq_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input encBits) :
    ComputableInPolyTime (fun a ↦ decide (f a = g a)) input encBool := bitsEq_polyTime.comp (hf.prod hg)

/-! ### Indicators and tables -/

theorem flipAt_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ flipAt p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encBits) encBits := by
  unfold flipAt
  polytime

@[fun_prop]
theorem flipAt_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ} {b : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hb : ComputableInPolyTime b input encBits) :
    ComputableInPolyTime (fun a ↦ flipAt (f a) (g a) (b a)) input encBits :=
  flipAt_polyTime.comp ((hf.prod hg).prod hb)

theorem unitL_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ unitL p.1 p.2) (encPair encUnary encUnary)
    encBits := by
  unfold unitL
  polytime

@[fun_prop]
theorem unitL_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ unitL (f a) (g a)) input encBits := unitL_polyTime.comp (hf.prod hg)

theorem emptyL_polyTime : ComputableInPolyTime emptyL encUnary encBits := by
  unfold emptyL
  polytime

@[fun_prop]
theorem emptyL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ emptyL (f a)) input encBits := emptyL_polyTime.comp hf

/-- Tables of values on indicators. -/
abbrev encTab : List (List Bool × ℚ) ↪ List Bool := encList (encPair encBits encRat)

theorem lookupL_polyTime : ComputableInPolyTime (fun p : List (List Bool × ℚ) × List Bool ↦ lookupL p.1 p.2)
    (encPair encTab encBits) encRat := by
  unfold lookupL
  have hf : ComputableInPolyTime (fun p : List (List Bool × ℚ) × List Bool ↦
      p.1.find? fun e ↦ decide (e.1 = p.2)) (encPair encTab encBits) (encOption (encPair encBits encRat)) :=
    ComputableInPolyTime.findWith (test := fun q : List Bool × (List Bool × ℚ) ↦ decide (q.2.1 = q.1))
      (by polytime) (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
  have e : (fun p : List (List Bool × ℚ) × List Bool ↦
      ((p.1.find? fun e ↦ decide (e.1 = p.2)).map Prod.snd).getD 0) = fun p ↦
      (p.1.find? fun e ↦ decide (e.1 = p.2)).elim 0 fun e ↦ e.2 := by
    funext p; cases p.1.find? fun e ↦ decide (e.1 = p.2) <;> rfl
  rw [e]
  exact ComputableInPolyTime.optionElimWithInput hf (by polytime) (by polytime)

@[fun_prop]
theorem lookupL_polyTime' {α : Type} {input : α ↪ List Bool} {t : α → List (List Bool × ℚ)}
    {b : α → List Bool}
    (ht : ComputableInPolyTime t input encTab) (hb : ComputableInPolyTime b input encBits) :
    ComputableInPolyTime (fun a ↦ lookupL (t a) (b a)) input encRat := lookupL_polyTime.comp (ht.prod hb)

/-! ### The decoded table and one step -/

theorem t0L_elim (n D : ℕ) (θ : ℚ) (dout : Output) (β : List Bool) :
    t0L n D θ dout β = dout.elim (if β.all (fun x ↦ !x) then 1 else 0) fun out ↦
      (1 - θ) * (if (β.filter id).length ≤ D then coeffQL n out (β.map fun x ↦ if x then 1 else 0) else 0) +
        θ * (if β.all (fun x ↦ !x) then 1 else 0) := by
  unfold t0L; cases dout <;> rfl

theorem t0L_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℚ × Output) × List Bool ↦ t0L p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encRat encOut')) encBits) encRat := by
  simp only [t0L_elim]
  exact ComputableInPolyTime.optionElimWithInput (encB := encRP) (by polytime) (by polytime) (by polytime)

@[fun_prop]
theorem t0L_polyTime' {α : Type} {input : α ↪ List Bool} {f D : α → ℕ} {θ : α → ℚ} {o : α → Output}
    {b : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hD : ComputableInPolyTime D input encUnary)
    (hθ : ComputableInPolyTime θ input encRat) (ho : ComputableInPolyTime o input encOut')
    (hb : ComputableInPolyTime b input encBits) :
    ComputableInPolyTime (fun a ↦ t0L (f a) (D a) (θ a) (o a) (b a)) input encRat :=
  t0L_polyTime.comp (((hf.prod hD).prod (hθ.prod ho)).prod hb)

/-- The sign drawn at a step. -/
def levC (n q : ℕ) (tab : List (List Bool × ℚ)) (j : ℕ) (l : List Bool) : Bool :=
  signDrawL q ((lookupL tab (emptyL n) + lookupL tab (unitL n j)) / 2) l

/-- The probability of that sign. -/
def levP (n q : ℕ) (tab : List (List Bool × ℚ)) (j : ℕ) (l : List Bool) : ℚ :=
  (lookupL tab (emptyL n) + sgnQ (levC n q tab j l) * lookupL tab (unitL n j)) / 2

theorem levelL_eq' (n q : ℕ) (tab : List (List Bool × ℚ)) (j : ℕ) (l : List Bool) :
    levelL n q tab j l = if levP n q tab j l = 0 then tab else
      tab.map fun e ↦ (e.1, (e.2 + sgnQ (levC n q tab j l) * lookupL tab (flipAt n j e.1)) / 2 /
        levP n q tab j l) := rfl

@[fun_prop]
theorem signDrawL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat)
    (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ signDrawL (f a) (g a) (l a)) input encBool :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℚ) × List Bool ↦ signDrawL p.1.1 p.1.2 p.2)
    (g := fun a ↦ ((f a, g a), l a)) signDrawL_polyTime ((hf.prod hg).prod hl)

abbrev encLev : (ℕ × ℕ) × List (List Bool × ℚ) × ℕ × List Bool ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encTab (encPair encUnary encBits))

theorem levC_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool × ℚ) × ℕ × List Bool ↦
    levC p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) encLev encBool := by
  unfold levC; polytime

@[fun_prop]
theorem levC_polyTime' {α : Type} {input : α ↪ List Bool} {f q j : α → ℕ}
    {t : α → List (List Bool × ℚ)} {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hq : ComputableInPolyTime q input encUnary)
    (ht : ComputableInPolyTime t input encTab) (hj : ComputableInPolyTime j input encUnary)
    (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ levC (f a) (q a) (t a) (j a) (l a)) input encBool :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ) × List (List Bool × ℚ) × ℕ × List Bool ↦
    levC p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) (g := fun a ↦ ((f a, q a), (t a, (j a, l a))))
    levC_polyTime ((hf.prod hq).prod (ht.prod (hj.prod hl)))

theorem sgnQ_polyTime : ComputableInPolyTime sgnQ encBool encRat := by
  unfold sgnQ; polytime

@[fun_prop]
theorem sgnQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f input encBool) :
    ComputableInPolyTime (fun a ↦ sgnQ (f a)) input encRat := sgnQ_polyTime.comp hf

theorem levP_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool × ℚ) × ℕ × List Bool ↦
    levP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) encLev encRat := by
  unfold levP; polytime

@[fun_prop]
theorem levP_polyTime' {α : Type} {input : α ↪ List Bool} {f q j : α → ℕ}
    {t : α → List (List Bool × ℚ)} {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hq : ComputableInPolyTime q input encUnary)
    (ht : ComputableInPolyTime t input encTab) (hj : ComputableInPolyTime j input encUnary)
    (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ levP (f a) (q a) (t a) (j a) (l a)) input encRat :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ) × List (List Bool × ℚ) × ℕ × List Bool ↦
    levP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) (g := fun a ↦ ((f a, q a), (t a, (j a, l a))))
    levP_polyTime ((hf.prod hq).prod (ht.prod (hj.prod hl)))

theorem levelL_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool × ℚ) × ℕ × List Bool ↦
    levelL p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) encLev encTab := by
  simp only [levelL_eq']
  polytime

/-! ### The family, capped by the pad -/

/-- Every member has length `n`, and there are `(n + 1) 2^i` of them. -/
theorem keysL_shape (n : ℕ) (js : List ℕ) :
    (∀ β ∈ js.foldl (keyStep n) (baseKeys n), β.length = n) ∧
      (js.foldl (keyStep n) (baseKeys n)).length = (n + 1) * 2 ^ js.length := by
  suffices h : ∀ (K : List (List Bool)), (∀ β ∈ K, β.length = n) →
      (∀ β ∈ js.foldl (keyStep n) K, β.length = n) ∧
        (js.foldl (keyStep n) K).length = K.length * 2 ^ js.length by
    obtain ⟨h1, h2⟩ := h (baseKeys n) (fun β hβ ↦ by
      rcases List.mem_cons.1 hβ with rfl | hβ
      · simp [emptyL]
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hβ; simp [unitL])
    refine ⟨h1, ?_⟩
    rw [h2]; simp [baseKeys]
  induction js with
  | nil => intro K hK; simpa using hK
  | cons j js ih =>
    intro K hK
    rw [List.foldl_cons]
    have hK' : ∀ β ∈ keyStep n K j, β.length = n := by
      intro β hβ
      rcases List.mem_append.1 hβ with hβ | hβ
      · exact hK β hβ
      · obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hβ; exact length_flipAt _ _ _
    obtain ⟨h1, h2⟩ := ih _ hK'
    refine ⟨h1, ?_⟩
    rw [h2, keyStep, List.length_append, List.length_map, List.length_cons, pow_succ]
    ring

theorem length_encList_bits {n : ℕ} (K : List (List Bool)) (hK : ∀ β ∈ K, β.length = n) :
    (encList encBits K).length = K.length * (2 * n + 1) := by
  rw [Turing.MultiTapeTM.length_encList]
  have : ∀ β ∈ K, 2 * (encBits β).length + 1 = 2 * n + 1 := fun β hβ ↦ by
    simp [encBits_apply, hK β hβ]
  rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul]

theorem two_pow_log_le (N : ℕ) : 2 ^ Nat.log 2 N ≤ N + 1 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  · exact (Nat.pow_log_le_self 2 hN.ne').trans (Nat.le_succ N)

theorem keyStep_polyTime : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ ↦ keyStep p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList encBits)) encUnary) (encList encBits) := by
  unfold keyStep; polytime

theorem baseKeys_polyTime : ComputableInPolyTime baseKeys encUnary (encList encBits) := by
  unfold baseKeys; polytime

theorem keysCap_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ ↦ keysL p.1.1 (p.2.take (Nat.log 2 p.1.2)))
      (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encBits) := by
  unfold keysL
  have hlog : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ ↦ Nat.log 2 p.1.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary :=
    ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encP := encUnary) (par := fun p ↦ p.1.1) (step := keyStep)
    (B := fun p ↦ (p.1.1 + 1) * (p.1.2 + 1) * (2 * p.1.1 + 1))
    (by polytime) (ComputableInPolyTime.listTakeWithInput (by polytime) hlog)
    (baseKeys_polyTime.comp (by polytime)) (keyStep_polyTime.comp ?_) ?_ ?_
  · polytime
  · refine PolyBounded.of_forall_le 3 3 fun p ↦ ?_
    set L := (encPair (encPair encUnary encUnary) (encList encUnary) p).length
    have hn : p.1.1 ≤ L := by simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hN : p.1.2 ≤ L := by simp only [L, length_encPair, encUnary_apply, List.length_replicate]; omega
    calc (p.1.1 + 1) * (p.1.2 + 1) * (2 * p.1.1 + 1) ≤ (L + 1) * (L + 1) * (2 * (L + 1)) := by
          gcongr <;> omega
      _ ≤ 3 * (L + 1) ^ 3 := by nlinarith
  · intro p i hi
    set js := (p.2.take (Nat.log 2 p.1.2)).take i
    obtain ⟨h1, h2⟩ := keysL_shape p.1.1 js
    simp only [Function.comp]
    rw [length_encList_bits _ h1, h2]
    have hlen : js.length ≤ Nat.log 2 p.1.2 := by
      simp only [js, List.length_take]; omega
    have hp : 2 ^ js.length ≤ p.1.2 + 1 :=
      (Nat.pow_le_pow_right (by norm_num) hlen).trans (two_pow_log_le _)
    calc (p.1.1 + 1) * 2 ^ js.length * (2 * p.1.1 + 1) ≤ (p.1.1 + 1) * (p.1.2 + 1) * (2 * p.1.1 + 1) := by
          gcongr

/-! ### Heights of the conditioned tables -/

theorem ht_div_le (a b : ℚ) : ht (a / b) ≤ ht a * ht b := by
  unfold ht
  have h1 := Rat.natAbs_num_div_le a b
  have h2 := Rat.den_div_le a b
  have h3 : max b.num.natAbs 1 ≤ b.num.natAbs + b.den := by have := b.den_pos; omega
  have h4 : a.den * max b.num.natAbs 1 ≤ a.den * (b.num.natAbs + b.den) := Nat.mul_le_mul_left _ h3
  have e : (a.num.natAbs + a.den) * (b.num.natAbs + b.den) = a.num.natAbs * b.num.natAbs +
      a.num.natAbs * b.den + a.den * (b.num.natAbs + b.den) := by ring
  rw [e]
  have := Nat.zero_le (a.num.natAbs * b.num.natAbs)
  omega

theorem ht_neg (y : ℚ) : ht (-y) = ht y := by simp [ht]

theorem ht_sgnQ_mul (c : Bool) (y : ℚ) : ht (sgnQ c * y) = ht y := by
  cases c <;> simp [sgnQ, ht_neg]

theorem ht_lookupL {tab : List (List Bool × ℚ)} {X : ℕ} (hX : 9 ≤ X) (h : ∀ e ∈ tab, 9 * ht e.2 ≤ X)
    (β : List Bool) : 9 * ht (lookupL tab β) ≤ X := by
  unfold lookupL
  cases hf : tab.find? (fun e ↦ decide (e.1 = β)) with
  | none => simp [ht]; omega
  | some e => simpa using h e (List.mem_of_find?_eq_some hf)

theorem levelL_inv {n q : ℕ} {tab : List (List Bool × ℚ)} {X : ℕ} (hX : 9 ≤ X)
    (h : ∀ e ∈ tab, 9 * ht e.2 ≤ X) (j : ℕ) (l : List Bool) :
    (levelL n q tab j l).map Prod.fst = tab.map Prod.fst ∧
      ∀ e ∈ levelL n q tab j l, 9 * ht e.2 ≤ X ^ 4 := by
  have hX4 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  rw [levelL_eq']
  split_ifs with hp
  · exact ⟨rfl, fun e he ↦ (h e he).trans hX4⟩
  · refine ⟨by simp [List.map_map, Function.comp_def], fun e he ↦ ?_⟩
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    simp only
    set a := e0.2
    set lk := lookupL tab (flipAt n j e0.1)
    set A := lookupL tab (emptyL n)
    set B := lookupL tab (unitL n j)
    have ha := h e0 he0
    have hlk := ht_lookupL hX h (flipAt n j e0.1)
    have hA := ht_lookupL hX h (emptyL n)
    have hB := ht_lookupL hX h (unitL n j)
    have h2 : ht (2 : ℚ) = 3 := by norm_num [ht]
    have hnum : ht ((a + sgnQ (levC n q tab j l) * lk) / 2) ≤ ht a * ht lk * 3 := by
      refine (ht_div_le _ _).trans ?_
      rw [h2]
      exact Nat.mul_le_mul_right _ ((ht_add_le _ _).trans (by rw [ht_sgnQ_mul]))
    have hden : ht (levP n q tab j l) ≤ ht A * ht B * 3 := by
      unfold levP
      refine (ht_div_le _ _).trans ?_
      rw [h2]
      exact Nat.mul_le_mul_right _ ((ht_add_le _ _).trans (by rw [ht_sgnQ_mul]))
    have hv : ht ((a + sgnQ (levC n q tab j l) * lk) / 2 / levP n q tab j l) ≤
        ht a * ht lk * 3 * (ht A * ht B * 3) :=
      (ht_div_le _ _).trans (Nat.mul_le_mul hnum hden)
    have hprod : (9 * ht a) * (9 * ht lk) * (9 * ht A) * (9 * ht B) ≤ X * X * X * X :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hlk) hA) hB
    calc 9 * ht ((a + sgnQ (levC n q tab j l) * lk) / 2 / levP n q tab j l)
        ≤ 9 * (ht a * ht lk * 3 * (ht A * ht B * 3)) := Nat.mul_le_mul_left _ hv
      _ ≤ (9 * ht a) * (9 * ht lk) * (9 * ht A) * (9 * ht B) := by ring_nf; omega
      _ ≤ X * X * X * X := hprod
      _ = X ^ 4 := by ring

/-! ### The conditioning fold -/

@[fun_prop]
theorem catDrawL_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ} {pr : α → List ℚ}
    {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hpr : ComputableInPolyTime pr input (encList encRat)) (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ catDrawL (f a) (g a) (pr a) (l a)) input encUnary :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ) × List ℚ × List Bool ↦ catDrawL p.1.1 p.1.2 p.2.1 p.2.2)
    (g := fun a ↦ ((f a, g a), (pr a, l a))) catDrawL_polyTime ((hf.prod hg).prod (hpr.prod hl))

theorem jsL_polyTime : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℚ) × List Bool × ℕ ↦
    jsL p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
    (encPair (encPair (encPair encUnary encUnary) (encList encRat)) (encPair encBits encUnary))
    (encList encUnary) := by
  unfold jsL; polytime

@[fun_prop]
theorem jsL_polyTime' {α : Type} {input : α ↪ List Bool} {f g h : α → ℕ} {pr : α → List ℚ}
    {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hpr : ComputableInPolyTime pr input (encList encRat)) (hl : ComputableInPolyTime l input encBits)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ jsL (f a) (g a) (pr a) (l a) (h a)) input (encList encUnary) :=
  ComputableInPolyTime.comp (f := fun p : ((ℕ × ℕ) × List ℚ) × List Bool × ℕ ↦
    jsL p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) (g := fun a ↦ (((f a, g a), pr a), (l a, h a)))
    jsL_polyTime (((hf.prod hg).prod hpr).prod (hl.prod hh))

@[fun_prop]
theorem levelL_polyTime' {α : Type} {input : α ↪ List Bool} {f q j : α → ℕ}
    {t : α → List (List Bool × ℚ)} {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hq : ComputableInPolyTime q input encUnary)
    (ht : ComputableInPolyTime t input encTab) (hj : ComputableInPolyTime j input encUnary)
    (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ levelL (f a) (q a) (t a) (j a) (l a)) input encTab :=
  ComputableInPolyTime.comp (f := fun p : (ℕ × ℕ) × List (List Bool × ℚ) × ℕ × List Bool ↦
    levelL p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) (g := fun a ↦ ((f a, q a), (t a, (j a, l a))))
    levelL_polyTime ((hf.prod hq).prod (ht.prod (hj.prod hl)))

/-- The inputs of the rounding: `((n, q, N), (h₀, pw), (D, θ, out)), coins`. -/
abbrev RIn := ((ℕ × ℕ × ℕ) × (ℕ × List ℚ) × (ℕ × ℚ × Output)) × List Bool

abbrev encRIn : RIn ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encPair encNat (encList encRat)) (encPair encUnary (encPair encRat encOut')))) encBits

/-- The capped depth `min (log₂ N) h₀`. -/
def capH (x : RIn) : ℕ := min (Nat.log 2 x.1.1.2.2) x.1.2.1.1

theorem capH_polyTime : ComputableInPolyTime capH encRIn encUnary := by
  unfold capH
  exact ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp (by polytime)))
    (by polytime)

def jsR (x : RIn) : List ℕ := jsL x.1.1.1 x.1.1.2.1 x.1.2.1.2 x.2 (capH x)

theorem jsR_polyTime : ComputableInPolyTime jsR encRIn (encList encUnary) := by
  have := capH_polyTime
  unfold jsR; polytime

theorem length_jsR (x : RIn) : (jsR x).length = capH x := by simp [jsR, jsL]

def tab0R (x : RIn) : List (List Bool × ℚ) :=
  (keysL x.1.1.1 (jsR x)).map fun β ↦ (β, t0L x.1.1.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 β)

theorem tab0R_polyTime : ComputableInPolyTime tab0R encRIn encTab := by
  have hK : ComputableInPolyTime (fun x : RIn ↦ keysL x.1.1.1 (jsR x)) encRIn (encList encBits) := by
    have h := keysCap_polyTime.comp (f := fun p : (ℕ × ℕ) × List ℕ ↦ keysL p.1.1 (p.2.take (Nat.log 2 p.1.2)))
      (g := fun x : RIn ↦ ((x.1.1.1, x.1.1.2.2), jsR x)) ((by polytime : ComputableInPolyTime
        (fun x : RIn ↦ (x.1.1.1, x.1.1.2.2)) encRIn (encPair encUnary encUnary)).prod jsR_polyTime)
    have e : (fun x : RIn ↦ keysL x.1.1.1 (jsR x)) =
        fun x ↦ keysL x.1.1.1 ((jsR x).take (Nat.log 2 x.1.1.2.2)) := by
      funext x
      rw [List.take_of_length_le (by rw [length_jsR]; exact min_le_left _ _)]
    rw [e]; exact h
  unfold tab0R
  exact ComputableInPolyTime.mapWith (f := fun p : RIn × List Bool ↦
      (p.2, t0L p.1.1.1.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.2)) (by polytime) ComputableInPolyTime.id' hK

/-- The fold of conditioning steps. -/
def roundR (x : RIn) : List (List Bool × ℚ) :=
  (List.range (capH x)).foldl (fun tab g ↦ levelL x.1.1.1 x.1.1.2.1 tab ((jsR x).getD g 0)
    (x.2.drop (x.1.1.2.1 * (2 * g + 1)))) (tab0R x)

theorem roundR_eq (x : RIn) :
    roundTabL x.1.1.1 x.1.1.2.1 (capH x) x.1.2.1.2 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2 = roundR x := rfl

theorem fold_inv {n q : ℕ} (js : List ℕ) (l : List Bool) :
    ∀ (L : List ℕ) (tab : List (List Bool × ℚ)) (X : ℕ), 9 ≤ X → (∀ e ∈ tab, 9 * ht e.2 ≤ X) →
      (L.foldl (fun tab g ↦ levelL n q tab (js.getD g 0) (l.drop (q * (2 * g + 1)))) tab).map Prod.fst =
          tab.map Prod.fst ∧
        ∀ e ∈ L.foldl (fun tab g ↦ levelL n q tab (js.getD g 0) (l.drop (q * (2 * g + 1)))) tab,
          9 * ht e.2 ≤ X ^ (4 ^ L.length)
  | [], tab, X, _, h => ⟨rfl, by simpa using h⟩
  | g :: L, tab, X, hX, h => by
    obtain ⟨h1, h2⟩ := levelL_inv (n := n) (q := q) hX h (js.getD g 0) (l.drop (q * (2 * g + 1)))
    have hX4 : 9 ≤ X ^ 4 := hX.trans (Nat.le_self_pow (by norm_num) X)
    obtain ⟨h3, h4⟩ := fold_inv js l L _ (X ^ 4) hX4 h2
    refine ⟨by rw [List.foldl_cons, h3, h1], fun e he ↦ ?_⟩
    have := h4 e he
    rwa [← pow_mul, ← pow_succ'] at this

theorem size_pow_le (a e : ℕ) (he : 1 ≤ e) : (a ^ e).size ≤ e * a.size := by
  rw [Nat.size_le]
  calc a ^ e < (2 ^ a.size) ^ e := Nat.pow_lt_pow_left (Nat.lt_size_self a) (by omega)
    _ = 2 ^ (e * a.size) := by rw [← pow_mul, mul_comm]

theorem length_encRat_le_of_ht {v : ℚ} {Y : ℕ} (h : ht v ≤ Y) : (encRat v).length ≤ 3 * Y.size + 3 :=
  (length_encRat_le_ht v).trans (by have := Nat.size_le_size h; omega)

theorem length_mem_le_encTab {tab : List (List Bool × ℚ)} {e : List Bool × ℚ} (he : e ∈ tab) :
    (encRat e.2).length ≤ (encTab tab).length := by
  show (encRat e.2).length ≤ (encList (encPair encBits encRat) tab).length
  have h1 := sum_length_le_length_encList (encPair encBits encRat) tab
  have h2 : (encPair encBits encRat e).length ≤ (tab.map fun a ↦ (encPair encBits encRat a).length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  rw [length_encPair] at h2
  omega

theorem length_encTab_le {tab : List (List Bool × ℚ)} {n R : ℕ} (hk : ∀ e ∈ tab, e.1.length = n)
    (hv : ∀ e ∈ tab, (encRat e.2).length ≤ R) :
    (encTab tab).length ≤ tab.length * (2 * (2 * n + 1 + R) + 1) := by
  rw [Turing.MultiTapeTM.length_encList]
  have : ∀ y ∈ tab.map fun a ↦ 2 * (encPair encBits encRat a).length + 1, y ≤ 2 * (2 * n + 1 + R) + 1 := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    rw [length_encPair, encBits_apply, hk e he]
    have := hv e he
    omega
  have h2 := List.sum_le_length_nsmul _ _ this
  simpa [smul_eq_mul] using h2

/-- The bound on the states of the fold. -/
def boundR (x : RIn) : ℕ :=
  (x.1.1.1 + 1) * (x.1.1.2.2 + 1) *
    (2 * (2 * x.1.1.1 + 1 + (3 * ((x.1.1.2.2 + 1) ^ 2 * ((encTab (tab0R x)).length + 4)) + 3)) + 1)

theorem roundR_polyTime : ComputableInPolyTime roundR encRIn encTab := by
  unfold roundR
  have hn : PolyBounded (fun x : RIn ↦ (encRIn x).length) fun x ↦ x.1.1.1 :=
    PolyBounded.self.mono fun x ↦ by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hN : PolyBounded (fun x : RIn ↦ (encRIn x).length) fun x ↦ x.1.1.2.2 :=
    PolyBounded.self.mono fun x ↦ by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hL := tab0R_polyTime.polyBounded_length
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encP := encRIn) (par := fun x ↦ x)
    (step := fun x tab g ↦ levelL x.1.1.1 x.1.1.2.1 tab ((jsR x).getD g 0) (x.2.drop (x.1.1.2.1 * (2 * g + 1))))
    (B := boundR) ComputableInPolyTime.id' (by have := capH_polyTime; polytime) tab0R_polyTime ?_ ?_ ?_
  · have := jsR_polyTime
    polytime
  · unfold boundR
    exact ((hn.add (PolyBounded.const 1)).mul (hN.add (PolyBounded.const 1))).mul
      (((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul hn).add (PolyBounded.const 1)).add
        (((PolyBounded.const 3).mul (((hN.add (PolyBounded.const 1)).pow 2).mul
          (hL.add (PolyBounded.const 4)))).add (PolyBounded.const 3)))).add (PolyBounded.const 1))
  · intro x i hi
    rw [List.length_range] at hi
    set js := jsR x
    have hkeys := keysL_shape x.1.1.1 js
    set X₀ := 9 * 2 ^ (encTab (tab0R x)).length
    have hX₀ : 9 ≤ X₀ := by have := Nat.one_le_two_pow (n := (encTab (tab0R x)).length); omega
    have h0 : ∀ e ∈ tab0R x, 9 * ht e.2 ≤ X₀ := by
      intro e he
      have h1 : ht e.2 < 2 ^ (ht e.2).size := Nat.lt_size_self _
      have h2 : (ht e.2).size ≤ (encTab (tab0R x)).length :=
        (size_ht_le _).trans (length_mem_le_encTab he)
      have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h2
      omega
    obtain ⟨hf, hv⟩ := fold_inv (n := x.1.1.1) (q := x.1.1.2.1) js x.2 ((List.range (capH x)).take i)
      (tab0R x) X₀ hX₀ h0
    have hlen : ((List.range (capH x)).take i).length ≤ Nat.log 2 x.1.1.2.2 := by
      simp only [List.length_take, List.length_range, capH]; omega
    have hpow : 2 ^ ((List.range (capH x)).take i).length ≤ x.1.1.2.2 + 1 :=
      (Nat.pow_le_pow_right (by norm_num) hlen).trans (two_pow_log_le _)
    set st := ((List.range (capH x)).take i).foldl (fun tab g ↦ levelL x.1.1.1 x.1.1.2.1 tab
      ((jsR x).getD g 0) (x.2.drop (x.1.1.2.1 * (2 * g + 1)))) (tab0R x)
    have hfst : st.map Prod.fst = keysL x.1.1.1 js := by
      rw [hf]; simp [tab0R, List.map_map, Function.comp_def, js]
    have hk : ∀ e ∈ st, e.1.length = x.1.1.1 := by
      intro e he
      exact hkeys.1 e.1 (by rw [← keysL, ← hfst]; exact List.mem_map_of_mem he)
    have hcount : st.length ≤ (x.1.1.1 + 1) * (x.1.1.2.2 + 1) := by
      have : st.length = (keysL x.1.1.1 js).length := by rw [← hfst, List.length_map]
      rw [this, keysL, hkeys.2, length_jsR]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)).trans
        (two_pow_log_le _))
    have hR : ∀ e ∈ st, (encRat e.2).length ≤
        3 * ((x.1.1.2.2 + 1) ^ 2 * ((encTab (tab0R x)).length + 4)) + 3 := by
      intro e he
      refine (length_encRat_le_of_ht ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (hv e he))).trans ?_
      have hs1 := size_pow_le X₀ (4 ^ ((List.range (capH x)).take i).length) (Nat.one_le_pow _ _ (by norm_num))
      have hs2 : X₀.size ≤ (encTab (tab0R x)).length + 4 := by
        rw [Nat.size_le]
        calc X₀ < 16 * 2 ^ (encTab (tab0R x)).length := by
              have := Nat.one_le_two_pow (n := (encTab (tab0R x)).length); omega
          _ = 2 ^ ((encTab (tab0R x)).length + 4) := by ring
      have hs3 : 4 ^ ((List.range (capH x)).take i).length ≤ (x.1.1.2.2 + 1) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        exact Nat.pow_le_pow_left hpow 2
      have := Nat.mul_le_mul hs3 hs2
      omega
    refine (length_encTab_le hk hR).trans ?_
    unfold boundR
    exact Nat.mul_le_mul_right _ hcount

end MaxCut.TM
