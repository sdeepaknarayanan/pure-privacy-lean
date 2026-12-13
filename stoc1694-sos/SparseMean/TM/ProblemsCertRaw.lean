import SparseMean.TM.DecodeProblem
import SparseMean.TM.ConstCert
import MaxCut.TM.ProblemsCert

/-!
# Polynomial-time certificates for the raw-polynomial arithmetic of `TM/Problem.lean`

The building blocks of the problem generators `defProblem`, `profProblem` (`TM/Problem.lean`) and
`bpProblem` (`TM/DecodeProblem.lean`), in cslib-frontier's encodings (raw polynomials in
`MaxCut.TM.encRP`, polynomials with raw coefficients in `encTP`, positions in unary):

* `addE_polyTime` (through `addEL`, the pointwise sum as a `map` over `List.range`,
  `addE_eq_addEL`), `expAt_polyTime`;
* `rC`, `rX`, `rsmul`, `rmul`, `rsub`; `tC`, `tX`, `tsmul`, `tmul`, `tsub`, `tcoeff`;
* `monsL_polyTime t`: for every fixed `t`, `D ↦ monsL D t` with `D` in unary. `monsL` recurses on
  `D` with a varying `t`; it is the last row of the table `monsT t D` of `monsL D t'` (`t' ≤ t`),
  computed by a fold of `monsStep` (`monsL_eq_fold`), whose states are polynomially bounded by
  `length_monsL_le : |monsL D t| ≤ (D + 1)^t`.

Each certificate has a primed form for composition (`@[fun_prop]`).
-/

open Turing.MultiTapeTM SoS.Solver

namespace SparseMean.TM

/-- Polynomials with raw coefficients (`TPoly`), in cslib-frontier's encodings. -/
abbrev encTP : TPoly ↪ List Bool := encList (encPair (encList encNat) MaxCut.TM.encRP)

/-! ### Exponent lists -/

/-- `addE` as a `map` over the positions. -/
def addEL (l l' : List ℕ) : List ℕ :=
  (List.range (max l.length l'.length)).map fun i => l.getD i 0 + l'.getD i 0

theorem length_addE : ∀ l l' : List ℕ, (addE l l').length = max l.length l'.length
  | [], l => by simp [addE]
  | a :: l, [] => by simp [addE]
  | a :: l, b :: l' => by simp [addE, length_addE l l', Nat.succ_max_succ]

theorem addE_eq_addEL (l l' : List ℕ) : addE l l' = addEL l l' := by
  apply List.ext_getElem
  · simp [addEL, length_addE]
  · intro i h1 h2
    have := getD_addE l l' i
    rw [List.getD_eq_getElem _ _ h1] at this
    rw [this]
    simp [addEL]

theorem addE_polyTime : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ addE p.1 p.2)
    (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  simp only [addE_eq_addEL]
  unfold addEL
  polytime

@[fun_prop]
theorem addE_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encNat))
    (hg : ComputableInPolyTime g input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ addE (f a) (g a)) input (encList encNat) :=
  addE_polyTime.comp (hf.prod hg)

theorem expAt_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ expAt p.1 p.2)
    (encPair encUnary encNat) (encList encNat) := by
  unfold expAt
  polytime

@[fun_prop]
theorem expAt_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a ↦ expAt (f a) (g a)) input (encList encNat) :=
  expAt_polyTime.comp (hf.prod hg)

/-! ### Raw polynomials -/

theorem rC_polyTime : ComputableInPolyTime rC encRat MaxCut.TM.encRP := by
  unfold rC
  polytime

@[fun_prop]
theorem rC_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ rC (f a)) input MaxCut.TM.encRP :=
  rC_polyTime.comp hf

theorem rX_polyTime : ComputableInPolyTime rX encUnary MaxCut.TM.encRP := by
  unfold rX
  polytime

@[fun_prop]
theorem rX_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ rX (f a)) input MaxCut.TM.encRP :=
  rX_polyTime.comp hf

theorem rsmul_polyTime : ComputableInPolyTime (fun p : ℚ × RawPoly ↦ rsmul p.1 p.2)
    (encPair encRat MaxCut.TM.encRP) MaxCut.TM.encRP := by
  unfold rsmul
  polytime

@[fun_prop]
theorem rsmul_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → RawPoly}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input MaxCut.TM.encRP) :
    ComputableInPolyTime (fun a ↦ rsmul (f a) (g a)) input MaxCut.TM.encRP :=
  rsmul_polyTime.comp (hf.prod hg)

theorem rmul_polyTime : ComputableInPolyTime (fun p : RawPoly × RawPoly ↦ rmul p.1 p.2)
    (encPair MaxCut.TM.encRP MaxCut.TM.encRP) MaxCut.TM.encRP := by
  unfold rmul
  polytime

@[fun_prop]
theorem rmul_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → RawPoly}
    (hf : ComputableInPolyTime f input MaxCut.TM.encRP)
    (hg : ComputableInPolyTime g input MaxCut.TM.encRP) :
    ComputableInPolyTime (fun a ↦ rmul (f a) (g a)) input MaxCut.TM.encRP :=
  rmul_polyTime.comp (hf.prod hg)

theorem rsub_polyTime : ComputableInPolyTime (fun p : RawPoly × RawPoly ↦ rsub p.1 p.2)
    (encPair MaxCut.TM.encRP MaxCut.TM.encRP) MaxCut.TM.encRP := by
  unfold rsub
  polytime

@[fun_prop]
theorem rsub_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → RawPoly}
    (hf : ComputableInPolyTime f input MaxCut.TM.encRP)
    (hg : ComputableInPolyTime g input MaxCut.TM.encRP) :
    ComputableInPolyTime (fun a ↦ rsub (f a) (g a)) input MaxCut.TM.encRP :=
  rsub_polyTime.comp (hf.prod hg)

/-! ### Polynomials with raw coefficients -/

theorem tC_polyTime : ComputableInPolyTime tC MaxCut.TM.encRP encTP := by
  unfold tC
  polytime

@[fun_prop]
theorem tC_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → RawPoly}
    (hf : ComputableInPolyTime f input MaxCut.TM.encRP) :
    ComputableInPolyTime (fun a ↦ tC (f a)) input encTP :=
  tC_polyTime.comp hf

theorem tX_polyTime : ComputableInPolyTime tX encUnary encTP := by
  unfold tX
  polytime

@[fun_prop]
theorem tX_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ tX (f a)) input encTP :=
  tX_polyTime.comp hf

theorem tsmul_polyTime : ComputableInPolyTime (fun p : ℚ × TPoly ↦ tsmul p.1 p.2)
    (encPair encRat encTP) encTP := by
  unfold tsmul
  polytime

@[fun_prop]
theorem tsmul_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → TPoly}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encTP) :
    ComputableInPolyTime (fun a ↦ tsmul (f a) (g a)) input encTP :=
  tsmul_polyTime.comp (hf.prod hg)

theorem tmul_polyTime : ComputableInPolyTime (fun p : TPoly × TPoly ↦ tmul p.1 p.2)
    (encPair encTP encTP) encTP := by
  unfold tmul
  polytime

@[fun_prop]
theorem tmul_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → TPoly}
    (hf : ComputableInPolyTime f input encTP) (hg : ComputableInPolyTime g input encTP) :
    ComputableInPolyTime (fun a ↦ tmul (f a) (g a)) input encTP :=
  tmul_polyTime.comp (hf.prod hg)

theorem tsub_polyTime : ComputableInPolyTime (fun p : TPoly × TPoly ↦ tsub p.1 p.2)
    (encPair encTP encTP) encTP := by
  unfold tsub
  polytime

@[fun_prop]
theorem tsub_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → TPoly}
    (hf : ComputableInPolyTime f input encTP) (hg : ComputableInPolyTime g input encTP) :
    ComputableInPolyTime (fun a ↦ tsub (f a) (g a)) input encTP :=
  tsub_polyTime.comp (hf.prod hg)

theorem flatMap_ite_nil {β γ : Type} (P : β → Bool) (g : β → List γ) (p : List β) :
    p.flatMap (fun t => if P t then g t else []) = (p.filter P).flatMap g := by
  induction p with
  | nil => rfl
  | cons t p ih => cases h : P t <;> simp [h, ih]

theorem tcoeff_eq' (D : ℕ) (p : TPoly) (m : List ℕ) : tcoeff D p m =
    (p.filter fun t => (List.range D).all fun i => MaxCut.TM.natEqB (t.1.getD i 0) (m.getD i 0)).flatMap
      fun t => t.2 := by
  unfold tcoeff
  rw [flatMap_ite_nil]
  rfl

theorem tcoeff_polyTime : ComputableInPolyTime (fun p : (ℕ × TPoly) × List ℕ ↦ tcoeff p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encTP) (encList encNat)) MaxCut.TM.encRP := by
  simp only [tcoeff_eq']
  polytime

@[fun_prop]
theorem tcoeff_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → TPoly}
    {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encTP)
    (hh : ComputableInPolyTime h input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ tcoeff (f a) (g a) (h a)) input MaxCut.TM.encRP :=
  tcoeff_polyTime.comp ((hf.prod hg).prod hh)

/-! ### The monomials of bounded degree -/

/-- One more position: row `t'` of the table becomes `monsL (D + 1) t'`. -/
def monsStep (t : ℕ) (T : List (List (List ℕ))) (_ : ℕ) : List (List (List ℕ)) :=
  (List.range (t + 1)).map fun t' => (List.range (t' + 1)).flatMap fun e =>
    (T.getD (t' - e) []).map (e :: ·)

/-- The table of `monsL D t'` for `t' ≤ t`. -/
def monsT (t D : ℕ) : List (List (List ℕ)) := (List.range (t + 1)).map (monsL D)

theorem monsStep_monsT (t D i : ℕ) : monsStep t (monsT t D) i = monsT t (D + 1) := by
  unfold monsStep monsT
  refine List.map_congr_left fun t' ht' => ?_
  have ht : t' < t + 1 := List.mem_range.1 ht'
  rw [monsL]
  congr 1
  funext e
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem foldl_monsStep (t D : ℕ) : (List.range D).foldl (monsStep t) (monsT t 0) = monsT t D := by
  induction D with
  | zero => rfl
  | succ D ih => rw [List.range_succ, List.foldl_append, ih]; simp [monsStep_monsT]

theorem monsL_eq_fold (t D : ℕ) :
    monsL D t = ((List.range D).foldl (monsStep t) (monsT t 0)).getD t [] := by
  rw [foldl_monsStep, monsT, List.getD_eq_getElem _ _ (by simp)]
  simp

theorem length_monsL_zero (D : ℕ) : (monsL D 0).length = 1 := by
  induction D with
  | zero => rfl
  | succ D ih => simp [monsL, ih]

theorem length_monsL_succ_succ (D t : ℕ) :
    (monsL (D + 1) (t + 1)).length = (monsL D (t + 1)).length + (monsL (D + 1) t).length := by
  rw [monsL, monsL, List.range_succ_eq_map, List.flatMap_cons, List.length_append,
    List.length_map, List.flatMap_map]
  congr 1
  simp only [List.length_flatMap, List.length_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp

theorem length_monsL_le : ∀ D t : ℕ, (monsL D t).length ≤ (D + 1) ^ t
  | 0, t => by simp [monsL]
  | D + 1, 0 => by rw [length_monsL_zero]; simp
  | D + 1, t + 1 => by
    rw [length_monsL_succ_succ]
    have h1 := length_monsL_le D (t + 1)
    have h2 := length_monsL_le (D + 1) t
    have h3 : (D + 1) ^ t ≤ (D + 1 + 1) ^ t := Nat.pow_le_pow_left (by omega) t
    calc (monsL D (t + 1)).length + (monsL (D + 1) t).length
        ≤ (D + 1) ^ (t + 1) + (D + 1 + 1) ^ t := Nat.add_le_add h1 h2
      _ = (D + 1) * (D + 1) ^ t + (D + 1 + 1) ^ t := by ring
      _ ≤ (D + 1) * (D + 1 + 1) ^ t + (D + 1 + 1) ^ t :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _
      _ = (D + 1 + 1) ^ (t + 1) := by ring
termination_by D t => D + t

/-- A bound for the binary lengths of the naturals up to `t`. -/
def natLenB (t : ℕ) : ℕ := ((List.range (t + 1)).map fun a => (encNat a).length).sum

theorem length_encNat_le_natLenB {a t : ℕ} (h : a ≤ t) : (encNat a).length ≤ natLenB t :=
  List.le_sum_of_mem (List.mem_map.2 ⟨a, List.mem_range.2 (by omega), rfl⟩)

theorem length_encList_le_of {β : Type} (enc : β ↪ List Bool) {l : List β} {c : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ c) : (encList enc l).length ≤ l.length * (2 * c + 1) := by
  rw [Turing.MultiTapeTM.length_encList]
  have : ∀ y ∈ l.map fun a => 2 * (enc a).length + 1, y ≤ 2 * c + 1 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    have := h a ha
    omega
  have h2 := List.sum_le_length_nsmul _ _ this
  simpa [smul_eq_mul] using h2

theorem length_encList_monsL_le {D t t' : ℕ} (ht : t' ≤ t) :
    (encList (encList encNat) (monsL D t')).length ≤
      (D + 1) ^ t * (2 * (D * (2 * natLenB t + 1)) + 1) := by
  have hc : ∀ l ∈ monsL D t', (encList encNat l).length ≤ D * (2 * natLenB t + 1) := by
    intro l hl
    obtain ⟨hlen, hsum⟩ := mem_monsL.1 hl
    have h := length_encList_le_of encNat (l := l) (c := natLenB t) fun a ha =>
      length_encNat_le_natLenB (((List.le_sum_of_mem ha).trans hsum).trans ht)
    rwa [hlen] at h
  calc (encList (encList encNat) (monsL D t')).length
      ≤ (monsL D t').length * (2 * (D * (2 * natLenB t + 1)) + 1) := length_encList_le_of _ hc
    _ ≤ _ := Nat.mul_le_mul_right _
        ((length_monsL_le D t').trans (Nat.pow_le_pow_right (by omega) ht))

theorem length_encList_monsT_le {D t : ℕ} :
    (encList (encList (encList encNat)) (monsT t D)).length ≤
      (t + 1) * (2 * ((D + 1) ^ t * (2 * (D * (2 * natLenB t + 1)) + 1)) + 1) := by
  have hc : ∀ T ∈ monsT t D, (encList (encList encNat) T).length ≤
      (D + 1) ^ t * (2 * (D * (2 * natLenB t + 1)) + 1) := by
    intro T hT
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hT
    exact length_encList_monsL_le (by simp at ht'; omega)
  have h := length_encList_le_of _ hc
  simpa [monsT] using h

/-- **The monomials of degree at most a fixed `t`**, with the number of positions in unary. -/
theorem monsL_polyTime (t : ℕ) :
    ComputableInPolyTime (fun D : ℕ ↦ monsL D t) encUnary (encList (encList encNat)) := by
  have hstep : ComputableInPolyTime (fun p : List (List (List ℕ)) × ℕ ↦ monsStep t p.1 p.2)
      (encPair (encList (encList (encList encNat))) encUnary)
      (encList (encList (encList encNat))) := by
    unfold monsStep
    polytime
  have hfold : ComputableInPolyTime (fun D : ℕ ↦ (List.range D).foldl (monsStep t) (monsT t 0))
      encUnary (encList (encList (encList encNat))) := by
    refine ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
      (B := fun D : ℕ ↦ (t + 1) * (2 * ((D + 1) ^ t * (2 * (D * (2 * natLenB t + 1)) + 1)) + 1))
      ?_ (ComputableInPolyTime.const _) hstep ?_ ?_
    · polytime
    · have hs : PolyBounded (fun D : ℕ ↦ (encUnary D).length) fun D ↦ D :=
        PolyBounded.self.mono fun D ↦ by simp
      exact (PolyBounded.const (t + 1)).mul (((PolyBounded.const 2).mul
        (((hs.add (PolyBounded.const 1)).pow t).mul (((PolyBounded.const 2).mul
          (hs.mul (PolyBounded.const (2 * natLenB t + 1)))).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1))
    · intro D i _
      rw [List.take_range, foldl_monsStep]
      refine length_encList_monsT_le.trans ?_
      have hm : min i D ≤ D := min_le_right _ _
      gcongr
  have hget : ComputableInPolyTime (fun D : ℕ ↦ ((List.range D).foldl (monsStep t) (monsT t 0)).getD t [])
      encUnary (encList (encList encNat)) := by
    polytime
  have e : (fun D : ℕ ↦ monsL D t) = fun D ↦ ((List.range D).foldl (monsStep t) (monsT t 0)).getD t [] :=
    funext fun D ↦ monsL_eq_fold t D
  rw [e]
  exact hget

end SparseMean.TM
