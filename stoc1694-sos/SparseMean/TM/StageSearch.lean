import SparseMean.TM.WeightCert
import SparseMean.Assembly.AlgPrivacy

/-!
# Polynomial-time certificates for the binary searches and `ivOf` (`TM_PLAN.md`, §5)

## The form of the profile

The coarse grid has `J + 1` indices with `log J ≲ n` only (the radius may be `2^n`), so the list
of all profile values `g 0, …, g J` can be exponentially long. The certificates therefore take the
profile as a **certified function**: a family `gF : π → ℕ → ℚ` of profiles indexed by a parameter
`p : π` (for the algorithm, the constants, the sketch and the records), with

  `hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat`,

the index in binary. Each search evaluates `gF p` at `⌊log₂ (J + 1)⌋ + 1` indices, and `J` is
in binary.

## The searches

`bsearch` is well-founded recursion; `searchI t J` iterates its halving step `bstep t`
`⌊log₂ (J + 1)⌋ + 1` times from `(0, J + 1)` and reads the upper end. `iterate_bstep`: after `k`
steps from `(lo, hi)` with `hi - lo < 2^k`, the upper end is `bsearch t lo hi`; so
`searchI_eq : searchI t J = bsearch t 0 (J + 1)`, and `firstBelow g s J`,
`firstStrictBelow g s J` are `searchI` of their tests.

* `searchI_polyTime`: for a certified test family `tF`, `(p, J) ↦ searchI (tF p) J`, `J` in binary
  (`ComputableInPolyTime.iterateWith`, the count `⌊log₂ (J + 1)⌋ + 1` in unary, every state
  bounded by `(J + 1, J + 1)`);
* `firstBelow_polyTime`, `firstStrictBelow_polyTime`: `((p, s), J) ↦ firstBelow (gF p) s J`;
* `ivOf_eq`: `ivOf g thr J L l = ivOfN g thr J L l` with `l : ℕ` (`ivOfN`), and
  `ofFn_ivOf : List.ofFn (ivOf g thr J L) = ivListN g thr J L`;
* `ivOfN_polyTime` (`J` binary, `L, l` unary), `ivListN_polyTime` (the `L + 1` intervals).

Output sizes: `searchI_le` (the result is at most `J + 1`), `firstBelow_size`, `ivOfN_size`,
`ivListN_size`, `length_ivListN`.
-/

open Turing.MultiTapeTM SparseMean.Bit SparseMean.Assembly

namespace SparseMean.TM

/-! ### The halving step -/

/-- One step of `bsearch`. -/
def bstep (t : ℕ → Bool) (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 < s.2 then
    (if t ((s.1 + s.2) / 2) then (s.1, (s.1 + s.2) / 2) else ((s.1 + s.2) / 2 + 1, s.2))
  else s

/-- **`k` halving steps finish the search** when the width is below `2^k`. -/
theorem iterate_bstep (t : ℕ → Bool) :
    ∀ (k lo hi : ℕ), hi - lo < 2 ^ k → ((bstep t)^[k] (lo, hi)).2 = bsearch t lo hi
  | 0, lo, hi, h => by
    have hlt : ¬ lo < hi := by simp at h; omega
    rw [bsearch, dif_neg hlt]
    rfl
  | k + 1, lo, hi, h => by
    rw [Function.iterate_succ_apply]
    have h2 : hi - lo < 2 ^ k * 2 := by rw [← pow_succ]; exact h
    by_cases hlt : lo < hi
    · rw [bsearch, dif_pos hlt]
      by_cases ht : t ((lo + hi) / 2) = true
      · have e : bstep t (lo, hi) = (lo, (lo + hi) / 2) := by simp [bstep, hlt, ht]
        rw [e, if_pos ht]
        exact iterate_bstep t k _ _ (by generalize 2 ^ k = P at *; omega)
      · have e : bstep t (lo, hi) = ((lo + hi) / 2 + 1, hi) := by simp [bstep, hlt, ht]
        rw [e, if_neg ht]
        exact iterate_bstep t k _ _ (by generalize 2 ^ k = P at *; omega)
    · have e : bstep t (lo, hi) = (lo, hi) := by simp [bstep, hlt]
      rw [e, Function.iterate_fixed e, bsearch, dif_neg hlt]

/-- The number of halving steps for `[0, J + 1]`. -/
def searchSteps (J : ℕ) : ℕ := Nat.log 2 (J + 1) + 1

/-- Binary search on `[0, J + 1]` by iteration. -/
def searchI (t : ℕ → Bool) (J : ℕ) : ℕ := ((bstep t)^[searchSteps J] (0, J + 1)).2

theorem searchI_eq (t : ℕ → Bool) (J : ℕ) : searchI t J = bsearch t 0 (J + 1) :=
  iterate_bstep t (searchSteps J) 0 (J + 1)
    (by simpa [searchSteps] using Nat.lt_pow_succ_log_self one_lt_two (J + 1))

theorem firstBelow_eq_searchI (g : ℕ → ℚ) (s : ℚ) (J : ℕ) :
    firstBelow g s J = searchI (fun j => decide (g j ≤ s)) J := (searchI_eq _ _).symm

theorem firstStrictBelow_eq_searchI (g : ℕ → ℚ) (s : ℚ) (J : ℕ) :
    firstStrictBelow g s J = searchI (fun j => decide (g j < s)) J := (searchI_eq _ _).symm

/-- The states stay below the initial upper end. -/
theorem bstep_le (t : ℕ → Bool) {B : ℕ} {s : ℕ × ℕ} (h : s.1 ≤ B ∧ s.2 ≤ B) :
    (bstep t s).1 ≤ B ∧ (bstep t s).2 ≤ B := by
  unfold bstep
  by_cases h1 : s.1 < s.2
  · rw [if_pos h1]
    by_cases h2 : t ((s.1 + s.2) / 2) = true
    · rw [if_pos h2]; exact ⟨h.1, show (s.1 + s.2) / 2 ≤ B by omega⟩
    · rw [if_neg h2]; exact ⟨show (s.1 + s.2) / 2 + 1 ≤ B by omega, h.2⟩
  · rw [if_neg h1]; exact h

theorem iterate_bstep_le (t : ℕ → Bool) (B : ℕ) :
    ∀ i, ((bstep t)^[i] (0, B)).1 ≤ B ∧ ((bstep t)^[i] (0, B)).2 ≤ B
  | 0 => ⟨Nat.zero_le _, le_refl _⟩
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact bstep_le t (iterate_bstep_le t B i)

theorem searchI_le (t : ℕ → Bool) (J : ℕ) : searchI t J ≤ J + 1 :=
  (iterate_bstep_le t (J + 1) _).2

/-! ### Certificates of the searches -/

section Search

variable {π : Type} {encP : π ↪ List Bool}

theorem searchSteps_polyTime : ComputableInPolyTime searchSteps encNat encUnary := by
  unfold searchSteps
  have h : ComputableInPolyTime (fun J : ℕ => Nat.log 2 (J + 1)) encNat encUnary :=
    ComputableInPolyTime.binary_log_two.comp (by polytime)
  polytime

/-- **Binary search with a certified test**, `J` in binary. -/
theorem searchI_polyTime {tF : π → ℕ → Bool}
    (ht : ComputableInPolyTime (fun q : π × ℕ => tF q.1 q.2) (encPair encP encNat) encBool) :
    ComputableInPolyTime (fun x : π × ℕ => searchI (tF x.1) x.2) (encPair encP encNat) encNat := by
  unfold searchI
  have hmid : ComputableInPolyTime (fun p : π × (ℕ × ℕ) => (p.1, (p.2.1 + p.2.2) / 2))
      (encPair encP (encPair encNat encNat)) (encPair encP encNat) := by polytime
  have hlt : ComputableInPolyTime (fun p : π × (ℕ × ℕ) => decide (p.2.1 < p.2.2))
      (encPair encP (encPair encNat encNat)) encBool := by polytime
  have hL : ComputableInPolyTime (fun p : π × (ℕ × ℕ) => (p.2.1, (p.2.1 + p.2.2) / 2))
      (encPair encP (encPair encNat encNat)) (encPair encNat encNat) := by polytime
  have hm : ComputableInPolyTime (fun p : π × (ℕ × ℕ) => (p.2.1 + p.2.2) / 2)
      (encPair encP (encPair encNat encNat)) encNat := (ComputableInPolyTime.snd encNat encNat).comp hL
  have hR : ComputableInPolyTime (fun p : π × (ℕ × ℕ) => ((p.2.1 + p.2.2) / 2 + 1, p.2.2))
      (encPair encP (encPair encNat encNat)) (encPair encNat encNat) :=
    (ComputableInPolyTime.binary_add' hm (ComputableInPolyTime.const 1)).prod (by polytime)
  have htm := ht.comp hmid
  have hstep : ComputableInPolyTime (fun p : π × (ℕ × ℕ) => bstep (tF p.1) p.2)
      (encPair encP (encPair encNat encNat)) (encPair encNat encNat) := by
    have e : (fun p : π × (ℕ × ℕ) => bstep (tF p.1) p.2) = fun p =>
        if decide (p.2.1 < p.2.2) = true then
          (if tF p.1 ((p.2.1 + p.2.2) / 2) = true then (p.2.1, (p.2.1 + p.2.2) / 2)
            else ((p.2.1 + p.2.2) / 2 + 1, p.2.2))
        else p.2 := by
      funext p
      simp only [bstep, decide_eq_true_eq]
    rw [e]
    exact hlt.ite' (htm.ite' hL hR) (ComputableInPolyTime.snd _ _)
  have hB : ComputableInPolyTime (fun x : π × ℕ => (x.2 + 1, x.2 + 1)) (encPair encP encNat)
      (encPair encNat encNat) := by polytime
  have hit := ComputableInPolyTime.iterateWith (encPar := encP)
    (par := fun x : π × ℕ => x.1) (step := fun p s => bstep (tF p) s)
    (count := fun x : π × ℕ => searchSteps x.2) (init := fun x : π × ℕ => (0, x.2 + 1))
    (ComputableInPolyTime.fst _ _) (searchSteps_polyTime.comp (ComputableInPolyTime.snd _ _))
    (by polytime) hstep hB.polyBounded_length (fun x i _ => by
      have e : (fun s => bstep (tF x.1) s) = bstep (tF x.1) := rfl
      obtain ⟨h1, h2⟩ := iterate_bstep_le (tF x.1) (x.2 + 1) i
      have e1 := length_encNat_mono h1
      have e2 := length_encNat_mono h2
      simp only [e, length_encPair]
      omega)
  exact (ComputableInPolyTime.snd encNat encNat).comp hit

/-- The test `g j ≤ s` of a certified profile family, with parameter `(p, s)`. -/
theorem leTest_polyTime {gF : π → ℕ → ℚ}
    (hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat) :
    ComputableInPolyTime (fun q : (π × ℚ) × ℕ => decide (gF q.1.1 q.2 ≤ q.1.2))
      (encPair (encPair encP encRat) encNat) encBool := by
  have hpj : ComputableInPolyTime (fun q : (π × ℚ) × ℕ => (q.1.1, q.2))
      (encPair (encPair encP encRat) encNat) (encPair encP encNat) := by polytime
  have h1 : ComputableInPolyTime (fun q : (π × ℚ) × ℕ => gF q.1.1 q.2)
      (encPair (encPair encP encRat) encNat) encRat := hg.comp hpj
  exact ComputableInPolyTime.rat_le' h1 (by polytime)

theorem ltTest_polyTime {gF : π → ℕ → ℚ}
    (hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat) :
    ComputableInPolyTime (fun q : (π × ℚ) × ℕ => decide (gF q.1.1 q.2 < q.1.2))
      (encPair (encPair encP encRat) encNat) encBool := by
  have hpj : ComputableInPolyTime (fun q : (π × ℚ) × ℕ => (q.1.1, q.2))
      (encPair (encPair encP encRat) encNat) (encPair encP encNat) := by polytime
  have h1 : ComputableInPolyTime (fun q : (π × ℚ) × ℕ => gF q.1.1 q.2)
      (encPair (encPair encP encRat) encNat) encRat := hg.comp hpj
  exact ComputableInPolyTime.rat_lt' h1 (by polytime)

/-- **`firstBelow` of a certified profile**, `J` in binary. -/
theorem firstBelow_polyTime {gF : π → ℕ → ℚ}
    (hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat) :
    ComputableInPolyTime (fun x : (π × ℚ) × ℕ => firstBelow (gF x.1.1) x.1.2 x.2)
      (encPair (encPair encP encRat) encNat) encNat := by
  have e : (fun x : (π × ℚ) × ℕ => firstBelow (gF x.1.1) x.1.2 x.2) =
      fun x => searchI ((fun (p : π × ℚ) (j : ℕ) => decide (gF p.1 j ≤ p.2)) x.1) x.2 :=
    funext fun x => firstBelow_eq_searchI _ _ _
  rw [e]
  exact searchI_polyTime (tF := fun (p : π × ℚ) (j : ℕ) => decide (gF p.1 j ≤ p.2)) (leTest_polyTime hg)

/-- **`firstStrictBelow` of a certified profile**, `J` in binary. -/
theorem firstStrictBelow_polyTime {gF : π → ℕ → ℚ}
    (hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat) :
    ComputableInPolyTime (fun x : (π × ℚ) × ℕ => firstStrictBelow (gF x.1.1) x.1.2 x.2)
      (encPair (encPair encP encRat) encNat) encNat := by
  have e : (fun x : (π × ℚ) × ℕ => firstStrictBelow (gF x.1.1) x.1.2 x.2) =
      fun x => searchI ((fun (p : π × ℚ) (j : ℕ) => decide (gF p.1 j < p.2)) x.1) x.2 :=
    funext fun x => firstStrictBelow_eq_searchI _ _ _
  rw [e]
  exact searchI_polyTime (tF := fun (p : π × ℚ) (j : ℕ) => decide (gF p.1 j < p.2)) (ltTest_polyTime hg)

theorem firstBelow_polyTime' {gF : π → ℕ → ℚ}
    (hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat)
    {α : Type} {input : α ↪ List Bool} {p : α → π} {s : α → ℚ} {J : α → ℕ}
    (hp : ComputableInPolyTime p input encP) (hs : ComputableInPolyTime s input encRat)
    (hJ : ComputableInPolyTime J input encNat) :
    ComputableInPolyTime (fun a => firstBelow (gF (p a)) (s a) (J a)) input encNat :=
  (firstBelow_polyTime hg).comp ((hp.prod hs).prod hJ)

theorem firstStrictBelow_polyTime' {gF : π → ℕ → ℚ}
    (hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat)
    {α : Type} {input : α ↪ List Bool} {p : α → π} {s : α → ℚ} {J : α → ℕ}
    (hp : ComputableInPolyTime p input encP) (hs : ComputableInPolyTime s input encRat)
    (hJ : ComputableInPolyTime J input encNat) :
    ComputableInPolyTime (fun a => firstStrictBelow (gF (p a)) (s a) (J a)) input encNat :=
  (firstStrictBelow_polyTime hg).comp ((hp.prod hs).prod hJ)

end Search

/-! ### The intervals -/

/-- `ivOf` with the level as a natural number. -/
def ivOfN (g : ℕ → ℚ) (thr : ℚ) (J L l : ℕ) : ℕ × ℕ :=
  if l = L then (0, J + 1)
  else
    (firstBelow g (thr + (l : ℚ) / 8) J,
      min (firstStrictBelow g (thr - (l : ℚ) / 8) J) J + 1 - firstBelow g (thr + (l : ℚ) / 8) J)

/-- **`ivOf` with a natural level.** -/
theorem ivOf_eq (g : ℕ → ℚ) (thr : ℚ) (J L : ℕ) (l : Fin (L + 1)) :
    ivOf g thr J L l = ivOfN g thr J L l := by
  unfold ivOf ivOfN
  have e : (l = Fin.last L) ↔ ((l : ℕ) = L) := by rw [Fin.ext_iff, Fin.val_last]
  by_cases h : (l : ℕ) = L
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h]

/-- The `L + 1` intervals. -/
def ivListN (g : ℕ → ℚ) (thr : ℚ) (J L : ℕ) : List (ℕ × ℕ) :=
  (List.range (L + 1)).map (ivOfN g thr J L)

theorem ofFn_ivOf (g : ℕ → ℚ) (thr : ℚ) (J L : ℕ) :
    List.ofFn (ivOf g thr J L) = ivListN g thr J L := by
  have e : ivOf g thr J L = fun l : Fin (L + 1) => ivOfN g thr J L l := funext (ivOf_eq g thr J L)
  rw [e, ivListN]
  exact MaxCut.TM.ofFn_val (L + 1) (ivOfN g thr J L)

theorem length_ivListN (g : ℕ → ℚ) (thr : ℚ) (J L : ℕ) : (ivListN g thr J L).length = L + 1 := by
  simp [ivListN]

section Iv

variable {π : Type} {encP : π ↪ List Bool} {gF : π → ℕ → ℚ}
  (hg : ComputableInPolyTime (fun q : π × ℕ => gF q.1 q.2) (encPair encP encNat) encRat)
include hg

/-- The arguments `((p, thr), J, L, l)`: `J` in binary, `L` and `l` in unary. -/
abbrev encIvArgs (encP : π ↪ List Bool) : (π × ℚ) × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair (encPair encP encRat) (encPair encNat (encPair encUnary encUnary))

/-- **One interval**, from a certified profile. -/
theorem ivOfN_polyTime :
    ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ => ivOfN (gF x.1.1) x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      (encIvArgs encP) (encPair encNat encNat) := by
  have hp : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ => x.1.1) (encIvArgs encP) encP := by
    polytime
  have hJ : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ => x.2.1) (encIvArgs encP) encNat := by
    polytime
  have hl : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ => ((x.2.2.2 : ℕ) : ℚ))
      (encIvArgs encP) encRat := unaryCastQ_polyTime' (by polytime)
  have hthr : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ => x.1.2) (encIvArgs encP) encRat := by
    polytime
  have hlo := firstBelow_polyTime' hg hp
    (s := fun x : (π × ℚ) × ℕ × ℕ × ℕ => x.1.2 + ((x.2.2.2 : ℕ) : ℚ) / 8)
    (ComputableInPolyTime.rat_add' hthr (ComputableInPolyTime.rat_div' hl
      (ComputableInPolyTime.const 8))) hJ
  have hhi := firstStrictBelow_polyTime' hg hp
    (s := fun x : (π × ℚ) × ℕ × ℕ × ℕ => x.1.2 - ((x.2.2.2 : ℕ) : ℚ) / 8)
    (ComputableInPolyTime.rat_sub' hthr (ComputableInPolyTime.rat_div' hl
      (ComputableInPolyTime.const 8))) hJ
  have hc : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ => decide (x.2.2.2 = x.2.2.1))
      (encIvArgs encP) encBool := by polytime
  have hmin : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ =>
      min (firstStrictBelow (gF x.1.1) (x.1.2 - ((x.2.2.2 : ℕ) : ℚ) / 8) x.2.1) x.2.1)
      (encIvArgs encP) encNat := by
    simp only [min_def]
    simpa only [decide_eq_true_eq] using (ComputableInPolyTime.binary_le' hhi hJ).ite' hhi hJ
  have hsnd : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ =>
      min (firstStrictBelow (gF x.1.1) (x.1.2 - ((x.2.2.2 : ℕ) : ℚ) / 8) x.2.1) x.2.1 + 1 -
        firstBelow (gF x.1.1) (x.1.2 + ((x.2.2.2 : ℕ) : ℚ) / 8) x.2.1)
      (encIvArgs encP) encNat :=
    ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hmin
      (ComputableInPolyTime.const 1)) hlo
  have htop : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ × ℕ => ((0 : ℕ), x.2.1 + 1))
      (encIvArgs encP) (encPair encNat encNat) := by polytime
  have e : (fun x : (π × ℚ) × ℕ × ℕ × ℕ => ivOfN (gF x.1.1) x.1.2 x.2.1 x.2.2.1 x.2.2.2) =
      fun x => if decide (x.2.2.2 = x.2.2.1) = true then ((0 : ℕ), x.2.1 + 1)
        else (firstBelow (gF x.1.1) (x.1.2 + ((x.2.2.2 : ℕ) : ℚ) / 8) x.2.1,
          min (firstStrictBelow (gF x.1.1) (x.1.2 - ((x.2.2.2 : ℕ) : ℚ) / 8) x.2.1) x.2.1 + 1 -
            firstBelow (gF x.1.1) (x.1.2 + ((x.2.2.2 : ℕ) : ℚ) / 8) x.2.1) := by
    funext x
    simp only [ivOfN, decide_eq_true_eq]
  rw [e]
  exact hc.ite' htop (hlo.prod hsnd)

theorem ivOfN_polyTime' {α : Type} {input : α ↪ List Bool} {p : α → π} {thr : α → ℚ}
    {J L l : α → ℕ} (hp : ComputableInPolyTime p input encP)
    (hthr : ComputableInPolyTime thr input encRat) (hJ : ComputableInPolyTime J input encNat)
    (hL : ComputableInPolyTime L input encUnary) (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun a => ivOfN (gF (p a)) (thr a) (J a) (L a) (l a)) input
      (encPair encNat encNat) :=
  (ivOfN_polyTime hg).comp ((hp.prod hthr).prod (hJ.prod (hL.prod hl)))

/-- The arguments `((p, thr), J, L)`: `J` in binary, `L` in unary. -/
abbrev encIvsArgs (encP : π ↪ List Bool) : (π × ℚ) × ℕ × ℕ ↪ List Bool :=
  encPair (encPair encP encRat) (encPair encNat encUnary)

/-- **The `L + 1` intervals**, from a certified profile. -/
theorem ivListN_polyTime :
    ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ => ivListN (gF x.1.1) x.1.2 x.2.1 x.2.2)
      (encIvsArgs encP) (encList (encPair encNat encNat)) := by
  unfold ivListN
  have hf : ComputableInPolyTime (fun q : ((π × ℚ) × ℕ × ℕ) × ℕ =>
      ivOfN (gF q.1.1.1) q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encIvsArgs encP) encUnary) (encPair encNat encNat) :=
    ivOfN_polyTime' hg (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have hr : ComputableInPolyTime (fun x : (π × ℚ) × ℕ × ℕ => List.range (x.2.2 + 1))
      (encIvsArgs encP) (encList encUnary) := by polytime
  exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' hr

theorem ivListN_polyTime' {α : Type} {input : α ↪ List Bool} {p : α → π} {thr : α → ℚ}
    {J L : α → ℕ} (hp : ComputableInPolyTime p input encP)
    (hthr : ComputableInPolyTime thr input encRat) (hJ : ComputableInPolyTime J input encNat)
    (hL : ComputableInPolyTime L input encUnary) :
    ComputableInPolyTime (fun a => ivListN (gF (p a)) (thr a) (J a) (L a)) input
      (encList (encPair encNat encNat)) :=
  (ivListN_polyTime hg).comp ((hp.prod hthr).prod (hJ.prod hL))

/-! ### Output sizes -/

theorem firstBelow_size :
    PolyBounded (fun x => (encPair (encPair encP encRat) encNat x).length)
      (fun x : (π × ℚ) × ℕ => (encNat (firstBelow (gF x.1.1) x.1.2 x.2)).length) :=
  (firstBelow_polyTime hg).polyBounded_length

theorem ivOfN_size :
    PolyBounded (fun x => (encIvArgs encP x).length)
      (fun x : (π × ℚ) × ℕ × ℕ × ℕ =>
        (encPair encNat encNat (ivOfN (gF x.1.1) x.1.2 x.2.1 x.2.2.1 x.2.2.2)).length) :=
  (ivOfN_polyTime hg).polyBounded_length

theorem ivListN_size :
    PolyBounded (fun x => (encIvsArgs encP x).length)
      (fun x : (π × ℚ) × ℕ × ℕ =>
        (encList (encPair encNat encNat) (ivListN (gF x.1.1) x.1.2 x.2.1 x.2.2)).length) :=
  (ivListN_polyTime hg).polyBounded_length

end Iv

end SparseMean.TM
