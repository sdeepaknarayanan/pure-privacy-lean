module

public import ListDecoding.DensestBallRuntime
public import ListDecoding.Aggregation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

/-!
# Canonical words for DensestBall requests

The cited encoding sorts the rational multiset. A lexicographic comparison looks for
the first unequal coordinate, or compares lengths when the common prefix agrees.
-/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 1000000

namespace ListDecoding

private abbrev encRats : List ℚ ↪ List Bool := encList encRat

private def ratListLT (xs ys : List ℚ) : Bool :=
  ((xs.zip ys).find? fun p => decide (p.1 ≠ p.2)).elim
    (decide (xs.length < ys.length)) (fun p => decide (p.1 < p.2))

private theorem ratListLT_eq (xs ys : List ℚ) :
    ratListLT xs ys = decide (xs < ys) := by
  have h : (xs < ys) ↔ List.Lex (· < ·) xs ys := Iff.rfl
  rw [show decide (xs < ys) = decide (List.Lex (· < ·) xs ys) from decide_eq_decide.mpr h]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [ratListLT]
    | cons y ys => simp [ratListLT]
  | cons x xs ih =>
    cases ys with
    | nil => simp [ratListLT]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simpa [ratListLT, List.cons_lex_cons_iff] using ih ys
      · simp [ratListLT, List.cons_lex_cons_iff, h]

private theorem ratListLT_polyTime :
    ComputableInPolyTime (fun p : List ℚ × List ℚ => ratListLT p.1 p.2)
      (encPair encRats encRats) encBool := by
  have hdiff : ComputableInPolyTime (fun p : List ℚ × List ℚ =>
      (p.1.zip p.2).find? fun p => decide (p.1 ≠ p.2))
      (encPair encRats encRats) (encOption (encPair encRat encRat)) := by
    apply ComputableInPolyTime.findWithInput (ComputableInPolyTime.zip encRat encRat)
    have heq :=
      (ComputableInPolyTime.fst encRat encRat).decide_eq' (ComputableInPolyTime.snd encRat encRat)
    exact (ComputableInPolyTime.bool_not.comp heq).comp
      (ComputableInPolyTime.snd (encPair encRats encRats) (encPair encRat encRat))
  have hlen := ComputableInPolyTime.length_list encRat
  exact hdiff.optionElimWithInput
    (ComputableInPolyTime.unary_lt'
      (hlen.comp (ComputableInPolyTime.fst encRats encRats))
      (hlen.comp (ComputableInPolyTime.snd encRats encRats)))
    (ComputableInPolyTime.rat_lt.comp
      (ComputableInPolyTime.snd (encPair encRats encRats) (encPair encRat encRat)))

private theorem ratListLE_polyTime :
    ComputableInPolyTime (fun p : List ℚ × List ℚ => decide (p.1 ≤ p.2))
      (encPair encRats encRats) encBool := by
  have hswap : ComputableInPolyTime (fun p : List ℚ × List ℚ => (p.2, p.1))
      (encPair encRats encRats) (encPair encRats encRats) := by
    exact (ComputableInPolyTime.snd encRats encRats).prod (ComputableInPolyTime.fst encRats encRats)
  refine (ComputableInPolyTime.bool_not.comp (ratListLT_polyTime.comp hswap)).of_enc_eq fun p => ?_
  change encBool (decide (p.1 ≤ p.2)) = encBool (!ratListLT p.2 p.1)
  rw [ratListLT_eq, ← decide_not]
  exact congrArg encBool (decide_eq_decide.mpr not_lt.symm)

/-- The machine representation of an ordered list that will be regarded as a multiset. -/
abbrev DensestRequestFields := ℕ × (ℚ × (ℚ × (ℚ × Output)))

abbrev encDensestRequestFields : DensestRequestFields ↪ List Bool :=
  encPair encNat (encPair encRat (encPair encRat (encPair encRat (encList (encList encRat)))))

/-- Interpret the candidate data as the cited multiset, keeping the same public fields. -/
def densestRequest (p : DensestRequestFields) : Cited.DensestBallInput :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- Sorting the multiset and writing the cited request use its exact frozen layout. -/
theorem densestRequestWord_polyTime :
    ComputableInPolyTime
      (fun a => Cited.encDensestBallInput (densestRequest a)) encDensestRequestFields encBits := by
  have hdata : ComputableInPolyTime (fun a : DensestRequestFields => a.2.2.2.2)
      encDensestRequestFields (encList encRats) := by unfold encDensestRequestFields; fun_prop
  have hrel : ComputableInPolyTime
      (fun a : (DensestRequestFields × List ℚ) × List ℚ => decide (a.1.2 ≤ a.2))
      (encCapturedComparison encDensestRequestFields encRats) encBool :=
    ratListLE_polyTime.comp
      (g := fun a : (DensestRequestFields × List ℚ) × List ℚ => (a.1.2, a.2))
      (by unfold encCapturedComparison; fun_prop)
  have hsort := ComputableInPolyTime.mergeSortWithInput (r := fun (_ : DensestRequestFields) =>
      (· ≤ ·)) hdata hrel (fun _ _ _ _ => le_trans) (fun _ => le_total)
  have hfields :
      ComputableInPolyTime (fun a : DensestRequestFields =>
        (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.mergeSort (fun x y => decide (x ≤ y))))
        encDensestRequestFields encDensestRequestFields := by
    apply ComputableInPolyTime.prod
    · unfold encDensestRequestFields; fun_prop
    apply ComputableInPolyTime.prod
    · unfold encDensestRequestFields; fun_prop
    apply ComputableInPolyTime.prod
    · unfold encDensestRequestFields; fun_prop
    apply ComputableInPolyTime.prod
    · unfold encDensestRequestFields; fun_prop
    exact hsort
  refine hfields.of_enc_eq fun a => ?_
  rcases a with ⟨d, ρ, ε, β, X⟩
  change encDensestRequestFields (d, ρ, ε, β, (X : Multiset (List ℚ)).sort (· ≤ ·)) =
    encDensestRequestFields (d, ρ, ε, β, X.mergeSort (fun x y => decide (x ≤ y)))
  rw [Multiset.coe_sort]

/-- Rescale candidates and write the exact request used by the aggregation stage. -/
theorem aggregationDensestInputWord_polyTime {A : Type} {encA : A ↪ List Bool}
    {params : A → AggregationParameters} {candidates : A → Output}
    (hd : ComputableInPolyTime (fun a => (params a).dimension) encA encNat)
    (hslots : ComputableInPolyTime (fun a => (params a).candidatesPerBlock) encA encNat)
    (hradius : ComputableInPolyTime (fun a => (params a).radius) encA encRat)
    (hbound : ComputableInPolyTime (fun a => (params a).bound) encA encRat)
    (hepsilon : ComputableInPolyTime (fun a => (params a).ε) encA encRat)
    (hbeta : ComputableInPolyTime (fun a => (params a).β) encA encRat)
    (hdata : ComputableInPolyTime candidates encA encOutput) :
    ComputableInPolyTime
      (fun a => Cited.encDensestBallInput ((params a).densestInput (candidates a)))
      encA encBits := by
  have hscaled : ComputableInPolyTime
      (fun a => (candidates a).map (List.map (· / (params a).bound)))
      encA encOutput := by
    apply ComputableInPolyTime.mapWithInput hdata
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd encA encRats)
    exact ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.snd (encPair encA encRats) encRat)
      (hbound.comp ((ComputableInPolyTime.fst encA encRats).comp
        (ComputableInPolyTime.fst (encPair encA encRats) encRat)))
  have hs := ComputableInPolyTime.rat_natCast.comp hslots
  have hρ := ComputableInPolyTime.rat_div' hradius hbound
  have hε := ComputableInPolyTime.rat_div' hepsilon
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.rat_pow' hs (ComputableInPolyTime.const 2)))
  have hβ := ComputableInPolyTime.rat_div' hbeta
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hs)
  refine densestRequestWord_polyTime.comp (g := fun a => ((params a).dimension,
    (params a).radius / (params a).bound,
    (params a).ε / (4 * ((params a).candidatesPerBlock : ℚ) ^ 2),
    (params a).β / (2 * ((params a).candidatesPerBlock : ℚ)),
    (candidates a).map (List.map (· / (params a).bound)))) ?_
  exact hd.prod (hρ.prod (hε.prod (hβ.prod hscaled)))

end ListDecoding
