import SparseMean.Deficit.Restrict

/-!
# The program in the variables `PVar`, for the approximate soundness proof (`DEFICIT.md` §5.3)

`progSystemA eqs X T` is the exact proof's program `𝒫_{X,T}` (`progSystem`), with a real threshold `T` and with
the Boolean bounds `wᵢ ≥ 0`, `1 - wᵢ ≥ 0` as inequalities. Restricting a pseudoexpectation of the
deficit's program `𝒫^L_T` (variables `DVar = PVar ⊕ CVar`) along `Sum.inl` gives one that satisfies
`progSystemA` up to the same slack (`approxSatisfies_progSystemA`).
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d m : ℕ} {ι : Type}

/-- The cardinality constraint `∑ᵢ wᵢ - n + T` in the variables `PVar`, for a real `T`. -/
def cardPolyR (T : ℝ) : MvPolynomial (PVar n d ι) ℝ := ∑ i, wP i + C (T - n)

/-- **`𝒫_{X,T}` with Boolean bounds**, in the variables `PVar`. -/
def progSystemA (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)) (X : Fin n → Vec d) (T : ℝ) :
    System (PVar n d ι) :=
  ⟨{cardPolyR T} ∪ Set.range (fun i : Fin n => wP i) ∪ Set.range (fun i : Fin n => 1 - wP i),
    (progSystem eqs X 0).eq⟩

theorem rename_wP (i : Fin n) :
    rename (Sum.inl : PVar n d ι → DVar n d ι) (wP i) = wD i := by
  simp [wP, wD]

theorem rename_cardPolyR (T : ℝ) :
    rename (Sum.inl : PVar n d ι → DVar n d ι) (cardPolyR T) = cardD (d := d) T := by
  simp [cardPolyR, cardD, map_sum, rename_wP]

variable [Fintype ι]

/-- **Restriction to `PVar`.** -/
theorem approxSatisfies_progSystemA {P : Params d m}
    {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d} {T a : ℝ}
    {E : PseudoExpectation (DVar n d ι) 8} (hE : E.ApproxSatisfies (sys P eqs X T) a) :
    (pERestrict E (Sum.inl_injective : Function.Injective
      (Sum.inl : PVar n d ι → DVar n d ι))).ApproxSatisfies (progSystemA eqs X T) a := by
  refine ApproxSatisfies.restrict Sum.inl_injective (fun p hp => ?_) (fun h hh => ?_) hE
  · simp only [progSystemA, Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hp
    rcases hp with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rw [rename_cardPolyR]; simp [sys, ineqs]
    · rw [rename_wP]; simp only [sys, ineqs, Set.mem_union, Set.mem_range]; tauto
    · rw [map_sub, map_one, rename_wP]; simp only [sys, ineqs, Set.mem_union, Set.mem_range]; tauto
  · exact ⟨h, hh, rfl⟩

end SparseMean.Deficit
