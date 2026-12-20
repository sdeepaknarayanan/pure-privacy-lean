import SparseMean.Deficit.Defs

/-!
# Restricting pseudoexpectations along an injective renaming (`DEFICIT.md` §5.3 (ii))

For an injective `f : σ → τ` and a pseudoexpectation `Ẽ` in the variables `τ`, `Ẽ ∘ rename f` is a
pseudoexpectation in the variables `σ` (`pERestrict`). Renaming preserves coefficient norms, total
degrees and sums of squares. So approximate satisfaction transfers to every system whose renamed
constraints are constraints of the original system (`ApproxSatisfies.restrict`). This takes the
deficit's program `𝒫^L_T` (variables `DVar`) back to the variables `PVar` of the exact soundness proof.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {σ τ : Type*} {ℓ : ℕ}

/-- Renaming along an injective map preserves the coefficient norm. -/
theorem coeffNorm_rename_of_injective {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℝ) : coeffNorm (rename f p) = coeffNorm p := by
  classical
  unfold coeffNorm
  congr 1
  rw [support_rename_of_injective hf, Finset.sum_image]
  · exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  · intro x _ y _ h
    exact Finsupp.mapDomain_injective hf h

theorem totalDegree_rename_of_injective {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℝ) : (rename f p).totalDegree = p.totalDegree :=
  MvPolynomial.totalDegree_rename_of_injective hf p

/-- `f ↦ Ẽ (rename f p)`, a pseudoexpectation in the variables `σ`. -/
def pERestrict (E : PseudoExpectation τ ℓ) {f : σ → τ} (hf : Function.Injective f) :
    PseudoExpectation σ ℓ where
  toLinearMap := E.toLinearMap.comp (rename f).toLinearMap
  map_one' := by simp
  isPosSemidef g hg := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      PseudoExpectation.coe_toLinearMap]
    exact E.map_mul_self_nonneg (by rwa [totalDegree_rename_of_injective hf])

@[simp] theorem pERestrict_apply (E : PseudoExpectation τ ℓ) {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℝ) : pERestrict E hf p = E (rename f p) := rfl

/-- **Approximate satisfaction restricts.** If every renamed inequality and equality of `A` is one
of `B`, then `Ẽ ⊨_a B` gives `Ẽ ∘ rename f ⊨_a A`. -/
theorem ApproxSatisfies.restrict {E : PseudoExpectation τ ℓ} {f : σ → τ}
    (hf : Function.Injective f) {A : System σ} {B : System τ} {a : ℝ}
    (hineq : ∀ p ∈ A.ineq, rename f p ∈ B.ineq) (heq : ∀ h ∈ A.eq, rename f h ∈ B.eq)
    (hE : E.ApproxSatisfies B a) : (pERestrict E hf).ApproxSatisfies A a := by
  classical
  have hinj : Function.Injective (rename f : MvPolynomial σ ℝ → MvPolynomial τ ℝ) :=
    rename_injective f hf
  refine ⟨fun S hS s hs hd => ?_, fun h hh r hd => ?_⟩
  · have hS' : ((S.image (rename f) : Finset (MvPolynomial τ ℝ)) : Set _) ⊆ B.ineq := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact hineq p (hS hp)
    have hs' : IsSumSq (rename f s) := SparseMean.isSumSq_map (rename f).toRingHom hs
    have hd' : (rename f s).totalDegree + ∑ p ∈ S.image (rename f), p.totalDegree ≤ ℓ := by
      rw [Finset.sum_image fun x _ y _ h => hinj h, totalDegree_rename_of_injective hf]
      simpa [totalDegree_rename_of_injective hf] using hd
    have := hE.1 _ hS' _ hs' hd'
    rw [Finset.prod_image fun x _ y _ h => hinj h, Finset.prod_image fun x _ y _ h => hinj h,
      coeffNorm_rename_of_injective hf] at this
    simp only [coeffNorm_rename_of_injective hf] at this
    simpa [pERestrict_apply, map_prod] using this
  · have := hE.2 _ (heq h hh) (rename f r) (by
      rwa [totalDegree_rename_of_injective hf, totalDegree_rename_of_injective hf])
    rw [coeffNorm_rename_of_injective hf, coeffNorm_rename_of_injective hf, ← map_mul] at this
    simpa [pERestrict_apply] using this

end SparseMean.Deficit
