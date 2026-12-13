module

public import MaxCut.DegreeRelease

/-!
# Private selection among the rounded cuts

The last step selects one of `J` cuts `x⁽¹⁾, …, x⁽ᴶ⁾` with probability proportional to
`e^{ε_S c_G(x⁽ʲ⁾)/4}`: cslib-frontier's exponential mechanism with utility `c_G(x⁽ʲ⁾)` and
sensitivity `Δ = 1`, run at privacy `ε_S/2`.

* `abs_cutSize_sub_le`: one edge changes every cut value by at most `1`;
* `selection_private`: the selector is pure `ε_S/2`-edge-private;
* `selection_utility`: it loses more than `(4/ε_S)(log J + t)` with probability at most `e^{-t}`.
-/

@[expose] public section

open scoped ENNReal

namespace MaxCut

open Classical

variable {n : ℕ}

theorem abs_cutSize_sub_le {G G' : SimpleGraph (Fin n)} (h : EdgeAdjacent G G')
    (x : Fin n → Bool) : |(cutSize G x : ℝ) - cutSize G' x| ≤ 1 := by
  obtain ⟨e, he⟩ := edgeAdjacent_cases h
  rcases he with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
  · have hfin : G.edgeFinset = insert e G'.edgeFinset := by
      ext y; simp [SimpleGraph.mem_edgeFinset, h3]
    have he' : e ∉ G'.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using h2
    simp only [cutSize]
    rw [hfin, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun h ↦ he' (Finset.mem_filter.1 h).1)]; simp
    · simp
  · have hfin : G'.edgeFinset = insert e G.edgeFinset := by
      ext y; simp [SimpleGraph.mem_edgeFinset, h3]
    have he' : e ∉ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using h2
    simp only [cutSize]
    rw [hfin, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun h ↦ he' (Finset.mem_filter.1 h).1)]; simp
    · simp

/-- The selector over a list of `J ≥ 1` cuts. -/
noncomputable def selectLaw {J : ℕ} [NeZero J] (εS : ℝ) (cuts : Fin J → Fin n → Bool)
    (G : SimpleGraph (Fin n)) : PMF (Fin J) :=
  Cslib.Privacy.exponentialMechanism (fun (G : SimpleGraph (Fin n)) j ↦ (cutSize G (cuts j) : ℝ))
    1 (εS / 2) G

theorem selection_private {J : ℕ} [NeZero J] {εS : ℝ} (hε : 0 ≤ εS)
    (cuts : Fin J → Fin n → Bool) :
    Cslib.Privacy.DifferentiallyPrivate (EdgeAdjacent (n := n)) (selectLaw εS cuts) (εS / 2) 0 :=
  Cslib.Privacy.differentiallyPrivate_exponentialMechanism one_pos (by positivity)
    fun {_ _} h j ↦ abs_cutSize_sub_le h (cuts j)

theorem selection_utility {J : ℕ} [NeZero J] {εS : ℝ} (hε : 0 < εS)
    (cuts : Fin J → Fin n → Bool) (G : SimpleGraph (Fin n)) (t : ℝ) :
    (selectLaw εS cuts G).toOuterMeasure
        {j | (cutSize G (cuts j) : ℝ) ≤
          Cslib.Privacy.optUtility (fun (G : SimpleGraph (Fin n)) j ↦ (cutSize G (cuts j) : ℝ)) G -
            4 / εS * (Real.log J + t)} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  have h := Cslib.Privacy.exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card
    (u := fun (G : SimpleGraph (Fin n)) j ↦ (cutSize G (cuts j) : ℝ)) (Δ := 1) (ε := εS / 2)
    one_pos (by positivity) G t
  rw [Fintype.card_fin, show (2 : ℝ) * 1 / (εS / 2) = 4 / εS by field_simp; ring] at h
  exact h

end MaxCut
