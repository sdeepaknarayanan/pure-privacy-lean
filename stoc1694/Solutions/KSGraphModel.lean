import Solutions.KSSparseConcentration
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false

/-!
# The actual finite balanced-SBM input model

Unordered edges are enumerated by their increasing endpoint pairs, once each.
The law is the independent Bernoulli product with probabilities
`d * (1 + gamma * z_i * z_j) / n`. The sparse concentration theorem is applied
to this law, not to an unspecified random-input distribution.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KS1694Graph

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

theorem edge_card (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  simp only [Edge, Fintype.card_subtype]
  simpa using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))

noncomputable def edgeIndex (n : ℕ) : Fin (n.choose 2) ≃ Edge n :=
  (Fintype.equivFinOfCardEq (edge_card n)).symm

abbrev GraphBits (n : ℕ) := Fin (n.choose 2) → Bool

/-- This finite representation decodes to a genuine undirected simple graph. -/
noncomputable def decodeGraph {n : ℕ} (ω : GraphBits n) : SimpleGraph (Fin n) where
  Adj i j := ∃ k, ω k = true ∧
    (((edgeIndex n k).val.1 = i ∧ (edgeIndex n k).val.2 = j) ∨
      ((edgeIndex n k).val.1 = j ∧ (edgeIndex n k).val.2 = i))
  symm := by
    constructor
    intro i j h
    obtain ⟨k, hk, hij⟩ := h
    exact ⟨k, hk, hij.symm⟩
  loopless := by
    constructor
    intro i h
    obtain ⟨k, hk, hij⟩ := h
    rcases hij with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      have hlt := (edgeIndex n k).property <;> simp [h1,h2] at hlt

theorem decodeGraph_edge {n : ℕ} (ω : GraphBits n) (k : Fin (n.choose 2)) :
    (decodeGraph ω).Adj (edgeIndex n k).val.1 (edgeIndex n k).val.2 ↔ ω k = true := by
  constructor
  · rintro ⟨l, hl, h | h⟩
    · have he : edgeIndex n l = edgeIndex n k := Subtype.ext (Prod.ext h.1 h.2)
      have hlk := (edgeIndex n).injective he
      simpa [hlk] using hl
    · have hk := (edgeIndex n k).property
      have hl' := (edgeIndex n l).property
      rw [h.1,h.2] at hl'
      exact False.elim (lt_asymm hk hl')
  · intro hk
    exact ⟨k,hk,Or.inl ⟨rfl,rfl⟩⟩

noncomputable def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : GraphBits n := by
  classical
  exact fun k => decide (G.Adj (edgeIndex n k).val.1 (edgeIndex n k).val.2)

theorem encode_decode {n : ℕ} (ω : GraphBits n) : encodeGraph (decodeGraph ω) = ω := by
  classical
  funext k
  simp only [encodeGraph, decodeGraph_edge]
  cases ω k <;> rfl

theorem decode_encode {n : ℕ} (G : SimpleGraph (Fin n)) : decodeGraph (encodeGraph G) = G := by
  classical
  ext i j
  constructor
  · rintro ⟨k,hk,h | h⟩
    · have hadj := of_decide_eq_true hk
      simpa only [h.1,h.2] using hadj
    · have hadj := of_decide_eq_true hk
      have hadj' : G.Adj j i := by simpa only [h.1,h.2] using hadj
      exact hadj'.symm
  · intro hadj
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hij | hji
    · let e : Edge n := ⟨(i,j),hij⟩
      let k := (edgeIndex n).symm e
      have hk : edgeIndex n k = e := (edgeIndex n).apply_symm_apply e
      refine ⟨k,?_,Or.inl ?_⟩
      · simp [encodeGraph,hk,e,hadj]
      · simp [hk,e]
    · let e : Edge n := ⟨(j,i),hji⟩
      let k := (edgeIndex n).symm e
      have hk : edgeIndex n k = e := (edgeIndex n).apply_symm_apply e
      refine ⟨k,?_,Or.inr ?_⟩
      · simp [encodeGraph,hk,e,hadj.symm]
      · simp [hk,e]

/-- There is no extra orientation, repeated edge, or loop in the bit representation. -/
noncomputable def graphEquiv (n : ℕ) : GraphBits n ≃ SimpleGraph (Fin n) where
  toFun := decodeGraph
  invFun := encodeGraph
  left_inv := encode_decode
  right_inv := decode_encode

noncomputable def edgeProbability {n : ℕ} (d γ : ℝ) (z : Fin n → ℝ) (k : Fin (n.choose 2)) : ℝ :=
  d * (1 + γ * z (edgeIndex n k).val.1 * z (edgeIndex n k).val.2) / n

theorem edgeProbability_bounds {n : ℕ} (hn : 0 < n) (d γ : ℝ)
    (hd : 0 ≤ d) (hγ : γ ∈ Set.Icc 0 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (k : Fin (n.choose 2)) :
    0 ≤ edgeProbability d γ z k ∧ edgeProbability d γ z k ≤ d * (1 + γ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold edgeProbability
  constructor
  · apply div_nonneg _ hnR.le
    apply mul_nonneg hd
    rcases hz (edgeIndex n k).val.1 with h1 | h1 <;>
      rcases hz (edgeIndex n k).val.2 with h2 | h2 <;>
      rw [h1,h2] <;> nlinarith [hγ.1,hγ.2]
  · apply div_le_div_of_nonneg_right _ hnR.le
    apply mul_le_mul_of_nonneg_left _ hd
    rcases hz (edgeIndex n k).val.1 with h1 | h1 <;>
      rcases hz (edgeIndex n k).val.2 with h2 | h2 <;>
      rw [h1,h2] <;> nlinarith [hγ.1,hγ.2]

noncomputable def edgeParameter {n : ℕ} (hn : 0 < n) (d γ : ℝ)
    (hd : 0 ≤ d) (hγ : γ ∈ Set.Icc 0 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n)
    (k : Fin (n.choose 2)) : unitInterval :=
  ⟨edgeProbability d γ z k, (edgeProbability_bounds hn d γ hd hγ z hz k).1,
    (edgeProbability_bounds hn d γ hd hγ z hz k).2.trans
      ((div_le_one (by exact_mod_cast hn : (0 : ℝ) < n)).mpr hsize)⟩

/-- The SBM graph-bit law, with the exact probabilities rather than clipped substitutes. -/
noncomputable def sbmLaw {n : ℕ} (hn : 0 < n) (d γ : ℝ)
    (hd : 0 ≤ d) (hγ : γ ∈ Set.Icc 0 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n) : Measure (GraphBits n) :=
  KS1694SparseConcentration.law (edgeParameter hn d γ hd hγ z hz hsize)

instance sbmLaw_probability {n : ℕ} (hn : 0 < n) (d γ : ℝ)
    (hd : 0 ≤ d) (hγ : γ ∈ Set.Icc 0 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n) :
    IsProbabilityMeasure (sbmLaw hn d γ hd hγ z hz hsize) := by
  unfold sbmLaw
  infer_instance

theorem sbm_edges_independent {n : ℕ} (hn : 0 < n) (d γ : ℝ)
    (hd : 0 ≤ d) (hγ : γ ∈ Set.Icc 0 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n) :
    iIndepFun (fun k (G : GraphBits n) => G k) (sbmLaw hn d γ hd hγ z hz hsize) := by
  exact iIndepFun_pi (X := fun _ b => b) (fun _ => measurable_id.aemeasurable)

theorem sbm_edge_mean {n : ℕ} (hn : 0 < n) (d γ : ℝ)
    (hd : 0 ≤ d) (hγ : γ ∈ Set.Icc 0 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n)
    (k : Fin (n.choose 2)) :
    (∫ G, (if G k then (1 : ℝ) else 0) ∂sbmLaw hn d γ hd hγ z hz hsize) =
      edgeProbability d γ z k := by
  unfold sbmLaw KS1694SparseConcentration.law
  change (∫ G, (fun b : Bool => if b then (1 : ℝ) else 0) (G k)
    ∂Measure.pi (fun i => bernoulliMeasure true false (edgeParameter hn d γ hd hγ z hz hsize i))) = _
  have he := integral_comp_eval
    (μ := fun i => bernoulliMeasure true false (edgeParameter hn d γ hd hγ z hz hsize i))
    (i := k) (f := fun b : Bool => if b then (1 : ℝ) else 0)
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).aestronglyMeasurable
  rw [he]
  rw [integral_bernoulliMeasure]
  simp [edgeParameter]

/-- Lemma 8.4 instantiated to the actual SBM parameters. Balancedness is not
needed for this concentration lemma, so the statement also covers unbalanced labels. -/
theorem sbm_sparse_lower_tail {n : ℕ} (hn : 0 < n) (d γ : ℝ)
    (hd : 0 < d) (hγ : γ ∈ Set.Icc 0 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n)
    (f : GraphBits n → ℝ) (Λ t : ℝ) (hΛ : 0 < Λ) (ht : 0 < t)
    (hf : KS1694SparseConcentration.CoordinateBound f (Λ / n)) :
    (sbmLaw hn d γ hd.le hγ z hz hsize).real
      {G | f G ≤ (∫ H, f H ∂sbmLaw hn d γ hd.le hγ z hz hsize) - t} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (2 * (d * Λ ^ 2 + Λ * t / 3))) := by
  apply KS1694SparseConcentration.lemma8_4 hn _ f hd hΛ ht _ hf
  intro k
  change edgeProbability d γ z k ≤ 2 * d / n
  apply (edgeProbability_bounds hn d γ hd.le hγ z hz k).2.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [hγ.2]

end KS1694Graph
