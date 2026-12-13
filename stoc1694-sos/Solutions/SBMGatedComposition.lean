module

public import Solutions.SBMFinitePrivacy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# The gated PMF composition in submitted Algorithm A.21

Source: *Pure privacy for structured problems in polynomial time*, submitted
paper 1694, Algorithm A.21 and the privacy proof of Proposition A.22,
printed p. 220 (PDF p. 221).

The algorithm below is an actual PMF bind: release the scalar pair, evaluate its
public gate, and either return the common fallback or draw a fresh public map,
sample a graph-dependent sketch, and decode it without further graph access.
The scalar and sketch privacy guarantees remain explicit hypotheses. This file
does not construct their implementations or claim their running-time bounds.
-/

namespace PurePrivacy1694.SBM.Gated

open scoped BigOperators

/-- Real atom mass of a genuine normalized probability mass function. -/
noncomputable def atom {Ω : Type*} (p : PMF Ω) (o : Ω) : ℝ := (p o).toReal

theorem atom_nonneg {Ω : Type*} (p : PMF Ω) (o : Ω) : 0 ≤ atom p o :=
  ENNReal.toReal_nonneg

theorem atom_bind {R Ω : Type*} [Fintype R] (p : PMF R) (K : R → PMF Ω) (o : Ω) :
    atom (p.bind K) o = ∑ r, atom p r * atom (K r) o := by
  classical
  unfold atom
  rw [PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun r _ => ENNReal.mul_ne_top (p.apply_ne_top r)
    ((K r).apply_ne_top o))]
  simp only [ENNReal.toReal_mul]

/-- All-event pure privacy, now restricted to normalized PMFs. -/
def PureDP {D Ω : Type*} [Fintype Ω] (adj : D → D → Prop)
    (p : D → PMF Ω) (ε : ℝ) : Prop :=
  FinitePureDP adj (fun d => atom (p d)) ε

theorem atom_le_of_private {D Ω : Type*} [Fintype Ω]
    {adj : D → D → Prop} {p : D → PMF Ω} {ε : ℝ}
    (h : PureDP adj p ε) {d d' : D} (hadj : adj d d') (o : Ω) :
    atom (p d) o ≤ Real.exp ε * atom (p d') o := by
  simpa only [eventMass_singleton] using h d d' hadj {o}

/-- The finite bind calculation underlying adaptive composition. -/
theorem bind_atom_le {R Ω : Type*} [Fintype R]
    (p p' : PMF R) (K K' : R → PMF Ω) (ε₁ ε₂ : ℝ)
    (hp : ∀ r, atom p r ≤ Real.exp ε₁ * atom p' r)
    (hK : ∀ r o, atom (K r) o ≤ Real.exp ε₂ * atom (K' r) o) (o : Ω) :
    atom (p.bind K) o ≤ Real.exp (ε₁ + ε₂) * atom (p'.bind K') o := by
  rw [atom_bind, atom_bind, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  calc
    atom p r * atom (K r) o ≤
        (Real.exp ε₁ * atom p' r) * (Real.exp ε₂ * atom (K' r) o) :=
      mul_le_mul (hp r) (hK r o) (atom_nonneg (K r) o)
        (mul_nonneg (Real.exp_pos _).le (atom_nonneg p' r))
    _ = Real.exp (ε₁ + ε₂) * (atom p' r * atom (K' r) o) := by
      rw [Real.exp_add]
      ring

theorem map_atom_le {Y Ω : Type*} [Fintype Y]
    (p p' : PMF Y) (decode : Y → Ω) (ε : ℝ)
    (hp : ∀ y, atom p y ≤ Real.exp ε * atom p' y) (o : Ω) :
    atom (p.map decode) o ≤ Real.exp ε * atom (p'.map decode) o := by
  simpa only [PMF.map, Function.comp_def, add_zero] using
    bind_atom_le p p' (fun y => PMF.pure (decode y))
      (fun y => PMF.pure (decode y)) ε 0 hp (by intro y o; simp) o

/-- The acceptance branch uses a fresh map with the same law on every graph. -/
noncomputable def acceptedLaw {D R A Y Ω : Type*}
    (publicMap : PMF A) (sketch : D → R → A → PMF Y)
    (decode : R → A → Y → Ω) (d : D) (r : R) : PMF Ω :=
  publicMap.bind fun a => (sketch d r a).map (decode r a)

/-- Rejecting a released scalar pair returns a fixed, graph-independent output. -/
noncomputable def branchLaw {D R A Y Ω : Type*}
    (accept : R → Bool) (fallback : Ω) (publicMap : PMF A)
    (sketch : D → R → A → PMF Y) (decode : R → A → Y → Ω)
    (d : D) (r : R) : PMF Ω :=
  if accept r then acceptedLaw publicMap sketch decode d r else PMF.pure fallback

/-- Algorithm A.21's probability-law structure. The scalar release is sampled
first; its realized value fixes the branch and any subsequent public parameters. -/
noncomputable def algorithmLaw {D R A Y Ω : Type*}
    (scalars : D → PMF R) (accept : R → Bool) (fallback : Ω) (publicMap : PMF A)
    (sketch : D → R → A → PMF Y) (decode : R → A → Y → Ω) (d : D) : PMF Ω :=
  (scalars d).bind (branchLaw accept fallback publicMap sketch decode d)

/-- Privacy of the actual bind, from per-atom stage guarantees valid on every input.
The second-stage guarantee is required for every released scalar pair and map,
not only on successful recovery or numerical events. -/
theorem algorithm_private_of_atoms {D R A Y Ω : Type*}
    [Fintype R] [Fintype A] [Fintype Y] [Fintype Ω]
    (adj : D → D → Prop) (scalars : D → PMF R) (accept : R → Bool)
    (fallback : Ω) (publicMap : PMF A) (sketch : D → R → A → PMF Y)
    (decode : R → A → Y → Ω) (ε₁ ε₂ : ℝ) (hε₂ : 0 ≤ ε₂)
    (hscalars : ∀ d d', adj d d' → ∀ r,
      atom (scalars d) r ≤ Real.exp ε₁ * atom (scalars d') r)
    (hsketch : ∀ d d', adj d d' → ∀ r a y,
      atom (sketch d r a) y ≤ Real.exp ε₂ * atom (sketch d' r a) y) :
    PureDP adj (algorithmLaw scalars accept fallback publicMap sketch decode) (ε₁ + ε₂) := by
  apply finite_pureDP_of_atom_inequality
  intro d d' hadj o
  apply bind_atom_le (scalars d) (scalars d') _ _ ε₁ ε₂ (hscalars d d' hadj)
  intro r o
  by_cases hgate : accept r = true
  · simp only [branchLaw, hgate, ↓reduceIte, acceptedLaw]
    simpa only [zero_add] using
      bind_atom_le publicMap publicMap
        (fun a => (sketch d r a).map (decode r a))
        (fun a => (sketch d' r a).map (decode r a)) 0 ε₂
        (by intro a; simp)
        (fun a o => map_atom_le _ _ (decode r a) ε₂ (hsketch d d' hadj r a) o) o
  · have hexp : 1 ≤ Real.exp ε₂ := by simpa using Real.exp_le_exp.mpr hε₂
    simpa [branchLaw, hgate] using
      mul_le_mul_of_nonneg_right hexp (atom_nonneg (PMF.pure fallback) o)

/-- The same composition theorem with the stages supplied as all-event DP laws. -/
theorem algorithm_private {D R A Y Ω : Type*}
    [Fintype R] [Fintype A] [Fintype Y] [Fintype Ω]
    (adj : D → D → Prop) (scalars : D → PMF R) (accept : R → Bool)
    (fallback : Ω) (publicMap : PMF A) (sketch : D → R → A → PMF Y)
    (decode : R → A → Y → Ω) (ε₁ ε₂ : ℝ) (hε₂ : 0 ≤ ε₂)
    (hscalars : PureDP adj scalars ε₁)
    (hsketch : ∀ r a, PureDP adj (fun d => sketch d r a) ε₂) :
    PureDP adj (algorithmLaw scalars accept fallback publicMap sketch decode) (ε₁ + ε₂) := by
  apply algorithm_private_of_atoms adj scalars accept fallback publicMap sketch decode ε₁ ε₂ hε₂
  · intro d d' hadj r
    exact atom_le_of_private hscalars hadj r
  · intro d d' hadj r a y
    exact atom_le_of_private (hsketch r a) hadj y

theorem private_mono {D Ω : Type*} [Fintype Ω]
    {adj : D → D → Prop} {p : D → PMF Ω} {ε ε' : ℝ}
    (h : PureDP adj p ε) (hε : ε ≤ ε') : PureDP adj p ε' := by
  intro d d' hadj E
  apply (h d d' hadj E).trans
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε)
  classical
  unfold eventMass
  apply Finset.sum_nonneg
  intro o _
  split_ifs
  · exact atom_nonneg (p d') o
  · exact le_refl 0

/-- The rational arithmetic in Algorithm A.21; no square-root computation is used. -/
def estimatedDegree (n : ℕ) (releasedEdges : ℚ) : ℚ :=
  min (n : ℚ) (max 1 (2 * releasedEdges / ((n : ℚ) - 1)))

def gateScore (n : ℕ) (C₀ α₀ ε₀ releasedScore : ℚ) : ℚ :=
  α₀ * releasedScore / (2048 * (n : ℚ)) - (C₀ + 1) / ε₀

def a21Accept (n : ℕ) (C₀ α₀ ε₀ : ℚ) (released : ℚ × ℚ) : Bool :=
  decide (0 ≤ gateScore n C₀ α₀ ε₀ released.2 ∧
    estimatedDegree n released.1 ≤ (gateScore n C₀ α₀ ε₀ released.2) ^ 2)

/-- The rejected branch is exactly the rational predicate displayed in A.21. -/
theorem a21_reject_iff (n : ℕ) (C₀ α₀ ε₀ : ℚ) (released : ℚ × ℚ) :
    a21Accept n C₀ α₀ ε₀ released = false ↔
      gateScore n C₀ α₀ ε₀ released.2 < 0 ∨
        (gateScore n C₀ α₀ ε₀ released.2) ^ 2 < estimatedDegree n released.1 := by
  simp only [a21Accept, decide_eq_false_iff_not, not_and_or, not_le]

/-- The exact privacy allocation in Proposition A.22, printed p. 220. -/
theorem paper_privacy_budget (ε ε₀ ω : ℝ) (hε : 0 < ε)
    (hω : ω ≤ ε₀ / 32) (hε₀ : ε₀ ≤ ε / 2) :
    ε₀ + 6 * ω ≤ 19 * ε₀ / 16 ∧
      19 * ε₀ / 16 ≤ 19 * ε / 32 ∧ 19 * ε / 32 < ε := by
  constructor
  · linarith
  constructor <;> linarith

/-- Algorithm A.21's gate and privacy budget, with the two finite-stage DP
guarantees of A.19 and A.16 explicit. `scalarValues` interprets the finite scalar
release alphabet as its pair of rational statistics. -/
theorem a21_private {D R A Y Ω : Type*}
    [Fintype R] [Fintype A] [Fintype Y] [Fintype Ω]
    (adj : D → D → Prop) (scalars : D → PMF R) (scalarValues : R → ℚ × ℚ)
    (fallback : Ω) (publicMap : PMF A) (sketch : D → R → A → PMF Y)
    (decode : R → A → Y → Ω) (n : ℕ) (C₀ α₀ ε₀ : ℚ) (ε ω : ℝ)
    (hε : 0 < ε) (hε₀pos : 0 < ε₀) (hωpos : 0 ≤ ω)
    (hω : ω ≤ (ε₀ : ℝ) / 32) (hε₀ : (ε₀ : ℝ) ≤ ε / 2)
    (hscalars : PureDP adj scalars ((ε₀ : ℝ) / 2 + 4 * ω))
    (hsketch : ∀ r a, PureDP adj (fun d => sketch d r a) ((ε₀ : ℝ) / 2 + 2 * ω)) :
    PureDP adj (algorithmLaw scalars
      (fun r => a21Accept n C₀ α₀ ε₀ (scalarValues r))
      fallback publicMap sketch decode) ε := by
  have hε₀posR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀pos
  have h := algorithm_private adj scalars
    (fun r => a21Accept n C₀ α₀ ε₀ (scalarValues r)) fallback publicMap sketch decode
    ((ε₀ : ℝ) / 2 + 4 * ω) ((ε₀ : ℝ) / 2 + 2 * ω)
    (by positivity) hscalars hsketch
  apply private_mono h
  obtain ⟨hb₁, hb₂, hb₃⟩ := paper_privacy_budget ε ε₀ ω hε hω hε₀
  linarith

end PurePrivacy1694.SBM.Gated
