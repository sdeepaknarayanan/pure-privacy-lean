module

public import Cslib.Probability.PMF
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Fixed-length finite random walks for paper 1694, Lemma A.16

The executable part is a structurally recursive loop over blocks of `q` Boolean bits.
Its output and full trajectory laws agree with sequential Markov-kernel execution.
Its transition-work bound is relative to an explicit primitive execution relation;
this file does not claim a Turing-machine or bit-complexity bound for an abstract callback.
Instantiating A.16 still requires its actual rational transition implementation,
its per-call execution-cost proof, and its mixing/transition-accuracy estimates.
-/

namespace SBM1694FiniteWalk

open scoped ENNReal

/-- One supplied block has exactly `q` Boolean coordinates. -/
abbrev BitBlock (q : ℕ) := Fin q → Bool

/-- Execute exactly one transition per supplied block, with no rejection loop. -/
def run {S : Type*} {q : ℕ} (step : S → BitBlock q → S) : S → List (BitBlock q) → S
  | s, [] => s
  | s, b :: bs => run step (step s b) bs

/-- The complete state trajectory, including the initial state. -/
def trajectory {S : Type*} {q : ℕ} (step : S → BitBlock q → S) :
    S → List (BitBlock q) → List S
  | s, [] => [s]
  | s, b :: bs => s :: trajectory step (step s b) bs

@[simp] theorem trajectory_length {S : Type*} {q : ℕ}
    (step : S → BitBlock q → S) (s : S) (bs : List (BitBlock q)) :
    (trajectory step s bs).length = bs.length + 1 := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => simp [trajectory, ih]

/-- The number of supplied bits; a transition is permitted to ignore some of them. -/
def suppliedBits {q : ℕ} (bs : List (BitBlock q)) : ℕ := bs.length * q

/-- Materializing each block into its `q` bits produces exactly the counted tape length. -/
theorem suppliedBits_eq_flatten_length {q : ℕ} (bs : List (BitBlock q)) :
    (bs.flatMap fun b => List.ofFn b).length = suppliedBits bs := by
  induction bs with
  | nil => simp [suppliedBits]
  | cons b bs ih => simp [suppliedBits, List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]

noncomputable def blockLaw (q : ℕ) : PMF (BitBlock q) :=
  Cslib.Probability.PMF.uniformOfFintype (BitBlock q)

/-- Every possible `q`-bit block has probability `2⁻q`. -/
theorem blockLaw_apply (q : ℕ) (b : BitBlock q) :
    blockLaw q b = ((2 : ℝ≥0∞) ^ q)⁻¹ := by
  simp [blockLaw, Cslib.Probability.PMF.uniformOfFintype_apply]

/-- Executable little-endian encoding of `q` Boolean bits as an integer below `2^q`. -/
def blockEquivFin (q : ℕ) : BitBlock q ≃ Fin (2 ^ q) :=
  (Equiv.piCongrRight fun _ : Fin q => finTwoEquiv.symm).trans finFunctionFinEquiv

/-- A uniformly supplied Boolean block induces the exact uniform `q`-bit integer law. -/
theorem blockEquivFin_uniform (q : ℕ) :
    (blockLaw q).map (blockEquivFin q) = Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ q)) := by
  classical
  ext i
  have heq (b : BitBlock q) : i = blockEquivFin q b ↔ b = (blockEquivFin q).symm i := by
    constructor
    · intro h
      apply (blockEquivFin q).injective
      simpa using h.symm
    · intro h
      subst b
      exact ((blockEquivFin q).apply_symm_apply i).symm
  simp only [PMF.map_apply, heq, blockLaw_apply, tsum_ite_eq,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- Independent fresh blocks, generated before running the deterministic loop. -/
noncomputable def tapeLaw (q : ℕ) : ℕ → PMF (List (BitBlock q))
  | 0 => PMF.pure []
  | T + 1 => (blockLaw q).bind fun b => (tapeLaw q T).map (List.cons b)

/-- The induced transition kernel of the supplied deterministic transition implementation. -/
noncomputable def kernel {S : Type*} {q : ℕ} (step : S → BitBlock q → S) (s : S) : PMF S :=
  (blockLaw q).map (step s)

/-- Adapter for a cumulative-integer transition sampler, as in Lemma A.16. -/
theorem kernel_from_uniform_integer {S : Type*} {q : ℕ}
    (next : S → Fin (2 ^ q) → S) (s : S) :
    kernel (fun x b => next x (blockEquivFin q b)) s =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ q))).map (next s) := by
  rw [← blockEquivFin_uniform q, PMF.map_comp]
  rfl

noncomputable def walkLaw {S : Type*} (K : S → PMF S) : ℕ → S → PMF S
  | 0, s => PMF.pure s
  | T + 1, s => (K s).bind (walkLaw K T)

noncomputable def pathLaw {S : Type*} (K : S → PMF S) : ℕ → S → PMF (List S)
  | 0, s => PMF.pure [s]
  | T + 1, s => (K s).bind fun t => (pathLaw K T t).map (List.cons s)

theorem tapeLaw_support {q T : ℕ} {bs : List (BitBlock q)} :
    bs ∈ (tapeLaw q T).support ↔ bs.length = T := by
  induction T generalizing bs with
  | zero => simp [tapeLaw]
  | succ T ih =>
    simp only [tapeLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨b, _, tail, htail, rfl⟩
      simpa using congrArg Nat.succ (ih.mp htail)
    · intro hlen
      cases bs with
      | nil => simp at hlen
      | cons b tail =>
        refine ⟨b, ?_, tail, ih.mpr ?_, rfl⟩
        · simp [blockLaw]
        · simpa using hlen

theorem tapeLaw_exact_bits {q T : ℕ} {bs : List (BitBlock q)}
    (h : bs ∈ (tapeLaw q T).support) : suppliedBits bs = q * T := by
  simp [suppliedBits, tapeLaw_support.mp h, Nat.mul_comm]

/-- Running a sampled finite tape equals sequential independent kernel sampling. -/
theorem run_law {S : Type*} {q : ℕ} (step : S → BitBlock q → S) (T : ℕ) (s : S) :
    (tapeLaw q T).map (run step s) = walkLaw (kernel step) T s := by
  induction T generalizing s with
  | zero => simp [tapeLaw, walkLaw, run, PMF.pure_map]
  | succ T ih =>
    simp only [tapeLaw, PMF.map_bind, PMF.map_comp, walkLaw, kernel, PMF.bind_map]
    change (blockLaw q).bind (fun b => (tapeLaw q T).map (run step (step s b))) = _
    simp only [ih]
    rfl

/-- The same equivalence holds jointly for every visited state, not only the final output. -/
theorem trajectory_law {S : Type*} {q : ℕ} (step : S → BitBlock q → S) (T : ℕ) (s : S) :
    (tapeLaw q T).map (trajectory step s) = pathLaw (kernel step) T s := by
  induction T generalizing s with
  | zero => simp [tapeLaw, pathLaw, trajectory, PMF.pure_map]
  | succ T ih =>
    simp only [tapeLaw, PMF.map_bind, PMF.map_comp, pathLaw, kernel, PMF.bind_map]
    apply congrArg ((blockLaw q).bind)
    funext b
    change (tapeLaw q T).map (trajectory step s ∘ List.cons b) =
      ((pathLaw (kernel step) T (step s b)).map (List.cons s))
    rw [← ih]
    rw [PMF.map_comp]
    rfl

/-- Relative operational semantics: each constructor requires a real primitive-execution
certificate. The index counts transition work only, without claiming a machine-level
implementation or charging an arbitrary callback a fictitious constant cost. -/
inductive Executes {S : Type*} {q : ℕ}
    (primitive : S → BitBlock q → S → ℕ → Prop) :
    List (BitBlock q) → S → S → ℕ → Prop
  | nil (s : S) : Executes primitive [] s s 0
  | cons {b : BitBlock q} {bs : List (BitBlock q)} {s t u : S} {c d : ℕ}
      (head : primitive s b t c) (tail : Executes primitive bs t u d) :
      Executes primitive (b :: bs) s u (c + d)

/-- A verified uniform bound on primitive executions gives a uniform bound on their
accumulated work along the actual executable loop. -/
theorem run_work_bound {S : Type*} {q C : ℕ} (step : S → BitBlock q → S)
    (primitive : S → BitBlock q → S → ℕ → Prop)
    (hstep : ∀ s b, ∃ c ≤ C, primitive s b (step s b) c)
    (bs : List (BitBlock q)) (s : S) :
    ∃ c ≤ bs.length * C, Executes primitive bs s (run step s bs) c := by
  induction bs generalizing s with
  | nil => exact ⟨0, by simp, Executes.nil s⟩
  | cons b bs ih =>
    obtain ⟨c, hc, he⟩ := hstep s b
    obtain ⟨d, hd, ht⟩ := ih (step s b)
    refine ⟨c + d, ?_, Executes.cons he ht⟩
    simpa [Nat.add_mul, Nat.add_comm] using Nat.add_le_add hc hd

/-- On every possible sampled tape, the loop has exactly `T` transitions and `q*T`
supplied bits, and its transition work is at most `T*C` under the given execution proof. -/
theorem sampled_run_work_bound {S : Type*} {q T C : ℕ} (step : S → BitBlock q → S)
    (primitive : S → BitBlock q → S → ℕ → Prop)
    (hstep : ∀ s b, ∃ c ≤ C, primitive s b (step s b) c)
    {bs : List (BitBlock q)} (hbs : bs ∈ (tapeLaw q T).support) (s : S) :
    bs.length = T ∧ suppliedBits bs = q * T ∧
      ∃ c ≤ T * C, Executes primitive bs s (run step s bs) c := by
  have hlen := tapeLaw_support.mp hbs
  refine ⟨hlen, tapeLaw_exact_bits hbs, ?_⟩
  simpa only [hlen] using run_work_bound step primitive hstep bs s

section FiniteTotalVariation

variable {S : Type*} [Fintype S]

/-- Real-valued masses are used only in the analysis, not by the executable loop. -/
noncomputable def mass (p : PMF S) (s : S) : ℝ := (p s).toReal

omit [Fintype S] in
@[simp] theorem mass_nonneg (p : PMF S) (s : S) : 0 ≤ mass p s := ENNReal.toReal_nonneg

theorem mass_sum (p : PMF S) : ∑ s, mass p s = 1 := by
  classical
  unfold mass
  rw [← ENNReal.toReal_sum (fun s _ => p.apply_ne_top s)]
  have hp : ∑ s, p s = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [hp]
  simp

theorem mass_bind (p : PMF S) (K : S → PMF S) (t : S) :
    mass (p.bind K) t = ∑ s, mass p s * mass (K s) t := by
  classical
  unfold mass
  rw [PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top (p.apply_ne_top s)
    ((K s).apply_ne_top t))]
  simp only [ENNReal.toReal_mul]

/-- On a finite space total variation is half the L1 distance between probability masses. -/
noncomputable def totalVariation (p r : PMF S) : ℝ :=
  (∑ s, |mass p s - mass r s|) / 2

@[simp] theorem totalVariation_self (p : PMF S) : totalVariation p p = 0 := by
  simp [totalVariation]

theorem totalVariation_triangle (p r u : PMF S) :
    totalVariation p u ≤ totalVariation p r + totalVariation r u := by
  classical
  have h : (∑ s, |mass p s - mass u s|) ≤
      (∑ s, |mass p s - mass r s|) + ∑ s, |mass r s - mass u s| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    simpa only [sub_add_sub_cancel] using
      abs_add_le (mass p s - mass r s) (mass r s - mass u s)
  unfold totalVariation
  linarith

/-- One binding step is contractive in the input law and adds at most the uniform
per-state total-variation error of its transition law. -/
theorem totalVariation_bind_le (p r : PMF S) (K L : S → PMF S) {η : ℝ}
    (hrow : ∀ s, totalVariation (K s) (L s) ≤ η) :
    totalVariation (p.bind K) (r.bind L) ≤ totalVariation p r + η := by
  classical
  have hrow' (s : S) : (∑ t, |mass (K s) t - mass (L s) t|) ≤ 2 * η := by
    have h := hrow s
    unfold totalVariation at h
    linarith
  have hpoint (t : S) :
      |mass (p.bind K) t - mass (r.bind L) t| ≤
        ∑ s, (|mass p s - mass r s| * mass (K s) t +
          mass r s * |mass (K s) t - mass (L s) t|) := by
    rw [mass_bind, mass_bind, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro s _
    have heq : mass p s * mass (K s) t - mass r s * mass (L s) t =
        (mass p s - mass r s) * mass (K s) t +
          mass r s * (mass (K s) t - mass (L s) t) := by ring
    rw [heq]
    calc
      _ ≤ |(mass p s - mass r s) * mass (K s) t| +
          |mass r s * (mass (K s) t - mass (L s) t)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (mass_nonneg (K s) t),
        abs_of_nonneg (mass_nonneg r s)]
  have hsum : (∑ t, |mass (p.bind K) t - mass (r.bind L) t|) ≤
      (∑ s, |mass p s - mass r s|) + 2 * η := by
    calc
      _ ≤ ∑ t, ∑ s, (|mass p s - mass r s| * mass (K s) t +
          mass r s * |mass (K s) t - mass (L s) t|) :=
        Finset.sum_le_sum (fun t _ => hpoint t)
      _ = (∑ s, |mass p s - mass r s|) +
          ∑ s, mass r s * ∑ t, |mass (K s) t - mass (L s) t| := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass_sum, mul_one]
      _ ≤ (∑ s, |mass p s - mass r s|) + ∑ s, mass r s * (2 * η) := by
        exact add_le_add le_rfl (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hrow' s) (mass_nonneg r s))
      _ = _ := by rw [← Finset.sum_mul, mass_sum, one_mul]
  unfold totalVariation
  linarith

/-- The telescoping estimate used by Lemma A.16: `T` transition errors of at most
`η` accumulate to at most `T*η`, with no mixing assumption. -/
theorem walkLaw_totalVariation_le (K L : S → PMF S) {η : ℝ}
    (hrow : ∀ s, totalVariation (K s) (L s) ≤ η) (T : ℕ) (s : S) :
    totalVariation (walkLaw K T s) (walkLaw L T s) ≤ T * η := by
  induction T generalizing s with
  | zero => simp [walkLaw]
  | succ T ih =>
    have h := totalVariation_bind_le (K s) (L s) (walkLaw K T) (walkLaw L T) ih
    have hr := hrow s
    simp only [walkLaw]
    push_cast
    nlinarith

/-- Connect the actual finite-tape loop to the ideal kernel, separating numerical
transition error from the ideal chain's mixing error. -/
theorem run_totalVariation_le {q : ℕ} (step : S → BitBlock q → S)
    (K : S → PMF S) (π : PMF S) {η δ : ℝ}
    (hrow : ∀ s, totalVariation (kernel step s) (K s) ≤ η)
    (T : ℕ) (s : S) (hmix : totalVariation (walkLaw K T s) π ≤ δ) :
    totalVariation ((tapeLaw q T).map (run step s)) π ≤ T * η + δ := by
  rw [run_law]
  exact (totalVariation_triangle _ (walkLaw K T s) π).trans
    (add_le_add (walkLaw_totalVariation_le _ _ hrow T s) hmix)

/-- A.16's numerical budget and ideal mixing budget each consume at most half of `δ`. -/
theorem run_totalVariation_le_of_half_budgets {q : ℕ}
    (step : S → BitBlock q → S) (K : S → PMF S) (π : PMF S) {η δ : ℝ}
    (hrow : ∀ s, totalVariation (kernel step s) (K s) ≤ η)
    (T : ℕ) (s : S) (hnum : (T : ℝ) * η ≤ δ / 2)
    (hmix : totalVariation (walkLaw K T s) π ≤ δ / 2) :
    totalVariation ((tapeLaw q T).map (run step s)) π ≤ δ := by
  have h := run_totalVariation_le step K π hrow T s hmix
  linarith

end FiniteTotalVariation

end SBM1694FiniteWalk
