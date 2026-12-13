module

public import MaxCut.Enclosure
public import Solutions.SBMPartialGridLaw

@[expose] public section

/-!
# The certified transition table of the grid walk

The grid sampler of `Solutions` (`PurePrivacy1694.SBMPartial.Grid.finiteGrid_law`) takes, for each
vertex `v` and direction `i`, a rational lower bound `lower v i` on the Metropolis probability

`directionProbability λ F v i = (1/4k) min(1, e^{λ(F w - F v)} 2^{bc(v) - bc(w)})`, `w` the
neighbor in direction `i`,

within `rowWidth`. Here `F` is known only through rational enclosures `lo ≤ F ≤ hi` at the grid
points (from the solver, `MaxCut.score_le_hiQ`, `MaxCut.loQ_le_score`). The table `walkLower` takes
`x = λ(lo w - hi v) ≤ λ(F w - F v)`, clamps it to `[-1, 1]`, and bounds `e^x` from below by its
Taylor polynomial minus the remainder bound of `Real.exp_bound`.

* `walkLower_le`: `walkLower ≤ directionProbability` when `|λ(F w - F v)| ≤ 1` for neighbors;
* `directionProbability_sub_walkLower_le`: the gap is at most `2^k/(4k) (3 λ (2 ω) + 2 e_N)`,
  `ω` the enclosure width and `e_N = (N+1)/(N! N)`.
-/

set_option autoImplicit false

open PurePrivacy1694.SBMPartial.Grid PurePrivacy1694.SBMPartial
open SBM1694FiniteWalk

namespace MaxCut

/-! ### Rational lower bounds for `exp` on `[-1, 1]` -/

/-- The Taylor polynomial `∑_{m < N} xᵐ/m!`. -/
def expSum (N : ℕ) (x : ℚ) : ℚ := ∑ m ∈ Finset.range N, x ^ m / m.factorial

/-- The remainder bound `(N + 1)/(N! N)`. -/
def expErr (N : ℕ) : ℚ := (N + 1) / (N.factorial * N)

/-- A lower bound for `eˣ` on `[-1, 1]`. -/
def expLo (N : ℕ) (x : ℚ) : ℚ := expSum N x - expErr N

theorem expErr_nonneg (N : ℕ) : 0 ≤ expErr N := by unfold expErr; positivity

theorem abs_exp_sub_expSum_le {N : ℕ} (hN : 0 < N) {x : ℚ} (hx : |(x : ℝ)| ≤ 1) :
    |Real.exp x - expSum N x| ≤ expErr N := by
  have h := Real.exp_bound hx hN
  have hp : |(x : ℝ)| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have e1 : ((expSum N x : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (x : ℝ) ^ m / m.factorial := by
    simp [expSum]
  have e2 : ((expErr N : ℚ) : ℝ) = (N.succ : ℝ) / (N.factorial * N) := by
    simp [expErr]
  rw [e1, e2]
  refine h.trans ?_
  have : 0 ≤ (N.succ : ℝ) / (N.factorial * N) := by positivity
  nlinarith

theorem expLo_le_exp {N : ℕ} (hN : 0 < N) {x : ℚ} (hx : |(x : ℝ)| ≤ 1) :
    (expLo N x : ℝ) ≤ Real.exp x := by
  have := abs_le.1 (abs_exp_sub_expSum_le hN hx)
  simp only [expLo, Rat.cast_sub]
  linarith [this.1]

theorem exp_sub_expLo_le {N : ℕ} (hN : 0 < N) {x : ℚ} (hx : |(x : ℝ)| ≤ 1) :
    Real.exp x - expLo N x ≤ 2 * expErr N := by
  have := abs_le.1 (abs_exp_sub_expSum_le hN hx)
  simp only [expLo, Rat.cast_sub]
  linarith [this.2]

/-- Clamping to `[-1, 1]`. -/
def clamp1 (x : ℚ) : ℚ := max (-1) (min x 1)

theorem abs_clamp1_le (x : ℚ) : |((clamp1 x : ℚ) : ℝ)| ≤ 1 := by
  have h1 : -1 ≤ clamp1 x := le_max_left _ _
  have h2 : clamp1 x ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  have h1' : (-1 : ℝ) ≤ clamp1 x := by exact_mod_cast h1
  have h2' : ((clamp1 x : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h2
  exact abs_le.2 ⟨h1', h2'⟩

/-- Clamping a lower bound of a point of `[-1, 1]` keeps a lower bound, losing nothing. -/
theorem clamp1_le {x : ℚ} {y : ℝ} (hxy : (x : ℝ) ≤ y) (hy : |y| ≤ 1) :
    ((clamp1 x : ℚ) : ℝ) ≤ y ∧ y - clamp1 x ≤ y - x := by
  have hy' := abs_le.1 hy
  unfold clamp1
  push_cast
  constructor
  · exact max_le (by linarith) ((min_le_left _ _).trans hxy)
  · have : (x : ℝ) ≤ max (-1) (min (x : ℝ) 1) := by
      rcases le_total (x : ℝ) 1 with h | h
      · rw [min_eq_left h]; exact le_max_right _ _
      · exact (by linarith : (x : ℝ) ≤ y).trans (by
          rw [min_eq_right h]; exact (by linarith : y ≤ 1).trans (le_max_right _ _))
    linarith

/-- `eʸ - eˣ ≤ eʸ (y - x)` for `x ≤ y`. -/
theorem exp_sub_exp_le {x y : ℝ} (hxy : x ≤ y) : Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by
  have h := Real.add_one_le_exp (x - y)
  have e : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
  rw [e]
  have := Real.exp_pos y
  nlinarith

/-! ### The table -/

variable {k M : ℕ}

/-- The certified table: `0` towards the outside of the grid, and otherwise
`(1/4k) min(1, max(0, expLo(clamp(λ(lo w - hi v)))) 2^{bc(v)} / 2^{bc(w)})`. -/
def walkLower (lam : ℚ) (N : ℕ) (lo hi : Vertex k M → ℚ) (v : Vertex k M) (i : Fin (2 * k)) : ℚ :=
  if Adjacent v (directionNext v i) then
    1 / (4 * k) * min 1 (max 0 (expLo N (clamp1 (lam * (lo (directionNext v i) - hi v)))) *
      ((2 : ℚ) ^ boundaryCount v / 2 ^ boundaryCount (directionNext v i)))
  else 0

theorem mass_reference (lam : ℝ) (F : Vertex k M → ℝ) (v : Vertex k M) :
    mass (reference lam F) v = weight lam F v / normalizer lam F := by
  unfold mass reference
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (div_nonneg (weight_pos lam F v).le (normalizer_pos lam F).le)]

theorem mass_ratio (lam : ℝ) (F : Vertex k M → ℝ) (v w : Vertex k M) :
    mass (reference lam F) w / mass (reference lam F) v =
      Real.exp (lam * (F w - F v)) * ((2 : ℝ) ^ boundaryCount v / 2 ^ boundaryCount w) := by
  rw [mass_reference, mass_reference, div_div_div_cancel_right₀ (normalizer_pos lam F).ne']
  unfold weight
  rw [mul_sub, Real.exp_sub]
  have := Real.exp_pos (lam * F v)
  field_simp

theorem directionProbability_eq (lam : ℝ) (F : Vertex k M → ℝ) (v : Vertex k M)
    (i : Fin (2 * k)) :
    directionProbability lam F v i =
      if Adjacent v (directionNext v i) then
        1 / (4 * k) * min 1 (Real.exp (lam * (F (directionNext v i) - F v)) *
          ((2 : ℝ) ^ boundaryCount v / 2 ^ boundaryCount (directionNext v i)))
      else 0 := by
  unfold directionProbability Metropolis.offDiag
  rw [mass_ratio]
  rfl

theorem boundaryFactor_pos (v w : Vertex k M) :
    0 < (2 : ℝ) ^ boundaryCount v / 2 ^ boundaryCount w := by positivity

theorem boundaryFactor_le (v w : Vertex k M) :
    (2 : ℝ) ^ boundaryCount v / 2 ^ boundaryCount w ≤ 2 ^ k := by
  rw [div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ boundaryCount v ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (boundaryCount_le v)
    _ ≤ 2 ^ k * 2 ^ boundaryCount w := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num))

variable {lam : ℚ} {N : ℕ} {lo hi : Vertex k M → ℚ} {F : Vertex k M → ℝ} {ω : ℝ}

/-- **The table is a lower bound.** -/
theorem walkLower_le (hN : 0 < N) (hlo : ∀ v, (lo v : ℝ) ≤ F v) (hhi : ∀ v, F v ≤ hi v)
    (hlam : 0 ≤ lam)
    (hstep : ∀ v w, Adjacent v w → |(lam : ℝ) * (F w - F v)| ≤ 1)
    (v : Vertex k M) (i : Fin (2 * k)) :
    (walkLower lam N lo hi v i : ℝ) ≤ directionProbability lam F v i := by
  rw [directionProbability_eq, walkLower]
  split_ifs with hadj
  · set w := directionNext v i
    set f : ℝ := (2 : ℝ) ^ boundaryCount v / 2 ^ boundaryCount w
    have hf : 0 < f := boundaryFactor_pos v w
    have hx : ((lam * (lo w - hi v) : ℚ) : ℝ) ≤ lam * (F w - F v) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith [hlo w, hhi v]) (by exact_mod_cast hlam)
    obtain ⟨hc, -⟩ := clamp1_le hx (hstep v w hadj)
    have he : (expLo N (clamp1 (lam * (lo w - hi v))) : ℝ) ≤ Real.exp (lam * (F w - F v)) :=
      (expLo_le_exp hN (abs_clamp1_le _)).trans (Real.exp_le_exp.2 hc)
    have hm : (max 0 (expLo N (clamp1 (lam * (lo w - hi v)))) : ℝ) ≤
        Real.exp (lam * (F w - F v)) := by
      push_cast
      exact max_le (Real.exp_pos _).le he
    push_cast
    have hk : (0 : ℝ) ≤ 1 / (4 * k) := by positivity
    refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hk
    have : ((2 : ℚ) ^ boundaryCount v / 2 ^ boundaryCount w : ℚ) = (f : ℝ) := by
      simp [f]
    exact mul_le_mul_of_nonneg_right hm hf.le
  · simp

/-- **Width of the table.** -/
theorem directionProbability_sub_walkLower_le (hN : 0 < N) (hlo : ∀ v, (lo v : ℝ) ≤ F v)
    (hhi : ∀ v, F v ≤ hi v) (hwid : ∀ v, (hi v : ℝ) - lo v ≤ ω) (hlam : 0 ≤ lam)
    (hstep : ∀ v w, Adjacent v w → |(lam : ℝ) * (F w - F v)| ≤ 1)
    (v : Vertex k M) (i : Fin (2 * k)) :
    directionProbability lam F v i - walkLower lam N lo hi v i ≤
      2 ^ k / (4 * k) * (3 * (lam * (2 * ω)) + 2 * expErr N) := by
  have hω : 0 ≤ ω := le_trans (by linarith [hlo v, hhi v]) (hwid v)
  have hrhs : 0 ≤ (2 : ℝ) ^ k / (4 * k) * (3 * (lam * (2 * ω)) + 2 * expErr N) := by
    have := expErr_nonneg N
    have : (0 : ℝ) ≤ lam := by exact_mod_cast hlam
    positivity
  rw [directionProbability_eq, walkLower]
  split_ifs with hadj
  swap
  · simpa using hrhs
  set w := directionNext v i
  set f : ℝ := (2 : ℝ) ^ boundaryCount v / 2 ^ boundaryCount w
  have hf : 0 < f := boundaryFactor_pos v w
  have hf2 : f ≤ 2 ^ k := boundaryFactor_le v w
  set y : ℝ := lam * (F w - F v)
  set x : ℚ := lam * (lo w - hi v)
  have hy : |y| ≤ 1 := hstep v w hadj
  have hx : (x : ℝ) ≤ y := by
    simp only [x, y]; push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [hlo w, hhi v]) (by exact_mod_cast hlam)
  obtain ⟨hc, hc2⟩ := clamp1_le hx hy
  have hyx : y - x ≤ lam * (2 * ω) := by
    simp only [x, y]; push_cast
    have : F w - F v - (lo w - hi v) ≤ 2 * ω := by
      linarith [hwid w, hwid v, hhi w, hlo v]
    have hl : (0 : ℝ) ≤ lam := by exact_mod_cast hlam
    nlinarith
  set e : ℚ := expLo N (clamp1 x)
  have he1 : Real.exp y - e ≤ 3 * (lam * (2 * ω)) + 2 * expErr N := by
    have h1 := exp_sub_exp_le hc
    have h2 := exp_sub_expLo_le hN (abs_clamp1_le x)
    have h3 : Real.exp y ≤ 3 := by
      have := Real.exp_le_exp.2 (abs_le.1 hy).2
      have := Real.exp_one_lt_d9
      linarith
    have h4 : y - clamp1 x ≤ lam * (2 * ω) := hc2.trans hyx
    have h5 : 0 ≤ y - clamp1 x := by linarith
    have : Real.exp y * (y - clamp1 x) ≤ 3 * (lam * (2 * ω)) := by
      have := Real.exp_pos y
      calc Real.exp y * (y - clamp1 x) ≤ 3 * (y - clamp1 x) :=
            mul_le_mul_of_nonneg_right h3 h5
        _ ≤ 3 * (lam * (2 * ω)) := by linarith
    simp only [e]
    linarith
  have hfac : ((2 : ℚ) ^ boundaryCount v / 2 ^ boundaryCount w : ℚ) = (f : ℝ) := by simp [f]
  push_cast
  rw [show ((2 : ℝ) ^ boundaryCount v / 2 ^ boundaryCount w) = f from rfl]
  -- `min 1 a - min 1 b ≤ a - b` for `b ≤ a` (here `b = max 0 e · f`)
  have hmax : (max 0 (e : ℝ)) * f ≤ Real.exp y * f := by
    refine mul_le_mul_of_nonneg_right (max_le (Real.exp_pos _).le ?_) hf.le
    exact (expLo_le_exp hN (abs_clamp1_le x)).trans (Real.exp_le_exp.2 hc)
  have hmin : min 1 (Real.exp y * f) - min 1 (max 0 (e : ℝ) * f) ≤
      (Real.exp y - e) * f := by
    have : Real.exp y * f - max 0 (e : ℝ) * f ≤ (Real.exp y - e) * f := by
      have : (e : ℝ) ≤ max 0 (e : ℝ) := le_max_right _ _
      nlinarith
    rcases le_total 1 (max 0 (e : ℝ) * f) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hmax)]
      nlinarith [Real.exp_pos y, le_max_right 0 (e : ℝ), le_max_left 0 (e : ℝ)]
    · rw [min_eq_right h]
      have := min_le_right 1 (Real.exp y * f)
      linarith
  have hk : (0 : ℝ) ≤ 1 / (4 * k) := by positivity
  have hcomb : (Real.exp y - e) * f ≤ (3 * (lam * (2 * ω)) + 2 * expErr N) * 2 ^ k := by
    have h0 : 0 ≤ Real.exp y - e := by
      have := (expLo_le_exp hN (abs_clamp1_le x)).trans (Real.exp_le_exp.2 hc); simp only [e]
      linarith
    exact mul_le_mul he1 hf2 hf.le (by linarith)
  calc 1 / (4 * (k : ℝ)) * min 1 (Real.exp y * f) - 1 / (4 * k) * min 1 (max 0 (e : ℝ) * f)
      = 1 / (4 * k) * (min 1 (Real.exp y * f) - min 1 (max 0 (e : ℝ) * f)) := by ring
    _ ≤ 1 / (4 * k) * ((3 * (lam * (2 * ω)) + 2 * expErr N) * 2 ^ k) :=
        mul_le_mul_of_nonneg_left (hmin.trans hcomb) hk
    _ = 2 ^ k / (4 * k) * (3 * (lam * (2 * ω)) + 2 * expErr N) := by ring

end MaxCut
