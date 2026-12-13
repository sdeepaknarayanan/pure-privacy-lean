import Solutions.KSFiniteSources

namespace PurePrivacy1694.PolyEvalRoot

/-- The interval has lower index `a` and denominator `s`, relative to the initial upper bound. -/
def endpoints (U : ℚ) (a s : ℕ) : ℚ × ℚ :=
  ((a : ℚ) * U / s, ((a : ℚ) + 1) * U / s)

/-- One dyadic bisection step for a nonnegative root. -/
def step (d : ℕ) (x U : ℚ) (state : ℕ × ℕ) : ℕ × ℕ :=
  let (a, s) := state
  let a' := 2 * a
  let s' := 2 * s
  let m := (endpoints U a' s').2
  (if m ^ d ≤ x then a' + 1 else a', s')

/-- Iterate the dyadic bisection with initial interval `[0,U]`. -/
def run (d bits : ℕ) (x U : ℚ) : ℕ × ℕ :=
  (step d x U)^[bits] (0, 1)

/-- Rational interval enclosing the requested root after the chosen number of bisections. -/
def rootInterval (d bits : ℕ) (x U : ℚ) : ℚ × ℚ :=
  let (a, s) := run d bits x U
  endpoints U a s

theorem run_snd (d bits : ℕ) (x U : ℚ) : (run d bits x U).2 = 2 ^ bits := by
  induction bits with
  | zero => rfl
  | succ bits ih =>
    unfold run
    rw [Function.iterate_succ_apply', pow_succ]
    change 2 * (run d bits x U).2 = 2 ^ bits * 2
    rw [ih, Nat.mul_comm]

theorem run_index (d bits : ℕ) (x U : ℚ) :
    (run d bits x U).1 + 1 ≤ (run d bits x U).2 := by
  induction bits with
  | zero => exact Nat.le_refl 1
  | succ bits ih =>
    change ((step d x U)^[bits + 1] (0, 1)).1 + 1 ≤ _
    rw [Function.iterate_succ_apply']
    change (step d x U (run d bits x U)).1 + 1 ≤ (run d (bits + 1) x U).2
    rw [run_snd, pow_succ, ← run_snd d bits x U]
    unfold step
    dsimp only
    split <;> omega

private theorem endpoints_cast (U : ℚ) (a s : ℕ) :
    ((endpoints U a s).1 : ℝ) = (a : ℝ) * U / s ∧
    ((endpoints U a s).2 : ℝ) = ((a : ℝ) + 1) * U / s := by
  constructor <;> norm_num [endpoints]

private theorem step_encloses {d : ℕ} (hd : d ≠ 0) {x U : ℚ} (hU : 0 ≤ (U : ℝ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hpow : ρ ^ d = (x : ℝ)) {a s : ℕ} (hs : 0 < s)
    (hlo : ((endpoints U a s).1 : ℝ) ≤ ρ) (hhi : ρ ≤ ((endpoints U a s).2 : ℝ)) :
    ((endpoints U (step d x U (a, s)).1 (step d x U (a, s)).2).1 : ℝ) ≤ ρ ∧
      ρ ≤ ((endpoints U (step d x U (a, s)).1 (step d x U (a, s)).2).2 : ℝ) := by
  rw [(endpoints_cast U a s).1] at hlo
  rw [(endpoints_cast U a s).2] at hhi
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hmlow : ((endpoints U (2 * a) (2 * s)).1 : ℝ) = (a : ℝ) * U / s := by
    rw [(endpoints_cast U _ _).1]
    push_cast
    field_simp [hs']
  have hmup : ((endpoints U (2 * a + 1) (2 * s)).2 : ℝ) = ((a : ℝ) + 1) * U / s := by
    rw [(endpoints_cast U _ _).2]
    push_cast
    field_simp [hs']
    ring
  have hmeq : ((endpoints U (2 * a + 1) (2 * s)).1 : ℝ) =
      ((endpoints U (2 * a) (2 * s)).2 : ℝ) := by
    rw [(endpoints_cast U _ _).1, (endpoints_cast U _ _).2]
    push_cast
    rfl
  have hm : 0 ≤ ((endpoints U (2 * a) (2 * s)).2 : ℝ) := by
    rw [(endpoints_cast U _ _).2]
    positivity
  dsimp only [step]
  split
  next h =>
    rw [hmeq, hmup]
    refine ⟨?_, hhi⟩
    by_contra! hlt
    have hp := pow_lt_pow_left₀ hlt hρ hd
    have hc : ((endpoints U (2 * a) (2 * s)).2 : ℝ) ^ d ≤ (x : ℝ) := by exact_mod_cast h
    exact (not_lt_of_ge hc) (hpow ▸ hp)
  next h =>
    rw [hmlow]
    refine ⟨hlo, ?_⟩
    by_contra! hlt
    have hp := pow_lt_pow_left₀ hlt hm hd
    apply h
    exact_mod_cast (hp.trans_eq hpow).le

/-- Correctness and exact width of dyadic bisection around any nonnegative root. -/
theorem rootInterval_spec {d : ℕ} (hd : d ≠ 0) (bits : ℕ) (x U : ℚ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hU : ρ ≤ (U : ℝ)) (hpow : ρ ^ d = (x : ℝ)) :
    let lu := rootInterval d bits x U
    0 ≤ (lu.1 : ℝ) ∧ (lu.1 : ℝ) ≤ ρ ∧ ρ ≤ (lu.2 : ℝ) ∧
      (lu.2 : ℝ) - (lu.1 : ℝ) = (U : ℝ) / (2 : ℝ) ^ bits := by
  have hU' := hρ.trans hU
  have encloses : ∀ j, ((rootInterval d j x U).1 : ℝ) ≤ ρ ∧
      ρ ≤ ((rootInterval d j x U).2 : ℝ) := by
    intro j
    induction j with
    | zero => simpa [rootInterval, run, endpoints] using And.intro hρ hU
    | succ j ih =>
      have hpos : 0 < (run d j x U).2 := by rw [run_snd]; positivity
      simpa only [rootInterval, run, Function.iterate_succ_apply'] using
        (step_encloses hd hU' hρ hpow hpos ih.1 ih.2)
  refine ⟨?_, (encloses bits).1, (encloses bits).2, ?_⟩
  · rw [rootInterval, (endpoints_cast U _ _).1]
    positivity
  · rw [rootInterval, (endpoints_cast U _ _).1, (endpoints_cast U _ _).2, run_snd]
    push_cast
    ring

/-- Square-root interval at width `2^{-bits}`, starting with dyadic upper bound `2^e`. -/
def sqrtInterval (bits e : ℕ) (x : ℚ) : ℚ × ℚ :=
  rootInterval 2 (bits + e) x ((2 : ℚ) ^ e)

/-- Square-root enclosure of width `2^{-bits}` given a valid dyadic upper bound. -/
theorem sqrtInterval_spec (bits e : ℕ) {x : ℚ} (hx : 0 ≤ x)
    (he : Real.sqrt (x : ℝ) ≤ (2 : ℝ) ^ e) :
    let lu := sqrtInterval bits e x
    0 ≤ (lu.1 : ℝ) ∧ (lu.1 : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) ≤ (lu.2 : ℝ) ∧
      (lu.2 : ℝ) - (lu.1 : ℝ) = 1 / (2 : ℝ) ^ bits := by
  have hxn : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hUc : Real.sqrt (x : ℝ) ≤ (((2 : ℚ) ^ e : ℚ) : ℝ) := by exact_mod_cast he
  have h := rootInterval_spec (d := 2) (by decide) (bits + e) x ((2 : ℚ) ^ e)
    (Real.sqrt_nonneg _) hUc (Real.sq_sqrt hxn)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ?_⟩
  push_cast
  rw [pow_add]
  have hp : (2 : ℝ) ^ e ≠ 0 := by positivity
  field_simp [hp]

/-- Enclose a rational `d`th root for `x ∈ [0,1]` at width `2^{-bits}`. -/
theorem unit_rootInterval_spec (d bits : ℕ) (hd : 1 ≤ d) {x : ℚ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let lu := rootInterval d bits x 1
    let ρ := (x : ℝ) ^ (1 / (d : ℝ))
    0 ≤ (lu.1 : ℝ) ∧ (lu.1 : ℝ) ≤ ρ ∧ ρ ≤ (lu.2 : ℝ) ∧
      (lu.2 : ℝ) - (lu.1 : ℝ) = 1 / (2 : ℝ) ^ bits := by
  have hx0' : 0 ≤ (x : ℝ) := by exact_mod_cast hx0
  have hx1' : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
  let ρ := (x : ℝ) ^ (1 / (d : ℝ))
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hx0' _
  have hρ1 : ρ ≤ ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_one]
    exact Real.rpow_le_one hx0' hx1' (by positivity)
  have hpow : ρ ^ d = (x : ℝ) := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0', div_mul_cancel₀ _ hd', Real.rpow_one]
  simpa only [Rat.cast_one] using rootInterval_spec (d := d) (by omega) bits x 1 hρ hρ1 hpow

/-- The dyadic radial coin as a rational. -/
def radialInput (q : ℕ) (c : ℕ) : ℚ :=
  ((c : ℚ) + 1) / (KSFinite.gridSize q : ℚ)

/-- Lower endpoint of the rational radial enclosure at the precision in Lemma A.31. -/
def ahatRat (d q c : ℕ) : ℚ :=
  (rootInterval d (3 * q) (radialInput q c) 1).1

/-- Radial evaluator for the types of Lemma A.31 and `A37Finite.FiniteSpec`. -/
def ahat (d q : ℕ) (c : Fin (KSFinite.gridSize q)) : ℝ :=
  (ahatRat d q c : ℝ)

theorem ahat_spec (d q : ℕ) (hd : 1 ≤ d) :
    ∀ c, 0 ≤ ahat d q c ∧ ahat d q c ≤ KSFinite.dyadicU q c ^ (1 / (d : ℝ)) ∧
      KSFinite.dyadicU q c ^ (1 / (d : ℝ)) - ahat d q c ≤ 1 / (2 : ℝ) ^ (3 * q) := by
  intro c
  have hcast : (radialInput q c : ℝ) = KSFinite.dyadicU q c := by
    norm_num [radialInput, KSFinite.dyadicU]
  have hc0 : 0 ≤ KSFinite.dyadicU q c := by unfold KSFinite.dyadicU; positivity
  have hc1 : KSFinite.dyadicU q c ≤ 1 := by
    unfold KSFinite.dyadicU
    rw [div_le_one (by positivity)]
    exact_mod_cast c.isLt
  have hx0 : 0 ≤ radialInput q c := by exact_mod_cast (show 0 ≤ (radialInput q c : ℝ) by rwa [hcast])
  have hx1 : radialInput q c ≤ 1 := by exact_mod_cast (show (radialInput q c : ℝ) ≤ 1 by rwa [hcast])
  have h := unit_rootInterval_spec d (3 * q) hd hx0 hx1
  dsimp only at h
  rw [hcast] at h
  unfold ahat ahatRat
  exact ⟨h.1, h.2.1, (sub_le_sub_right h.2.2.1 _).trans_eq h.2.2.2⟩

end PurePrivacy1694.PolyEvalRoot
