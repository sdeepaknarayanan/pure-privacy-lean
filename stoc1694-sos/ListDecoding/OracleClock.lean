module

public import ListDecoding.Cited
public import MaxCut.ParamTools

/-!
# The oracle clocks computed from rational inputs

The statement's real binary logarithms are only used under a natural ceiling. They
are decided exactly by integer power comparisons, including equality at powers of two.
-/

@[expose] public section

namespace ListDecoding

theorem hkmnCeilLog_eq_clogQ {q : ℚ} (hq : 0 < q) :
    Cited.hkmnCeilLog (q : ℝ) = MaxCut.clogQ q := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Cited.hkmnCeilLog, MaxCut.clogQ, Nat.clog_le_iff_le_pow (by decide : 1 < 2),
    Nat.ceil_le, Nat.ceil_le, div_le_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow,
    Real.log_le_log_iff (by exact_mod_cast hq) (by positivity)]
  exact_mod_cast (Iff.rfl : _ ↔ _)

/-- The exact rational sampler size used in the frozen clock. -/
def samplerSize (p : Cited.HKMNGridParams) : ℕ :=
  1 + p.dimension + MaxCut.clogQ (p.outerRadius / p.innerRadius) +
    MaxCut.clogQ (1 / p.meshAccuracy)

theorem samplerSize_eq (p : Cited.HKMNGridParams) (hp : p.Valid) :
    samplerSize p = Cited.hkmnSize p := by
  obtain ⟨_, hri, _, hro, hγ, _⟩ := hp
  have hratio : 0 < p.outerRadius / p.innerRadius := div_pos (by linarith) hri
  have hacc : 0 < 1 / p.meshAccuracy := div_pos (by norm_num) hγ
  have ha := hkmnCeilLog_eq_clogQ hratio
  have hb := hkmnCeilLog_eq_clogQ hacc
  push_cast at ha hb
  simp only [samplerSize, Cited.hkmnSize, ha, hb]

def counterSize (p : Cited.HKMNGridParams) (ζ β₀ : ℚ) : ℕ :=
  samplerSize p + ⌈1 / ζ⌉₊ + MaxCut.clogQ (1 / β₀)

theorem counterSize_eq (p : Cited.HKMNGridParams) (hp : p.Valid) (ζ β₀ : ℚ) (hβ : 0 < β₀) :
    counterSize p ζ β₀ = Cited.hkmnCountSize p ζ β₀ := by
  have ha := hkmnCeilLog_eq_clogQ (q := 1 / β₀) (div_pos (by norm_num) hβ)
  push_cast at ha
  rw [counterSize, Cited.hkmnCountSize, samplerSize_eq p hp, ha]

/-- Public clock and fair-tape length for one A.9 call. -/
def sampleClock (C c : ℕ) (p : Cited.HKMNGridParams) : ℕ :=
  C * (samplerSize p + (Cited.hkmnGridBits p).length) ^ c

/-- Public clock and fair-tape length for one A.10 call. -/
def countClock (C c : ℕ) (p : Cited.HKMNGridParams) (ζ β₀ : ℚ) : ℕ :=
  C * (counterSize p ζ β₀ + (Cited.hkmnCountBits p ζ β₀).length) ^ c

theorem sampleClock_eq (C c : ℕ) (p : Cited.HKMNGridParams) (hp : p.Valid) :
    sampleClock C c p = C * (Cited.hkmnSize p + (Cited.hkmnGridBits p).length) ^ c := by
  rw [sampleClock, samplerSize_eq p hp]

theorem countClock_eq (C c : ℕ) (p : Cited.HKMNGridParams) (hp : p.Valid)
    (ζ β₀ : ℚ) (hβ : 0 < β₀) :
    countClock C c p ζ β₀ = C * (Cited.hkmnCountSize p ζ β₀ +
      (Cited.hkmnCountBits p ζ β₀).length) ^ c := by
  rw [countClock, counterSize_eq p hp ζ β₀ hβ]


/-- The public grid parameters of A.69. The outer radius is chosen for local coordinates. -/
def scoreGridParams (d : ℕ) (ε ρ η : ℚ) : Cited.HKMNGridParams :=
  let r := min η 1 / 4
  let outer := 2 * ρ + 2
  let L := MaxCut.clogQ (outer / r)
  let ζ := ε / 32
  ⟨d, r, outer, ((2 : ℚ) ^ MaxCut.clogQ (2 * (d : ℚ) ^ 100 * (L : ℚ) / ζ))⁻¹⟩

private theorem scoreGrid_params_positive {ρ η : ℚ} (hρ : 1 ≤ ρ) (hη : 0 < η) :
    0 < min η 1 / 4 ∧ min η 1 / 4 < 1 ∧ 1 < (2 * ρ + 2) ∧
      0 < MaxCut.clogQ ((2 * ρ + 2) / (min η 1 / 4)) := by
  have hr : (0 : ℚ) < min η 1 / 4 := div_pos (lt_min hη (by norm_num)) (by norm_num)
  have hsmall : min η 1 / 4 < (1 : ℚ) := by
    have h := min_le_right η 1
    linarith
  refine ⟨hr, hsmall, by linarith, ?_⟩
  have hp := MaxCut.le_two_pow_clogQ ((2 * ρ + 2) / (min η 1 / 4))
  by_contra! h
  rw [show MaxCut.clogQ ((2 * ρ + 2) / (min η 1 / 4)) = 0 by omega, pow_zero] at hp
  have ht := (div_le_iff₀ hr).mp hp
  linarith

/-- The mesh meets both the sampler bound and the stricter counting mesh condition. -/
theorem scoreGridParams_valid {d : ℕ} (hd : 0 < d) {ε ρ η : ℚ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hρ : 1 ≤ ρ) (hη : 0 < η) :
    let p := scoreGridParams d ε ρ η
    p.Valid ∧
      (p.meshAccuracy : ℝ) ≤ ((ε : ℝ) / 64) /
        ((d : ℝ) ^ 100 * Real.log ((p.outerRadius : ℝ) / p.innerRadius)) := by
  dsimp only
  obtain ⟨hr, hr₁, ho, hL⟩ := scoreGrid_params_positive hρ hη
  let r := min η 1 / 4
  let ρ' := 2 * ρ + 2
  let L := MaxCut.clogQ (ρ' / r)
  let ζ : ℚ := ε / 32
  have hζ : 0 < ζ := div_pos hε (by norm_num)
  have hL' : 0 < (L : ℚ) := by exact_mod_cast hL
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  let q : ℚ := 2 * (d : ℚ) ^ 100 * (L : ℚ) / ζ
  have hq : 0 < q := by dsimp [q]; positivity
  have hdy : (((2 : ℚ) ^ MaxCut.clogQ q)⁻¹ : ℝ) ≤ 1 / (q : ℝ) := by
    push_cast
    exact MaxCut.inv_two_pow_clogQ_le hq
  have hcast : 1 / (q : ℝ) = ((ε : ℝ) / 64) / ((d : ℝ) ^ 100 * (L : ℝ)) := by
    unfold q ζ
    push_cast
    simp [div_eq_mul_inv]
    ring
  have hLreal : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hεreal : (ε : ℝ) ≤ 1 := by exact_mod_cast hε₁
  have hratio : 0 < ρ' / r := div_pos (by dsimp [ρ']; linarith) hr
  have hlog : Real.log ((ρ' : ℝ) / (r : ℝ)) ≤ (L : ℝ) := by
    have hp := MaxCut.le_two_pow_clogQ_real (ρ' / r)
    unfold L
    push_cast at hp
    have hh := Real.log_le_log (by exact_mod_cast hratio) hp
    rw [Real.log_pow] at hh
    have h2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 (show
      (0 : ℝ) ≤ MaxCut.clogQ (ρ' / r) by positivity)])
  have hlogpos : 0 < Real.log ((ρ' : ℝ) / (r : ℝ)) := by
    apply Real.log_pos
    have : 1 < ρ' / r := (lt_div_iff₀ hr).2 (by dsimp [r, ρ'] at *; linarith)
    exact_mod_cast this
  rw [hcast] at hdy
  have hgamma : (0 : ℚ) < ((2 : ℚ) ^ MaxCut.clogQ q)⁻¹ := by positivity
  have hsmall : ((ε : ℝ) / 64) * (L : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ (by linarith)).2 (by linarith)
  have hbound : ((ε : ℝ) / 64) / ((d : ℝ) ^ 100 * (L : ℝ)) ≤ ((d : ℝ) ^ 100)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv]
    calc
      _ = ((ε : ℝ) / 64 * (L : ℝ)⁻¹) * ((d : ℝ) ^ 100)⁻¹ := by ring
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right hsmall
          (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 100))
  have hcount := hdy.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ (ε : ℝ) / 64)
    (by positivity : 0 < (d : ℝ) ^ 100 * Real.log ((ρ' : ℝ) / (r : ℝ)))
    (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (d : ℝ) ^ 100)))
  have hmesh : (scoreGridParams d ε ρ η).meshAccuracy = ((2 : ℚ) ^ MaxCut.clogQ q)⁻¹ := by
    simp only [scoreGridParams, q, L, ρ', r, ζ]
  refine ⟨⟨hd, hr, hr₁, ho, ?_, ?_⟩, ?_⟩
  · rwa [hmesh]
  · simpa [hmesh, scoreGridParams] using hdy.trans hbound
  · rw [hmesh]
    simpa only [Rat.cast_inv, Rat.cast_pow, scoreGridParams] using hcount

/-- Common shell tolerance for the two callers, written using an exact dyadic rational. -/
def jointShellTolerance (p : Cited.HKMNGridParams) (Cs cs Cc cc : ℕ) : ℚ :=
  ((2 : ℚ) ^ max (Cs * samplerSize p ^ cs) (Cc * samplerSize p ^ cc))⁻¹

end ListDecoding
