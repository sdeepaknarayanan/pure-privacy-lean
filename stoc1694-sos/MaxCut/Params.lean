module

public import MaxCut.ParamTools

@[expose] public section

/-!
# The parameters

`Const` holds the numbers fixed by the input parameters `(d₀, η, τ, ε, r)` and the constants of the
cited RIP statement; `Const.par c n` is the parameter record for `n` vertices, by explicit formulas.
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

/-- The numbers fixed by the input parameters. -/
structure Const where
  /-- the privacy budget, a rational in `[ε/2, ε]` -/
  e : ℚ
  /-- the accuracy, a rational in `[η/2, η]` -/
  ηq : ℚ
  /-- `⌈r⌉` -/
  rN : ℕ
  /-- the recovery rank parameter `s' ≥ 900 r/η²` -/
  s' : ℕ
  /-- the rounding depth `2^t ≥ 225 r/η²` -/
  t : ℕ
  /-- the weight precision `w ≥ 7200/η²` -/
  w : ℕ
  /-- the penalty root `lp ≥ 180 r/η` -/
  lp : ℕ
  /-- `⌈D_RIP⌉` and `⌈log(1000 A_RIP)/c_RIP⌉` -/
  Dr : ℕ
  K₀ : ℕ
  /-- the bases, with `log β_R ∈ (e/96, e/48)`, `log β_S ∈ (e/48, e/24)` -/
  βR : ℚ
  βS : ℚ

namespace Const

variable (c : Const) (n : ℕ)

def D : ℕ := 6 + 2 * 2 ^ c.t
def lam : ℚ := c.e / 8
def X : ℕ := c.Dr * n * (4 * c.s') + c.K₀
def s : ℕ := Nat.sqrt (c.X n) + 1
def k : ℕ := c.s n ^ 2
def R (_c : Const) (n : ℕ) : ℚ := (n : ℚ) ^ 3
def Lv : ℚ := (c.lp : ℚ) ^ 2 * (2 * (n : ℚ) ^ 3 + 6 * ((c.k n : ℚ) * c.R n))
def M : ℕ := ⌈40 * c.lam * c.Lv n * c.R n * c.k n⌉₊ + 1
def Wq : ℚ := (n : ℚ) ^ 2 + (c.lp : ℚ) ^ 2 * ((n : ℚ) ^ 3 + c.k n * c.R n) ^ 2
def rw : ℚ := rowWidth (c.k n) (c.M n) c.lam (c.Wq n)
def Bq : ℚ := (1 + 3 * (n : ℚ)) ^ (c.D / 2)
def Q₁ : ℚ := (n : ℚ) ^ 2 + c.lp * ((n : ℚ) ^ 3 + c.R n)
def Kδ (Q : ℚ) : ℚ := 4 * Q + 2 * c.D * 2 ^ n * (Q + Q * c.Bq n)
def K₁ : ℚ := 1 + c.Kδ n (c.Q₁ n) * (1 + c.k n * (1 + 2 * c.Q₁ n * c.Bq n))
def ι₁ : ℚ := 1 / 2 ^ clogQ (c.K₁ n * (1 + 3 * 2 ^ c.k n * c.lam / (c.rw n * c.k n)))
def N : ℕ := clogQ (4 * 2 ^ c.k n / (c.rw n * c.k n)) + 1
def Q₂ : ℚ := (n : ℚ) ^ 3 + c.R n
def ι₂ : ℚ := 1 / 2 ^ clogQ (1600 * c.rN * (1 + c.s n * c.Kδ n (c.Q₂ n)) ^ 2 / c.ηq ^ 2)
def aR : ℚ := min (1 / 2) (c.e / 24) / n
def aS : ℚ := min (1 / 2) (c.e / 24)
def qR : ℕ := clogQ (16 * (n : ℚ) ^ 2 * c.βR ^ n / c.aR n)
def qS : ℕ := clogQ (4096 * c.βS ^ (n ^ 2) / c.aS)
def qr : ℕ := clogQ (40 * (2 + 2 ^ c.t * (4 + (n : ℚ) * n)) / c.ηq)

/-- The parameter record for `n` vertices. -/
def par : Par where
  qR := c.qR n
  w := c.w
  βR := c.βR
  s := c.s n
  R := c.R n
  M := c.M n
  lam := c.lam
  Wq := c.Wq n
  N := c.N n
  lp := c.lp
  D := c.D
  η₁ := c.ι₁ n
  γ₁ := c.ι₁ n
  θ₁ := 2 * c.ι₁ n * c.D * 2 ^ n
  η₂ := c.ι₂ n
  γ₂ := c.ι₂ n
  θ₂ := 2 * c.ι₂ n * c.D * 2 ^ n
  qr := c.qr n
  t := c.t
  J := 15
  βS := c.βS
  qS := c.qS n

end Const

namespace Const

variable (c : Const) {n : ℕ}

theorem s_pos (n : ℕ) : 0 < c.s n := Nat.succ_pos _

theorem k_pos (n : ℕ) : 0 < c.k n := by unfold k; exact pow_pos (c.s_pos n) 2

theorem M_pos (n : ℕ) : 0 < c.M n := Nat.succ_pos _

theorem D_ge (_n : ℕ) : 6 ≤ c.D := by unfold D; omega

theorem R_pos (hn : 0 < n) : 0 < c.R n := by unfold R; exact pow_pos (by exact_mod_cast hn) 3

theorem Bq_ge_one (n : ℕ) : 1 ≤ c.Bq n := by
  unfold Bq
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  exact one_le_pow₀ (by linarith)

theorem Q₁_ge_one (hn : 0 < n) : 1 ≤ c.Q₁ n := by
  unfold Q₁ R
  have : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have : (0 : ℚ) ≤ c.lp * ((n : ℚ) ^ 3 + (n : ℚ) ^ 3) := by positivity
  nlinarith

theorem Kδ_ge {Q : ℚ} (hQ : 1 ≤ Q) (n : ℕ) : 2 * c.D * 2 ^ n ≤ c.Kδ n Q ∧ 0 ≤ c.Kδ n Q := by
  unfold Kδ
  have := c.Bq_ge_one n
  have h0 : (0 : ℚ) ≤ 2 * c.D * 2 ^ n := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℚ) ≤ Q + Q * c.Bq n by nlinarith) h0]
  · positivity

theorem K₁_ge (hn : 0 < n) : c.Kδ n (c.Q₁ n) ≤ c.K₁ n ∧ 1 ≤ c.K₁ n := by
  unfold K₁
  have hK := (c.Kδ_ge (c.Q₁_ge_one hn) n).2
  have := c.Bq_ge_one n
  have := c.Q₁_ge_one hn
  have : (1 : ℚ) ≤ 1 + c.k n * (1 + 2 * c.Q₁ n * c.Bq n) := by
    have : (0 : ℚ) ≤ c.k n * (1 + 2 * c.Q₁ n * c.Bq n) := by positivity
    linarith
  constructor <;> nlinarith

theorem rw_pos (he : 0 < c.e) (n : ℕ) : 0 < c.rw n :=
  rowWidth_pos (c.k_pos n) (c.M_pos n) (by unfold lam; positivity)

theorem ι₁_facts (he : 0 < c.e) (hn : 0 < n) :
    0 < c.ι₁ n ∧ c.ι₁ n * c.K₁ n * (1 + 3 * 2 ^ c.k n * c.lam / (c.rw n * c.k n)) ≤ 1 := by
  have hrw := c.rw_pos he n
  have hk : (0 : ℚ) < c.k n := by exact_mod_cast c.k_pos n
  have hlam : 0 < c.lam := by unfold lam; positivity
  have hK := (c.K₁_ge hn).2
  set Y := c.K₁ n * (1 + 3 * 2 ^ c.k n * c.lam / (c.rw n * c.k n))
  have hY : 1 ≤ Y := by
    have : (0 : ℚ) ≤ 3 * 2 ^ c.k n * c.lam / (c.rw n * c.k n) := by positivity
    nlinarith
  have h2 := le_two_pow_clogQ Y
  have hp : (0 : ℚ) < 2 ^ clogQ Y := by positivity
  refine ⟨by unfold ι₁; positivity, ?_⟩
  unfold ι₁
  rw [mul_assoc, div_mul_eq_mul_div, one_mul, div_le_one hp]
  exact h2

theorem walkOK (he : 0 < c.e) (hn : 0 < n) (hw : 0 < c.w) : WalkOK (c.par n) n := by
  have hrw := c.rw_pos he n
  have hk : (0 : ℚ) < c.k n := by exact_mod_cast c.k_pos n
  have hlam : 0 < c.lam := by unfold lam; positivity
  obtain ⟨hι0, hι⟩ := c.ι₁_facts he hn
  obtain ⟨hKK, hK1⟩ := c.K₁_ge hn
  have hQ1 := c.Q₁_ge_one hn
  obtain ⟨hKδD, hKδ0⟩ := c.Kδ_ge hQ1 n
  have hX0 : (0 : ℚ) ≤ 3 * 2 ^ c.k n * c.lam / (c.rw n * c.k n) := by positivity
  -- `ι K₁ ≤ 1`, `ι Kδ ≤ 1`, `ι ≤ 1/5`
  have hιK₁ : c.ι₁ n * c.K₁ n ≤ 1 := by nlinarith
  have hKδ4 : 4 ≤ c.Kδ n (c.Q₁ n) := by
    unfold Kδ; have := c.Bq_ge_one n
    have : (0 : ℚ) ≤ 2 * c.D * 2 ^ n * (c.Q₁ n + c.Q₁ n * c.Bq n) := by positivity
    nlinarith
  have hK₁5 : 1 + c.Kδ n (c.Q₁ n) ≤ c.K₁ n := by
    unfold K₁
    have := c.Bq_ge_one n
    have : (0 : ℚ) ≤ c.k n * (1 + 2 * c.Q₁ n * c.Bq n) := by positivity
    nlinarith
  have hι5 : c.ι₁ n ≤ 1 / 5 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hιKδ : c.ι₁ n * c.Kδ n (c.Q₁ n) ≤ 1 := by nlinarith
  have hθ1 : 2 * c.ι₁ n * c.D * 2 ^ n ≤ 1 := by nlinarith
  refine ⟨hn, c.s_pos n, hw, ?_, ?_, c.M_pos n, Nat.succ_pos _, hι0, hι0,
    (show (0 : ℚ) ≤ 2 * c.ι₁ n * c.D * 2 ^ n by positivity), hθ1,
    theta_ok (n := n) c.D hι0.le, c.R_pos hn, hlam, (show (0 : ℚ) ≤ (c.lp : ℚ) by positivity),
    ?_, ?_, ?_⟩
  · show Even (6 + 2 * 2 ^ c.t); exact ⟨3 + 2 ^ c.t, by ring⟩
  · show 2 ≤ 6 + 2 * 2 ^ c.t; omega
  · -- the mesh
    show 40 * ((c.lam : ℚ) : ℝ) * (c.par n).Lv n * ((c.R n : ℚ) : ℝ) * (c.k n : ℝ) ≤ (c.M n : ℝ)
    have h1 : (40 * c.lam * c.Lv n * c.R n * c.k n : ℚ) ≤ c.M n := by
      unfold M; push_cast; have := Nat.le_ceil (40 * c.lam * c.Lv n * c.R n * c.k n); linarith
    have e : (c.par n).Lv n = ((c.Lv n : ℚ) : ℝ) := by
      simp only [Par.Lv, Lv, par, Par.k, k]; push_cast; ring
    rw [e]; exact_mod_cast h1
  · show (n : ℝ) ^ 2 + ((c.lp : ℚ) : ℝ) ^ 2 * ((n : ℝ) ^ 3 + (c.k n : ℝ) * ((c.R n : ℚ) : ℝ)) ^ 2 ≤
      ((c.Wq n : ℚ) : ℝ)
    simp [Wq]
  · -- the width
    have hιR : (0 : ℝ) < ((c.ι₁ n : ℚ) : ℝ) := Rat.cast_pos.2 hι0
    have hkR : (0 : ℝ) < (c.k n : ℝ) := by exact_mod_cast c.k_pos n
    have hlR : (0 : ℝ) < ((c.lam : ℚ) : ℝ) := Rat.cast_pos.2 hlam
    have hrR : (0 : ℝ) < ((c.rw n : ℚ) : ℝ) := Rat.cast_pos.2 hrw
    have hQR : (1 : ℝ) ≤ ((c.Q₁ n : ℚ) : ℝ) := by exact_mod_cast hQ1
    have hBq : (1 : ℝ) ≤ ((c.Bq n : ℚ) : ℝ) := by exact_mod_cast c.Bq_ge_one n
    have hι5R : ((c.ι₁ n : ℚ) : ℝ) ≤ 1 / 5 := by
      have h := (Rat.cast_le (K := ℝ)).2 hι5
      simpa using h
    have hιK₁R' : ((c.ι₁ n : ℚ) : ℝ) * ((c.K₁ n : ℚ) : ℝ) *
        (1 + 3 * 2 ^ c.k n * ((c.lam : ℚ) : ℝ) / (((c.rw n : ℚ) : ℝ) * (c.k n : ℝ))) ≤ 1 := by
      exact_mod_cast hι
    have hιKdR' : ((c.ι₁ n : ℚ) : ℝ) * ((c.Kδ n (c.Q₁ n) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hιKδ
    set ι : ℝ := ((c.ι₁ n : ℚ) : ℝ)
    set kR : ℝ := (c.k n : ℝ)
    set lR : ℝ := ((c.lam : ℚ) : ℝ)
    set rR : ℝ := ((c.rw n : ℚ) : ℝ)
    set Q : ℝ := ((c.Q₁ n : ℚ) : ℝ)
    set Kd : ℝ := ((c.Kδ n (c.Q₁ n) : ℚ) : ℝ)
    set K1 : ℝ := ((c.K₁ n : ℚ) : ℝ)
    set Bq : ℝ := ((c.Bq n : ℚ) : ℝ)
    have hιK₁R : ι * K1 * (1 + 3 * 2 ^ c.k n * lR / (rR * kR)) ≤ 1 := hιK₁R'
    have hιKdR : ι * Kd ≤ 1 := hιKdR'
    have hK1def : K1 = 1 + Kd * (1 + kR * (1 + 2 * Q * Bq)) := by
      simp only [K1, Kd, kR, Q, Bq, K₁]; push_cast; ring
    have hKddef : Kd = 4 * Q + 2 * c.D * 2 ^ n * (Q + Q * (1 + 3 * n) ^ (c.D / 2)) := by
      simp only [Kd, Q, Kδ, Const.Bq]; push_cast; ring
    have hQdef : (c.par n).Q n = Q := by
      simp only [Par.Q, Q, Q₁, par, R]; push_cast; ring
    -- the repair error
    have hι12 : ι ≤ 1 / 2 := by linarith
    have hδ := enclδ_le (n := n) c.D hι0.le hι12 (show 0 ≤ Q by linarith)
    rw [← hKddef] at hδ
    have hB := enclB_le (n := n) c.D hι0.le hι0.le (by linarith)
    have hB' : enclB n c.D (c.ι₁ n) (c.ι₁ n) ≤ Bq := by
      refine hB.trans (le_of_eq ?_); simp only [Bq, Const.Bq]; push_cast; ring
    have hB0 := enclB_nonneg (n := n) c.D hι0.le hι0.le
    set δ := enclδ n c.D (c.ι₁ n) (c.ι₁ n) (2 * c.ι₁ n * c.D * 2 ^ n) Q
    have hδ0 : 0 ≤ δ := by
      simp only [δ, enclδ]
      have : (0 : ℝ) ≤ ((2 * c.ι₁ n * c.D * 2 ^ n : ℚ) : ℝ) := by
        have : (0 : ℚ) ≤ 2 * c.ι₁ n * c.D * 2 ^ n := by positivity
        exact_mod_cast this
      push_cast at this ⊢
      have : (0 : ℝ) ≤ Q := by linarith
      positivity
    have hδ1 : δ ≤ 1 := hδ.trans hιKdR
    have hω : (c.par n).ω n ≤ ι * K1 := by
      simp only [Par.ω, hQdef]
      show ι + δ * (1 + kR * (δ + 2 * Q * enclB n c.D (c.ι₁ n) (c.ι₁ n))) ≤ ι * K1
      rw [hK1def]
      have h1 : δ + 2 * Q * enclB n c.D (c.ι₁ n) (c.ι₁ n) ≤ 1 + 2 * Q * Bq := by
        have := mul_le_mul_of_nonneg_left hB' (show 0 ≤ 2 * Q by linarith)
        linarith
      have h2 : 1 + kR * (δ + 2 * Q * enclB n c.D (c.ι₁ n) (c.ι₁ n)) ≤
          1 + kR * (1 + 2 * Q * Bq) := by nlinarith
      have h3 : 0 ≤ 1 + kR * (δ + 2 * Q * enclB n c.D (c.ι₁ n) (c.ι₁ n)) := by positivity
      have h4 := mul_le_mul hδ h2 h3 (by positivity)
      nlinarith
    -- assemble
    set Xr : ℝ := 3 * 2 ^ c.k n * lR / (rR * kR)
    have hX0 : 0 < Xr := by positivity
    have hωX : (c.par n).ω n ≤ 1 / Xr := by
      refine hω.trans ?_
      rw [le_div_iff₀ hX0]
      nlinarith
    have hN := expErr_le (N := (c.par n).N) (Nat.succ_pos _)
    have hNp : (8 * 2 ^ c.k n / (rR * kR) : ℝ) ≤ 2 ^ (c.par n).N := by
      show _ ≤ (2 : ℝ) ^ (clogQ (4 * 2 ^ c.k n / (c.rw n * c.k n)) + 1)
      rw [pow_succ]
      have := le_two_pow_clogQ_real (4 * 2 ^ c.k n / (c.rw n * c.k n))
      push_cast at this
      simp only [rR, kR]
      have e : (8 * 2 ^ c.k n / (((c.rw n : ℚ) : ℝ) * (c.k n : ℝ)) : ℝ) =
          2 * (4 * 2 ^ c.k n / (((c.rw n : ℚ) : ℝ) * (c.k n : ℝ))) := by ring
      rw [e]
      linarith
    have hpar : ((c.par n).k : ℝ) = kR := by simp [par, Par.k, kR, k]
    have hrw' : ((rowWidth (c.par n).k (c.par n).M (c.par n).lam (c.par n).Wq : ℚ) : ℝ) = rR := rfl
    rw [hrw', hpar]
    have hlam' : (((c.par n).lam : ℚ) : ℝ) = lR := rfl
    rw [hlam']
    have h2k : (0 : ℝ) < 2 ^ c.k n := by positivity
    have hkpow : (2 : ℝ) ^ (c.k n) = 2 ^ ((c.par n).k) := rfl
    rw [← hkpow]
    have t1 : 2 ^ c.k n / (4 * kR) * (3 * (lR * (2 * (c.par n).ω n))) ≤ rR / 2 := by
      have := mul_le_mul_of_nonneg_left hωX (show (0 : ℝ) ≤ 2 ^ c.k n / (4 * kR) * (6 * lR) by
        positivity)
      calc 2 ^ c.k n / (4 * kR) * (3 * (lR * (2 * (c.par n).ω n)))
          = 2 ^ c.k n / (4 * kR) * (6 * lR) * (c.par n).ω n := by ring
        _ ≤ 2 ^ c.k n / (4 * kR) * (6 * lR) * (1 / Xr) := this
        _ = rR / 2 := by simp only [Xr]; field_simp; ring
    have t2 : 2 ^ c.k n / (4 * kR) * (2 * (expErr (c.par n).N : ℝ)) ≤ rR / 2 := by
      have hpN : (0 : ℝ) < 2 ^ (c.par n).N := by positivity
      have h4 : (expErr (c.par n).N : ℝ) ≤ 4 * (rR * kR) / (8 * 2 ^ c.k n) := by
        refine hN.trans ?_
        rw [div_le_div_iff₀ hpN (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hNp
        nlinarith
      calc 2 ^ c.k n / (4 * kR) * (2 * (expErr (c.par n).N : ℝ))
          ≤ 2 ^ c.k n / (4 * kR) * (2 * (4 * (rR * kR) / (8 * 2 ^ c.k n))) := by gcongr
        _ = rR / 4 := by field_simp; ring
        _ ≤ rR / 2 := by linarith
    nlinarith

/-- The bases are above one. -/
theorem one_lt_of_log_pos {β : ℚ} (h0 : 0 < β) (h : 0 < Real.log β) : 1 < β := by
  have : (1 : ℝ) < β := by
    by_contra hc
    push Not at hc
    have := Real.log_nonpos (by exact_mod_cast h0.le) hc
    linarith
  exact_mod_cast this

theorem aR_facts (he : 0 < c.e) (hn : 0 < n) :
    0 < c.aR n ∧ c.aR n ≤ 1 ∧ (n : ℚ) * c.aR n ≤ c.e / 24 ∧ (n : ℚ) * c.aR n ≤ 1 / 2 := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hm : 0 < min (1 / 2 : ℚ) (c.e / 24) := lt_min (by norm_num) (by positivity)
  have e : (n : ℚ) * c.aR n = min (1 / 2) (c.e / 24) := by unfold aR; field_simp
  refine ⟨by unfold aR; positivity, ?_, ?_, ?_⟩
  · unfold aR
    rw [div_le_one hnQ]
    exact (min_le_left _ _).trans (by linarith)
  · rw [e]; exact min_le_right _ _
  · rw [e]; exact min_le_left _ _

theorem aS_facts (he : 0 < c.e) : 0 < c.aS ∧ c.aS ≤ 1 ∧ c.aS ≤ c.e / 24 := by
  unfold aS
  refine ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num),
    min_le_right _ _⟩

theorem privOK (he : 0 < c.e) (hn : 0 < n) (hw : 0 < c.w) (hβR0 : 0 < c.βR)
    (hβR : 0 < Real.log c.βR) (hβS0 : 0 < c.βS) (hβS : 0 < Real.log c.βS) :
    PrivOK (c.par n) n (c.aR n) c.aS := by
  obtain ⟨ha0, ha1, -, -⟩ := c.aR_facts he hn
  obtain ⟨hs0, hs1, -⟩ := c.aS_facts he
  have hβR1 := one_lt_of_log_pos hβR0 hβR
  have hβS1 := one_lt_of_log_pos hβS0 hβS
  refine ⟨c.walkOK he hn hw, hβR1.le, by exact_mod_cast ha0.le, by exact_mod_cast ha1, ?_,
    hβS1.le, by exact_mod_cast hs0.le, by exact_mod_cast hs1, ?_⟩
  · -- release bits
    show (n : ℝ) * (2 ^ c.qR n : ℝ)⁻¹ ≤ ((c.aR n : ℚ) : ℝ) * ((c.βR⁻¹ ^ n / n : ℚ) : ℝ) / 16
    have hx : 0 < 16 * (n : ℚ) ^ 2 * c.βR ^ n / c.aR n := by positivity
    have h := inv_two_pow_clogQ_le hx
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hβRR : (0 : ℝ) < c.βR := by exact_mod_cast hβR0
    have haR : (0 : ℝ) < c.aR n := by exact_mod_cast ha0
    calc (n : ℝ) * (2 ^ c.qR n : ℝ)⁻¹ ≤ n * (1 / ((16 * (n : ℚ) ^ 2 * c.βR ^ n / c.aR n : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h hnR.le
      _ = ((c.aR n : ℚ) : ℝ) * ((c.βR⁻¹ ^ n / n : ℚ) : ℝ) / 16 := by
          push_cast
          rw [inv_pow]
          field_simp
  · -- selection bits
    show (((15 + 1 : ℕ) : ℕ) : ℝ) * (2 ^ c.qS n : ℝ)⁻¹ ≤
      ((c.aS : ℚ) : ℝ) * ((c.βS⁻¹ ^ (n ^ 2) / (15 + 1 : ℕ) : ℚ) : ℝ) / 16
    have hx : 0 < 4096 * c.βS ^ (n ^ 2) / c.aS := by positivity
    have h := inv_two_pow_clogQ_le hx
    have hβSR : (0 : ℝ) < c.βS := by exact_mod_cast hβS0
    have haS : (0 : ℝ) < c.aS := by exact_mod_cast hs0
    calc (((15 + 1 : ℕ) : ℕ) : ℝ) * (2 ^ c.qS n : ℝ)⁻¹ ≤
          16 * (1 / ((4096 * c.βS ^ (n ^ 2) / c.aS : ℚ) : ℝ)) := by
          have e : (((15 + 1 : ℕ) : ℕ) : ℝ) = 16 := by norm_num
          rw [e]; exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ = ((c.aS : ℚ) : ℝ) * ((c.βS⁻¹ ^ (n ^ 2) / (15 + 1 : ℕ) : ℚ) : ℝ) / 16 := by
          push_cast
          rw [inv_pow]
          field_simp
          ring

/-- **The total privacy loss is at most `e`.** -/
theorem εtot_le (he : 0 < c.e) (hn : 0 < n) (hβR : Real.log c.βR ≤ c.e / 48)
    (hβS : Real.log c.βS ≤ c.e / 24) :
    (c.par n).εtot n (c.aR n) c.aS ≤ c.e := by
  obtain ⟨-, -, hna, -⟩ := c.aR_facts he hn
  obtain ⟨-, -, hsa⟩ := c.aS_facts he
  have hnaR : (n : ℝ) * ((c.aR n : ℚ) : ℝ) ≤ (c.e : ℝ) / 24 := by exact_mod_cast hna
  have hsaR : ((c.aS : ℚ) : ℝ) ≤ (c.e : ℝ) / 24 := by exact_mod_cast hsa
  have hlog : ((logError c.lam : ℚ) : ℝ) ≤ (c.lam : ℝ) / 4 := by
    have : logError c.lam ≤ c.lam / 4 := min_le_left _ _
    exact_mod_cast this
  have hlam : ((c.lam : ℚ) : ℝ) = (c.e : ℝ) / 8 := by unfold lam; push_cast; ring
  show (4 * Real.log c.βR + 2 * (n * ((c.aR n : ℚ) : ℝ))) +
      (2 * ((c.lam : ℚ) : ℝ) * 1 + 2 * ((logError c.lam : ℚ) : ℝ)) +
      (2 * Real.log c.βS + 2 * ((c.aS : ℚ) : ℝ)) ≤ c.e
  rw [hlam] at hlog ⊢
  have : (0 : ℝ) < c.e := by exact_mod_cast he
  linarith

/-! ### Utility -/

theorem ι₂_le (he : 0 < c.e) (hn : 0 < n) (hηq : 0 < c.ηq) (hηq1 : c.ηq ≤ 1) (hrN : 1 ≤ c.rN) :
    0 < c.ι₂ n ∧ c.ι₂ n ≤ c.ηq ^ 2 / (1600 * c.rN * (1 + c.s n * c.Kδ n (c.Q₂ n)) ^ 2) ∧
      2 * c.ι₂ n * c.D * 2 ^ n ≤ 1 ∧ c.ι₂ n ≤ 1 / 2 := by
  have hQ2 : 1 ≤ c.Q₂ n := by
    unfold Q₂ R; have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    nlinarith [pow_le_pow_left₀ (show (0 : ℚ) ≤ 1 by norm_num) this 3]
  obtain ⟨hKD, hK0⟩ := c.Kδ_ge hQ2 n
  have hsQ : (1 : ℚ) ≤ c.s n := by exact_mod_cast c.s_pos n
  set K := c.Kδ n (c.Q₂ n)
  set Y := 1600 * (c.rN : ℚ) * (1 + c.s n * K) ^ 2 / c.ηq ^ 2
  have hrNQ : (1 : ℚ) ≤ c.rN := by exact_mod_cast hrN
  have hsK : K ≤ (1 + c.s n * K) ^ 2 := by
    have h1 : K ≤ c.s n * K := le_mul_of_one_le_left hK0 hsQ
    have h2 : (0 : ℚ) ≤ c.s n * K := by positivity
    nlinarith
  have hY : 1600 * (2 * c.D * 2 ^ n) ≤ Y := by
    simp only [Y]
    rw [le_div_iff₀ (by positivity)]
    have : c.ηq ^ 2 ≤ 1 := by nlinarith
    have h1 : (2 * c.D * 2 ^ n : ℚ) ≤ (1 + c.s n * K) ^ 2 := hKD.trans hsK
    have h2 : (0 : ℚ) ≤ 2 * c.D * 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 1600 * c.rN by positivity)]
  have hD0' : (0 : ℚ) < 2 * c.D * 2 ^ n := by
    have : (0 : ℚ) < c.D := by have := c.D_ge n; exact_mod_cast (show 0 < c.D by omega)
    positivity
  have hY0 : 0 < Y := lt_of_lt_of_le (by linarith) hY
  have hι : c.ι₂ n ≤ 1 / Y := by
    unfold ι₂
    exact one_div_le_one_div_of_le hY0 (le_two_pow_clogQ Y)
  have hιpos : 0 < c.ι₂ n := by unfold ι₂; positivity
  have hD0 : (0 : ℚ) < 2 * c.D * 2 ^ n := hD0'
  have hι' : c.ι₂ n * (2 * c.D * 2 ^ n) ≤ 1 / 1600 := by
    calc c.ι₂ n * (2 * c.D * 2 ^ n) ≤ 1 / Y * (2 * c.D * 2 ^ n) :=
          mul_le_mul_of_nonneg_right hι hD0.le
      _ ≤ 1 / 1600 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hY0 (by norm_num)]; linarith
  refine ⟨hιpos, ?_, by nlinarith, ?_⟩
  · refine hι.trans (le_of_eq ?_)
    simp only [Y]; rw [one_div_div]
  · have hD1 : (1 : ℚ) ≤ c.D := by exact_mod_cast (show 1 ≤ c.D by have := c.D_ge n; omega)
    have h2n : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have : (1 : ℚ) ≤ 2 * c.D * 2 ^ n := by nlinarith
    nlinarith

theorem decOK (he : 0 < c.e) (hn : 0 < n) (hηq : 0 < c.ηq) (hηq1 : c.ηq ≤ 1) (hrN : 1 ≤ c.rN) :
    DecOK (c.par n) n := by
  obtain ⟨h0, -, h1, -⟩ := c.ι₂_le he hn hηq hηq1 hrN
  exact ⟨h0, h0, (show (0 : ℚ) ≤ 2 * c.ι₂ n * c.D * 2 ^ n by positivity), h1,
    theta_ok (n := n) c.D h0.le⟩

end Const

end MaxCut
