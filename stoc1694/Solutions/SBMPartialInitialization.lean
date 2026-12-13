import Solutions.SBMPartialScalarSchedule
import Solutions.SBMPartialEmpirical
import Solutions.KSGlue

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Scalar

open KSMain SBM1694FiniteWalk Set
open scoped BigOperators

/-- All public parameters of the two scalar releases. -/
def mesh (ε₀ : ℚ) : ℕ := ⌈max 1 ε₀⌉₊
def rate (ε₀ : ℚ) (Δ : ℕ) : ℚ := ε₀ / (4 * (Δ : ℚ))
def omega (ε₀ : ℚ) : ℚ := min (ε₀ / 32) (1 / 1000)

abbrev Release (n : ℕ) (ε₀ : ℚ) := Option (Fin (n.choose 2 * mesh ε₀))

def budget (n : ℕ) (ε₀ : ℚ) (Δ : ℕ) : ℕ :=
  ticketBits (n.choose 2) (mesh ε₀) (rate ε₀ Δ) (omega ε₀)

def requestedWidth (n : ℕ) (ε₀ : ℚ) (Δ : ℕ) : ℚ :=
  centerWidth (n.choose 2) (mesh ε₀) (rate ε₀ Δ) (omega ε₀)

def numericValue {n : ℕ} {ε₀ : ℚ} (r : Release n ε₀) : ℚ :=
  ((meshIndex r).val : ℚ) / mesh ε₀

def drawRelease (n : ℕ) (ε₀ : ℚ) (Δ : ℕ) (center : ℚ)
    (b : BitBlock (budget n ε₀ Δ)) : Release n ε₀ :=
  tapeSample _ (fun j => scheduledLower (n.choose 2) (mesh ε₀) (rate ε₀ Δ) (omega ε₀) center j.val) b

noncomputable def releaseLaw (n : ℕ) (ε₀ : ℚ) (Δ : ℕ) (center : ℚ) : PMF (Release n ε₀) :=
  (blockLaw (budget n ε₀ Δ)).map (drawRelease n ε₀ Δ center)

private theorem mesh_one (ε₀ : ℚ) : 1 ≤ mesh ε₀ := by
  unfold mesh
  exact_mod_cast ((le_max_left (1 : ℚ) ε₀).trans (Nat.le_ceil (max 1 ε₀)))

private theorem omega_pos {ε₀ : ℚ} (hε₀ : 0 < ε₀) : 0 < omega ε₀ := by
  unfold omega
  exact lt_min (by positivity) (by norm_num)

private theorem rate_ratio {ε₀ : ℚ} {Δ : ℕ} (hΔ : 0 < Δ) :
    ((rate ε₀ Δ : ℚ) : ℝ) / (mesh ε₀ : ℝ) ≤ 1 / 4 := by
  have hJ := mesh_one ε₀
  have hcapQ := (le_max_right (1 : ℚ) ε₀).trans (Nat.le_ceil (max 1 ε₀))
  have hcap : (ε₀ : ℝ) ≤ mesh ε₀ := by unfold mesh; exact_mod_cast hcapQ
  have hJR : (1 : ℝ) ≤ mesh ε₀ := by exact_mod_cast hJ
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast (Nat.one_le_of_lt hΔ)
  unfold rate
  push_cast
  rw [div_div]
  apply (div_le_iff₀ (by positivity)).2
  have hJΔ := mul_le_mul_of_nonneg_right hΔR (show (0 : ℝ) ≤ mesh ε₀ by positivity)
  nlinarith only [hJΔ, hcap]

theorem requestedWidth_pos (n : ℕ) (ε₀ : ℚ) (Δ : ℕ) (hε₀ : 0 < ε₀) (hΔ : 0 < Δ) :
    0 < requestedWidth n ε₀ Δ := by unfold requestedWidth centerWidth rate; positivity

theorem edgeCount_range {n : ℕ} (G : Graph n) : edgeCount G ∈ Icc 0 (n.choose 2 : ℝ) := by
  constructor
  · unfold edgeCount
    exact Finset.sum_nonneg (fun e _ => by unfold edgeValue; split_ifs <;> norm_num)
  · unfold edgeCount
    calc
      _ ≤ ∑ _ : Edge n, (1 : ℝ) := Finset.sum_le_sum fun e _ => by unfold edgeValue; split_ifs <;> norm_num
      _ = pairMass n := by simp [pairMass]
      _ = _ := pairMass_eq_choose n

/-- The exact scheduled A.19 release, on any statistic with the stated
range, sensitivity, and certified approximation at the public precision. -/
theorem scheduledRelease_spec {D : Type*} (n : ℕ) (hn : 2 ≤ n) (ε₀ : ℚ) (hε₀ : 0 < ε₀)
    (Δ : ℕ) (hΔ : 0 < Δ) (adj : D → D → Prop) (T : D → ℝ) (center : D → ℚ)
    (hT : ∀ d, T d ∈ Icc 0 (n.choose 2 : ℝ))
    (hsens : ∀ d d', adj d d' → |T d - T d'| ≤ Δ)
    (hc : ∀ d, (center d : ℝ) ∈ Icc 0 (n.choose 2 : ℝ) ∧
      |T d - (center d : ℝ)| ≤ (requestedWidth n ε₀ Δ : ℝ)) :
    SBM.Gated.PureDP adj (fun d => releaseLaw n ε₀ Δ (center d))
      ((ε₀ : ℝ) / 4 + 2 * (omega ε₀ : ℝ)) ∧
    ∀ d, eventProb (releaseLaw n ε₀ Δ (center d))
      {r | 4 * (Δ : ℝ) * n / (ε₀ : ℝ) < |(numericValue r : ℝ) - T d|} ≤
      2 * Real.exp (-(n : ℝ)) := by
  let N := n.choose 2
  let J := mesh ε₀
  let ρ := rate ε₀ Δ
  let a := omega ε₀
  let q := ticketBits N J ρ a
  let lower (d : D) (j : Fin (N * J)) := scheduledLower N J ρ a (center d) j.val
  have hN : 0 < N := Nat.choose_pos hn
  have hJ : 0 < J := lt_of_lt_of_le (by decide : 0 < 1) (mesh_one ε₀)
  have hρ : 0 < ρ := by unfold ρ rate; positivity
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have ha : 0 < a := omega_pos hε₀
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
  have haSmall : (a : ℝ) ≤ 1 / 1000 := by
    have h : (a : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by
      exact_mod_cast (min_le_right (ε₀ / 32) (1 / 1000))
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hratio : (ρ : ℝ) / (J : ℝ) ≤ 1 / 4 := rate_ratio hΔ
  have hJρ : (ρ : ℝ) ≤ J := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < J)).mp hratio
    linarith only [h, show (0 : ℝ) ≤ J by positivity]
  have hρeq : (ρ : ℝ) * (Δ : ℝ) = (ε₀ : ℝ) / 4 := by
    unfold ρ rate
    push_cast
    field_simp
  have hrad : (n : ℝ) / (ρ : ℝ) = 4 * (Δ : ℝ) * n / (ε₀ : ℝ) := by
    unfold ρ rate
    push_cast
    field_simp
    <;> ring
  have hcert (d : D) (j : Fin (N * J)) :=
    scheduledLower_certified hN hJ ρ a (center d) hρ (T d) (hc d).1 (hc d).2 j
  have hbits := ticketBits_bound N hJ hρ ha
  have hf := atomFloor_le N J hρ
  constructor
  · change SBM.FinitePureDP adj (fun d => mass (tapeSampleLaw q (lower d))) _
    rw [← hρeq]
    exact tapeScalar_private hN hJ hρR hJρ adj T (Δ : ℝ) hT hsens q lower haR
      (by linarith only [haSmall]) hf (fun d j => (hcert d j).1) (fun d j => (hcert d j).2) hbits
  · intro d
    rw [KSGlue.eventProb_eq_eventMass, ← hrad]
    simp only [numericValue, Rat.cast_div, Rat.cast_natCast]
    exact tapeScalar_tail hN hJ hρR hratio (hT d) n hn q (lower d) haR haSmall hf
      (fun j => (hcert d j).1) (fun j => (hcert d j).2) hbits

end PurePrivacy1694.SBMPartial.Scalar
