import SparseMean.Psi

/-!
# Choice of the parameters (proof of Theorem 10.1, "Choice of the parameters")

For `η = c α / √(log(1/α))` with `c ≤ 1/64` and `α ≤ c`:
`η ≤ 1/64`, `ψ(η) ≥ c α`, `log(1/η) ≤ (2 + log(1/c)) log(1/α)` and `ψ(7η) ≤ √(14c) α`.

The last bound replaces the paper's `δ₀ ≤ 7 C_rob c √(3/2 + log(1/(7c))) α` (part "Choice of the parameters");
both tend to `0` with `c`, which is all the proof uses.
-/

noncomputable section

namespace SparseMean

theorem one_le_log_inv_alpha {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 64) : 1 ≤ Real.log (1 / α) :=
  one_le_log_inv hα0 (by linarith)

theorem log_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < x); linarith

theorem sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

theorem etaOf_pos {c α : ℝ} (hc0 : 0 < c) (hα0 : 0 < α) (hα : α ≤ 1 / 64) : 0 < etaOf c α := by
  unfold etaOf
  have := one_le_log_inv_alpha hα0 hα
  have : 0 < Real.sqrt (Real.log (1 / α)) := Real.sqrt_pos.2 (by linarith)
  positivity

/-- The facts on `η` used in the proof of Theorem 10.1. -/
theorem eta_facts {c α : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 64) (hα0 : 0 < α) (hα : α ≤ c) :
    0 < etaOf c α ∧ etaOf c α ≤ 1 / 64 ∧ c * α ≤ psi (etaOf c α) ∧
      Real.log (1 / etaOf c α) ≤ (2 + Real.log (1 / c)) * Real.log (1 / α) := by
  have hα64 : α ≤ 1 / 64 := hα.trans hc
  set a := Real.log (1 / α) with ha
  have ha1 : 1 ≤ a := one_le_log_inv_alpha hα0 hα64
  set s := Real.sqrt a with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 ha1
  have hss : s * s = a := Real.mul_self_sqrt (by linarith)
  have hsa : s ≤ a := sqrt_le_self_of_one_le ha1
  have hη : etaOf c α = c * α / s := rfl
  have hηpos := etaOf_pos hc0 hα0 hα64
  have hlogc : 0 ≤ Real.log (1 / c) := log_inv_nonneg hc0 (by linarith)
  have hlog : Real.log (1 / etaOf c α) = Real.log s + Real.log (1 / c) + a := by
    rw [hη, ha, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hlogs : Real.log s ≤ a := (log_le_self_of_one_le hs1).trans hsa
  refine ⟨hηpos, ?_, ?_, ?_⟩
  · rw [hη, div_le_iff₀ (by linarith)]
    have : c * α ≤ c * (1 / 64) := mul_le_mul_of_nonneg_left hα64 hc0.le
    nlinarith
  · have hge : a ≤ Real.log (1 / etaOf c α) := by rw [hlog]; linarith
    have hsq : (c * α) ^ 2 ≤ psi (etaOf c α) ^ 2 := by
      have hp : psi (etaOf c α) ^ 2 = etaOf c α ^ 2 * Real.log (1 / etaOf c α) := by
        rw [psi, mul_pow, Real.sq_sqrt (by linarith)]
      rw [hp, hη, div_pow]
      rw [show s ^ 2 = a by rw [sq]; exact hss]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hge (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (by positivity) (psi_nonneg hηpos.le) two_ne_zero).1 hsq
  · rw [hlog]
    have : Real.log (1 / c) ≤ Real.log (1 / c) * a := le_mul_of_one_le_right hlogc ha1
    nlinarith

/-- `ψ(7η) ≤ √(14 c) α` for `c ≤ 1/64`. -/
theorem psi_seven_eta_le {c α : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 64) (hα0 : 0 < α) (hα : α ≤ c) :
    psi (7 * etaOf c α) ≤ Real.sqrt (14 * c) * α := by
  have hα64 : α ≤ 1 / 64 := hα.trans hc
  set a := Real.log (1 / α) with ha
  have ha1 : 1 ≤ a := one_le_log_inv_alpha hα0 hα64
  set s := Real.sqrt a with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 ha1
  have hss : s * s = a := Real.mul_self_sqrt (by linarith)
  have hsa : s ≤ a := sqrt_le_self_of_one_le ha1
  have hη : etaOf c α = c * α / s := rfl
  have hηpos := etaOf_pos hc0 hα0 hα64
  set u := 1 / (7 * c) with hu
  have hu3 : 3 ≤ u := by rw [hu, le_div_iff₀ (by positivity)]; linarith
  have hx : 7 * etaOf c α = 7 * c * α / s := by rw [hη]; ring
  have hlog : Real.log (1 / (7 * etaOf c α)) = Real.log s + Real.log u + a := by
    rw [hx, ha, hu, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hlogs : Real.log s ≤ a := (log_le_self_of_one_le hs1).trans hsa
  have hlogu : Real.log u ≤ u := log_le_self_of_one_le (by linarith)
  have hbound : Real.log (1 / (7 * etaOf c α)) ≤ 2 * a * u := by
    rw [hlog]; nlinarith
  have hxpos : 0 < 7 * etaOf c α := by positivity
  have hx18 : 7 * etaOf c α ≤ 1 / 8 := by
    have := (eta_facts hc0 hc hα0 hα).2.1; linarith
  have hlog0 : 0 ≤ Real.log (1 / (7 * etaOf c α)) := log_inv_nonneg hxpos (by linarith)
  have hsq : psi (7 * etaOf c α) ^ 2 ≤ (Real.sqrt (14 * c) * α) ^ 2 := by
    have hp : psi (7 * etaOf c α) ^ 2 =
        (7 * etaOf c α) ^ 2 * Real.log (1 / (7 * etaOf c α)) := by
      rw [psi, mul_pow, Real.sq_sqrt hlog0]
    rw [hp, show (Real.sqrt (14 * c) * α) ^ 2 = 14 * c * α ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]]
    calc (7 * etaOf c α) ^ 2 * Real.log (1 / (7 * etaOf c α))
        ≤ (7 * etaOf c α) ^ 2 * (2 * a * u) := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = 14 * c * α ^ 2 := by
          rw [hx, hu, div_pow]
          rw [show s ^ 2 = a by rw [sq]; exact hss]
          field_simp
          ring
  exact (pow_le_pow_iff_left₀ (psi_nonneg hxpos.le) (by positivity) two_ne_zero).1 hsq

/-- `√(log(1/α)) ≤ 1/α` for `α ∈ (0, 1)`. -/
theorem sqrt_log_le_inv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.sqrt (Real.log (1 / α)) ≤ 1 / α := by
  have h1 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hlog : Real.log (1 / α) ≤ 1 / α := log_le_self_of_one_le h1
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

end SparseMean
