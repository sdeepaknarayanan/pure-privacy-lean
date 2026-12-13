import Solutions.KSLogIntegral
import Solutions.PolyRationalEncoding

set_option autoImplicit false

/-! Error propagation for the rational height query of the A.28 lift. -/

namespace PurePrivacy1694.KST81.A28

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem scaled_error {a δ e : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (he : |e| ≤ δ / (8 * (1 + a))) : |a * e| ≤ δ / 8 := by
  have hone : 0 < 1 + a := by linarith
  have hden : 0 ≤ δ / (8 * (1 + a)) := div_nonneg hδ (by positivity)
  rw [abs_mul, abs_of_nonneg ha]
  calc
    a * |e| ≤ a * (δ / (8 * (1 + a))) := mul_le_mul_of_nonneg_left he ha
    _ ≤ (1 + a) * (δ / (8 * (1 + a))) :=
      mul_le_mul_of_nonneg_right (by linarith) hden
    _ = δ / 8 := by field_simp

private theorem abs_norm_sq_sub_le {n : ℕ} {R : ℝ} {y u û : E n}
    (hy : ‖y‖ ≤ R + 1) (hu : ‖u‖ ≤ 1) (hû : ‖û‖ ≤ 1) :
    |‖y - û‖ ^ 2 - ‖y - u‖ ^ 2| ≤ (2 * (R + 2)) * ‖û - u‖ := by
  have hdiff : |‖y - û‖ - ‖y - u‖| ≤ ‖û - u‖ := by
    have h := abs_norm_sub_norm_le (y - û) (y - u)
    rw [show (y - û) - (y - u) = u - û by abel, norm_sub_rev u û] at h
    exact h
  have hsum : ‖y - û‖ + ‖y - u‖ ≤ 2 * (R + 2) :=
    (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans (by linarith)
  calc
    |‖y - û‖ ^ 2 - ‖y - u‖ ^ 2| =
        |(‖y - û‖ - ‖y - u‖) * (‖y - û‖ + ‖y - u‖)| := by congr 1; ring
    _ = |‖y - û‖ - ‖y - u‖| * (‖y - û‖ + ‖y - u‖) := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ ‖û - u‖ * (2 * (R + 2)) := mul_le_mul hdiff hsum (by positivity) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- Score, chart, and norm evaluations at the stated precisions give the height accuracy
required by `KSLogInt.memTest_valid`. -/
theorem memHeight_accuracy {m n j : ℕ} (hj : 0 < j)
    {δ β σ C R : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hσ : 0 < σ)
    {F : E m → ℝ} {u : E m → E n} {z : E m} {y û : E n} {v : E j} {Fhat vhat : ℝ}
    (hy : ‖y‖ ≤ R + 1) (hu : ‖u z‖ ≤ 1) (hû : ‖û‖ ≤ 1)
    (hF : |Fhat - F z| ≤ δ / (8 * (1 + (n : ℝ) * β)))
    (hU : ‖û - u z‖ ≤ δ / (8 * (1 + (n : ℝ) * (R + 2) / σ ^ 2)))
    (hV : |vhat - ‖v‖| ≤ δ / 8) :
    |vhat + (C - (n : ℝ) * β * Fhat + (n : ℝ) * ‖y - û‖ ^ 2 / (2 * σ ^ 2)) / j -
      (‖v‖ + KSLogInt.gY β σ (n : ℝ) C F u y z / j)| ≤ δ / 2 := by
  let es := (n : ℝ) * β * (Fhat - F z)
  let eu := (n : ℝ) / (2 * σ ^ 2) * (‖y - û‖ ^ 2 - ‖y - u z‖ ^ 2)
  let a := (n : ℝ) * (R + 2) / σ ^ 2
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hj
  have hR : 0 ≤ R + 2 := by linarith [norm_nonneg y]
  have ha : 0 ≤ a := by unfold a; positivity
  have hes : |es| ≤ δ / 8 := scaled_error (mul_nonneg (Nat.cast_nonneg n) hβ) hδ.le hF
  have heu : |eu| ≤ δ / 8 := by
    have hn : 0 ≤ (n : ℝ) / (2 * σ ^ 2) := by positivity
    unfold eu
    rw [abs_mul, abs_of_nonneg hn]
    calc
      (n : ℝ) / (2 * σ ^ 2) * |‖y - û‖ ^ 2 - ‖y - u z‖ ^ 2| ≤
          (n : ℝ) / (2 * σ ^ 2) * ((2 * (R + 2)) * ‖û - u z‖) :=
        mul_le_mul_of_nonneg_left (abs_norm_sq_sub_le hy hu hû) hn
      _ = a * ‖û - u z‖ := by
        unfold a
        field_simp
        <;> ring
      _ = |a * ‖û - u z‖| := (abs_of_nonneg (by positivity)).symm
      _ ≤ δ / 8 := scaled_error ha hδ.le (by simpa only [abs_of_nonneg (norm_nonneg _)] using hU)
  have hsum : |(eu - es) / (j : ℝ)| ≤ (δ / 8 + δ / 8) / j := by
    rw [abs_div, show |(j : ℝ)| = (j : ℝ) from abs_of_nonneg (Nat.cast_nonneg j)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add heu hes)) (Nat.cast_nonneg j)
  have e : vhat + (C - (n : ℝ) * β * Fhat + (n : ℝ) * ‖y - û‖ ^ 2 / (2 * σ ^ 2)) / j -
      (‖v‖ + KSLogInt.gY β σ (n : ℝ) C F u y z / j) =
        (vhat - ‖v‖) + (eu - es) / (j : ℝ) := by
    unfold KSLogInt.gY KSLogConcave.psi es eu
    ring
  rw [e]
  calc
    |(vhat - ‖v‖) + (eu - es) / (j : ℝ)| ≤ |vhat - ‖v‖| + |(eu - es) / (j : ℝ)| :=
      abs_add_le _ _
    _ ≤ δ / 8 + (δ / 8 + δ / 8) / j := add_le_add hV hsum
    _ ≤ δ / 2 := by
      have h := div_le_self (by positivity : 0 ≤ δ / 8 + δ / 8) hj1
      linarith

/-- The length of the standard rational encoding supplies a dyadic precision at least
as fine as every positive rational tolerance. -/
theorem dyadic_le_rat_of_encRat_length (τ : ℚ) (hτ : 0 < τ) :
    1 / (2 : ℝ) ^ (Cited.encRat τ).length ≤ (τ : ℝ) := by
  have hlen : τ.den.size ≤ (Cited.encRat τ).length := by
    rw [show Cited.encRat τ = PolyRational.citedCodec.encode τ from rfl,
      PolyRational.citedCodec_length]
    omega
  have hd : (τ.den : ℝ) ≤ (2 : ℝ) ^ (Cited.encRat τ).length := by
    exact_mod_cast ((Nat.lt_size_self τ.den).le.trans (Nat.pow_le_pow_right (by decide) hlen))
  have hnum : (1 : ℝ) ≤ τ.num := by
    exact_mod_cast (Int.add_one_le_iff.mpr (Rat.num_pos.mpr hτ))
  have hinv : ((τ : ℝ)⁻¹) ≤ (2 : ℝ) ^ (Cited.encRat τ).length := by
    rw [Rat.cast_def, inv_div]
    exact (div_le_self (by positivity) hnum).trans hd
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  apply (div_le_iff₀ (by positivity)).2
  calc
    (1 : ℝ) = (τ : ℝ) * (τ : ℝ)⁻¹ := (mul_inv_cancel₀ hτ'.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hinv hτ'.le

/-- The same dyadic guarantee with base one half, the chart evaluator's error convention. -/
theorem half_pow_le_rat_of_encRat_length (τ : ℚ) (hτ : 0 < τ) :
    (1 / 2 : ℝ) ^ (Cited.encRat τ).length ≤ (τ : ℝ) := by
  rw [div_pow, one_pow]
  exact dyadic_le_rat_of_encRat_length τ hτ

end PurePrivacy1694.KST81.A28
