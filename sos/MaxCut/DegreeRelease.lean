module

public import MaxCut.Geometric
public import MaxCut.Score
public import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Markov

/-!
# Private degree release

Each vertex draws `zᵢ ∈ {0, …, n - 1}` with probability proportional to `e^{-λ|dᵢ - zᵢ|}`
(`degLaw`), independently (`releaseLaw`). This is cslib-frontier's exponential mechanism with
utility `-|d - z|`, so each coordinate is `2λ`-private for degrees that differ by at most `1`.

* `degree_add_edge`: adding one edge `e` raises the degrees of its two endpoints by one;
* `releaseLaw_apply_le`: the release is pure `4λ`-edge-private, pointwise;
* `sum_mul_abs_sub_le`: `E |zᵢ - dᵢ| ≤ 2q/(1 - q)` for `q = e^{-λ}` (the truncated geometric
  bound, split at `dᵢ`).
-/

@[expose] public section

open scoped ENNReal

namespace MaxCut

open Classical

variable {n : ℕ}

/-! ### One coordinate -/

/-- The utility `-|d - z|`. -/
noncomputable def degUtility (n : ℕ) (d : ℕ) (z : Fin n) : ℝ := -|((z : ℕ) : ℝ) - d|

/-- The law of one released degree. -/
noncomputable def degLaw (hn : 0 < n) (lam : ℝ) (d : ℕ) : PMF (Fin n) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Cslib.Privacy.exponentialMechanism (degUtility n) 1 (2 * lam) d

theorem degLaw_apply (hn : 0 < n) (lam : ℝ) (d : ℕ) (z : Fin n) :
    degLaw hn lam d z = ENNReal.ofReal (Real.exp (-lam * |((z : ℕ) : ℝ) - d|) /
      ∑ z' : Fin n, Real.exp (-lam * |((z' : ℕ) : ℝ) - d|)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [degLaw, Cslib.Privacy.exponentialMechanism_apply]
  congr 2
  · congr 1; simp only [degUtility]; ring
  · refine Finset.sum_congr rfl fun z' _ ↦ ?_
    congr 1; simp only [degUtility]; ring

/-- Degrees that differ by at most one give laws within a factor `e^{2λ}`. -/
theorem degLaw_apply_le (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) {d d' : ℕ}
    (hd : |(d : ℝ) - d'| ≤ 1) (z : Fin n) :
    degLaw hn lam d z ≤ ENNReal.ofReal (Real.exp (2 * lam)) * degLaw hn lam d' z := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdp := Cslib.Privacy.differentiallyPrivate_exponentialMechanism
    (Adj := fun (d d' : ℕ) ↦ |(d : ℝ) - d'| ≤ 1) (u := degUtility n) (Δ := 1) (ε := 2 * lam)
    one_pos (by positivity) (fun {d d'} h z ↦ by
      simp only [degUtility]
      have h1 := abs_abs_sub_abs_le_abs_sub (((z : ℕ) : ℝ) - d) (((z : ℕ) : ℝ) - d')
      rw [show ((z : ℕ) : ℝ) - d - (((z : ℕ) : ℝ) - d') = (d' : ℝ) - d by ring,
        abs_sub_comm (d' : ℝ)] at h1
      rw [show -|((z : ℕ) : ℝ) - d| - -|((z : ℕ) : ℝ) - d'| =
        -(|((z : ℕ) : ℝ) - d| - |((z : ℕ) : ℝ) - d'|) by ring, abs_neg]
      exact h1.trans h)
  exact (Cslib.Privacy.DifferentiallyPrivate.iff_apply_le.1 hdp) hd z

/-! ### The expected deviation -/

theorem sum_exp_dist_split (d : ℕ) (hd : d < n) (f : ℕ → ℝ) :
    ∑ z : Fin n, f (Int.natAbs ((z : ℤ) - d)) =
      ∑ j ∈ Finset.range (n - d), f j + ∑ j ∈ Finset.range d, f (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun z ↦ f (Int.natAbs ((z : ℤ) - d))) n]
  rw [← Finset.sum_range_add_sum_Ico _ (show d ≤ n by omega), add_comm]
  congr 1
  · rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; omega
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    congr 1; omega

/-- **The expected deviation of one released degree**:
`∑_z |z - d| e^{-λ|z - d|} ≤ (2q/(1 - q)) ∑_z e^{-λ|z - d|}` for `q = e^{-λ}`. -/
theorem sum_abs_sub_le (lam : ℝ) (hlam : 0 < lam) (d : ℕ) (hd : d < n) :
    ∑ z : Fin n, |((z : ℕ) : ℝ) - d| * Real.exp (-lam * |((z : ℕ) : ℝ) - d|) ≤
      2 * (Real.exp (-lam) / (1 - Real.exp (-lam))) *
        ∑ z : Fin n, Real.exp (-lam * |((z : ℕ) : ℝ) - d|) := by
  set q := Real.exp (-lam)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have habs : ∀ z : Fin n, |((z : ℕ) : ℝ) - d| = (Int.natAbs ((z : ℤ) - d) : ℝ) := fun z ↦ by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
  have hexp : ∀ m : ℕ, Real.exp (-lam * m) = q ^ m := fun m ↦ by
    rw [← Real.exp_natCast_mul]; ring_nf
  simp only [habs, hexp]
  rw [sum_exp_dist_split d hd (fun j ↦ (j : ℝ) * q ^ j),
    sum_exp_dist_split d hd (fun j ↦ q ^ j)]
  set D1 := n - d
  have hD1 : 0 < D1 := by omega
  -- the two sides
  set A1 := ∑ j ∈ Finset.range D1, (j : ℝ) * q ^ j
  set B1 := ∑ j ∈ Finset.range D1, q ^ j
  set A2 := ∑ j ∈ Finset.range d, ((j + 1 : ℕ) : ℝ) * q ^ (j + 1)
  set B2 := ∑ j ∈ Finset.range d, q ^ (j + 1)
  have hB1 : 1 ≤ B1 := by
    obtain ⟨D, hD⟩ : ∃ D, D1 = D + 1 := ⟨D1 - 1, by omega⟩
    simp only [B1, hD, Finset.sum_range_succ']
    have := Finset.sum_nonneg (s := Finset.range D) fun j _ ↦ pow_nonneg hq0 (j + 1)
    simp; linarith
  have hB2 : 0 ≤ B2 := Finset.sum_nonneg fun j _ ↦ pow_nonneg hq0 _
  have hc : (0 : ℝ) < 1 - q := by linarith
  -- the right side of the split, at offsets `0, …, D1 - 1`
  have h1 : (1 - q) * A1 ≤ q * B1 := by
    obtain ⟨D, hD⟩ : ∃ D, D1 = D + 1 := ⟨D1 - 1, by omega⟩
    simp only [A1, B1, hD]
    exact truncated_mean_le hq0 hq1.le D
  -- the left side, at offsets `1, …, d`, compared with `0, …, d`
  have h2 : (1 - q) * A2 ≤ q * (1 + B2) := by
    have := truncated_mean_le hq0 hq1.le d
    have eA : ∑ j ∈ Finset.range (d + 1), (j : ℝ) * q ^ j = A2 := by
      rw [Finset.sum_range_succ']; simp [A2]
    have eB : ∑ j ∈ Finset.range (d + 1), q ^ j = 1 + B2 := by
      rw [Finset.sum_range_succ']; simp [B2, add_comm]
    rw [eA, eB] at this
    exact this
  -- combine: numerator `A1 + A2`, denominator `B1 + B2 ≥ max(B1, 1 + B2)`
  have hden1 : B1 ≤ B1 + B2 := by linarith
  have hden2 : 1 + B2 ≤ B1 + B2 := by linarith
  rw [div_eq_mul_inv]
  have hA1 : A1 ≤ q / (1 - q) * (B1 + B2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have hA2 : A2 ≤ q / (1 - q) * (B1 + B2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have : A1 + A2 ≤ 2 * (q / (1 - q)) * (B1 + B2) := by linarith
  simpa [div_eq_mul_inv] using this

theorem two_q_div_le (lam : ℝ) (hlam : 0 < lam) :
    2 * (Real.exp (-lam) / (1 - Real.exp (-lam))) ≤ 2 / lam := by
  have h1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpos : 0 < 1 - Real.exp (-lam) := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ hpos hlam]
  -- `e^{-λ} λ ≤ 1 - e^{-λ}`, i.e. `1 + λ ≤ e^{λ}`
  have := Real.add_one_le_exp lam
  have he : Real.exp (-lam) * Real.exp lam = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-lam)]

/-! ### Degrees under one edge change -/

theorem degree_insert {G G' : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} (he : e ∉ G'.edgeSet)
    (hG : G.edgeSet = insert e G'.edgeSet) (i : Fin n) :
    G.degree i = G'.degree i + if i ∈ e then 1 else 0 := by
  rw [← G.card_incidenceFinset_eq_degree, ← G'.card_incidenceFinset_eq_degree,
    G.incidenceFinset_eq_filter, G'.incidenceFinset_eq_filter]
  have hfin : G.edgeFinset = insert e G'.edgeFinset := by
    ext x; simp [SimpleGraph.mem_edgeFinset, hG]
  rw [hfin, Finset.filter_insert]
  have he' : e ∉ G'.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using he
  split_ifs with hi
  · rw [Finset.card_insert_of_notMem (fun h ↦ he' (Finset.mem_filter.1 h).1)]
  · rfl

theorem card_mem_sym2_le (e : Sym2 (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ i ∈ e).card ≤ 2 := by
  induction e using Sym2.ind with
  | h u v =>
    refine (Finset.card_le_card (t := {u, v}) fun i hi ↦ ?_).trans Finset.card_le_two
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hi
    simp [hi]

/-! ### The product release -/

/-- The release of all degrees. -/
noncomputable def releaseLaw (hn : 0 < n) (lam : ℝ) (G : SimpleGraph (Fin n)) :
    PMF (Fin n → Fin n) :=
  Cslib.Probability.PMF.pi fun i ↦ degLaw hn lam (G.degree i)

/-- **The release is pure `4λ`-edge-private**, pointwise. -/
theorem releaseLaw_apply_le (hn : 0 < n) {lam : ℝ} (hlam : 0 ≤ lam) {G G' : SimpleGraph (Fin n)}
    (h : EdgeAdjacent G G') (z : Fin n → Fin n) :
    releaseLaw hn lam G z ≤ ENNReal.ofReal (Real.exp (4 * lam)) * releaseLaw hn lam G' z := by
  obtain ⟨e, he⟩ := edgeAdjacent_cases h
  -- per coordinate, a factor `e^{2λ}` at the endpoints of `e` and `1` elsewhere
  set c : Fin n → ℝ≥0∞ := fun i ↦ if i ∈ e then ENNReal.ofReal (Real.exp (2 * lam)) else 1
  have hcoord : ∀ i, degLaw hn lam (G.degree i) (z i) ≤
      c i * degLaw hn lam (G'.degree i) (z i) := by
    intro i
    have hdeg : |((G.degree i : ℕ) : ℝ) - G'.degree i| ≤ 1 := by
      rcases he with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
      · rw [degree_insert h2 h3 i]; split_ifs <;> simp
      · rw [degree_insert h2 h3 i]; split_ifs <;> simp
    by_cases hi : i ∈ e
    · simp only [c, if_pos hi]
      exact degLaw_apply_le hn hlam hdeg (z i)
    · have heq : G.degree i = G'.degree i := by
        rcases he with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · rw [degree_insert h2 h3 i, if_neg hi, add_zero]
        · rw [degree_insert h2 h3 i, if_neg hi, add_zero]
      simp [c, hi, heq]
  have hprod : ∏ i, c i ≤ ENNReal.ofReal (Real.exp (4 * lam)) := by
    have hsplit : ∏ i, c i = ENNReal.ofReal (Real.exp (2 * lam)) ^
        (Finset.univ.filter fun i : Fin n ↦ i ∈ e).card := by
      simp only [c]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hsplit]
    have h1 : 1 ≤ ENNReal.ofReal (Real.exp (2 * lam)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    calc ENNReal.ofReal (Real.exp (2 * lam)) ^ (Finset.univ.filter fun i : Fin n ↦ i ∈ e).card
        ≤ ENNReal.ofReal (Real.exp (2 * lam)) ^ 2 := pow_le_pow_right₀ h1 (card_mem_sym2_le e)
      _ = ENNReal.ofReal (Real.exp (4 * lam)) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          push_cast; ring_nf
  simp only [releaseLaw, Cslib.Probability.PMF.pi_apply]
  calc ∏ i, degLaw hn lam (G.degree i) (z i) ≤ ∏ i, c i * degLaw hn lam (G'.degree i) (z i) :=
        Finset.prod_le_prod' fun i _ ↦ hcoord i
    _ = (∏ i, c i) * ∏ i, degLaw hn lam (G'.degree i) (z i) := Finset.prod_mul_distrib
    _ ≤ _ := by gcongr

/-! ### The total error -/

theorem degLaw_expected_error (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) {d : ℕ} (hd : d < n) :
    ∑ a : Fin n, (degLaw hn lam d a).toReal * |((a : ℕ) : ℝ) - d| ≤ 2 / lam := by
  set S := ∑ z' : Fin n, Real.exp (-lam * |((z' : ℕ) : ℝ) - d|)
  have hS : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have e : ∀ a : Fin n, (degLaw hn lam d a).toReal * |((a : ℕ) : ℝ) - d| =
      |((a : ℕ) : ℝ) - d| * Real.exp (-lam * |((a : ℕ) : ℝ) - d|) / S := fun a ↦ by
    rw [degLaw_apply, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hS.le)]
    ring
  simp only [e, ← Finset.sum_div]
  rw [div_le_iff₀ hS]
  exact (sum_abs_sub_le lam hlam d hd).trans
    (mul_le_mul_of_nonneg_right (two_q_div_le lam hlam) hS.le)

/-- `E ∑ᵢ |zᵢ - dᵢ| ≤ 2n/λ`. -/
theorem release_expected_error (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) (G : SimpleGraph (Fin n)) :
    ∑ z, (releaseLaw hn lam G z).toReal * ∑ i, |(((z i : Fin n) : ℕ) : ℝ) - G.degree i| ≤
      n * (2 / lam) := by
  rw [releaseLaw]
  calc _ = ∑ i, ∑ a, (degLaw hn lam (G.degree i) a).toReal * |((a : ℕ) : ℝ) - G.degree i| := by
        convert Cslib.Probability.PMF.sum_pi_mul_sum (fun i ↦ degLaw hn lam (G.degree i))
          (fun i a ↦ |((a : ℕ) : ℝ) - G.degree i|)
    _ ≤ ∑ _i : Fin n, 2 / lam :=
        Finset.sum_le_sum fun i _ ↦ degLaw_expected_error hn hlam (by simpa using G.degree_lt_card_verts i)
    _ = n * (2 / lam) := by simp

/-- **Markov**: `Pr[∑ᵢ |zᵢ - dᵢ| ≥ T] ≤ (2n/λ)/T`. -/
theorem release_error_tail (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) (G : SimpleGraph (Fin n))
    {T : ℝ} (hT : 0 < T) :
    (releaseLaw hn lam G).toOuterMeasure
        {z | T ≤ ∑ i, |(((z i : Fin n) : ℕ) : ℝ) - G.degree i|} ≤
      ENNReal.ofReal (n * (2 / lam) / T) := by
  set f : (Fin n → Fin n) → ℝ := fun z ↦ ∑ i, |(((z i : Fin n) : ℕ) : ℝ) - G.degree i|
  have hf0 : ∀ z, 0 ≤ f z := fun z ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm := Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum (releaseLaw hn lam G)
    (fun z ↦ ENNReal.ofReal (f z)) (ENNReal.ofReal T)
  have hset : {z | ENNReal.ofReal T ≤ ENNReal.ofReal (f z)} = {z | T ≤ f z} :=
    Set.ext fun z ↦ ENNReal.ofReal_le_ofReal_iff (hf0 z)
  rw [hset, tsum_fintype] at hm
  have hsum : ∑ z, releaseLaw hn lam G z * ENNReal.ofReal (f z) =
      ENNReal.ofReal (∑ z, (releaseLaw hn lam G z).toReal * f z) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 z))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [hsum] at hm
  have hE := release_expected_error hn hlam G
  have hle : ENNReal.ofReal T * (releaseLaw hn lam G).toOuterMeasure {z | T ≤ f z} ≤
      ENNReal.ofReal (n * (2 / lam)) := hm.trans (ENNReal.ofReal_le_ofReal hE)
  rw [ENNReal.ofReal_div_of_pos hT]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hT)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact hle

end MaxCut
