import SparseMean.Gibbs
import SparseMean.Bit.GridCount

/-!
# Fact 10.17 on the grid (`fact:sparse-em`, bit-level sampler)

The sampler of [HKMN23, Theorem 4.1] outputs points of `γ ℤ^D ∩ Θ` with probability within
`e^{±c}` of `e^{-ε S(θ)} / Z`, where `Z` sums the weights over the grid points of `Θ`. This file
proves the accuracy statement of `SparseMean.gibbs_tail` for such laws.

* `tail_discrete`: for a finite set `G`, scores `S ≤ N` on `G` and counts
  `Nc(t) = #{θ ∈ G : S θ ≤ t}`, if `Nc(ηN) > 0` and
  `8 (log(Nc(η'N)/Nc(ηN)) + log(1/(βη)))/(εη') ≤ N` for all `η' ∈ [η, 1]`, then the weights
  `e^{-εS}` give `{S > 2ηN}` at most a `β` fraction of the total. Same dyadic peeling as
  `gibbs_tail`, same constant `8`.
* `law_tail_discrete`: a law `p` on `G` with `p θ ≤ e^c e^{-εS θ}/Z` gives `{S > 2ηN}` mass
  at most `e^c β` (only the upper half of the two-sided bound is used).
* `count_ratio_le`: Fact 4.6 (`grid_count`) turns count ratios into volume ratios with a factor
  `4` when `2 D³ γ ≤ r`.
* `grid_law_tail`: the combined statement. Under the volume condition of `gibbs_tail` with
  `log 4` added, the grid law errs with probability at most `e^c β` (`grid_law_tail_two`: the
  weaker `e^{2c} β`).
-/

open MeasureTheory Metric
open scoped BigOperators

noncomputable section

namespace SparseMean.Bit

open SparseMean.Bit.GridCount

/-! ### Dyadic peeling -/

/-- There is a number of dyadic shells `K` with `2^K η ≥ 1`. -/
lemma exists_shells {η : ℝ} (hη : 0 < η) : ∃ K : ℕ, 1 ≤ (2 : ℝ) ^ K * η := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / η) (by norm_num : (1 : ℝ) < 2)
  exact ⟨K, by rw [div_lt_iff₀ hη] at hK; linarith⟩

/-- A value `s ∈ (2ηN, N]` lies in a shell `(2^j ηN, min(2^{j+1}η, 1) N]` with `1 ≤ j < K`. -/
lemma dyadic_cover {η N s : ℝ} (hη : 0 < η) (hN : 0 ≤ N) {K : ℕ} (hK : 1 ≤ (2 : ℝ) ^ K * η)
    (hs : 2 * η * N < s) (hsN : s ≤ N) :
    ∃ j ∈ Finset.Ico 1 K,
      (2 : ℝ) ^ j * η * N < s ∧ s ≤ min ((2 : ℝ) ^ (j + 1) * η) 1 * N := by
  have hex : ∃ j : ℕ, s ≤ (2 : ℝ) ^ (j + 1) * η * N := by
    refine ⟨K, hsN.trans ?_⟩
    have h2 : (2 : ℝ) ^ K * η ≤ (2 : ℝ) ^ (K + 1) * η := by
      rw [pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) K]
    nlinarith
  set j := Nat.find hex
  have hjspec : s ≤ (2 : ℝ) ^ (j + 1) * η * N := Nat.find_spec hex
  have hj1 : 1 ≤ j := by
    by_contra h
    have h0 : j = 0 := by omega
    rw [h0] at hjspec
    simp at hjspec
    linarith
  have hjlow : (2 : ℝ) ^ j * η * N < s := by
    have := Nat.find_min hex (show j - 1 < j by omega)
    push Not at this
    rwa [show j - 1 + 1 = j by omega] at this
  have hjK : j < K := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ K * η ≤ (2 : ℝ) ^ j * η :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hη.le
    nlinarith
  refine ⟨j, Finset.mem_Ico.2 ⟨hj1, hjK⟩, hjlow, ?_⟩
  rw [min_mul_of_nonneg _ _ hN, one_mul]
  exact le_min hjspec hsN

/-! ### The shell estimate for a monotone sublevel function -/

/-- One shell: `e^{-ε 2^j ηN} V(η_j N) ≤ (βη)² e^{-εηN} V(ηN)`, `η_j = min(2^{j+1}η, 1)`. -/
lemma shell_term (V : ℝ → ℝ) (hVmono : ∀ t t', t ≤ t' → V t ≤ V t') {ε η β N : ℝ}
    (hη : 0 < η) (hη1 : η < 1) (hβ : 0 < β) (hN : 0 ≤ N) (hV : 0 < V (η * N))
    (hn : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log (V (η' * N) / V (η * N)) + Real.log (1 / (β * η))) / (ε * η') ≤ N)
    (hε : 0 < ε) {j : ℕ} (hj1 : 1 ≤ j) :
    Real.exp (-ε * ((2 : ℝ) ^ j * η * N)) * V (min ((2 : ℝ) ^ (j + 1) * η) 1 * N) ≤
      (β * η) ^ 2 * (Real.exp (-ε * (η * N)) * V (η * N)) := by
  set ηp := min ((2 : ℝ) ^ (j + 1) * η) 1
  set Vη := V (η * N)
  have h2j : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj1
  have hηp1 : ηp ≤ 1 := min_le_right _ _
  have hηp2 : ηp ≤ 2 ^ (j + 1) * η := min_le_left _ _
  have hηpη : η ≤ ηp := le_min (by
    rw [pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) j]) hη1.le
  have hVj : Vη ≤ V (ηp * N) := hVmono _ _ (by nlinarith)
  set L := Real.log (V (ηp * N) / Vη)
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hV]; linarith)
  have hVL : V (ηp * N) = Vη * Real.exp L := by
    rw [Real.exp_log (div_pos (lt_of_lt_of_le hV hVj) hV)]; field_simp
  have hnj := hn ηp hηpη hηp1
  have hηppos : 0 < ηp := lt_of_lt_of_le hη hηpη
  rw [div_le_iff₀ (by positivity)] at hnj
  have hshell : 2 * (L + Real.log (1 / (β * η))) ≤ ε * ((2 ^ j - 1) * η * N) := by
    have : ηp ≤ 4 * ((2 ^ j - 1) * η) := by
      rw [pow_succ] at hηp2; nlinarith
    have : ε * ηp * N ≤ ε * (4 * ((2 ^ j - 1) * η)) * N := by gcongr
    nlinarith
  have hexp2 : Real.exp (-(2 * Real.log (1 / (β * η)))) = (β * η) ^ 2 := by
    rw [show -(2 * Real.log (1 / (β * η))) = 2 * Real.log (β * η) by
      rw [one_div, Real.log_inv]; ring]
    rw [show 2 * Real.log (β * η) = Real.log ((β * η) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  calc Real.exp (-ε * ((2 : ℝ) ^ j * η * N)) * V (ηp * N)
      = Real.exp (-ε * (η * N)) * Vη * Real.exp (L - ε * ((2 ^ j - 1) * η * N)) := by
        have e1 : Real.exp (-ε * ((2 : ℝ) ^ j * η * N)) = Real.exp (-ε * (η * N)) *
            Real.exp (-(ε * ((2 ^ j - 1) * η * N))) := by rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (L - ε * ((2 ^ j - 1) * η * N)) = Real.exp L *
            Real.exp (-(ε * ((2 ^ j - 1) * η * N))) := by rw [← Real.exp_add]; congr 1
        rw [hVL, e1, e2]; ring
    _ ≤ Real.exp (-ε * (η * N)) * Vη * Real.exp (-(2 * Real.log (1 / (β * η)))) := by
        gcongr; linarith
    _ = _ := by rw [hexp2]; ring

/-- All shells: `∑_{1 ≤ j < K} e^{-ε 2^j ηN} V(η_j N) ≤ β e^{-εηN} V(ηN)` when `K` is the least
index with `2^K η ≥ 1`. -/
lemma shell_sum (V : ℝ → ℝ) (hVmono : ∀ t t', t ≤ t' → V t ≤ V t') {ε η β N : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) (hβ : 0 < β) (hβ1 : β < 1) (hN : 0 ≤ N)
    (hV : 0 < V (η * N))
    (hn : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log (V (η' * N) / V (η * N)) + Real.log (1 / (β * η))) / (ε * η') ≤ N)
    {K : ℕ} (hK1 : 1 ≤ K) (hKmin : ∀ j, j < K → (2 : ℝ) ^ j * η < 1) :
    ∑ j ∈ Finset.Ico 1 K,
        Real.exp (-ε * ((2 : ℝ) ^ j * η * N)) * V (min ((2 : ℝ) ^ (j + 1) * η) 1 * N) ≤
      β * (Real.exp (-ε * (η * N)) * V (η * N)) := by
  have hKη : ((K : ℝ) - 1) * η ≤ 1 := by
    have h1 := hKmin (K - 1) (by omega)
    have h2 : ((K - 1 : ℕ) : ℝ) < 2 ^ (K - 1) := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK1]; simp
    rw [h3] at h2
    nlinarith
  have hE : 0 ≤ Real.exp (-ε * (η * N)) * V (η * N) := by positivity
  calc ∑ j ∈ Finset.Ico 1 K,
        Real.exp (-ε * ((2 : ℝ) ^ j * η * N)) * V (min ((2 : ℝ) ^ (j + 1) * η) 1 * N)
      ≤ ∑ _j ∈ Finset.Ico 1 K, (β * η) ^ 2 * (Real.exp (-ε * (η * N)) * V (η * N)) :=
        Finset.sum_le_sum fun j hj => shell_term V hVmono hη hη1 hβ hN hV hn hε
          (Finset.mem_Ico.1 hj).1
    _ = ((K : ℝ) - 1) * ((β * η) ^ 2 * (Real.exp (-ε * (η * N)) * V (η * N))) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hK1]; simp
    _ ≤ β * (Real.exp (-ε * (η * N)) * V (η * N)) := by
        have : ((K : ℝ) - 1) * (β * η) ^ 2 ≤ β := by
          have hβη : β * η ≤ 1 := by nlinarith
          calc ((K : ℝ) - 1) * (β * η) ^ 2 = (((K : ℝ) - 1) * η) * (β * (β * η)) := by ring
            _ ≤ 1 * (β * 1) := by
                have : 0 ≤ ((K : ℝ) - 1) * η := by
                  have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
                  nlinarith
                gcongr
            _ = β := by ring
        nlinarith

/-! ### The discrete tail bound -/

/-- `Nc(t) = #{θ ∈ G : S θ ≤ t}`. -/
def countLE {α : Type*} (G : Finset α) (S : α → ℝ) (t : ℝ) : ℕ := {θ ∈ G | S θ ≤ t}.card

lemma countLE_mono {α : Type*} (G : Finset α) (S : α → ℝ) {t t' : ℝ} (h : t ≤ t') :
    countLE G S t ≤ countLE G S t' :=
  Finset.card_le_card fun θ hθ => by
    rw [Finset.mem_filter] at hθ ⊢
    exact ⟨hθ.1, hθ.2.trans h⟩

/-- `∑_{θ ∈ G} 1[S θ ≤ t] a = Nc(t) a`. -/
lemma sum_ite_le_eq {α : Type*} (G : Finset α) (S : α → ℝ) (t a : ℝ) :
    ∑ θ ∈ G, (if S θ ≤ t then a else 0) = a * countLE G S t := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, countLE, mul_comm]

/-- The normalizer is at least `e^{-εηN} Nc(ηN)`. -/
lemma normalizer_ge {α : Type*} (G : Finset α) (S : α → ℝ) {ε t : ℝ} (hε : 0 < ε) :
    Real.exp (-ε * t) * countLE G S t ≤ ∑ θ ∈ G, Real.exp (-ε * S θ) := by
  calc Real.exp (-ε * t) * countLE G S t
      = ∑ θ ∈ G, (if S θ ≤ t then Real.exp (-ε * t) else 0) := (sum_ite_le_eq G S t _).symm
    _ ≤ ∑ θ ∈ G, Real.exp (-ε * S θ) := Finset.sum_le_sum fun θ _ => by
        split_ifs with h
        · exact Real.exp_le_exp.2 (by nlinarith)
        · exact (Real.exp_pos _).le

/-- **Fact 10.17 for a finite set** with `C = 8`. Let `G` be finite, `S ≤ N` on `G`, and
`Nc(t) = #{θ ∈ G : S θ ≤ t}`. If `Nc(ηN) > 0` and
`8 (log(Nc(η'N)/Nc(ηN)) + log(1/(βη)))/(εη') ≤ N` for all `η' ∈ [η, 1]`, then
`∑_{θ ∈ G, S θ > 2ηN} e^{-εS θ} ≤ β ∑_{θ ∈ G} e^{-εS θ}`. -/
theorem tail_discrete {α : Type*} (G : Finset α) (S : α → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hS : ∀ θ ∈ G, S θ ≤ N) {ε η β : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hV : 0 < countLE G S (η * N))
    (hn : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log ((countLE G S (η' * N) : ℝ) / countLE G S (η * N)) +
        Real.log (1 / (β * η))) / (ε * η') ≤ N) :
    ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, Real.exp (-ε * S θ) ≤
      β * ∑ θ ∈ G, Real.exp (-ε * S θ) := by
  classical
  set V : ℝ → ℝ := fun t => (countLE G S t : ℝ)
  have hVmono : ∀ t t', t ≤ t' → V t ≤ V t' := fun t t' h => by
    show (countLE G S t : ℝ) ≤ countLE G S t'
    exact_mod_cast countLE_mono G S h
  have hV' : 0 < V (η * N) := by
    show (0 : ℝ) < countLE G S (η * N)
    exact_mod_cast hV
  have hexK := exists_shells hη
  set K := Nat.find hexK
  have hKspec : 1 ≤ (2 : ℝ) ^ K * η := Nat.find_spec hexK
  have hKmin : ∀ j, j < K → (2 : ℝ) ^ j * η < 1 := fun j hj => not_le.1 (Nat.find_min hexK hj)
  have hK1 : 1 ≤ K := by
    by_contra h
    have h0 : K = 0 := by omega
    rw [h0, pow_zero, one_mul] at hKspec
    linarith
  set c : ℕ → ℝ := fun j => Real.exp (-ε * ((2 : ℝ) ^ j * η * N))
  set ηp : ℕ → ℝ := fun j => min ((2 : ℝ) ^ (j + 1) * η) 1
  set f : α → ℕ → ℝ := fun θ j => if S θ ≤ ηp j * N then c j else 0
  have hf0 : ∀ θ j, 0 ≤ f θ j := fun θ j => by
    simp only [f]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  -- pointwise peeling
  have hpoint : ∀ θ ∈ G, ¬ S θ ≤ 2 * η * N →
      Real.exp (-ε * S θ) ≤ ∑ j ∈ Finset.Ico 1 K, f θ j := by
    intro θ hθ hb
    obtain ⟨j, hj, hlow, hup⟩ := dyadic_cover hη hN hKspec (not_le.1 hb) (hS θ hθ)
    calc Real.exp (-ε * S θ) ≤ c j := Real.exp_le_exp.2 (by nlinarith)
      _ = f θ j := (ite_eq_left (show S θ ≤ ηp j * N from hup)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j => f θ j) (fun j _ => hf0 θ j) hj
  -- the bad mass
  have hbad : ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, Real.exp (-ε * S θ) ≤
      ∑ j ∈ Finset.Ico 1 K, c j * V (ηp j * N) := by
    calc ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, Real.exp (-ε * S θ)
        ≤ ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, ∑ j ∈ Finset.Ico 1 K, f θ j :=
          Finset.sum_le_sum fun θ hθ => by
            rw [Finset.mem_filter] at hθ
            exact hpoint θ hθ.1 hθ.2
      _ ≤ ∑ θ ∈ G, ∑ j ∈ Finset.Ico 1 K, f θ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun θ _ _ => Finset.sum_nonneg fun j _ => hf0 θ j
      _ = ∑ j ∈ Finset.Ico 1 K, ∑ θ ∈ G, f θ j := Finset.sum_comm
      _ = ∑ j ∈ Finset.Ico 1 K, c j * V (ηp j * N) :=
          Finset.sum_congr rfl fun j _ => sum_ite_le_eq G S _ _
  have hsum := shell_sum V hVmono hε hη hη1 hβ hβ1 hN hV' hn hK1 hKmin
  have hZ := normalizer_ge G S (t := η * N) hε
  calc ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, Real.exp (-ε * S θ)
      ≤ β * (Real.exp (-ε * (η * N)) * V (η * N)) := hbad.trans hsum
    _ ≤ β * ∑ θ ∈ G, Real.exp (-ε * S θ) := mul_le_mul_of_nonneg_left hZ hβ.le

/-- **Fact 10.17 for a law on a finite set.** Under the hypotheses of `tail_discrete`, a law `p`
on `G` with `p θ ≤ e^c e^{-εS θ}/Z` (`Z = ∑_{θ ∈ G} e^{-εS θ}`) gives `{S > 2ηN}` mass at most
`e^c β`. -/
theorem law_tail_discrete {α : Type*} (G : Finset α) (S : α → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hS : ∀ θ ∈ G, S θ ≤ N) {ε η β : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hV : 0 < countLE G S (η * N))
    (hn : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log ((countLE G S (η' * N) : ℝ) / countLE G S (η * N)) +
        Real.log (1 / (β * η))) / (ε * η') ≤ N)
    (p : α → ℝ) {c : ℝ}
    (hp : ∀ θ ∈ G, p θ ≤ Real.exp c * (Real.exp (-ε * S θ) / ∑ θ' ∈ G, Real.exp (-ε * S θ'))) :
    ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, p θ ≤ Real.exp c * β := by
  set Z := ∑ θ' ∈ G, Real.exp (-ε * S θ')
  have hG : G.Nonempty := by
    obtain ⟨θ, hθ⟩ := Finset.card_pos.1 hV
    exact ⟨θ, (Finset.mem_filter.1 hθ).1⟩
  have hZ : 0 < Z := Finset.sum_pos (fun θ _ => Real.exp_pos _) hG
  have hdisc := tail_discrete G S N hN hS hε hη hη1 hβ hβ1 hV hn
  calc ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, p θ
      ≤ ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, Real.exp c * (Real.exp (-ε * S θ) / Z) :=
        Finset.sum_le_sum fun θ hθ => hp θ (Finset.mem_filter.1 hθ).1
    _ = Real.exp c / Z * ∑ θ ∈ G with ¬ S θ ≤ 2 * η * N, Real.exp (-ε * S θ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.exp c / Z * (β * Z) := mul_le_mul_of_nonneg_left hdisc (by positivity)
    _ = Real.exp c * β := by field_simp

/-! ### Counts and volumes -/

/-- From Fact 4.6 (`grid_count`): if `K₁ ⊆ K₂` are bounded convex sets in `ℝ^D`, `K₁` contains
an open ball of radius `r`, and `2D³γ ≤ r`, then `#(γℤ^D ∩ K₁) > 0`, `vol(K₁) > 0`, and
`#(γℤ^D ∩ K₂)/#(γℤ^D ∩ K₁) ≤ 4 vol(K₂)/vol(K₁)`. -/
theorem count_ratio_le {D : ℕ} (hD : 0 < D) {γ r : ℝ} (hγ : 0 < γ)
    (hγr : 2 * (D : ℝ) ^ 3 * γ ≤ r) {K₁ K₂ : Set (EuclideanSpace ℝ (Fin D))}
    (hK₁ : Convex ℝ K₁) (hK₁b : Bornology.IsBounded K₁) (hK₂ : Convex ℝ K₂)
    (hK₂b : Bornology.IsBounded K₂) {x₀ : EuclideanSpace ℝ (Fin D)} (hball : ball x₀ r ⊆ K₁)
    (h12 : K₁ ⊆ K₂) :
    0 < (grid D γ ∩ K₁).ncard ∧ 0 < (volume K₁).toReal ∧
      ((grid D γ ∩ K₂).ncard : ℝ) / (grid D γ ∩ K₁).ncard ≤
        4 * ((volume K₂).toReal / (volume K₁).toReal) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hr : 0 < r := by
    have : 0 < 2 * (D : ℝ) ^ 3 * γ := by positivity
    linarith
  have ha : γ * (D : ℝ) ^ 2 / r ≤ 1 / 2 := by
    have : γ * (D : ℝ) ^ 2 ≤ γ * D ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (by norm_num)) hγ.le
    rw [div_le_iff₀ hr]; linarith
  have ha0 : 0 ≤ γ * (D : ℝ) ^ 2 / r := by positivity
  have hV₁ : 0 < (volume K₁).toReal := ENNReal.toReal_pos
    ((measure_ball_pos volume x₀ hr).trans_le (measure_mono hball)).ne'
    hK₁b.measure_lt_top.ne
  have hγD : 0 < γ ^ D := pow_pos hγ D
  obtain ⟨_, hlow, _⟩ := grid_count hD hK₁ hK₁b hγ hball hγr
  obtain ⟨_, _, hup⟩ := grid_count hD hK₂ hK₂b hγ (hball.trans h12) hγr
  -- `N₁ ≥ vol(K₁)/(2γ^D)` and `N₂ ≤ 2 vol(K₂)/γ^D`
  have hlow' : (volume K₁).toReal / γ ^ D / 2 ≤ (grid D γ ∩ K₁).ncard := by
    refine le_trans ?_ hlow
    rw [mul_div_assoc]
    have : 0 ≤ (volume K₁).toReal / γ ^ D := by positivity
    nlinarith
  have hup' : ((grid D γ ∩ K₂).ncard : ℝ) ≤ 2 * ((volume K₂).toReal / γ ^ D) := by
    refine hup.trans ?_
    rw [mul_div_assoc]
    have : 0 ≤ (volume K₂).toReal / γ ^ D := by positivity
    have : 1 + 2 * γ * (D : ℝ) ^ 2 / r ≤ 2 := by
      rw [mul_assoc 2 γ, mul_div_assoc]; linarith
    nlinarith
  have hN₁ : (0 : ℝ) < (grid D γ ∩ K₁).ncard := lt_of_lt_of_le (by positivity) hlow'
  refine ⟨by exact_mod_cast hN₁, hV₁, ?_⟩
  rw [div_le_iff₀ hN₁]
  calc ((grid D γ ∩ K₂).ncard : ℝ) ≤ 2 * ((volume K₂).toReal / γ ^ D) := hup'
    _ = 4 * ((volume K₂).toReal / (volume K₁).toReal) * ((volume K₁).toReal / γ ^ D / 2) := by
        field_simp; ring
    _ ≤ 4 * ((volume K₂).toReal / (volume K₁).toReal) * (grid D γ ∩ K₁).ncard :=
        mul_le_mul_of_nonneg_left hlow' (by positivity)

/-! ### The combined statement -/

section Combined

variable {D : ℕ} {γ r : ℝ} {Θ : Set (Vec D)} {S : Vec D → ℝ} {N : ℝ}

/-- The grid points of `Θ` with `S ≤ t`, as a filter of the finite set of grid points of `Θ`. -/
lemma toFinset_filter_coe (hG : (grid D γ ∩ Θ).Finite) (t : ℝ) :
    ((({θ ∈ hG.toFinset | S θ ≤ t} : Finset (Vec D))) : Set (Vec D)) =
      grid D γ ∩ (Θ ∩ {θ | S θ ≤ t}) := by
  ext θ
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

lemma countLE_eq_ncard (hG : (grid D γ ∩ Θ).Finite) (t : ℝ) :
    countLE hG.toFinset S t = (grid D γ ∩ (Θ ∩ {θ | S θ ≤ t})).ncard := by
  rw [← toFinset_filter_coe hG t, Set.ncard_coe_finset]
  rfl

/-- The volume condition (with `log 4` added) implies the count condition of
`tail_discrete` for the grid points of `Θ`. -/
lemma count_condition (hD : 0 < D) (hγ : 0 < γ) (hγr : 2 * (D : ℝ) ^ 3 * γ ≤ r)
    (hΘb : Bornology.IsBounded Θ) (hN : 0 ≤ N) {ε η β : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hη1 : η < 1) {x₀ : Vec D} (hball : ball x₀ r ⊆ Θ ∩ {θ | S θ ≤ η * N})
    (hconv : ∀ t, η * N ≤ t → t ≤ N → Convex ℝ (Θ ∩ {θ | S θ ≤ t}))
    (hn : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log (sublevelVol Θ S (η' * N) / sublevelVol Θ S (η * N)) + Real.log 4 +
        Real.log (1 / (β * η))) / (ε * η') ≤ N)
    (hG : (grid D γ ∩ Θ).Finite) :
    0 < countLE hG.toFinset S (η * N) ∧
    ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log ((countLE hG.toFinset S (η' * N) : ℝ) / countLE hG.toFinset S (η * N)) +
        Real.log (1 / (β * η))) / (ε * η') ≤ N := by
  have hηN : η * N ≤ N := by nlinarith
  have hb : ∀ t, Bornology.IsBounded (Θ ∩ {θ | S θ ≤ t}) := fun t =>
    hΘb.subset Set.inter_subset_left
  have hratio : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      0 < countLE hG.toFinset S (η * N) ∧ 0 < sublevelVol Θ S (η * N) ∧
      (countLE hG.toFinset S (η' * N) : ℝ) / countLE hG.toFinset S (η * N) ≤
        4 * (sublevelVol Θ S (η' * N) / sublevelVol Θ S (η * N)) := by
    intro η' h1 h2
    have ht1 : η * N ≤ η' * N := mul_le_mul_of_nonneg_right h1 hN
    have ht2 : η' * N ≤ N := by nlinarith
    have h12 : Θ ∩ {θ | S θ ≤ η * N} ⊆ Θ ∩ {θ | S θ ≤ η' * N} :=
      Set.inter_subset_inter_right _ fun θ (hθ : S θ ≤ η * N) =>
        (show S θ ≤ η' * N from hθ.trans ht1)
    rw [countLE_eq_ncard, countLE_eq_ncard]
    exact count_ratio_le hD hγ hγr (hconv _ le_rfl hηN) (hb _) (hconv _ ht1 ht2) (hb _)
      hball h12
  refine ⟨(hratio η le_rfl hη1.le).1, fun η' h1 h2 => ?_⟩
  obtain ⟨hpos, hV, hr⟩ := hratio η' h1 h2
  have hη' : 0 < η' := hη.trans_le h1
  have hpos' : (0 : ℝ) < countLE hG.toFinset S (η * N) := by exact_mod_cast hpos
  have hab : 0 < (countLE hG.toFinset S (η' * N) : ℝ) / countLE hG.toFinset S (η * N) := by
    have : (countLE hG.toFinset S (η * N) : ℝ) ≤ countLE hG.toFinset S (η' * N) := by
      exact_mod_cast countLE_mono _ S (mul_le_mul_of_nonneg_right h1 hN)
    exact div_pos (hpos'.trans_le this) hpos'
  have hR : 0 < sublevelVol Θ S (η' * N) / sublevelVol Θ S (η * N) := by
    have := hab.trans_le hr
    linarith
  have hlog : Real.log ((countLE hG.toFinset S (η' * N) : ℝ) / countLE hG.toFinset S (η * N)) ≤
      Real.log (sublevelVol Θ S (η' * N) / sublevelVol Θ S (η * N)) + Real.log 4 := by
    rw [add_comm, ← Real.log_mul (by norm_num) hR.ne']
    exact Real.log_le_log hab hr
  refine le_trans ?_ (hn η' h1 h2)
  gcongr

/-- **Fact 10.17 for the grid law** (`fact:sparse-em` for the sampler of [HKMN23, Theorem 4.1]).
Let `Θ ⊆ ℝ^D` (`D ≥ 1`) be bounded, `S ≤ N` on `Θ`, and let the sublevel sets
`K_t = Θ ∩ {S ≤ t}` be convex for `t ∈ [ηN, N]`, with `B(x₀, r) ⊆ K_{ηN}` and `2D³γ ≤ r`.
Let `V(t) = vol(K_t)`. If for all `η' ∈ [η, 1]`
`8 (log(V(η'N)/V(ηN)) + log 4 + log(1/(βη)))/(εη') ≤ N`, and `p` is a function on `ℝ^D` with
`p θ ≤ e^c e^{-εS θ}/Z` on the grid points of `Θ` (`Z = ∑_{θ ∈ γℤ^D ∩ Θ} e^{-εS θ}`), then
`∑_{θ ∈ γℤ^D ∩ Θ, S θ > 2ηN} p θ ≤ e^c β`. -/
theorem grid_law_tail (hD : 0 < D) (hγ : 0 < γ) (hγr : 2 * (D : ℝ) ^ 3 * γ ≤ r)
    (hΘb : Bornology.IsBounded Θ) (hN : 0 ≤ N) (hS : ∀ θ ∈ Θ, S θ ≤ N) {ε η β : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) (hβ : 0 < β) (hβ1 : β < 1)
    {x₀ : Vec D} (hball : ball x₀ r ⊆ Θ ∩ {θ | S θ ≤ η * N})
    (hconv : ∀ t, η * N ≤ t → t ≤ N → Convex ℝ (Θ ∩ {θ | S θ ≤ t}))
    (hn : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log (sublevelVol Θ S (η' * N) / sublevelVol Θ S (η * N)) + Real.log 4 +
        Real.log (1 / (β * η))) / (ε * η') ≤ N)
    (p : Vec D → ℝ) {c : ℝ}
    (hp : ∀ θ ∈ grid D γ ∩ Θ, p θ ≤ Real.exp c *
      (Real.exp (-ε * S θ) / ∑ᶠ θ' ∈ grid D γ ∩ Θ, Real.exp (-ε * S θ'))) :
    ∑ᶠ θ ∈ grid D γ ∩ Θ ∩ {θ | ¬ S θ ≤ 2 * η * N}, p θ ≤ Real.exp c * β := by
  have hηN : η * N ≤ N := by nlinarith
  have hΘeq : Θ ∩ {θ | S θ ≤ N} = Θ := Set.inter_eq_left.2 fun θ hθ => hS θ hθ
  have hΘconv : Convex ℝ Θ := hΘeq ▸ hconv N hηN le_rfl
  have hG : (grid D γ ∩ Θ).Finite :=
    (grid_count hD hΘconv hΘb hγ (hball.trans Set.inter_subset_left) hγr).1
  obtain ⟨hV, hn'⟩ := count_condition hD hγ hγr hΘb hN hε hη hη1 hball hconv hn hG
  have hZ : ∑ᶠ θ' ∈ grid D γ ∩ Θ, Real.exp (-ε * S θ') =
      ∑ θ' ∈ hG.toFinset, Real.exp (-ε * S θ') := finsum_mem_eq_finite_toFinset_sum _ hG
  have hp' : ∀ θ ∈ hG.toFinset, p θ ≤ Real.exp c *
      (Real.exp (-ε * S θ) / ∑ θ' ∈ hG.toFinset, Real.exp (-ε * S θ')) := fun θ hθ => by
    rw [← hZ]; exact hp θ (hG.mem_toFinset.1 hθ)
  have hB : (grid D γ ∩ Θ ∩ {θ | ¬ S θ ≤ 2 * η * N}).Finite := hG.subset Set.inter_subset_left
  have hBeq : hB.toFinset = {θ ∈ hG.toFinset | ¬ S θ ≤ 2 * η * N} := by
    ext θ; simp [Set.Finite.mem_toFinset, and_assoc]
  rw [finsum_mem_eq_finite_toFinset_sum _ hB, hBeq]
  exact law_tail_discrete hG.toFinset S N hN (fun θ hθ => hS θ (hG.mem_toFinset.1 hθ).2)
    hε hη hη1 hβ hβ1 hV hn' p hp'

/-- The form with `e^{2c}`, for `c ≥ 0` (the two-sided bound `e^{±c}` of the cited sampler). -/
theorem grid_law_tail_two (hD : 0 < D) (hγ : 0 < γ) (hγr : 2 * (D : ℝ) ^ 3 * γ ≤ r)
    (hΘb : Bornology.IsBounded Θ) (hN : 0 ≤ N) (hS : ∀ θ ∈ Θ, S θ ≤ N) {ε η β : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) (hβ : 0 < β) (hβ1 : β < 1)
    {x₀ : Vec D} (hball : ball x₀ r ⊆ Θ ∩ {θ | S θ ≤ η * N})
    (hconv : ∀ t, η * N ≤ t → t ≤ N → Convex ℝ (Θ ∩ {θ | S θ ≤ t}))
    (hn : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log (sublevelVol Θ S (η' * N) / sublevelVol Θ S (η * N)) + Real.log 4 +
        Real.log (1 / (β * η))) / (ε * η') ≤ N)
    (p : Vec D → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ θ ∈ grid D γ ∩ Θ, p θ ≤ Real.exp c *
      (Real.exp (-ε * S θ) / ∑ᶠ θ' ∈ grid D γ ∩ Θ, Real.exp (-ε * S θ'))) :
    ∑ᶠ θ ∈ grid D γ ∩ Θ ∩ {θ | ¬ S θ ≤ 2 * η * N}, p θ ≤ Real.exp (2 * c) * β :=
  (grid_law_tail hD hγ hγr hΘb hN hS hε hη hη1 hβ hβ1 hball hconv hn p hp).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hβ.le)

end Combined

end SparseMean.Bit
