import SparseMean.Assembly.AlgPrivacy
import SparseMean.Assembly.RadiusRational

/-!
# Utility of the two radius stages of `alg` (`ASSEMBLY_PLAN.md`, utility chain, step 6)

For a fixed sketch (and fixed data), the coarse stage of `alg` draws `j₁` from
`radiusLaw w₁ (ivOf g₁ thr₁ J_c L_c) q₁ b₁` (`Parts.law₁`), the fine stage draws `j₂` from
`radiusLaw w₂ (ivOf (g₂ j₁) thr₂ J_f L_f) q₂ b₂` (`Parts.law₂`), and the radius is
`L̂ = Lhat j₁ j₂`. Here the approximate profile values `g₁`, `g₂ j₁` are within `γ` of an exact
profile `F : ℝ → ℝ` on the rational grids of `radius_select_rat`, `F` is monotone up to `δ` on these
grids, and `γ + δ ≤ 1/16` (all inside `RadStage`, as in the privacy proof).

## Main results

* `RadStage.le_expMass`: one stage's coin law is at most `e^{2τ + a/4 + ζ}` times the exact crossing
  law `expMass (crossScore f thr) a` (`radiusCoins_le_exact` with the `LevelHyp` instance
  `radiusLevelHyp'`, and `exactProb_eq_expMass_gen`).
* `RadStage.out`: one stage's coin law vanishes beyond `J`.
* `radius_stages_bad_le`: with the exact profiles equal to `F` on the grids `coarseGridH h`,
  `fineGridH h δ (coarseGridH h j₁)`, the thresholds `n/32` and `2ηn`, `L̂` the rational grid
  point `fineGridQ h δ (coarseGridQ h j₁) j₂`, and the hypotheses of `radius_select_rat`, the
  probability that `L̂` is not good (`¬ RadiusGoodF F k n η (4 δ₀) μ⋆ L̂`) is at most
  `e^{2(κ + ζ)} β` with `κ = 2τ + a/4`.
* `Parts.radius_bad_le`: the same for `Parts.law₁`, `Parts.law₂` and `Parts.Lhat` of `alg`, at the
  records `Yof x` of a point `x` of any data type.
-/

open scoped ENNReal
open Finset

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit

/-! ### Crossing scores only read the profile up to the index -/

theorem crossScore_congr {f f' : ℕ → ℝ} (b : ℝ) {J : ℕ} (h : ∀ i, i ≤ J → f i = f' i) {j : ℕ}
    (hj : j ≤ J) : crossScore f b j = crossScore f' b j := by
  unfold crossScore
  split_ifs with h0
  · rw [h 0 (Nat.zero_le _)]
  · rw [h j hj, h (j - 1) (by omega)]

theorem expMass_crossScore_congr {J : ℕ} {f f' : ℕ → ℝ} {b b' : ℝ} (hb : b = b')
    (h : ∀ i, i ≤ J → f i = f' i) (a : ℝ) (j : Fin (J + 1)) :
    expMass (fun i : Fin (J + 1) => crossScore f b i) a j =
      expMass (fun i : Fin (J + 1) => crossScore f' b' i) a j := by
  subst hb
  have e : (fun i : Fin (J + 1) => crossScore f b i) = fun i : Fin (J + 1) => crossScore f' b i :=
    funext fun i => crossScore_congr b h (Nat.lt_succ_iff.mp i.isLt)
  rw [e]

/-! ### One stage against the exact crossing law -/

section Stage

variable {D : Type*} {Adj : D → D → Prop} {J L : ℕ} {thr : ℚ} {w : Fin (L + 1) → ℚ} {q bb : ℕ}
  {g : D → ℕ → ℚ} {f : D → ℕ → ℝ} {nb δ γ a τ ζ p₀ : ℝ}

/-- **One radius stage, upper envelope.** The coin law at `j ≤ J` is at most `e^{2τ + a/4 + ζ}`
times the exact crossing law of the exact profile. -/
theorem RadStage.le_expMass (hS : RadStage Adj J L thr w q bb g f nb δ γ a τ ζ p₀) (x : D)
    (j : Fin (J + 1)) :
    (radiusLaw w (ivOf (g x) thr J L) q bb j).toReal ≤
      Real.exp (2 * τ + a / 4 + ζ) *
        expMass (fun i : Fin (J + 1) => crossScore (fun i => f x i) thr i) a j := by
  have hLH := radiusLevelHyp' hS.profile thr hS.range hS.a_pos hS.τ_nonneg hS.slack
    (ĉ := fun _ l => (w l : ℝ)) (fun _ l => hS.weight_lo l) (fun _ l => hS.weight_hi l)
  have hc : CoinHyp (fun (_ : D) l => (w l : ℝ)) (radiusSet g thr J L) (fun _ => w)
      (fun x => ivOf (g x) thr J L) :=
    ⟨fun _ _ => rfl, fun x l j => mem_radiusSet_iff g thr J L x l j,
      fun x l => ivOf_inRange (g x) thr J L l⟩
  have h := radiusCoins_le_exact hLH hc (q := q) (b := bb) (p₀ := p₀) hS.level_lo
    hS.ζ_nonneg hS.ζ_le hS.level_bits hS.index_bits x j
  rw [exactProb_eq_expMass_gen] at h
  have e : 2 * τ + a * (4 * (1 / 32 : ℝ) + 1 / 8) + ζ = 2 * τ + a / 4 + ζ := by ring
  rw [e] at h
  exact h

/-- One stage's coin law vanishes beyond `J`. -/
theorem RadStage.out (hS : RadStage Adj J L thr w q bb g f nb δ γ a τ ζ p₀) (x : D) {m : ℕ}
    (hm : J + 1 ≤ m) : radiusLaw w (ivOf (g x) thr J L) q bb m = 0 := by
  have hLH := radiusLevelHyp' hS.profile thr hS.range hS.a_pos hS.τ_nonneg hS.slack
    (ĉ := fun _ l => (w l : ℝ)) (fun _ l => hS.weight_lo l) (fun _ l => hS.weight_hi l)
  have hc : CoinHyp (fun (_ : D) l => (w l : ℝ)) (radiusSet g thr J L) (fun _ => w)
      (fun x => ivOf (g x) thr J L) :=
    ⟨fun _ _ => rfl, fun x l j => mem_radiusSet_iff g thr J L x l j,
      fun x l => ivOf_inRange (g x) thr J L l⟩
  exact radiusCoins_out hLH hc (q := q) (b := bb) (p₀ := p₀) hS.level_lo hS.ζ_nonneg hS.ζ_le
    hS.level_bits hS.index_bits x hm

end Stage

/-! ### The two stages -/

open Classical in
/-- **Utility of the two radius stages.** At a point `x`, the coarse stage has an exact profile
`f₁ x` equal to `F` on the coarse grid `coarseGridH h` and threshold `n/32`; for every coarse index
`j₁ ≤ J_c`, the fine stage has an exact profile `f₂ j₁ x` equal to `F` on the fine grid
`fineGridH h δ (coarseGridH h j₁)` and threshold `2ηn`; both stages satisfy `RadStage` with the
same `a, τ, ζ` (approximate values within `γ`, monotonicity up to `δ`, `γ + δ ≤ 1/16`, weights,
bits); the radius is the rational grid point `L̂ = fineGridQ h δ (coarseGridQ h j₁) j₂`; and the
hypotheses of `radius_select_rat` hold. Then `L̂` fails `RadiusGoodF F k n η (4 δ₀) μ⋆` with
probability at most `e^{2(κ + ζ)} β`, `κ = 2τ + a/4`. -/
theorem radius_stages_bad_le {D : Type*} {Adj : D → D → Prop} (x : D) {d k n Jc Jf Lc Lf qc bc qf bf : ℕ}
    {thr₁ thr₂ : ℚ} {w₁ : Fin (Lc + 1) → ℚ} {w₂ : Fin (Lf + 1) → ℚ} {g₁ : D → ℕ → ℚ}
    {f₁ : D → ℕ → ℝ} {g₂ : ℕ → D → ℕ → ℚ} {f₂ : ℕ → D → ℕ → ℝ} {Lhat : ℕ → ℕ → ℚ}
    {F : ℝ → ℝ} {h δ : ℚ} {μs : Vec d} {η a τ ζ β δ0 C0 : ℝ}
    (h₁ : ∃ nb δ' γ p₀ : ℝ, RadStage Adj Jc Lc thr₁ w₁ qc bc g₁ f₁ nb δ' γ a τ ζ p₀)
    (h₂ : ∀ j₁, j₁ ≤ Jc → ∃ nb δ' γ p₀ : ℝ,
      RadStage Adj Jf Lf thr₂ w₂ qf bf (g₂ j₁) (f₂ j₁) nb δ' γ a τ ζ p₀)
    (hf₁ : ∀ i, i ≤ Jc → f₁ x i = F (coarseGridH h i))
    (hf₂ : ∀ j₁ i, j₁ ≤ Jc → i ≤ Jf → f₂ j₁ x i = F (fineGridH h δ (coarseGridH h j₁) i))
    (hthr₁ : (thr₁ : ℝ) = n / 32) (hthr₂ : (thr₂ : ℝ) = 2 * η * n)
    (hL : ∀ j₁ j₂, j₁ ≤ Jc → j₂ ≤ Jf → Lhat j₁ j₂ = fineGridQ h δ (coarseGridQ h j₁) j₂)
    (hη : 0 < η) (hη64 : η ≤ 1 / 64) (hβ : 0 < β) (hβ2 : β < 2) (hδ0 : 0 < δ0)
    (hC0 : 0 ≤ C0) (hh1 : Real.sqrt k ≤ h) (hh2 : (h : ℝ) ≤ 2 * Real.sqrt k)
    (hδ1 : δ0 ≤ δ) (hδ2 : (δ : ℝ) ≤ 2 * δ0)
    (hJf : (1 + C0) / δ0 + 1 ≤ Jf) (hJc : l1Norm μs ≤ coarseGrid k Jc)
    (hW : ∀ L, l1Norm μs ≤ L → F L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → F L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * Real.sqrt k)
    (hτc : (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128)
    (hτf : (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ η * n / 2) :
    ((radiusLaw w₁ (ivOf (g₁ x) thr₁ Jc Lc) qc bc).bind fun j₁ =>
        (radiusLaw w₂ (ivOf (g₂ j₁ x) thr₂ Jf Lf) qf bf).map (Lhat j₁)).toOuterMeasure
      {L : ℚ | ¬ RadiusGoodF F k n η (4 * δ0) μs (L : ℝ)} ≤
      ENNReal.ofReal (Real.exp (2 * (2 * τ + a / 4 + ζ)) * β) := by
  obtain ⟨nb₁, δ₁, γ₁, p₁, hS₁⟩ := h₁
  set P₁ := radiusLaw w₁ (ivOf (g₁ x) thr₁ Jc Lc) qc bc with hP₁
  set P₂ : ℕ → PMF ℕ := fun j₁ => radiusLaw w₂ (ivOf (g₂ j₁ x) thr₂ Jf Lf) qf bf with hP₂
  set B : Set ℚ := {L : ℚ | ¬ RadiusGoodF F k n η (4 * δ0) μs (L : ℝ)} with hB
  set κ := 2 * τ + a / 4 + ζ with hκ
  have ha : 0 < a := hS₁.a_pos
  -- the bad event of a pair
  set Bad : ℕ → ℕ → Prop := fun j₁ j₂ => ¬ RadiusGoodF F k n η (4 * δ0) μs (Lhat j₁ j₂ : ℝ)
    with hBad
  -- reduce the outer measure to a finite double sum
  have e1 : ((P₁.bind fun j₁ => (P₂ j₁).map (Lhat j₁)).toOuterMeasure B) =
      ∑ i : Fin (Jc + 1), ∑ j : Fin (Jf + 1),
        (if Bad i j then P₁ i * P₂ i j else 0) := by
    rw [PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    rw [tsum_eq_sum (s := range (Jc + 1)) fun j₁ hj₁ => by
      rw [hS₁.out x (by simpa using hj₁), zero_mul]]
    rw [Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨nb₂, δ₂, γ₂, p₂, hS₂⟩ := h₂ i (Nat.lt_succ_iff.mp i.isLt)
    rw [tsum_eq_sum (s := range (Jf + 1)) fun j₂ hj₂ => by
      rw [Set.indicator_apply]
      split_ifs
      · exact hS₂.out x (by simpa using hj₂)
      · rfl]
    rw [Finset.sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Set.indicator_apply]
    by_cases hb : Bad i j
    · have hm : (j : ℕ) ∈ Lhat i ⁻¹' B := hb
      simp only [hm, hb, ↓reduceIte]
    · have hm : (j : ℕ) ∉ Lhat i ⁻¹' B := hb
      simp only [hm, hb, ↓reduceIte, mul_zero]
  -- real versions of the stage probabilities
  set pc : Fin (Jc + 1) → ℝ := fun i => (P₁ i).toReal with hpc
  set pf : Fin (Jc + 1) → Fin (Jf + 1) → ℝ := fun i j => (P₂ i j).toReal with hpf
  have e2 : ∀ i : Fin (Jc + 1), ∀ j : Fin (Jf + 1),
      (if Bad i j then P₁ i * P₂ i j else 0) =
        ENNReal.ofReal (if Bad i j then pc i * pf i j else 0) := by
    intro i j
    split_ifs
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    · simp
  have hnn : ∀ i : Fin (Jc + 1), ∀ j : Fin (Jf + 1),
      0 ≤ (if Bad i j then pc i * pf i j else 0) := fun i j => by
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · exact le_rfl
  have e3 : (∑ i : Fin (Jc + 1), ∑ j : Fin (Jf + 1),
      ENNReal.ofReal (if Bad i j then pc i * pf i j else 0)) =
        ENNReal.ofReal (∑ i : Fin (Jc + 1), ∑ j : Fin (Jf + 1),
          (if Bad i j then pc i * pf i j else 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sum_nonneg fun j _ => hnn i j]
    exact sum_congr rfl fun i _ =>
      (ENNReal.ofReal_sum_of_nonneg fun j _ => hnn i j).symm
  rw [e1]
  simp_rw [e2]
  rw [e3]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the stage envelopes
  have hpc_le : ∀ i : Fin (Jc + 1), pc i ≤ Real.exp κ * coarseMassH F n a h Jc i := by
    intro i
    refine (hS₁.le_expMass x i).trans (le_of_eq ?_)
    unfold coarseMassH
    rw [expMass_crossScore_congr hthr₁ hf₁ a i]
  have hpf_le : ∀ (i : Fin (Jc + 1)) (j : Fin (Jf + 1)),
      pf i j ≤ Real.exp κ * fineMassH F n η h δ a Jf i j := by
    intro i j
    obtain ⟨nb₂, δ₂, γ₂, p₂, hS₂⟩ := h₂ i (Nat.lt_succ_iff.mp i.isLt)
    refine (hS₂.le_expMass x j).trans (le_of_eq ?_)
    unfold fineMassH
    rw [expMass_crossScore_congr hthr₂
      (fun i' hi' => hf₂ i i' (Nat.lt_succ_iff.mp i.isLt) hi') a j]
  -- the bad pairs are the bad grid points of `radius_select_rat`
  have key := radius_select_rat (h := h) (δ := δ) hη hη64 ha hβ hβ2 hδ0 hC0 hh1 hh2 hδ1 hδ2
    hJf hJc hW hS hτc hτf
  have e4 : (∑ i : Fin (Jc + 1), ∑ j : Fin (Jf + 1), (if Bad i j then pc i * pf i j else 0)) =
      ∑ q ∈ univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodF F k n η (4 * δ0) μs (fineGridQ h δ (coarseGridQ h q.1) q.2)),
        pc q.1 * pf q.1 q.2 := by
    rw [sum_filter, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun q _ => ?_
    have hq : Lhat q.1 q.2 = fineGridQ h δ (coarseGridQ h q.1) q.2 :=
      hL q.1 q.2 (Nat.lt_succ_iff.mp q.1.isLt) (Nat.lt_succ_iff.mp q.2.isLt)
    have hiff : Bad q.1 q.2 ↔
        ¬ RadiusGoodF F k n η (4 * δ0) μs (fineGridQ h δ (coarseGridQ h q.1) q.2) := by
      simp only [hBad, hq]
    exact if_congr hiff rfl rfl
  rw [e4]
  calc ∑ q ∈ univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodF F k n η (4 * δ0) μs (fineGridQ h δ (coarseGridQ h q.1) q.2)),
        pc q.1 * pf q.1 q.2
      ≤ ∑ q ∈ univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodF F k n η (4 * δ0) μs (fineGridQ h δ (coarseGridQ h q.1) q.2)),
        Real.exp (2 * κ) * (coarseMassH F n a h Jc q.1 * fineMassH F n η h δ a Jf q.1 q.2) := by
        refine sum_le_sum fun q _ => ?_
        have hc0 : 0 ≤ Real.exp κ * coarseMassH F n a h Jc q.1 :=
          mul_nonneg (Real.exp_pos _).le (expMass_nonneg _ _ _)
        calc pc q.1 * pf q.1 q.2
            ≤ (Real.exp κ * coarseMassH F n a h Jc q.1) *
                (Real.exp κ * fineMassH F n η h δ a Jf q.1 q.2) :=
              mul_le_mul (hpc_le q.1) (hpf_le q.1 q.2) ENNReal.toReal_nonneg hc0
          _ = Real.exp (2 * κ) *
                (coarseMassH F n a h Jc q.1 * fineMassH F n η h δ a Jf q.1 q.2) := by
              rw [mul_mul_mul_comm, ← Real.exp_add, two_mul]
    _ = Real.exp (2 * κ) * ∑ q ∈ univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodF F k n η (4 * δ0) μs (fineGridQ h δ (coarseGridQ h q.1) q.2)),
        coarseMassH F n a h Jc q.1 * fineMassH F n η h δ a Jf q.1 q.2 := by
        rw [mul_sum]
    _ ≤ Real.exp (2 * κ) * β := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

/-! ### The radius stages of `alg` -/

open Classical in
/-- **The radius stages of `alg`, for a fixed sketch.** `radius_stages_bad_le` for `Parts.law₁`,
`Parts.law₂` and `Parts.Lhat`, at the normalized records `Yof x` of a point `x` of a data type
`D` with adjacency `Adj` (for instance `D = Data n d`, `Yof = C.nrec c`, `Adj = QNeighbor`, the
shapes of `Parts.Coarse` and `Parts.Fine`). -/
theorem Parts.radius_bad_le {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (c : Cst) (sk : Sk)
    {D : Type*} {Adj : D → D → Prop} (Yof : D → List Rec) (x : D) {d k n : ℕ}
    {f₁ : D → ℕ → ℝ} {f₂ : ℕ → D → ℕ → ℝ} {F : ℝ → ℝ} {h δ : ℚ} {μs : Vec d}
    {η a τ ζ β δ0 C0 : ℝ}
    (h₁ : ∃ nb δ' γ p₀ : ℝ, RadStage Adj (C.J₁ c) (C.L₁ c) (C.thr₁ c) (C.w₁ c) (C.q₁ c)
      (C.b₁ c) (fun x => C.prof₁ c sk (Yof x)) f₁ nb δ' γ a τ ζ p₀)
    (h₂ : ∀ j₁, j₁ ≤ C.J₁ c → ∃ nb δ' γ p₀ : ℝ, RadStage Adj (C.J₂ c) (C.L₂ c) (C.thr₂ c)
      (C.w₂ c) (C.q₂ c) (C.b₂ c) (fun x => C.prof₂ c sk j₁ (Yof x)) (f₂ j₁) nb δ' γ a τ ζ p₀)
    (hf₁ : ∀ i, i ≤ C.J₁ c → f₁ x i = F (coarseGridH h i))
    (hf₂ : ∀ j₁ i, j₁ ≤ C.J₁ c → i ≤ C.J₂ c →
      f₂ j₁ x i = F (fineGridH h δ (coarseGridH h j₁) i))
    (hthr₁ : (C.thr₁ c : ℝ) = n / 32) (hthr₂ : (C.thr₂ c : ℝ) = 2 * η * n)
    (hL : ∀ j₁ j₂, j₁ ≤ C.J₁ c → j₂ ≤ C.J₂ c →
      C.Lhat c j₁ j₂ = fineGridQ h δ (coarseGridQ h j₁) j₂)
    (hη : 0 < η) (hη64 : η ≤ 1 / 64) (hβ : 0 < β) (hβ2 : β < 2) (hδ0 : 0 < δ0)
    (hC0 : 0 ≤ C0) (hh1 : Real.sqrt k ≤ h) (hh2 : (h : ℝ) ≤ 2 * Real.sqrt k)
    (hδ1 : δ0 ≤ δ) (hδ2 : (δ : ℝ) ≤ 2 * δ0)
    (hJf : (1 + C0) / δ0 + 1 ≤ C.J₂ c) (hJc : l1Norm μs ≤ coarseGrid k (C.J₁ c))
    (hW : ∀ L, l1Norm μs ≤ L → F L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → F L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * Real.sqrt k)
    (hτc : (Real.log ((C.J₁ c : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128)
    (hτf : (Real.log ((C.J₂ c : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ η * n / 2) :
    ((C.law₁ c (Yof x) sk).bind fun j₁ =>
        (C.law₂ c (Yof x) sk j₁).map (C.Lhat c j₁)).toOuterMeasure
      {L : ℚ | ¬ RadiusGoodF F k n η (4 * δ0) μs (L : ℝ)} ≤
      ENNReal.ofReal (Real.exp (2 * (2 * τ + a / 4 + ζ)) * β) :=
  radius_stages_bad_le (g₁ := fun x => C.prof₁ c sk (Yof x))
    (g₂ := fun j₁ x => C.prof₂ c sk j₁ (Yof x)) x h₁ h₂ hf₁ hf₂ hthr₁ hthr₂ hL hη hη64 hβ hβ2
    hδ0 hC0 hh1 hh2 hδ1 hδ2 hJf hJc hW hS hτc hτf

end SparseMean.Assembly
