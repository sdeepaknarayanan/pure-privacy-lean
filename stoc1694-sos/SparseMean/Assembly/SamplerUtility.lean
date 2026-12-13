import SparseMean.Deficit.Volume
import SparseMean.Deficit.Decode
import SparseMean.Bit.GridTail
import SparseMean.Bit.Cited

/-!
# Utility of the sampler and decoding stages (`ASSEMBLY_PLAN.md`, utility chain steps 7–8)

For ONE fixed public input: deficit parameters `P` (sketch `P.A`, radius `P.L = L̂`, proximity
radius `P.r`), equations `eqs`, data `X`, and the deficit score `σ θ = deficit P eqs X θ` on
`Θ = B(0, ρ) ⊆ ℝ^m` (`ρ = 3R` in the algorithm). Facts about the instance are hypotheses, bundled
in `DeficitFacts` (Volume.lean's `hsound`, `hl1`, RIP of order `2k`, `P.L ≤ ‖μ⋆‖₁ + Δ`).

1. **Sampler tail** (`sampler_tail`): a law `p` on lists with support on the grid points of `Θ`
   and the upper envelope of `HKMNScore.Concl` (`SamplerEnv`, factor `e^c`) gives
   `p{σ > 6ηn} ≤ e^c β`, provided a witness (`Ẽ₀` feasible at `T₀ ≤ 3ηn` with `B(A Ẽ₀[μ̃], r) ⊆ Θ`)
   and the two-range volume condition
   * `8 (m log G(η') + log 4 + log(1/(β·3η)))/(εη') ≤ n` for `η' ∈ [3η, η₁]`, where the upper
     radius `R_{t'} = r + ν_ρ t' + 6 B(t') + 2(Δ + ξ)/√k` is at most `G(η') r` at some
     `t' ∈ (η'n, n]`;
   * `8 (m log(ρ/r) + log 4 + log(1/(β·3η)))/(εη') ≤ n` for `η' ∈ (η₁, 1]`.

   `sampler_tail_M1` is the form with `G(η') = 9η'/η`, `ρ = 3R`, `r = δ₀` (M1's `hEM1`, `hEM2`
   with `log 4` added). `witness_of_profile` discharges the witness from `profile ≤ 5ηn/2`.
2. **Accuracy of `θ`** (`norm_sub_le_of_deficit`): `σ(θ) ≤ t < t'` gives
   `‖θ - A μ⋆‖ ≤ R_{t'}`; with `r = δ₀`, `Δ = 4√k δ₀` this is `9δ₀ + ν_ρ t' + 6B(t') + 2ξ/√k`
   (`radius_eq_of_delta`).
3. **Decoding** (`decode_close`): with `decode_error`, `‖ẑ - μ⋆‖ ≤ 6(E + 2ξ_d) ≤ α`;
   `six_mul_le_of` gives `6(10δ̄₀ + 2ξ_d) ≤ α` from `ξ_d ≤ δ̄₀` and `72 δ̄₀ ≤ α`.
4. **Combined** (`sampler_decode_utility`): `p{‖dec θ - μ⋆‖ > α} ≤ e^c β`.

The transport between lists `List ℚ` (the sampler's outputs) and points of `ℝ^m` is
`vecOfList`, a bijection from the `OnGrid` lists onto `grid m γ` (`image_vecOfList`,
`injOn_vecOfList`).
-/

open MeasureTheory Metric MvPolynomial SoS
open scoped BigOperators ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean.Deficit SparseMean.Bit SparseMean.Bit.GridCount

/-! ### Lists and grid points -/

section Transport

variable {D : ℕ} {γ : ℚ}

theorem vecOfList_apply (θ : List ℚ) (i : Fin D) : vecOfList D θ i = (θ.getD i 0 : ℝ) := rfl

theorem vecOfList_mem_grid {θ : List ℚ} (h : OnGrid D γ θ) :
    vecOfList D θ ∈ grid D (γ : ℝ) := by
  intro i
  have hi : (i : ℕ) < θ.length := h.1 ▸ i.isLt
  obtain ⟨z, hz⟩ := h.2 _ (List.getElem_mem hi)
  refine ⟨z, ?_⟩
  rw [vecOfList_apply, List.getD_eq_getElem _ _ hi, hz]
  push_cast
  ring

/-- `vecOfList D` is injective on lists of length `D`. -/
theorem injOn_vecOfList : Set.InjOn (vecOfList D) {θ : List ℚ | θ.length = D} := by
  intro θ₁ h₁ θ₂ h₂ he
  have h₁' : θ₁.length = D := h₁
  have h₂' : θ₂.length = D := h₂
  refine List.ext_getElem (h₁'.trans h₂'.symm) fun i hi₁ hi₂ => ?_
  have hi : i < D := h₁' ▸ hi₁
  have := congrArg (fun v : Vec D => v ⟨i, hi⟩) he
  simp only [vecOfList_apply] at this
  rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at this
  exact_mod_cast this

/-- The `OnGrid` lists with `vecOfList` in `Q` are carried onto `grid D γ ∩ Q`. -/
theorem image_vecOfList (Q : Set (Vec D)) :
    vecOfList D '' {θ : List ℚ | OnGrid D γ θ ∧ vecOfList D θ ∈ Q} = grid D (γ : ℝ) ∩ Q := by
  ext v
  constructor
  · rintro ⟨θ, ⟨hg, hQ⟩, rfl⟩
    exact ⟨vecOfList_mem_grid hg, hQ⟩
  · rintro ⟨hv, hQ⟩
    choose z hz using (hv : ∀ i, ∃ z : ℤ, v i = (γ : ℝ) * z)
    have hθv : vecOfList D (List.ofFn fun i : Fin D => (z i : ℚ) * γ) = v := by
      ext i
      rw [vecOfList_apply, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, hz i]
      push_cast
      ring
    refine ⟨List.ofFn fun i : Fin D => (z i : ℚ) * γ, ⟨⟨List.length_ofFn, fun q hq => ?_⟩, hθv ▸ hQ⟩, hθv⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    exact ⟨z i, rfl⟩

/-- Sums over grid points of `Q` are sums over the corresponding lists. -/
theorem finsum_grid_eq (F : Vec D → ℝ) (Q : Set (Vec D)) :
    ∑ᶠ v ∈ grid D (γ : ℝ) ∩ Q, F v =
      ∑ᶠ θ ∈ {θ : List ℚ | OnGrid D γ θ ∧ vecOfList D θ ∈ Q}, F (vecOfList D θ) := by
  rw [← image_vecOfList Q]
  exact finsum_mem_image (injOn_vecOfList.mono fun θ hθ => hθ.1.1)

theorem tsum_subtype_eq_finsum {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ) :
    ∑' x : s, f x = ∑ᶠ x ∈ s, f x := by
  have := hs.to_subtype
  rw [tsum_eq_finsum (Set.toFinite _), finsum_set_coe_eq_finsum_mem]

end Transport

/-! ### The instance -/

variable {n d m : ℕ} {ι : Type} [Fintype ι]
variable {P : Params d m} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d}

/-- The deficit as a function on `ℝ^m`. -/
def defScore (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) (θ : Vec m) : ℝ :=
  deficit P eqs X (WithLp.ofLp θ)

/-- The facts about the deficit instance used here: `n ≥ 4`, `κ ≥ 2`, `ν_c, ν_ρ ≥ 0`, `r > 0`,
RIP of order `2k` with constant `1/10`, `μ⋆` `k`-sparse, `L ≤ ‖μ⋆‖₁ + Δ`, the soundness bound `B`
(Volume.lean's `hsound`) and the `ℓ₁` bound (`hl1`). -/
structure DeficitFacts (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) (k : ℕ) (μs : Vec d) (Δ ξ ηc ρmax : ℝ) (B : ℝ → ℝ) : Prop where
  n_ge : 4 ≤ n
  kappa_ge : 2 ≤ P.kappa
  nuc_nonneg : 0 ≤ P.nuc
  nur_nonneg : 0 ≤ P.nur
  r_pos : 0 < P.r
  k_pos : 0 < k
  rip : IsRIP (2 * k) (1 / 10) (bpMap P.A)
  sparse : IsSparse k μs
  radius : P.L ≤ l1Norm μs + Δ
  sound : ∀ T : ℝ, 0 ≤ T → T ≤ n → ηc + T / n ≤ ρmax → ∀ E, Feasible P eqs X T E →
    sparseNorm k (WithLp.toLp 2 (meanT E) - μs) ≤ B T
  l1 : ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ E, Feasible P eqs X T E →
    l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + ξ

theorem rip_norm_le_two {k : ℕ} {A : Vec d →ₗ[ℝ] Vec m} (h : IsRIP (2 * k) (1 / 10) A) :
    ∀ x : Vec d, IsSparse k x → ‖A x‖ ≤ 2 * ‖x‖ := by
  intro x hx
  have := (h x (isSparse_mono (by omega) hx)).2
  have h2 : ‖A x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The sublevel sets of the deficit, cut to a ball, are convex (quasi-convexity, Lemma M). -/
theorem convex_ball_inter_sublevel (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) (ρ t : ℝ) :
    Convex ℝ (closedBall (0 : Vec m) ρ ∩ {θ | defScore P eqs X θ ≤ t}) := by
  refine (convex_closedBall _ _).inter ?_
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have e : WithLp.ofLp (a • θ₁ + (1 - a) • θ₂) =
      fun i => a * WithLp.ofLp θ₁ i + (1 - a) * WithLp.ofLp θ₂ i := by
    funext i
    simp
  show deficit P eqs X (WithLp.ofLp (a • θ₁ + (1 - a) • θ₂)) ≤ t
  rw [e]
  exact (deficit_quasiconvex (monoM (by omega)) hn hκ hnuc hnur _ _ ha (by linarith)).trans
    (max_le h₁ h₂)

/-! ### Volume ratios -/

/-- `log(V_t/V_3) ≤ log c` from `v ≤ V_3 ≤ V_t ≤ max(c, 0) v` and `v > 0`. -/
theorem log_ratio_le {Vt V3 v c : ℝ} (hv : 0 < v) (hV3 : v ≤ V3) (hVt : V3 ≤ Vt)
    (h : Vt ≤ max c 0 * v) : Real.log (Vt / V3) ≤ Real.log c := by
  have hV3p : 0 < V3 := hv.trans_le hV3
  have hq : 0 < Vt / V3 := div_pos (hV3p.trans_le hVt) hV3p
  have h1 : Vt / V3 ≤ max c 0 := by
    calc Vt / V3 ≤ Vt / v := div_le_div_of_nonneg_left (hV3p.trans_le hVt).le hv hV3
      _ ≤ max c 0 := by rw [div_le_iff₀ hv]; exact h
  have hc : 0 < c := by
    by_contra hc
    rw [max_eq_right (not_lt.1 hc)] at h1
    linarith
  rw [max_eq_left hc.le] at h1
  exact Real.log_le_log hq h1

/-- From `volume S ≤ ofReal a · volume K` with `volume K < ∞`, the real form. -/
theorem toReal_le_of_le_ofReal_mul {S K : Set (Vec m)} {a : ℝ} (hK : volume K ≠ ⊤)
    (h : volume S ≤ ENNReal.ofReal a * volume K) :
    (volume S).toReal ≤ max a 0 * (volume K).toReal := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at this

/-! ### Step 1: the sampler tail -/

section Tail

variable {k : ℕ} {μs : Vec d} {Δ ξ ηc ρmax : ℝ} {B : ℝ → ℝ}

/-- The upper radius `R_{t'} = r + ν_ρ t' + 6 B(t') + 2(Δ + ξ)/√k`. -/
def upRad (P : Params d m) (k : ℕ) (Δ ξ : ℝ) (B : ℝ → ℝ) (t' : ℝ) : ℝ :=
  P.r + P.nur * t' + 6 * B t' + 2 * (Δ + ξ) / Real.sqrt k

/-- **The sampler tail on `ℝ^m`.** A function `p` on `ℝ^m` with `p θ ≤ e^c e^{-εσ(θ)}/Z` on the
grid points of `Θ = B(0, ρ)` has mass `≤ e^c β` on `{σ > 6ηn}`, under the witness and the two-range
volume condition. -/
theorem sampler_tail_vec (H : DeficitFacts P eqs X k μs Δ ξ ηc ρmax B) {ρ ε η β : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη3 : 3 * η < 1) (hβ : 0 < β) (hβ1 : β < 1)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hT₀n : T₀ ≤ 3 * η * n) {E₀ : PseudoExpectation (DVar n d ι) 8}
    (hwit : Feasible P eqs X T₀ E₀)
    (hΘ : ‖bpMap P.A (WithLp.toLp 2 (meanT E₀))‖ + P.r ≤ ρ)
    (hm : 0 < m) {γ rIn : ℝ} (hγ : 0 < γ) (hγr : 2 * (m : ℝ) ^ 3 * γ ≤ rIn) (hrIn : rIn ≤ P.r)
    (G : ℝ → ℝ) (η₁ : ℝ)
    (hrad : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ η₁ → ∃ t' : ℝ, η' * n < t' ∧ t' ≤ n ∧
      ηc + t' / n ≤ ρmax ∧ upRad P k Δ ξ B t' ≤ G η' * P.r)
    (hEM1 : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ η₁ →
      8 * (m * Real.log (G η') + Real.log 4 + Real.log (1 / (β * (3 * η)))) / (ε * η') ≤ n)
    (hEM2 : ∀ η' : ℝ, η₁ < η' → η' ≤ 1 →
      8 * (m * Real.log (ρ / P.r) + Real.log 4 + Real.log (1 / (β * (3 * η)))) / (ε * η') ≤ n)
    (p : Vec m → ℝ) {c : ℝ}
    (hp : ∀ θ ∈ grid m γ ∩ closedBall (0 : Vec m) ρ, p θ ≤ Real.exp c *
      (Real.exp (-ε * defScore P eqs X θ) /
        ∑ᶠ θ' ∈ grid m γ ∩ closedBall (0 : Vec m) ρ, Real.exp (-ε * defScore P eqs X θ'))) :
    ∑ᶠ θ ∈ grid m γ ∩ closedBall (0 : Vec m) ρ ∩ {θ | ¬ defScore P eqs X θ ≤ 6 * η * n},
      p θ ≤ Real.exp c * β := by
  set Θ := closedBall (0 : Vec m) ρ with hΘdef
  set S : Vec m → ℝ := defScore P eqs X with hSdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := H.n_ge; omega)
  have hr := H.r_pos
  have hA := rip_norm_le_two H.rip
  set c₀ := bpMap P.A (WithLp.toLp 2 (meanT E₀)) with hc₀
  have hT₀n' : T₀ ≤ n := hT₀n.trans (by nlinarith)
  -- the witness ball lies in `Θ` and in the sublevel set at `T₀`
  have hcΘ : closedBall c₀ P.r ⊆ Θ := by
    intro θ hθ
    rw [mem_closedBall, dist_eq_norm] at hθ
    rw [hΘdef, mem_closedBall, dist_zero_right]
    calc ‖θ‖ = ‖(θ - c₀) + c₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖θ - c₀‖ + ‖c₀‖ := norm_add_le _ _
      _ ≤ ρ := by linarith
  have hcS : closedBall c₀ P.r ⊆ subl P eqs X T₀ :=
    closedBall_subset_subl H.nur_nonneg ⟨hT₀, hT₀n'⟩ hwit
  have hball : ball c₀ rIn ⊆ Θ ∩ {θ | S θ ≤ 3 * η * n} := by
    intro θ hθ
    have h1 : θ ∈ closedBall c₀ P.r := ball_subset_closedBall (ball_subset_ball hrIn hθ)
    refine ⟨hcΘ h1, ?_⟩
    have h2 : deficit P eqs X (WithLp.ofLp θ) ≤ T₀ := hcS h1
    show deficit P eqs X (WithLp.ofLp θ) ≤ 3 * η * n
    linarith
  have hconv : ∀ t, 3 * η * n ≤ t → t ≤ n → Convex ℝ (Θ ∩ {θ | S θ ≤ t}) := fun t _ _ =>
    convex_ball_inter_sublevel H.n_ge H.kappa_ge H.nuc_nonneg H.nur_nonneg ρ t
  -- volumes
  set v := volume (closedBall (0 : Vec m) P.r) with hv
  have hv0 : 0 < v.toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne
  have hfin : ∀ t, volume (Θ ∩ {θ | S θ ≤ t}) ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.inter_subset_left)
  have hmono : ∀ t t', t ≤ t' → sublevelVol Θ S t ≤ sublevelVol Θ S t' := fun t t' h =>
    ENNReal.toReal_mono (hfin t') (measure_mono (Set.inter_subset_inter_right _
      fun θ (hθ : S θ ≤ t) => (show S θ ≤ t' from hθ.trans h)))
  have hV3 : v.toReal ≤ sublevelVol Θ S (3 * η * n) := by
    have h1 : v ≤ volume (Θ ∩ subl P eqs X T₀) :=
      volume_closedBall_le_subl H.nur_nonneg ⟨hT₀, hT₀n'⟩ hwit hcΘ
    exact (ENNReal.toReal_mono (hfin T₀) h1).trans (hmono _ _ hT₀n)
  have hvol : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ 1 →
      8 * (Real.log (sublevelVol Θ S (η' * n) / sublevelVol Θ S (3 * η * n)) + Real.log 4 +
        Real.log (1 / (β * (3 * η)))) / (ε * η') ≤ n := by
    intro η' h3 h1
    have hη' : 0 < ε * η' := mul_pos hε (by linarith)
    have hVle : sublevelVol Θ S (3 * η * n) ≤ sublevelVol Θ S (η' * n) :=
      hmono _ _ (by nlinarith)
    by_cases hcase : η' ≤ η₁
    · obtain ⟨t', ht', ht'n, hρ', hR⟩ := hrad η' h3 hcase
      have hsub : Θ ∩ {θ | S θ ≤ η' * n} ⊆ closedBall (bpMap P.A μs) (G η' * P.r) :=
        Set.inter_subset_right.trans ((subl_subset_closedBall H.n_ge H.kappa_ge H.nuc_nonneg
          H.nur_nonneg H.k_pos hA H.sparse H.radius H.sound H.l1 ht' ht'n hρ').trans
          (closedBall_subset_closedBall hR))
      have h2 := toReal_le_of_le_ofReal_mul measure_closedBall_lt_top.ne
        (volume_le_ratio_of_subset hr hsub)
      rw [mul_div_cancel_right₀ _ hr.ne'] at h2
      have hlog := log_ratio_le hv0 hV3 hVle h2
      rw [Real.log_pow] at hlog
      refine le_trans ?_ (hEM1 η' h3 hcase)
      exact div_le_div_of_nonneg_right (by linarith) hη'.le
    · have h2 := toReal_le_of_le_ofReal_mul measure_closedBall_lt_top.ne
        (volume_le_ratio_of_subset (c := (0 : Vec m)) (R := ρ) hr
          (Set.inter_subset_left (s := Θ) (t := {θ | S θ ≤ η' * n})))
      have hlog := log_ratio_le hv0 hV3 hVle h2
      rw [Real.log_pow] at hlog
      refine le_trans ?_ (hEM2 η' (not_le.1 hcase) h1)
      exact div_le_div_of_nonneg_right (by linarith) hη'.le
  have h := grid_law_tail hm hγ hγr isBounded_closedBall (Nat.cast_nonneg n)
    (fun θ _ => (deficit_mem_Icc (P := P) (eqs := eqs) (X := X) (WithLp.ofLp θ)).2)
    hε (by positivity : 0 < 3 * η) hη3 hβ hβ1 hball hconv hvol p hp
  rwa [show 2 * (3 * η) * (n : ℝ) = 6 * η * n by ring] at h

/-- The sampler's law at one public input, in the shape of `HKMNScore.Concl`: support on the
grid points `γ ℤ^D ∩ B(0, ρ)` (as lists), and the upper envelope `e^c e^{-εS}/Z`. -/
structure SamplerEnv (D : ℕ) (γ : ℚ) (ρ ε c : ℝ) (S : Vec D → ℝ) (p : PMF (List ℚ)) : Prop where
  supp : ∀ θ ∈ p.support, OnGrid D γ θ ∧ vecOfList D θ ∈ closedBall (0 : Vec D) ρ
  env : ∀ θ : List ℚ, OnGrid D γ θ → vecOfList D θ ∈ closedBall (0 : Vec D) ρ →
    p θ ≤ ENNReal.ofReal (Real.exp c * Real.exp (-ε * S (vecOfList D θ)) /
      ∑' θ' : {θ' : List ℚ // OnGrid D γ θ' ∧ vecOfList D θ' ∈ closedBall (0 : Vec D) ρ},
        Real.exp (-ε * S (vecOfList D θ'.1)))

/-- **From `HKMNScore.Concl`**: its per-input clause gives `SamplerEnv` with `c = Cp ε`. -/
theorem samplerEnv_of_concl {Pp Rec : Type} (I : HKMNScore Pp Rec)
    (Smp : (Pp × List Rec) × List Bool → List ℚ) (coins : Pp × List Rec → ℕ) (γ₅ : Pp → ℚ)
    (Cp : ℝ) (p : Pp) (Y : List Rec)
    (hlaw : (∀ θ ∈ (HKMNScore.lawOf Smp coins (p, Y)).support,
        OnGrid (I.dim p) (γ₅ p) θ ∧ vecOfList (I.dim p) θ ∈ I.Theta p) ∧
      ∀ θ : List ℚ, OnGrid (I.dim p) (γ₅ p) θ → vecOfList (I.dim p) θ ∈ I.Theta p →
        ENNReal.ofReal (Real.exp (-(Cp * I.eps p)) * I.weight p Y θ /
            I.normalizer p Y (γ₅ p)) ≤ HKMNScore.lawOf Smp coins (p, Y) θ ∧
          HKMNScore.lawOf Smp coins (p, Y) θ ≤ ENNReal.ofReal (Real.exp (Cp * I.eps p) *
            I.weight p Y θ / I.normalizer p Y (γ₅ p))) :
    SamplerEnv (I.dim p) (γ₅ p) (I.rOut p) (I.eps p) (Cp * I.eps p) (I.score p Y)
      (HKMNScore.lawOf Smp coins (p, Y)) :=
  ⟨hlaw.1, fun θ h1 h2 => (hlaw.2 θ h1 h2).2⟩

/-- **Step 1, the sampler tail** (Fact 10.17 for the deficit on the grid): a law `p` with
`SamplerEnv` (factor `e^c`) has `p{θ | σ(θ) > 6ηn} ≤ e^c β`, under the witness `hwit` (with
`B(A Ẽ₀[μ̃], r) ⊆ Θ`), the grid condition `2 m³ γ ≤ r_in ≤ r` and the two-range volume
condition `hEM1`, `hEM2`. -/
theorem sampler_tail (H : DeficitFacts P eqs X k μs Δ ξ ηc ρmax B) {ρ ε η β : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη3 : 3 * η < 1) (hβ : 0 < β) (hβ1 : β < 1)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hT₀n : T₀ ≤ 3 * η * n) {E₀ : PseudoExpectation (DVar n d ι) 8}
    (hwit : Feasible P eqs X T₀ E₀)
    (hΘ : ‖bpMap P.A (WithLp.toLp 2 (meanT E₀))‖ + P.r ≤ ρ)
    (hm : 0 < m) {γ : ℚ} {rIn : ℝ} (hγ : 0 < γ) (hγr : 2 * (m : ℝ) ^ 3 * γ ≤ rIn)
    (hrIn : rIn ≤ P.r) (G : ℝ → ℝ) (η₁ : ℝ)
    (hrad : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ η₁ → ∃ t' : ℝ, η' * n < t' ∧ t' ≤ n ∧
      ηc + t' / n ≤ ρmax ∧ upRad P k Δ ξ B t' ≤ G η' * P.r)
    (hEM1 : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ η₁ →
      8 * (m * Real.log (G η') + Real.log 4 + Real.log (1 / (β * (3 * η)))) / (ε * η') ≤ n)
    (hEM2 : ∀ η' : ℝ, η₁ < η' → η' ≤ 1 →
      8 * (m * Real.log (ρ / P.r) + Real.log 4 + Real.log (1 / (β * (3 * η)))) / (ε * η') ≤ n)
    {p : PMF (List ℚ)} {c : ℝ} (hp : SamplerEnv m γ ρ ε c (defScore P eqs X) p) :
    p.toOuterMeasure {θ | ¬ defScore P eqs X (vecOfList m θ) ≤ 6 * η * n} ≤
      ENNReal.ofReal (Real.exp c * β) := by
  classical
  set Θ := closedBall (0 : Vec m) ρ with hΘdef
  set S : Vec m → ℝ := defScore P eqs X with hSdef
  set GLs : Set (List ℚ) := {θ | OnGrid m γ θ ∧ vecOfList m θ ∈ Θ} with hGLs
  set Bad : Set (List ℚ) := {θ | ¬ S (vecOfList m θ) ≤ 6 * η * n} with hBad
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
  -- finiteness of the grid points of `Θ`
  have hΘne : ball (bpMap P.A (WithLp.toLp 2 (meanT E₀))) rIn ⊆ Θ := by
    intro θ hθ
    rw [mem_ball, dist_eq_norm] at hθ
    rw [hΘdef, mem_closedBall, dist_zero_right]
    calc ‖θ‖ = ‖(θ - bpMap P.A (WithLp.toLp 2 (meanT E₀))) +
          bpMap P.A (WithLp.toLp 2 (meanT E₀))‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ ρ := by linarith
  have hgridfin : (grid m (γ : ℝ) ∩ Θ).Finite :=
    (grid_count hm (convex_closedBall _ _) isBounded_closedBall hγ' hΘne hγr).1
  have hGLsfin : GLs.Finite := by
    refine Set.Finite.of_finite_image ?_ (injOn_vecOfList.mono fun θ hθ => hθ.1.1)
    rw [hGLs, image_vecOfList]
    exact hgridfin
  have hFin : (GLs ∩ Bad).Finite := hGLsfin.subset Set.inter_subset_left
  -- the normalizers agree
  set Zv := ∑ᶠ v ∈ grid m (γ : ℝ) ∩ Θ, Real.exp (-ε * S v) with hZv
  have hZ : ∑' θ' : {θ' : List ℚ // OnGrid m γ θ' ∧ vecOfList m θ' ∈ Θ},
      Real.exp (-ε * S (vecOfList m θ'.1)) = Zv := by
    rw [hZv, finsum_grid_eq]
    exact tsum_subtype_eq_finsum (s := GLs) hGLsfin (fun θ => Real.exp (-ε * S (vecOfList m θ)))
  have hZv0 : 0 ≤ Zv := by
    rw [hZv, finsum_mem_eq_finite_toFinset_sum _ hgridfin]
    exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  set F : Vec m → ℝ := fun v => Real.exp c * (Real.exp (-ε * S v) / Zv) with hF
  -- reduce to a finite sum
  have h1 : p.toOuterMeasure Bad ≤ p.toOuterMeasure ↑hFin.toFinset := by
    refine p.toOuterMeasure_mono fun θ hθ => ?_
    rw [Set.Finite.coe_toFinset]
    exact ⟨hp.supp θ hθ.2, hθ.1⟩
  rw [p.toOuterMeasure_apply_finset] at h1
  have h2 : ∑ θ ∈ hFin.toFinset, p θ ≤ ENNReal.ofReal (∑ θ ∈ hFin.toFinset, F (vecOfList m θ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun θ _ =>
      mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hZv0)]
    refine Finset.sum_le_sum fun θ hθ => ?_
    rw [Set.Finite.mem_toFinset] at hθ
    refine (hp.env θ hθ.1.1 hθ.1.2).trans (le_of_eq ?_)
    rw [hZ, mul_div_assoc]
  have h3 : ∑ θ ∈ hFin.toFinset, F (vecOfList m θ) =
      ∑ᶠ v ∈ grid m (γ : ℝ) ∩ Θ ∩ {v | ¬ S v ≤ 6 * η * n}, F v := by
    have hset : GLs ∩ Bad =
        {θ | OnGrid m γ θ ∧ vecOfList m θ ∈ Θ ∩ {v | ¬ S v ≤ 6 * η * n}} := by
      ext θ
      simp only [hGLs, hBad, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [← finsum_mem_eq_finite_toFinset_sum _ hFin, Set.inter_assoc, finsum_grid_eq, hset]
  have h4 := sampler_tail_vec H hε hη hη3 hβ hβ1 hT₀ hT₀n hwit hΘ hm hγ' hγr hrIn G η₁ hrad hEM1
    hEM2 F (c := c) (fun θ _ => le_rfl)
  rw [← h3] at h4
  exact h1.trans (h2.trans (ENNReal.ofReal_le_ofReal h4))

/-- **Step 1 in M1's form** (`hEM1`, `hEM2` of `SparseMean.utility_fixed`, with `log 4` added):
`r = δ₀`, `Θ = B(0, 3R)`, and the upper radius `R_{t'} ≤ (9η'/η) δ₀` on the first range. -/
theorem sampler_tail_M1 (H : DeficitFacts P eqs X k μs Δ ξ ηc ρmax B) {R δ₀ ε η β : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη3 : 3 * η < 1) (hβ : 0 < β) (hβ1 : β < 1) (hr : P.r = δ₀)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hT₀n : T₀ ≤ 3 * η * n) {E₀ : PseudoExpectation (DVar n d ι) 8}
    (hwit : Feasible P eqs X T₀ E₀)
    (hΘ : ‖bpMap P.A (WithLp.toLp 2 (meanT E₀))‖ + δ₀ ≤ 3 * R)
    (hm : 0 < m) {γ : ℚ} {rIn : ℝ} (hγ : 0 < γ) (hγr : 2 * (m : ℝ) ^ 3 * γ ≤ rIn)
    (hrIn : rIn ≤ δ₀) (η₁ : ℝ)
    (hrad : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ η₁ → ∃ t' : ℝ, η' * n < t' ∧ t' ≤ n ∧
      ηc + t' / n ≤ ρmax ∧ upRad P k Δ ξ B t' ≤ 9 * η' / η * δ₀)
    (hEM1 : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ η₁ →
      8 * (m * Real.log (9 * η' / η) + Real.log 4 + Real.log (1 / (β * (3 * η)))) /
        (ε * η') ≤ n)
    (hEM2 : ∀ η' : ℝ, η₁ < η' → η' ≤ 1 →
      8 * (m * Real.log (3 * R / δ₀) + Real.log 4 + Real.log (1 / (β * (3 * η)))) /
        (ε * η') ≤ n)
    {p : PMF (List ℚ)} {c : ℝ} (hp : SamplerEnv m γ (3 * R) ε c (defScore P eqs X) p) :
    p.toOuterMeasure {θ | ¬ defScore P eqs X (vecOfList m θ) ≤ 6 * η * n} ≤
      ENNReal.ofReal (Real.exp c * β) := by
  subst hr
  exact sampler_tail H hε hη hη3 hβ hβ1 hT₀ hT₀n hwit hΘ hm hγ hγr hrIn
    (fun η' => 9 * η' / η) η₁ hrad hEM1 hEM2 hp

/-- **The witness from a good radius.** If `profile ≤ 5ηn/2` (so the program is feasible at
`3ηn`), soundness applies at `3ηn` (`ηc + 3η ≤ ρmax`, `3η ≤ 1`), and
`2‖μ⋆‖ + 6 B(3ηn) + 2(Δ + ξ)/√k + r ≤ ρ`, then some `Ẽ₀` is feasible at `3ηn` with
`‖A Ẽ₀[μ̃]‖ + r ≤ ρ`. -/
theorem witness_of_profile (H : DeficitFacts P eqs X k μs Δ ξ ηc ρmax B) {ρ η : ℝ}
    (hη : 0 < η) (hη3 : 3 * η ≤ 1) (hρm : ηc + 3 * η ≤ ρmax)
    (hprof : SparseMean.Deficit.profile P eqs X ≤ 5 / 2 * η * n)
    (hρ : 2 * ‖μs‖ + 6 * B (3 * η * n) + 2 * (Δ + ξ) / Real.sqrt k + P.r ≤ ρ) :
    ∃ E₀ : PseudoExpectation (DVar n d ι) 8, Feasible P eqs X (3 * η * n) E₀ ∧
      ‖bpMap P.A (WithLp.toLp 2 (meanT E₀))‖ + P.r ≤ ρ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := H.n_ge; omega)
  have hup : ∀ T T', CertNP P eqs X T → T ≤ T' → T' ≤ (n : ℝ) → CertNP P eqs X T' :=
    fun _ _ hc hle _ => certNP_mono (monoM (by have := H.n_ge; omega)) H.n_ge H.kappa_ge
      H.nuc_nonneg hc hle
  have hlt : SparseMean.Deficit.profile P eqs X < 3 * η * n := by nlinarith
  rw [profile_eq_thr] at hlt
  obtain ⟨E₀, hE₀⟩ := of_thr_lt hup hlt (by nlinarith)
  refine ⟨E₀, hE₀, ?_⟩
  have hT0 : (0 : ℝ) ≤ 3 * η * n := by positivity
  have hTn : 3 * η * (n : ℝ) ≤ n := by nlinarith
  have hs := H.sound _ hT0 hTn (by rw [mul_div_assoc, div_self hnR.ne', mul_one]; exact hρm)
    E₀ hE₀
  have hl := H.l1 _ hT0 hTn E₀ hE₀
  have hA := rip_norm_le_two H.rip
  have hsk := sketch_bound H.k_pos (bpMap P.A) hA H.sparse (z := WithLp.toLp 2 (meanT E₀))
    (Δ := Δ + ξ) (by linarith [H.radius])
  have hμ := hA μs H.sparse
  calc ‖bpMap P.A (WithLp.toLp 2 (meanT E₀))‖ + P.r
      = ‖(bpMap P.A (WithLp.toLp 2 (meanT E₀)) - bpMap P.A μs) + bpMap P.A μs‖ + P.r := by
        rw [sub_add_cancel]
    _ ≤ ‖bpMap P.A (WithLp.toLp 2 (meanT E₀)) - bpMap P.A μs‖ + ‖bpMap P.A μs‖ + P.r := by
        linarith [norm_add_le (bpMap P.A (WithLp.toLp 2 (meanT E₀)) - bpMap P.A μs)
          (bpMap P.A μs)]
    _ ≤ ρ := by linarith

end Tail

/-! ### Step 2: accuracy of `θ` -/

section Accuracy

variable {k : ℕ} {μs : Vec d} {Δ ξ ηc ρmax : ℝ} {B : ℝ → ℝ}

/-- **Accuracy of the sketch.** `σ(θ) ≤ t < t' ≤ n` with `ηc + t'/n ≤ ρmax` gives
`‖θ - A μ⋆‖ ≤ r + ν_ρ t' + 6 B(t') + 2(Δ + ξ)/√k`. -/
theorem norm_sub_le_of_deficit (H : DeficitFacts P eqs X k μs Δ ξ ηc ρmax B) {θ : Vec m}
    {t t' : ℝ} (hθ : defScore P eqs X θ ≤ t) (htt : t < t') (ht'n : t' ≤ n)
    (hρ : ηc + t' / n ≤ ρmax) : ‖θ - bpMap P.A μs‖ ≤ upRad P k Δ ξ B t' := by
  have h : θ ∈ closedBall (bpMap P.A μs) (upRad P k Δ ξ B t') :=
    subl_subset_closedBall H.n_ge H.kappa_ge H.nuc_nonneg H.nur_nonneg H.k_pos
      (rip_norm_le_two H.rip) H.sparse H.radius H.sound H.l1 htt ht'n hρ hθ
  rwa [mem_closedBall, dist_eq_norm] at h

/-- With `r = δ₀` and `Δ = 4√k δ₀`: `R_{t'} = 9δ₀ + ν_ρ t' + 6 B(t') + 2ξ/√k`. -/
theorem radius_eq_of_delta (hk : 0 < k) {δ₀ : ℝ} (hr : P.r = δ₀) (t' : ℝ) :
    upRad P k (4 * Real.sqrt k * δ₀) ξ B t' =
      9 * δ₀ + P.nur * t' + 6 * B t' + 2 * ξ / Real.sqrt k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [upRad, hr]
  field_simp
  ring

end Accuracy

/-! ### Step 3: decoding -/

/-- **Decoding.** If `‖θ - A μ⋆‖ ≤ E`, `μ⋆` is `k`-sparse with `‖μ⋆‖₁ ≤ L_b` and
`∑ⱼ (μ⋆ⱼ² + |μ⋆ⱼ|²) ≤ B_b`, and the solver's answer `ans` (accuracies `a, γ_s`) on `bpSys` decodes
to `z` (`z = bpDecode F` whenever `ans = some F`), then under the tiny-error conditions of
`decode_error` and `6(E + 2ξ_d) ≤ α`, `‖z - μ⋆‖ ≤ α`. -/
theorem decode_close {k : ℕ} (hk : 0 < k) {A : Fin m → Fin d → ℝ}
    (hRIP : IsRIP (2 * k) (1 / 10) (bpMap A)) {μs : Vec d} (hμ : IsSparse k μs) {θ : Vec m}
    {E Lb Bb a γs ξd α : ℝ} (hθ : ‖θ - bpMap A μs‖ ≤ E) (hl1 : l1Norm μs ≤ Lb)
    (hball : ∑ j, (μs j ^ 2 + |μs j| ^ 2) ≤ Bb) (ha : 0 ≤ a) (hγs : 0 ≤ γs)
    (hξfit : E ^ 2 + (a + γs) * coeffNorm (bpFit A (WithLp.ofLp θ) E) ≤ (E + ξd) ^ 2)
    (hξl1 : (a + γs) * bpSlack d + γs ≤ ξd) (hα : 6 * (E + 2 * ξd) ≤ α)
    {ans : Option (PseudoExpectation (BVar d) 2)}
    (hans : SolverAnswerDeg 2 (bpSys A (WithLp.ofLp θ) E Lb Bb) a γs bpObj ans) {z : Vec d}
    (hz : ∀ F, ans = some F → z = bpDecode F) : ‖z - μs‖ ≤ α := by
  have hfit : ‖bpMap A μs - WithLp.toLp 2 (WithLp.ofLp θ)‖ ≤ E := by
    rw [WithLp.toLp_ofLp, norm_sub_rev]; exact hθ
  obtain ⟨F, rfl⟩ := Option.isSome_iff_exists.1 (solverAnswer_isSome ha hfit hl1 hball hans)
  rw [hz F rfl]
  exact (decode_error hk ha hγs hRIP hμ hfit hl1 hball hξfit hξl1 hans).trans hα

/-- The arithmetic condition with `E = 10 δ̄₀`: `ξ_d ≤ δ̄₀` and `72 δ̄₀ ≤ α` give
`6(10 δ̄₀ + 2ξ_d) ≤ α`. -/
theorem six_mul_le_of {δ ξd α : ℝ} (hξ : ξd ≤ δ) (h72 : 72 * δ ≤ α) :
    6 * (10 * δ + 2 * ξd) ≤ α := by
  linarith

/-! ### Step 4: combined -/

section Combined

variable {k : ℕ} {μs : Vec d} {Δ ξ ηc ρmax : ℝ} {B : ℝ → ℝ}

/-- **Sampler and decoding together.** Under the hypotheses of `sampler_tail`, an accuracy radius
`R_{t₁} ≤ E` at some `t₁ ∈ (6ηn, n]`, and a decoder `dec` that on every grid point `θ` of `Θ`
returns the decoding of a solver answer on `bpSys A θ E L_b B_b` (with the tiny-error
conditions of `decode_error`), the decoded output misses `‖· - μ⋆‖ ≤ α` with probability at most
`e^c β`. -/
theorem sampler_decode_utility (H : DeficitFacts P eqs X k μs Δ ξ ηc ρmax B) {ρ ε η β : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη3 : 3 * η < 1) (hβ : 0 < β) (hβ1 : β < 1)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hT₀n : T₀ ≤ 3 * η * n) {E₀ : PseudoExpectation (DVar n d ι) 8}
    (hwit : Feasible P eqs X T₀ E₀)
    (hΘ : ‖bpMap P.A (WithLp.toLp 2 (meanT E₀))‖ + P.r ≤ ρ)
    (hm : 0 < m) {γ : ℚ} {rIn : ℝ} (hγ : 0 < γ) (hγr : 2 * (m : ℝ) ^ 3 * γ ≤ rIn)
    (hrIn : rIn ≤ P.r) (G : ℝ → ℝ) (η₁ : ℝ)
    (hrad : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ η₁ → ∃ t' : ℝ, η' * n < t' ∧ t' ≤ n ∧
      ηc + t' / n ≤ ρmax ∧ upRad P k Δ ξ B t' ≤ G η' * P.r)
    (hEM1 : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ η₁ →
      8 * (m * Real.log (G η') + Real.log 4 + Real.log (1 / (β * (3 * η)))) / (ε * η') ≤ n)
    (hEM2 : ∀ η' : ℝ, η₁ < η' → η' ≤ 1 →
      8 * (m * Real.log (ρ / P.r) + Real.log 4 + Real.log (1 / (β * (3 * η)))) / (ε * η') ≤ n)
    {p : PMF (List ℚ)} {c : ℝ} (hp : SamplerEnv m γ ρ ε c (defScore P eqs X) p)
    {E Lb Bb a γs ξd α : ℝ}
    (hacc : ∃ t₁ : ℝ, 6 * η * n < t₁ ∧ t₁ ≤ n ∧ ηc + t₁ / n ≤ ρmax ∧ upRad P k Δ ξ B t₁ ≤ E)
    (hl1 : l1Norm μs ≤ Lb) (hball : ∑ j, (μs j ^ 2 + |μs j| ^ 2) ≤ Bb) (ha : 0 ≤ a)
    (hγs : 0 ≤ γs)
    (hξfit : ∀ θ : List ℚ, OnGrid m γ θ → vecOfList m θ ∈ closedBall (0 : Vec m) ρ →
      E ^ 2 + (a + γs) * coeffNorm (bpFit P.A (WithLp.ofLp (vecOfList m θ)) E) ≤ (E + ξd) ^ 2)
    (hξl1 : (a + γs) * bpSlack d + γs ≤ ξd) (hα : 6 * (E + 2 * ξd) ≤ α)
    (dec : List ℚ → Vec d)
    (hdec : ∀ θ : List ℚ, OnGrid m γ θ → vecOfList m θ ∈ closedBall (0 : Vec m) ρ →
      ∃ ans : Option (PseudoExpectation (BVar d) 2),
        SolverAnswerDeg 2 (bpSys P.A (WithLp.ofLp (vecOfList m θ)) E Lb Bb) a γs bpObj ans ∧
        ∀ F, ans = some F → dec θ = bpDecode F) :
    p.toOuterMeasure {θ | ¬ ‖dec θ - μs‖ ≤ α} ≤ ENNReal.ofReal (Real.exp c * β) := by
  obtain ⟨t₁, ht₁, ht₁n, hρ₁, hE⟩ := hacc
  refine le_trans (p.toOuterMeasure_mono fun θ hθ => ?_)
    (sampler_tail H hε hη hη3 hβ hβ1 hT₀ hT₀n hwit hΘ hm hγ hγr hrIn G η₁ hrad hEM1 hEM2 hp)
  obtain ⟨hg, hΘθ⟩ := hp.supp θ hθ.2
  intro hlow
  obtain ⟨ans, hans, hz⟩ := hdec θ hg hΘθ
  have hθE := (norm_sub_le_of_deficit H hlow ht₁ ht₁n hρ₁).trans hE
  exact hθ.1 (decode_close H.k_pos H.rip H.sparse hθE hl1 hball ha hγs (hξfit θ hg hΘθ) hξl1 hα
    hans hz)

end Combined

end SparseMean.Assembly
