import SparseMean.Deficit.Instances
import SparseMean.Deficit.FirstMoment
import SparseMean.Deficit.Witness
import SparseMean.Deficit.Decode
import SparseMean.Score

/-!
# Volume growth for the deficit (Lemma 10.18, `lem:sparse-volume`)

`SparseMean/Bit/DEFICIT.md` §5.4 and `numerical_implementation.tex` (lines 259–265, 396–414):
the deficit version of M1's `volume_lemma` (`SparseMean/Score.lean`). The sketch matrix is the
linear map `bpMap P.A = matMap P.A`, and sketches `θ` live in `Vec m`; the deficit is evaluated at
`WithLp.ofLp θ`.

Soundness and the `ℓ₁` bound of feasible pseudoexpectations are hypotheses here (`hsound`,
`hl1`); they are discharged from `SparseMean/Deficit/ApproxSound.lean` and
`FirstMoment.mean_l1_le`.

* `subl_subset_closedBall`: **upper inclusion**, `{σ ≤ t} ⊆ B(A μ⋆, r + ν_ρ t' + 6 B(t') +
  2(Δ + ξ)/√k)` for every `t' ∈ (t, n]` with `η + t'/n ≤ ρmax`.
* `subl_subset_closedBall_of_cont`: the same at `t' = t`, when `B` is right-continuous at `t`.
* `closedBall_subset_subl`: **lower inclusion**, `B(A Ẽ₀[μ̃], r) ⊆ {σ ≤ T₀}` for `Ẽ₀` feasible
  at `T₀ ∈ [0, n]`; `closedBall_subset_subl_ofPoint` for the witness point, centered at `A μ⋆`.
* `volume_closedBall_le_subl`, `volume_subl_le`, `volume_subl_le_ratio`, `volume_lemma_deficit`:
  the volume consequences.
-/

open MeasureTheory Filter Topology MvPolynomial SoS
open scoped BigOperators ENNReal

noncomputable section

namespace SparseMean.Deficit

variable {n d m : ℕ} {ι : Type} [Fintype ι]
variable {P : Params d m} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d}

/-- The sublevel set `{θ ∈ ℝ^m : σ_{X,L}(θ) ≤ t}`. -/
def subl (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) (t : ℝ) : Set (Vec m) :=
  {θ | deficit P eqs X (WithLp.ofLp θ) ≤ t}

omit [Fintype ι] in
/-- `proxDist` is the Euclidean distance `‖A Ẽ[μ̃] - θ‖₂`. -/
theorem proxDist_eq_norm_sub (P : Params d m) {ℓ : ℕ} (E : PseudoExpectation (DVar n d ι) ℓ)
    (θ : Vec m) :
    proxDist P E (WithLp.ofLp θ) = ‖bpMap P.A (WithLp.toLp 2 (meanT E)) - θ‖ := by
  rw [proxDist_eq_norm]
  congr 1

/-! ### Upper inclusion -/

/-- **Upper inclusion.** Every `θ` with `σ(θ) ≤ t` lies within
`r + ν_ρ t' + 6 B(t') + 2(Δ + ξ)/√k` of `A μ⋆`, for every `t' ∈ (t, n]` with `η + t'/n ≤ ρmax`. -/
theorem subl_subset_closedBall (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) {k : ℕ} (hk : 0 < k)
    (hA : ∀ x : Vec d, IsSparse k x → ‖bpMap P.A x‖ ≤ 2 * ‖x‖) {μs : Vec d} (hμ : IsSparse k μs)
    {Δ ξ η ρmax : ℝ} {B : ℝ → ℝ} (hLΔ : P.L ≤ l1Norm μs + Δ)
    (hsound : ∀ T : ℝ, 0 ≤ T → T ≤ n → η + T / n ≤ ρmax → ∀ E, Feasible P eqs X T E →
      sparseNorm k (WithLp.toLp 2 (meanT E) - μs) ≤ B T)
    (hl1 : ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ E, Feasible P eqs X T E →
      l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + ξ)
    {t t' : ℝ} (htt : t < t') (ht'n : t' ≤ n) (hρ : η + t' / n ≤ ρmax) :
    subl P eqs X t ⊆ Metric.closedBall (bpMap P.A μs)
      (P.r + P.nur * t' + 6 * B t' + 2 * (Δ + ξ) / Real.sqrt k) := by
  intro θ hθ
  have hlt : deficit P eqs X (WithLp.ofLp θ) < t' := lt_of_le_of_lt hθ htt
  obtain ⟨E, hE, hprox⟩ := cert_of_deficit_lt (monoM (by omega)) hn hκ hnuc hnur hlt ht'n
  have ht'0 : 0 ≤ t' :=
    le_trans (deficit_mem_Icc (P := P) (eqs := eqs) (X := X) (WithLp.ofLp θ)).1 hlt.le
  have h1 := hsound t' ht'0 ht'n hρ E hE
  have h2 := hl1 t' ht'0 ht'n E hE
  have h3 := sketch_bound hk (bpMap P.A) hA hμ (z := WithLp.toLp 2 (meanT E)) (Δ := Δ + ξ)
    (by linarith)
  rw [proxDist_eq_norm_sub] at hprox
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h4 := norm_sub_le_norm_sub_add_norm_sub θ (bpMap P.A (WithLp.toLp 2 (meanT E)))
    (bpMap P.A μs)
  rw [norm_sub_rev θ (bpMap P.A (WithLp.toLp 2 (meanT E)))] at h4
  linarith

/-- **Upper inclusion at `t' = t`**, when `B` is right-continuous at `t`, `t < n` and
`η + t/n < ρmax`. -/
theorem subl_subset_closedBall_of_cont (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) {k : ℕ} (hk : 0 < k)
    (hA : ∀ x : Vec d, IsSparse k x → ‖bpMap P.A x‖ ≤ 2 * ‖x‖) {μs : Vec d} (hμ : IsSparse k μs)
    {Δ ξ η ρmax : ℝ} {B : ℝ → ℝ} (hLΔ : P.L ≤ l1Norm μs + Δ)
    (hsound : ∀ T : ℝ, 0 ≤ T → T ≤ n → η + T / n ≤ ρmax → ∀ E, Feasible P eqs X T E →
      sparseNorm k (WithLp.toLp 2 (meanT E) - μs) ≤ B T)
    (hl1 : ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ E, Feasible P eqs X T E →
      l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + ξ)
    {t : ℝ} (htn : t < n) (hρ : η + t / n < ρmax) (hBc : ContinuousWithinAt B (Set.Ioi t) t) :
    subl P eqs X t ⊆ Metric.closedBall (bpMap P.A μs)
      (P.r + P.nur * t + 6 * B t + 2 * (Δ + ξ) / Real.sqrt k) := by
  intro θ hθ
  set g : ℝ → ℝ := fun s => P.r + P.nur * s + 6 * B s + 2 * (Δ + ξ) / Real.sqrt k with hg
  have hgc : ContinuousWithinAt g (Set.Ioi t) t :=
    ((continuousWithinAt_const.add (continuousWithinAt_const.mul continuousWithinAt_id)).add
      (continuousWithinAt_const.mul hBc)).add continuousWithinAt_const
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : t < min (n : ℝ) (n * (ρmax - η)) := by
    refine lt_min htn ?_
    have : t / n < ρmax - η := by linarith
    rwa [div_lt_iff₀ hnR, mul_comm] at this
  have hev : ∀ᶠ s in 𝓝[>] t, dist θ (bpMap P.A μs) ≤ g s := by
    filter_upwards [Ioo_mem_nhdsGT hu] with s hs
    have hsn : s ≤ n := hs.2.le.trans (min_le_left _ _)
    have hsρ : η + s / n ≤ ρmax := by
      have h1 : s ≤ n * (ρmax - η) := hs.2.le.trans (min_le_right _ _)
      have h2 : s / n ≤ ρmax - η := by rw [div_le_iff₀ hnR]; linarith
      linarith
    exact subl_subset_closedBall hn hκ hnuc hnur hk hA hμ hLΔ hsound hl1 hs.1 hsn hsρ hθ
  exact ge_of_tendsto hgc hev

/-! ### Lower inclusion -/

/-- **Lower inclusion.** If `Ẽ₀` is feasible at `T₀ ∈ [0, n]`, then every `θ` within `r` of
`A Ẽ₀[μ̃]` has `σ(θ) ≤ T₀`. -/
theorem closedBall_subset_subl (hnur : 0 ≤ P.nur) {T₀ : ℝ} (hT : T₀ ∈ Set.Icc (0 : ℝ) n)
    {E₀ : PseudoExpectation (DVar n d ι) 8} (hE : Feasible P eqs X T₀ E₀) :
    Metric.closedBall (bpMap P.A (WithLp.toLp 2 (meanT E₀))) P.r ⊆ subl P eqs X T₀ := by
  intro θ hθ
  refine deficit_le_of_cert hT ⟨E₀, hE, ?_⟩
  rw [proxDist_eq_norm_sub]
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hθ
  nlinarith [mul_nonneg hnur hT.1]

/-- The lower inclusion for the witness point of `Witness.lean`: centered at `A μ⋆`. -/
theorem closedBall_subset_subl_ofPoint {Xs : Fin n → Vec d} {μs : Vec d} (aux : ι → ℝ)
    {T₀ : ℝ} (hT : T₀ ∈ Set.Icc (0 : ℝ) n) (H : WitHyp Xs X μs P T₀)
    (heqs : ∀ e ∈ eqs, eval (yAssign Xs aux) e = 0)
    (hball : ∑ v, witPt Xs X μs aux P.k v ^ 2 ≤ P.ball) (hnuc : 0 ≤ P.nuc) (hnur : 0 ≤ P.nur) :
    Metric.closedBall (bpMap P.A μs) P.r ⊆ subl P eqs X T₀ := by
  have h := closedBall_subset_subl hnur hT (feasible_ofPoint aux H heqs hball hnuc)
  have e : (WithLp.toLp 2 (meanT (PseudoExpectation.ofPoint 8 (witPt Xs X μs aux P.k))) :
      Vec d) = μs := by
    ext j
    exact meanT_ofPoint (Xs := Xs) (X := X) (μs := μs) aux P.k j
  rwa [e] at h

/-! ### Volumes -/

/-- A set inside `B(c, R)` has volume at most `(R/r)^m vol(r B_m)`, for `r > 0`. -/
theorem volume_le_ratio_of_subset {S : Set (Vec m)} {c : Vec m} {R r : ℝ} (hr : 0 < r)
    (hS : S ⊆ Metric.closedBall c R) :
    volume S ≤ ENNReal.ofReal ((R / r) ^ m) * volume (Metric.closedBall (0 : Vec m) r) := by
  by_cases hR : 0 ≤ R
  · calc volume S ≤ volume (Metric.closedBall c R) := measure_mono hS
      _ = volume (Metric.closedBall c (R / r * r)) := by rw [div_mul_cancel₀ R hr.ne']
      _ = _ := volume_closedBall_scale c hr.le (div_nonneg hR hr.le)
  · rw [Metric.closedBall_eq_empty.2 (not_le.1 hR), Set.subset_empty_iff] at hS
    rw [hS, measure_empty]
    exact zero_le

/-- **Lower volume bound**: `vol(r B_m) ≤ vol{θ ∈ Θ : σ(θ) ≤ T₀}` when `Ẽ₀` is feasible at `T₀`
and `B(A Ẽ₀[μ̃], r) ⊆ Θ`. -/
theorem volume_closedBall_le_subl (hnur : 0 ≤ P.nur) {T₀ : ℝ} (hT : T₀ ∈ Set.Icc (0 : ℝ) n)
    {E₀ : PseudoExpectation (DVar n d ι) 8} (hE : Feasible P eqs X T₀ E₀) {Θ : Set (Vec m)}
    (hΘ : Metric.closedBall (bpMap P.A (WithLp.toLp 2 (meanT E₀))) P.r ⊆ Θ) :
    volume (Metric.closedBall (0 : Vec m) P.r) ≤ volume (Θ ∩ subl P eqs X T₀) := by
  rw [← Measure.addHaar_closedBall_center volume (bpMap P.A (WithLp.toLp 2 (meanT E₀))) P.r]
  exact measure_mono (Set.subset_inter hΘ (closedBall_subset_subl hnur hT hE))

/-- **Upper volume bound**: `vol{θ ∈ Θ : σ(θ) ≤ t} ≤ vol(R_{t'} B_m)` with
`R_{t'} = r + ν_ρ t' + 6 B(t') + 2(Δ + ξ)/√k`. -/
theorem volume_subl_le (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) {k : ℕ} (hk : 0 < k)
    (hA : ∀ x : Vec d, IsSparse k x → ‖bpMap P.A x‖ ≤ 2 * ‖x‖) {μs : Vec d} (hμ : IsSparse k μs)
    {Δ ξ η ρmax : ℝ} {B : ℝ → ℝ} (hLΔ : P.L ≤ l1Norm μs + Δ)
    (hsound : ∀ T : ℝ, 0 ≤ T → T ≤ n → η + T / n ≤ ρmax → ∀ E, Feasible P eqs X T E →
      sparseNorm k (WithLp.toLp 2 (meanT E) - μs) ≤ B T)
    (hl1 : ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ E, Feasible P eqs X T E →
      l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + ξ)
    {t t' : ℝ} (htt : t < t') (ht'n : t' ≤ n) (hρ : η + t' / n ≤ ρmax) (Θ : Set (Vec m)) :
    volume (Θ ∩ subl P eqs X t) ≤ volume (Metric.closedBall (0 : Vec m)
      (P.r + P.nur * t' + 6 * B t' + 2 * (Δ + ξ) / Real.sqrt k)) := by
  rw [← Measure.addHaar_closedBall_center volume (bpMap P.A μs)]
  exact measure_mono (Set.inter_subset_right.trans
    (subl_subset_closedBall hn hκ hnuc hnur hk hA hμ hLΔ hsound hl1 htt ht'n hρ))

/-- **Upper volume bound, ratio form**:
`vol{θ ∈ Θ : σ(θ) ≤ t} ≤ (R_{t'}/r)^m vol(r B_m)` for `r > 0`. -/
theorem volume_subl_le_ratio (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) (hr : 0 < P.r) {k : ℕ} (hk : 0 < k)
    (hA : ∀ x : Vec d, IsSparse k x → ‖bpMap P.A x‖ ≤ 2 * ‖x‖) {μs : Vec d} (hμ : IsSparse k μs)
    {Δ ξ η ρmax : ℝ} {B : ℝ → ℝ} (hLΔ : P.L ≤ l1Norm μs + Δ)
    (hsound : ∀ T : ℝ, 0 ≤ T → T ≤ n → η + T / n ≤ ρmax → ∀ E, Feasible P eqs X T E →
      sparseNorm k (WithLp.toLp 2 (meanT E) - μs) ≤ B T)
    (hl1 : ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ E, Feasible P eqs X T E →
      l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + ξ)
    {t t' : ℝ} (htt : t < t') (ht'n : t' ≤ n) (hρ : η + t' / n ≤ ρmax) (Θ : Set (Vec m)) :
    volume (Θ ∩ subl P eqs X t) ≤
      ENNReal.ofReal (((P.r + P.nur * t' + 6 * B t' + 2 * (Δ + ξ) / Real.sqrt k) / P.r) ^ m) *
        volume (Metric.closedBall (0 : Vec m) P.r) :=
  volume_le_ratio_of_subset hr (Set.inter_subset_right.trans
    (subl_subset_closedBall hn hκ hnuc hnur hk hA hμ hLΔ hsound hl1 htt ht'n hρ))

/-- **Upper volume bound at `t' = t`, ratio form**, for `B` right-continuous at `t`. -/
theorem volume_subl_le_ratio_of_cont (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) (hr : 0 < P.r) {k : ℕ} (hk : 0 < k)
    (hA : ∀ x : Vec d, IsSparse k x → ‖bpMap P.A x‖ ≤ 2 * ‖x‖) {μs : Vec d} (hμ : IsSparse k μs)
    {Δ ξ η ρmax : ℝ} {B : ℝ → ℝ} (hLΔ : P.L ≤ l1Norm μs + Δ)
    (hsound : ∀ T : ℝ, 0 ≤ T → T ≤ n → η + T / n ≤ ρmax → ∀ E, Feasible P eqs X T E →
      sparseNorm k (WithLp.toLp 2 (meanT E) - μs) ≤ B T)
    (hl1 : ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ E, Feasible P eqs X T E →
      l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + ξ)
    {t : ℝ} (htn : t < n) (hρ : η + t / n < ρmax) (hBc : ContinuousWithinAt B (Set.Ioi t) t)
    (Θ : Set (Vec m)) :
    volume (Θ ∩ subl P eqs X t) ≤
      ENNReal.ofReal (((P.r + P.nur * t + 6 * B t + 2 * (Δ + ξ) / Real.sqrt k) / P.r) ^ m) *
        volume (Metric.closedBall (0 : Vec m) P.r) :=
  volume_le_ratio_of_subset hr (Set.inter_subset_right.trans
    (subl_subset_closedBall_of_cont hn hκ hnuc hnur hk hA hμ hLΔ hsound hl1 htn hρ hBc))

/-- **Lemma 10.18 for the deficit** (`lem:sparse-volume`). With `Θ = B(0, R₀)`, a pseudoexpectation
`Ẽ₀` feasible at `T₀ ∈ [0, n]` with `B(A Ẽ₀[μ̃], r) ⊆ Θ`, soundness `hsound` and the `ℓ₁` bound
`hl1`:
* `vol(r B_m) ≤ vol{θ ∈ Θ : σ(θ) ≤ T₀}`;
* `vol{θ ∈ Θ : σ(θ) ≤ t} ≤ (R_{t'}/r)^m vol(r B_m)` for `t < t' ≤ n` with `η + t'/n ≤ ρmax`;
* `vol{θ ∈ Θ : σ(θ) ≤ t} ≤ (R₀/r)^m vol(r B_m)` for all `t`. -/
theorem volume_lemma_deficit (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) (hr : 0 < P.r) {k : ℕ} (hk : 0 < k)
    (hA : ∀ x : Vec d, IsSparse k x → ‖bpMap P.A x‖ ≤ 2 * ‖x‖) {μs : Vec d} (hμ : IsSparse k μs)
    {Δ ξ η ρmax : ℝ} {B : ℝ → ℝ} (hLΔ : P.L ≤ l1Norm μs + Δ)
    (hsound : ∀ T : ℝ, 0 ≤ T → T ≤ n → η + T / n ≤ ρmax → ∀ E, Feasible P eqs X T E →
      sparseNorm k (WithLp.toLp 2 (meanT E) - μs) ≤ B T)
    (hl1 : ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ E, Feasible P eqs X T E →
      l1Norm (WithLp.toLp 2 (meanT E)) ≤ P.L + ξ)
    {R₀ T₀ : ℝ} (hT : T₀ ∈ Set.Icc (0 : ℝ) n) {E₀ : PseudoExpectation (DVar n d ι) 8}
    (hE : Feasible P eqs X T₀ E₀)
    (hΘ : Metric.closedBall (bpMap P.A (WithLp.toLp 2 (meanT E₀))) P.r ⊆
      Metric.closedBall (0 : Vec m) R₀) :
    volume (Metric.closedBall (0 : Vec m) P.r) ≤
        volume (Metric.closedBall (0 : Vec m) R₀ ∩ subl P eqs X T₀) ∧
      (∀ t t' : ℝ, t < t' → t' ≤ n → η + t' / n ≤ ρmax →
        volume (Metric.closedBall (0 : Vec m) R₀ ∩ subl P eqs X t) ≤
          ENNReal.ofReal (((P.r + P.nur * t' + 6 * B t' + 2 * (Δ + ξ) / Real.sqrt k) / P.r) ^ m) *
            volume (Metric.closedBall (0 : Vec m) P.r)) ∧
      (∀ t : ℝ, volume (Metric.closedBall (0 : Vec m) R₀ ∩ subl P eqs X t) ≤
          ENNReal.ofReal ((R₀ / P.r) ^ m) * volume (Metric.closedBall (0 : Vec m) P.r)) :=
  ⟨volume_closedBall_le_subl hnur hT hE hΘ,
    fun _ _ htt ht'n hρ => volume_subl_le_ratio hn hκ hnuc hnur hr hk hA hμ hLΔ hsound hl1 htt
      ht'n hρ _,
    fun _ => volume_le_ratio_of_subset hr Set.inter_subset_left⟩

end SparseMean.Deficit
