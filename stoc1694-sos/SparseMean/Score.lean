import SparseMean.Profile
import SparseMean.Gibbs
import Mathlib.Analysis.Convex.Measure

/-!
# The score (Lemma 10.13, `lem:sparse-score`) and volume growth (Lemma 10.16)

* `score_neighbor_le`, `score_abs_sub_le`: sensitivity `1`.
* `score_sublevel_convex`, `score_sublevel_null`: convex, hence null-measurable, sublevel sets.
* `score_ball`: the ball of minimal scores.
* `volume_lemma`: Lemma 10.16 (`lem:sparse-volume`).
-/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace SparseMean

variable {F : CertFamily} {n d m : ℕ}

theorem score_mem (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (L r : ℝ)
    (θ : Vec m) :
    score F k R η A X L r θ ∈
      ({n} ∪ {T | T ≤ n ∧ ∃ x ∈ F.M k R η A X T ∩ l1Ball d L, ‖θ - A x‖ ≤ r} : Set ℕ) :=
  Nat.sInf_mem ⟨n, Or.inl rfl⟩

theorem score_le_n (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (L r : ℝ)
    (θ : Vec m) : score F k R η A X L r θ ≤ n :=
  Nat.sInf_le (Or.inl rfl)

theorem score_le_of_mem {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X : Fin n → Vec d}
    {L r : ℝ} {θ : Vec m} {T : ℕ} (hT : T ≤ n) {x : Vec d} (hx : x ∈ F.M k R η A X T ∩ l1Ball d L)
    (hθ : ‖θ - A x‖ ≤ r) : score F k R η A X L r θ ≤ T :=
  Nat.sInf_le (Or.inr ⟨hT, x, hx, hθ⟩)

/-- A score below `n` is attained by a witness. -/
theorem score_spec {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X : Fin n → Vec d} {L r : ℝ}
    {θ : Vec m} (h : score F k R η A X L r θ < n) :
    ∃ x ∈ F.M k R η A X (score F k R η A X L r θ) ∩ l1Ball d L, ‖θ - A x‖ ≤ r := by
  rcases score_mem k R η A X L r θ with h1 | ⟨_, h2⟩
  · exact absurd (Set.mem_singleton_iff.1 h1) (ne_of_lt h)
  · exact h2

/-- **Lemma 10.13**, sensitivity: `S_{X',L}(θ) ≤ S_{X,L}(θ) + 1` for neighbors. -/
theorem score_neighbor_le {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X X' : Fin n → Vec d}
    (hXX : Neighbor X X') (L r : ℝ) (θ : Vec m) :
    score F k R η A X' L r θ ≤ score F k R η A X L r θ + 1 := by
  by_cases h : score F k R η A X L r θ < n
  · obtain ⟨x, hx, hθ⟩ := score_spec h
    exact score_le_of_mem h ⟨F.neighbor k R η A X X' _ hXX h hx.1, hx.2⟩ hθ
  · have := score_le_n (F := F) k R η A X' L r θ
    omega

/-- **Lemma 10.13**, sensitivity `1`. -/
theorem score_abs_sub_le {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X X' : Fin n → Vec d}
    (hXX : Neighbor X X') (L r : ℝ) (θ : Vec m) :
    |(score F k R η A X L r θ : ℝ) - score F k R η A X' L r θ| ≤ 1 := by
  have h1 := score_neighbor_le (F := F) (k := k) (R := R) (η := η) (A := A) hXX L r θ
  have h2 := score_neighbor_le (F := F) (k := k) (R := R) (η := η) (A := A)
    (neighbor_symm hXX) L r θ
  have h1' : (score F k R η A X' L r θ : ℝ) ≤ score F k R η A X L r θ + 1 := by exact_mod_cast h1
  have h2' : (score F k R η A X L r θ : ℝ) ≤ score F k R η A X' L r θ + 1 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

theorem l1Norm_convex_comb (x y : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    l1Norm (a • x + b • y) ≤ a * l1Norm x + b * l1Norm y := by
  refine (l1Norm_add_le _ _).trans ?_
  rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- **Lemma 10.13**, convex sublevel sets: `{θ : S_{X,L}(θ) ≤ t}` is convex for every real `t`. -/
theorem score_sublevel_convex (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (L r t : ℝ) : Convex ℝ {θ : Vec m | (score F k R η A X L r θ : ℝ) ≤ t} := by
  by_cases ht : (n : ℝ) ≤ t
  · convert convex_univ (𝕜 := ℝ) (E := Vec m) using 1
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_trans (by exact_mod_cast score_le_n (F := F) k R η A X L r θ) ht
  rw [not_le] at ht
  intro θ1 h1 θ2 h2 a b ha hb hab
  simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) h1
  have hlt : ∀ θ, (score F k R η A X L r θ : ℝ) ≤ t → score F k R η A X L r θ < n := by
    intro θ h; exact_mod_cast lt_of_le_of_lt h ht
  obtain ⟨x1, hx1, hθ1⟩ := score_spec (hlt θ1 h1)
  obtain ⟨x2, hx2, hθ2⟩ := score_spec (hlt θ2 h2)
  set T := ⌊t⌋₊
  have hTn : T ≤ n := Nat.floor_le_of_le ht.le
  have hle : ∀ θ, (score F k R η A X L r θ : ℝ) ≤ t → score F k R η A X L r θ ≤ T :=
    fun θ h => Nat.le_floor h
  have hx1T := F.mono k R η A X _ _ (hle θ1 h1) hx1.1
  have hx2T := F.mono k R η A X _ _ (hle θ2 h2) hx2.1
  have hxT := F.convex k R η A X T hx1T hx2T ha hb hab
  have hl1 : a • x1 + b • x2 ∈ l1Ball d L := by
    show l1Norm (a • x1 + b • x2) ≤ L
    have := l1Norm_convex_comb x1 x2 ha hb
    have h1' : l1Norm x1 ≤ L := hx1.2
    have h2' : l1Norm x2 ≤ L := hx2.2
    have := mul_le_mul_of_nonneg_left h1' ha
    have := mul_le_mul_of_nonneg_left h2' hb
    have : a * L + b * L = L := by rw [← add_mul, hab, one_mul]
    linarith
  have hdist : ‖a • θ1 + b • θ2 - A (a • x1 + b • x2)‖ ≤ r := by
    have e : a • θ1 + b • θ2 - A (a • x1 + b • x2) = a • (θ1 - A x1) + b • (θ2 - A x2) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have := mul_le_mul_of_nonneg_left hθ1 ha
    have := mul_le_mul_of_nonneg_left hθ2 hb
    have : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith
  calc (score F k R η A X L r (a • θ1 + b • θ2) : ℝ) ≤ T := by
        exact_mod_cast score_le_of_mem hTn ⟨hxT, hl1⟩ hdist
    _ ≤ t := Nat.floor_le ht0

theorem score_sublevel_null (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (L r : ℝ) (Θ : Set (Vec m)) (t : ℝ) :
    NullMeasurableSet {θ : Vec m | (score F k R η A X L r θ : ℝ) ≤ t} (volume.restrict Θ) :=
  (score_sublevel_convex k R η A X L r t).nullMeasurableSet volume |>.mono_ac
    Measure.restrict_le_self.absolutelyContinuous

/-- **Lemma 10.13**, the ball of minimal scores: if `x₀ ∈ M_T(X) ∩ 𝓑₁(L)` and `r ≤ R`, then
`A(x₀) + r B_m ⊆ Θ = 3R B_m` and the score is at most `T` on this ball. -/
theorem score_ball {k : ℕ} {R η : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {X : Fin n → Vec d} {L r : ℝ}
    {T : ℕ} (hT : T ≤ n) {x0 : Vec d} (hx0 : x0 ∈ F.M k R η A X T ∩ l1Ball d L) (hrR : r ≤ R) :
    Metric.closedBall (A x0) r ⊆ Metric.closedBall 0 (3 * R) ∧
      ∀ θ ∈ Metric.closedBall (A x0) r, score F k R η A X L r θ ≤ T := by
  have hA := F.sketch_le k R η A X T x0 hx0.1
  refine ⟨fun θ hθ => ?_, fun θ hθ => score_le_of_mem hT hx0 (by
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ; exact hθ)⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hθ ⊢
  rw [sub_zero]
  calc ‖θ‖ = ‖(θ - A x0) + A x0‖ := by rw [sub_add_cancel]
    _ ≤ ‖θ - A x0‖ + ‖A x0‖ := norm_add_le _ _
    _ ≤ 3 * R := by linarith

/-! ### Volume growth -/

theorem volume_closedBall_eq (c : Vec m) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ m) * volume (Metric.ball (0 : Vec m) 1) := by
  rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin]

theorem volume_closedBall_scale (c : Vec m) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    volume (Metric.closedBall c (s * r)) =
      ENNReal.ofReal (s ^ m) * volume (Metric.closedBall (0 : Vec m) r) := by
  rw [volume_closedBall_eq c (mul_nonneg hs hr), volume_closedBall_eq 0 hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- The sublevel volume `V_{η'} = vol{θ ∈ Θ : S_{X,L}(θ) ≤ η' n}`, as a measure. -/
def scoreVol (F : CertFamily) {n d m : ℕ} (k : ℕ) (R η Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m)
    (X : Fin n → Vec d) (L t : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Vec m) (3 * R) ∩
    {θ | (score F k R η A X L (delta0 Crob η) θ : ℝ) ≤ t * n})

/-- `C_rob ψ(η + η') ≤ (η'/η) δ₀` for `3η ≤ η'` (proof of Lemma 10.16). -/
theorem psi_sum_le {Crob η η' : ℝ} (hC : 0 ≤ Crob) (hη : 0 < η) (hη64 : η ≤ 1 / 64)
    (h3 : 3 * η ≤ η') :
    Crob * psi (η + η') ≤ η' / η * delta0 Crob η := by
  unfold delta0
  have hratio : 3 ≤ η' / η := by rw [le_div_iff₀ hη]; linarith
  by_cases hcase : η + η' ≤ 7 * η
  · have := psi_mono (by linarith : 0 < η + η') hcase (by linarith)
    have hp : 0 ≤ Crob * psi (7 * η) := mul_nonneg hC (psi_nonneg (by linarith))
    calc Crob * psi (η + η') ≤ Crob * psi (7 * η) := mul_le_mul_of_nonneg_left this hC
      _ ≤ η' / η * (Crob * psi (7 * η)) := le_mul_of_one_le_left hp (by linarith)
  · rw [not_le] at hcase
    have h1 := psi_le_ratio (x := 7 * η) (y := η + η') (by linarith) hcase.le
    have h2 : (η + η') / (7 * η) ≤ η' / η := by
      rw [div_le_div_iff₀ (by linarith) hη]; nlinarith
    have hp : 0 ≤ psi (7 * η) := psi_nonneg (by linarith)
    calc Crob * psi (η + η') ≤ Crob * ((η + η') / (7 * η) * psi (7 * η)) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ ≤ Crob * (η' / η * psi (7 * η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hp) hC
      _ = η' / η * (Crob * psi (7 * η)) := by ring

/-- **Lemma 10.16** (`lem:sparse-volume`, volume growth). Under the conclusions of Lemma 10.6,
`‖A(x)‖₂ ≤ 2‖x‖₂` on `k`-sparse `x`, `f_X(L) ≤ (5/2) η n` and `L ≤ L⋆ + √k δ₀`:
`V_{3η} ≥ vol(r B_m)`, `V_{η'} ≤ (9η'/η)^m vol(r B_m)` for `3η ≤ η' ≤ 1/8 - η`, and
`V_{η'} ≤ (3R/δ₀)^m vol(r B_m)` for all `η'`. -/
theorem volume_lemma {k : ℕ} (hk : 1 ≤ k) {R η Crob : ℝ} {A : Vec d →ₗ[ℝ] Vec m} {μs : Vec d}
    {X : Fin n → Vec d} (hn : 0 < n) (hη : 0 < η) (hη64 : η ≤ 1 / 64) (hC : 0 < Crob)
    (hδ1 : delta0 Crob η ≤ 1) (hR : 1 ≤ R) (hsound : SoundConclusions F k R η Crob A μs X)
    (hA : ∀ x : Vec d, IsSparse k x → ‖A x‖ ≤ 2 * ‖x‖) (hμ : IsSparse k μs) {L : ℝ}
    (hL0 : 0 ≤ L) (hLf : (profile F k R η A X L : ℝ) ≤ 5 / 2 * η * n)
    (hLL : L ≤ l1Norm μs + Real.sqrt k * delta0 Crob η) :
    volume (Metric.closedBall (0 : Vec m) (delta0 Crob η)) ≤ scoreVol F k R η Crob A X L (3 * η) ∧
    (∀ η' : ℝ, 3 * η ≤ η' → η' ≤ 1 / 8 - η →
      scoreVol F k R η Crob A X L η' ≤
        ENNReal.ofReal ((9 * η' / η) ^ m) * volume (Metric.closedBall (0 : Vec m) (delta0 Crob η))) ∧
    (∀ η' : ℝ, scoreVol F k R η Crob A X L η' ≤
        ENNReal.ofReal ((3 * R / delta0 Crob η) ^ m) *
          volume (Metric.closedBall (0 : Vec m) (delta0 Crob η))) := by
  set δ0 := delta0 Crob η with hδ0
  have hδ0pos : 0 < δ0 := mul_pos hC (psi_pos (by linarith) (by linarith))
  have hη8 : η ≤ 1 / 8 := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  refine ⟨?_, ?_, ?_⟩
  · -- lower bound on `V_{3η}`
    obtain ⟨hle, x0, hx0⟩ := profile_spec X hη hη8 (by linarith) hL0 (F := F) (A := A) (k := k) (R := R)
    obtain ⟨hsub, hsc⟩ := score_ball hle hx0 (hδ1.trans hR) (r := δ0)
    calc volume (Metric.closedBall (0 : Vec m) δ0) = volume (Metric.closedBall (A x0) δ0) := by
          rw [volume_closedBall_eq _ hδ0pos.le, volume_closedBall_eq _ hδ0pos.le]
      _ ≤ _ := by
        unfold scoreVol
        exact measure_mono fun θ hθ => ⟨hsub hθ, by
          show (score F k R η A X L δ0 θ : ℝ) ≤ 3 * η * n
          have := hsc θ hθ
          have : (score F k R η A X L δ0 θ : ℝ) ≤ profile F k R η A X L := by exact_mod_cast this
          nlinarith⟩
  · -- upper bound for `3η ≤ η' ≤ 1/8 - η`
    intro η' h3 h8
    have hη'1 : η' < 1 := by linarith
    have hratio : 3 ≤ η' / η := by rw [le_div_iff₀ hη]; linarith
    have hsub : Metric.closedBall (0 : Vec m) (3 * R) ∩
        {θ | (score F k R η A X L δ0 θ : ℝ) ≤ η' * n} ⊆
        Metric.closedBall (A μs) (9 * η' / η * δ0) := by
      rintro θ ⟨-, hθ⟩
      simp only [Set.mem_ofPred_eq] at hθ
      have hlt : score F k R η A X L δ0 θ < n := by
        have : (score F k R η A X L δ0 θ : ℝ) < n := by nlinarith
        exact_mod_cast this
      obtain ⟨x, hx, hθx⟩ := score_spec hlt
      set T := ⌊η' * n⌋₊
      have hTn : T ≤ n := Nat.floor_le_of_le (by nlinarith)
      have hsT : score F k R η A X L δ0 θ ≤ T := Nat.le_floor hθ
      have hxT : x ∈ F.M k R η A X T ∩ l1Ball d L := ⟨F.mono k R η A X _ _ hsT hx.1, hx.2⟩
      have hTr : (T : ℝ) / n ≤ η' := by
        rw [div_le_iff₀ hnR]; exact Nat.floor_le (mul_nonneg (by linarith) hnR.le)
      have hρ : η + T / n ≤ 1 / 8 := by linarith
      have hsk' := sketch_lemma F (by omega) hsound hA hμ hTn hρ hLL hxT
      have hψ : psi (η + T / n) ≤ psi (η + η') :=
        psi_mono (by positivity) (by linarith) (by linarith)
      have hψ2 := psi_sum_le hC.le hη hη64 h3
      have h2 : 2 * (Real.sqrt k * δ0) / Real.sqrt k = 2 * δ0 := by field_simp
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖θ - A μs‖ ≤ ‖θ - A x‖ + ‖A x - A μs‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ0 + (6 * (Crob * psi (η + T / n)) + 2 * δ0) := by rw [← h2]; linarith
        _ ≤ δ0 + 6 * (η' / η * δ0) + 2 * δ0 := by
            have := mul_le_mul_of_nonneg_left hψ hC.le
            linarith
        _ ≤ 9 * η' / η * δ0 := by
            have : δ0 ≤ η' / η * δ0 := le_mul_of_one_le_left hδ0pos.le (by linarith)
            have e : 9 * η' / η * δ0 = 9 * (η' / η * δ0) := by ring
            rw [e]; linarith
    calc scoreVol F k R η Crob A X L η' ≤ volume (Metric.closedBall (A μs) (9 * η' / η * δ0)) :=
          measure_mono hsub
      _ = _ := volume_closedBall_scale _ hδ0pos.le (div_nonneg (by linarith) hη.le)
  · -- upper bound by `vol(Θ)`
    intro η'
    have hR3 : 3 * R = 3 * R / δ0 * δ0 := by field_simp
    calc scoreVol F k R η Crob A X L η' ≤ volume (Metric.closedBall (0 : Vec m) (3 * R)) :=
          measure_mono Set.inter_subset_left
      _ = volume (Metric.closedBall (0 : Vec m) (3 * R / δ0 * δ0)) := by rw [← hR3]
      _ = _ := volume_closedBall_scale _ hδ0pos.le (div_nonneg (by linarith) hδ0pos.le)

end SparseMean
