import SparseMean.Deficit.Defs

/-!
# The deficit: the witness point (completeness)

`SparseMean/Bit/DEFICIT.md` §5.1. The evaluation at an explicit point satisfies the program
`𝒫^L_T` (`sys`) exactly, hence up to every slack `a ≥ 0`. The point is
* `wᵢ = 1` if `Xᵢ = X⋆ᵢ` and `0` otherwise, `Y = X⋆`, and auxiliary values `aux` solving the
  encoding (as produced by `SparseEncoding.extend_norm`);
* `μ̃ = μ⋆`, `sⱼ = |μ⋆ⱼ|`, `yⱼ = (μ⋆ⱼ - μⱼ(X⋆))²`;
* `λ = min_{j ∈ S*} yⱼ` and `tⱼ = (yⱼ - λ)₊`, where `S*` maximizes `∑_{j ∈ S} yⱼ` over `|S| = k`.

The exchange argument shows `yⱼ ≤ λ` off `S*`, hence `kλ + ∑ⱼ tⱼ = ∑_{S*} yⱼ`.

Main results: `feasible_ofPoint` (`Feasible`, `CertNP`), `cert_ofPoint` (`Cert`), and the norm
identity `ptNormSq_eq` with the bound `ptNormSq_le` for the ball.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

/-! ### The top-`k` linear program -/

section TopK

variable {d : ℕ}

/-- A set `S*` of `k` coordinates maximizing `∑_{j ∈ S} yⱼ` (empty if `k > d`). -/
def topSet (k : ℕ) (y : Fin d → ℝ) : Finset (Fin d) :=
  if h : (Finset.univ.powersetCard k : Finset (Finset (Fin d))).Nonempty then
    Classical.choose ((Finset.univ.powersetCard k).exists_max_image (fun S => ∑ j ∈ S, y j) h)
  else ∅

/-- `λ = min_{j ∈ S*} yⱼ` (`0` if `S*` is empty). -/
def lamW (k : ℕ) (y : Fin d → ℝ) : ℝ :=
  if h : (topSet k y).Nonempty then (topSet k y).inf' h y else 0

/-- `tⱼ = (yⱼ - λ)₊`. -/
def tW (k : ℕ) (y : Fin d → ℝ) (j : Fin d) : ℝ := max (y j - lamW k y) 0

theorem topSet_spec {k : ℕ} (hk : k ≤ d) (y : Fin d → ℝ) :
    topSet k y ∈ Finset.univ.powersetCard k ∧
      ∀ S ∈ Finset.univ.powersetCard k, ∑ j ∈ S, y j ≤ ∑ j ∈ topSet k y, y j := by
  have h : (Finset.univ.powersetCard k : Finset (Finset (Fin d))).Nonempty :=
    Finset.powersetCard_nonempty.2 (by simpa using hk)
  rw [topSet, dite_eq_left h]
  exact Classical.choose_spec
    ((Finset.univ.powersetCard k).exists_max_image (fun S => ∑ j ∈ S, y j) h)

theorem topSet_card {k : ℕ} (hk : k ≤ d) (y : Fin d → ℝ) : (topSet k y).card = k :=
  (Finset.mem_powersetCard.1 (topSet_spec hk y).1).2

theorem lamW_le {k : ℕ} (y : Fin d → ℝ) {j : Fin d} (hj : j ∈ topSet k y) : lamW k y ≤ y j := by
  rw [lamW, dite_eq_left ⟨j, hj⟩]
  exact Finset.inf'_le _ hj

/-- The exchange argument: off `S*`, `yⱼ ≤ λ`. -/
theorem le_lamW {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ d) (y : Fin d → ℝ) {j : Fin d}
    (hj : j ∉ topSet k y) : y j ≤ lamW k y := by
  have hc := topSet_card hk y
  have hne : (topSet k y).Nonempty := Finset.card_pos.1 (by omega)
  rw [lamW, dite_eq_left hne]
  obtain ⟨j0, hj0, h0⟩ := Finset.exists_mem_eq_inf' hne y
  rw [h0]
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hj0' : j ∉ (topSet k y).erase j0 := fun h => hj (Finset.mem_of_mem_erase h)
  have hcard : (insert j ((topSet k y).erase j0)).card = k := by
    rw [Finset.card_insert_of_notMem hj0', Finset.card_erase_of_mem hj0]
    omega
  have hmax := (topSet_spec hk y).2 _
    (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)
  rw [Finset.sum_insert hj0'] at hmax
  have hs := Finset.add_sum_erase (topSet k y) y hj0
  linarith

theorem tW_eq_ite {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ d) (y : Fin d → ℝ) (j : Fin d) :
    tW k y j = if j ∈ topSet k y then y j - lamW k y else 0 := by
  rw [tW]
  split_ifs with hj
  · exact max_eq_left (sub_nonneg.2 (lamW_le y hj))
  · exact max_eq_right (sub_nonpos.2 (le_lamW hk1 hk y hj))

/-- `kλ + ∑ⱼ tⱼ = ∑_{j ∈ S*} yⱼ`. -/
theorem topK_sum_eq {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ d) (y : Fin d → ℝ) :
    (k : ℝ) * lamW k y + ∑ j, tW k y j = ∑ j ∈ topSet k y, y j := by
  simp_rw [tW_eq_ite hk1 hk y]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_const,
    topSet_card hk, nsmul_eq_mul]
  ring

theorem tW_nonneg (k : ℕ) (y : Fin d → ℝ) (j : Fin d) : 0 ≤ tW k y j := le_max_right _ _

theorem tW_sub_nonneg (k : ℕ) (y : Fin d → ℝ) (j : Fin d) : 0 ≤ tW k y j - y j + lamW k y := by
  have := le_max_left (y j - lamW k y) 0
  rw [tW]
  linarith

theorem lamW_nonneg {k : ℕ} {y : Fin d → ℝ} (hy : ∀ j, 0 ≤ y j) : 0 ≤ lamW k y := by
  rw [lamW]
  split_ifs with h
  · exact (Finset.le_inf'_iff h y).2 fun j _ => hy j
  · exact le_rfl

theorem tW_le {k : ℕ} {y : Fin d → ℝ} (hy : ∀ j, 0 ≤ y j) (j : Fin d) : tW k y j ≤ y j :=
  max_le (by linarith [lamW_nonneg (k := k) hy]) (hy j)

theorem lamW_sq_le (k : ℕ) (y : Fin d → ℝ) :
    lamW k y ^ 2 ≤ ∑ j, y j ^ 2 := by
  rw [lamW]
  split_ifs with h
  · obtain ⟨j0, -, h0⟩ := Finset.exists_mem_eq_inf' h y
    rw [h0]
    exact Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j0)
  · rw [sq, zero_mul]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _

end TopK

/-! ### The point -/

section Point

variable {n d m : ℕ} {ι : Type}

/-- `yⱼ = (μ⋆ⱼ - μⱼ(X⋆))²`. -/
def yW (Xs : Fin n → Vec d) (μs : Vec d) (j : Fin d) : ℝ := (μs j - meanR Xs j) ^ 2

open Classical in
/-- `wᵢ = 1` if `Xᵢ = X⋆ᵢ` and `0` otherwise. -/
def wW (Xs X : Fin n → Vec d) (i : Fin n) : ℝ := if X i = Xs i then 1 else 0

/-- The candidate values `(μ̃, s, y, t)`. -/
def candW (Xs : Fin n → Vec d) (μs : Vec d) (k : ℕ) (qj : Fin 4 × Fin d) : ℝ :=
  ![μs qj.2, |μs qj.2|, yW Xs μs qj.2, tW k (yW Xs μs) qj.2] qj.1

section CandW

variable (Xs : Fin n → Vec d) (μs : Vec d) (k : ℕ) (j : Fin d)

@[simp] theorem candW_zero : candW Xs μs k (0, j) = μs j := rfl
@[simp] theorem candW_one : candW Xs μs k (1, j) = |μs j| := rfl
@[simp] theorem candW_two : candW Xs μs k (2, j) = yW Xs μs j := rfl
@[simp] theorem candW_three : candW Xs μs k (3, j) = tW k (yW Xs μs) j := rfl

end CandW

/-- **The witness point** of `DEFICIT.md` §5.1. -/
def witPt (Xs X : Fin n → Vec d) (μs : Vec d) (aux : ι → ℝ) (k : ℕ) : DVar n d ι → ℝ :=
  Sum.elim (Sum.elim (wW Xs X) (yAssign Xs aux))
    (Sum.elim (candW Xs μs k) fun _ => lamW k (yW Xs μs))

variable (Xs X : Fin n → Vec d) (μs : Vec d) (aux : ι → ℝ) (k : ℕ)

@[simp] theorem eval_witPt_wD (i : Fin n) : eval (witPt Xs X μs aux k) (wD i) = wW Xs X i := by
  simp [wD, witPt]

@[simp] theorem eval_witPt_yD (i : Fin n) (a : Fin d) :
    eval (witPt Xs X μs aux k) (yD i a) = Xs i a := by
  simp [yD, witPt, yAssign]

@[simp] theorem eval_witPt_muT (j : Fin d) : eval (witPt Xs X μs aux k) (muT j) = μs j := by
  simp [muT, cand, witPt, candW]

@[simp] theorem eval_witPt_sV (j : Fin d) : eval (witPt Xs X μs aux k) (sV j) = |μs j| := by
  simp [sV, cand, witPt, candW]

@[simp] theorem eval_witPt_yT (j : Fin d) : eval (witPt Xs X μs aux k) (yT j) = yW Xs μs j := by
  simp [yT, cand, witPt, candW]

@[simp] theorem eval_witPt_tV (j : Fin d) :
    eval (witPt Xs X μs aux k) (tV j) = tW k (yW Xs μs) j := by
  simp [tV, cand, witPt, candW]

@[simp] theorem eval_witPt_lamV : eval (witPt Xs X μs aux k) lamV = lamW k (yW Xs μs) := by
  simp [lamV, witPt]

@[simp] theorem eval_witPt_meanD (j : Fin d) :
    eval (witPt Xs X μs aux k) (meanD j) = meanR Xs j := by
  simp [meanD, meanR]

theorem yW_nonneg (j : Fin d) : 0 ≤ yW Xs μs j := sq_nonneg _

theorem wW_sq (i : Fin n) : wW Xs X i ^ 2 = wW Xs X i := by
  rw [wW]; split_ifs <;> norm_num

/-! ### The squared norm of the point -/

section Norm

variable [Fintype ι]

/-- **The squared norm of the witness point**: `#good + ∑ X⋆² + ∑ aux² + 2‖μ⋆‖² + ∑ y² + ∑ t²
+ λ²`. -/
theorem ptNormSq_eq :
    ∑ v, witPt Xs X μs aux k v ^ 2 =
      ∑ i, wW Xs X i + ∑ i, ∑ a, Xs i a ^ 2 + ∑ x, aux x ^ 2 +
        (2 * ∑ j, μs j ^ 2 + ∑ j, yW Xs μs j ^ 2 + ∑ j, tW k (yW Xs μs) j ^ 2) +
          lamW k (yW Xs μs) ^ 2 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_four, witPt, Sum.elim_inl,
    Sum.elim_inr, wW_sq, yAssign, candW_zero, candW_one, candW_two, candW_three,
    Fintype.sum_unique, sq_abs]
  ring

/-- A bound on the squared norm by `n + ∑ X⋆² + ∑ aux² + 2‖μ⋆‖² + 3 ∑ⱼ yⱼ²`. -/
theorem ptNormSq_le :
    ∑ v, witPt Xs X μs aux k v ^ 2 ≤
      n + ∑ i, ∑ a, Xs i a ^ 2 + ∑ x, aux x ^ 2 + 2 * ∑ j, μs j ^ 2 +
        3 * ∑ j, yW Xs μs j ^ 2 := by
  rw [ptNormSq_eq]
  have hy := yW_nonneg Xs μs
  have hw : ∑ i, wW Xs X i ≤ n := by
    calc ∑ i, wW Xs X i ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by rw [wW]; split_ifs <;> norm_num
      _ = n := by simp
  have ht : ∑ j, tW k (yW Xs μs) j ^ 2 ≤ ∑ j, yW Xs μs j ^ 2 :=
    Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (tW_nonneg _ _ _) (tW_le hy j) 2
  have hl := lamW_sq_le k (yW Xs μs)
  linarith

end Norm

end Point

/-! ### The constraints at the point -/

section Constraints

variable {n d m : ℕ} {ι : Type} [Fintype ι]
variable (Xs X : Fin n → Vec d) (μs : Vec d) (aux : ι → ℝ)

theorem witPt_eq (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)) (P : Params d m) (T : ℝ)
    (k : ℕ) (heqs : ∀ e ∈ eqs, eval (yAssign Xs aux) e = 0) :
    ∀ h ∈ (sys P eqs X T).eq, eval (witPt Xs X μs aux k) h = 0 := by
  rintro _ ⟨h, hh, rfl⟩
  rw [eval_rename]
  simp only [progSystem, Set.mem_union, Set.mem_range, Set.mem_image] at hh
  rcases hh with (⟨i, rfl⟩ | ⟨p, rfl⟩) | ⟨e, he, rfl⟩
  · simp only [wP, map_sub, map_pow, eval_X, Function.comp_apply, witPt, Sum.elim_inl]
    rw [wW_sq, sub_self]
  · by_cases hx : X p.1 = Xs p.1
    · simp [wP, yP, witPt, yAssign, hx]
    · simp [wP, yP, witPt, wW, hx]
  · rw [eval_rename]
    exact heqs e he

theorem card_good_add_bad :
    ((Finset.univ.filter fun i => X i = Xs i).card : ℝ) +
      ((Finset.univ.filter fun i => X i ≠ Xs i).card : ℝ) = n := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin n => X i = Xs i)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

theorem sum_wW : ∑ i, wW Xs X i = ((Finset.univ.filter fun i => X i = Xs i).card : ℝ) := by
  simp only [wW]
  rw [Finset.sum_boole]

theorem norm_sq_eq_sum (x : Vec d) : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The hypotheses of the witness (`DEFICIT.md` §5.1), apart from the ball. -/
structure WitHyp (P : Params d m) (T : ℝ) : Prop where
  hk1 : 1 ≤ P.k
  hkd : P.k ≤ d
  card : ((Finset.univ.filter fun i => X i ≠ Xs i).card : ℝ) ≤ T
  l1 : l1Norm μs ≤ P.L
  norm : ‖μs‖ ≤ P.R
  sketch : ∑ i, (∑ j, P.A i j * μs j) ^ 2 ≤ 4 * P.R ^ 2
  topk : ∀ S : Finset (Fin d), S.card ≤ P.k → ∑ j ∈ S, (μs j - meanR Xs j) ^ 2 ≤ P.psiB ^ 2

variable {Xs X μs}

omit [Fintype ι] in
theorem eval_cardD_nonneg {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T) :
    0 ≤ eval (witPt Xs X μs aux P.k) (cardD T) := by
  have h1 := card_good_add_bad Xs X
  have h2 := sum_wW Xs X
  simp only [cardD, map_add, map_sum, eval_witPt_wD, eval_C]
  linarith [H.card]

omit [Fintype ι] in
theorem eval_normR_nonneg {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T) :
    0 ≤ eval (witPt Xs X μs aux P.k) (normR P.R) := by
  simp only [normR, map_sub, map_sum, map_pow, eval_witPt_muT, eval_C]
  rw [← norm_sq_eq_sum]
  exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) H.norm 2)

omit [Fintype ι] in
theorem eval_normA_nonneg {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T) :
    0 ≤ eval (witPt Xs X μs aux P.k) (normA P.R P.A) := by
  simp only [normA, sketchP, map_sub, map_sum, map_pow, map_mul, eval_witPt_muT, eval_C]
  exact sub_nonneg.2 H.sketch

omit [Fintype ι] in
theorem eval_gL_nonneg {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T) :
    0 ≤ eval (witPt Xs X μs aux P.k) (gL P.L) := by
  simp only [gL, map_sub, map_sum, eval_witPt_sV, eval_C]
  exact sub_nonneg.2 H.l1

omit [Fintype ι] in
theorem eval_topK_nonneg {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T) :
    0 ≤ eval (witPt Xs X μs aux P.k) (topK P.psiB P.k) := by
  simp only [topK, map_sub, map_sum, map_mul, eval_witPt_tV, eval_witPt_lamV, eval_C]
  have hs := topK_sum_eq H.hk1 H.hkd (yW Xs μs)
  have ht : ∑ j ∈ topSet P.k (yW Xs μs), yW Xs μs j ≤ P.psiB ^ 2 :=
    H.topk (topSet P.k (yW Xs μs)) (topSet_card H.hkd _).le
  linarith

/-- Every inequality of `𝒫^L_T` holds at the witness point. -/
theorem witPt_ineq {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T)
    (hball : ∑ v, witPt Xs X μs aux P.k v ^ 2 ≤ P.ball) :
    ∀ p ∈ ineqs P T, 0 ≤ eval (witPt Xs X μs aux P.k) p := by
  intro p hp
  simp only [ineqs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hp
  rcases hp with (((((((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) |
    ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
  · simp only [ballP, map_sub, map_sum, map_pow, eval_X, eval_C]
    exact sub_nonneg.2 hball
  · exact eval_cardD_nonneg aux H
  · exact eval_gL_nonneg aux H
  · exact eval_normR_nonneg aux H
  · exact eval_normA_nonneg aux H
  · exact eval_topK_nonneg aux H
  · rw [eval_witPt_wD, wW]; split_ifs <;> norm_num
  · rw [map_sub, map_one, eval_witPt_wD, wW]; split_ifs <;> norm_num
  · rw [map_sub, eval_witPt_sV, eval_witPt_muT]; exact sub_nonneg.2 (le_abs_self _)
  · rw [map_add, eval_witPt_sV, eval_witPt_muT]; linarith [neg_abs_le (μs j)]
  · simp [yW]
  · rw [eval_witPt_tV]; exact tW_nonneg _ _ _
  · rw [map_add, map_sub, eval_witPt_tV, eval_witPt_yT, eval_witPt_lamV]
    exact tW_sub_nonneg _ _ _

/-! ### Main results -/

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)}

/-- **The witness** (`DEFICIT.md` §5.1): the evaluation at the witness point satisfies `𝒫^L_T`
exactly, hence up to every slack `a ≥ 0`. -/
theorem approxSatisfies_ofPoint {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T)
    (heqs : ∀ e ∈ eqs, eval (yAssign Xs aux) e = 0)
    (hball : ∑ v, witPt Xs X μs aux P.k v ^ 2 ≤ P.ball) {a : ℝ} (ha : 0 ≤ a) :
    (PseudoExpectation.ofPoint 8 (witPt Xs X μs aux P.k)).ApproxSatisfies (sys P eqs X T) a :=
  ((PseudoExpectation.satisfies_ofPoint (witPt_ineq aux H hball)
    (witPt_eq Xs X μs aux eqs P T P.k heqs)).approxSatisfies).weaken ha

theorem slackF_nonneg (κ : ℕ) (T : ℝ) : 0 ≤ slackF κ T :=
  mul_nonneg (zpow_nonneg (by norm_num) _) (by linarith [Int.fract_nonneg ((κ : ℝ) * T)])

/-- The witness point is feasible at `T` when `ν_c ≥ 0`. -/
theorem feasible_ofPoint {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T)
    (heqs : ∀ e ∈ eqs, eval (yAssign Xs aux) e = 0)
    (hball : ∑ v, witPt Xs X μs aux P.k v ^ 2 ≤ P.ball) (hnuc : 0 ≤ P.nuc) :
    Feasible P eqs X T (PseudoExpectation.ofPoint 8 (witPt Xs X μs aux P.k)) :=
  approxSatisfies_ofPoint aux H heqs hball (mul_nonneg hnuc (slackF_nonneg _ _))

theorem certNP_ofPoint {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T)
    (heqs : ∀ e ∈ eqs, eval (yAssign Xs aux) e = 0)
    (hball : ∑ v, witPt Xs X μs aux P.k v ^ 2 ≤ P.ball) (hnuc : 0 ≤ P.nuc) :
    CertNP P eqs X T :=
  ⟨_, feasible_ofPoint aux H heqs hball hnuc⟩

omit [Fintype ι] in
/-- The first moments of the witness are `μ⋆`. -/
theorem meanT_ofPoint (k : ℕ) (j : Fin d) :
    meanT (PseudoExpectation.ofPoint 8 (witPt Xs X μs aux k)) j = μs j := by
  rw [meanT, PseudoExpectation.ofPoint_apply, eval_witPt_muT]

/-- The witness certifies every `θ` with `‖A μ⋆ - θ‖₂ ≤ r`, when `ν_c ≥ 0` and `ν_ρ T ≥ 0`. -/
theorem cert_ofPoint {P : Params d m} {T : ℝ} (H : WitHyp Xs X μs P T)
    (heqs : ∀ e ∈ eqs, eval (yAssign Xs aux) e = 0)
    (hball : ∑ v, witPt Xs X μs aux P.k v ^ 2 ≤ P.ball) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur * T) {θ : Fin m → ℝ}
    (hθ : Real.sqrt (∑ i, (∑ j, P.A i j * μs j - θ i) ^ 2) ≤ P.r) :
    Cert P eqs X θ T := by
  refine ⟨_, feasible_ofPoint aux H heqs hball hnuc, ?_⟩
  rw [proxDist]
  simp only [meanT_ofPoint]
  linarith

/-! ### The top-`k` hypothesis from the sparse norm -/

omit [Fintype ι] in
theorem sum_sq_le_of_sparseNorm {k : ℕ} {x : Vec d} {ψ : ℝ} (hx : sparseNorm k x ≤ ψ)
    (S : Finset (Fin d)) (hS : S.card ≤ k) : ∑ j ∈ S, x j ^ 2 ≤ ψ ^ 2 := by
  have h1 : ‖restrictTo S x‖ ≤ sparseNorm k x :=
    le_ciSup (f := fun S : {S : Finset (Fin d) // S.card ≤ k} => ‖restrictTo S.1 x‖)
      (Set.finite_range _).bddAbove ⟨S, hS⟩
  have h2 : ‖restrictTo S x‖ ^ 2 = ∑ j ∈ S, x j ^ 2 := by
    rw [norm_sq_eq_sum]
    have hj : ∀ j, ((restrictTo S x) j) ^ 2 = if j ∈ S then x j ^ 2 else 0 := fun j => by
      simp only [restrictTo, PiLp.toLp_apply]
      split_ifs <;> simp
    simp_rw [hj]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans hx) 2

omit [Fintype ι] in
/-- The top-`k` hypothesis of `WitHyp` from `‖μ⋆ - μ(X⋆)‖_{2,k} ≤ ψ̄`. -/
theorem topk_of_sparseNorm {k : ℕ} {ψ : ℝ}
    (h : sparseNorm k (μs - WithLp.toLp 2 (meanR Xs)) ≤ ψ) (S : Finset (Fin d))
    (hS : S.card ≤ k) : ∑ j ∈ S, (μs j - meanR Xs j) ^ 2 ≤ ψ ^ 2 := by
  have := sum_sq_le_of_sparseNorm h S hS
  simpa using this

end Constraints

end SparseMean.Deficit
