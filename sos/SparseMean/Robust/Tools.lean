import SparseMean.SoS.Family
import SparseMean.Resilience

/-!
# Tools for the proof of Lemma 10.6 (Section 10.7.2, `sec:sparse-robust`)

Throughout, `Ẽ` is a degree-`8` pseudoexpectation satisfying `𝒫_{X,T}`, `X` is a corruption of
`X⋆`, and `w⋆ᵢ = 𝟙[Xᵢ = X⋆ᵢ]`. The sum-of-squares steps of the paper are used through their
consequences for `Ẽ` (soundness applied to each step): every degree-`≤ 6` multiple of an equality
of `𝒫_{X,T}` has `Ẽ`-value `0`, every square of degree `≤ 8` has nonnegative `Ẽ`-value, and so on.

* `degLE`: degree bookkeeping.
* `pE_bb`, `pE_null`: the equalities of Lemma 10.22 (`lem:sparse-overlap`), parts 1–2.
* `pE_sq_mul_b`, `pE_sq_mul_w`, `pE_sq_mul_slack`: parts 3–4 of Lemma 10.22, multiplied by squares.
* `pE_cauchySchwarz`: the sum-of-squares Cauchy–Schwarz inequality used in the proof.
* `pE_selector`: Lemma 10.23 (`lem:sparse-selector`), in pseudoexpectation form.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {n d : ℕ} {ι : Type}

/-! ### Degrees -/

/-- `p` has total degree at most `k`. -/
def DegLE (k : ℕ) (p : MvPolynomial (PVar n d ι) ℝ) : Prop := p.totalDegree ≤ k

namespace DegLE

variable {k k' : ℕ} {p q : MvPolynomial (PVar n d ι) ℝ}

theorem add (hp : DegLE k p) (hq : DegLE k q) : DegLE k (p + q) :=
  (totalDegree_add _ _).trans (max_le hp hq)
theorem sub (hp : DegLE k p) (hq : DegLE k q) : DegLE k (p - q) :=
  (totalDegree_sub _ _).trans (max_le hp hq)
theorem mul (hp : DegLE k p) (hq : DegLE k' q) : DegLE (k + k') (p * q) :=
  (totalDegree_mul _ _).trans (add_le_add hp hq)
theorem mono (hp : DegLE k p) (h : k ≤ k') : DegLE k' p := le_trans hp h
theorem sq (hp : DegLE k p) : DegLE (2 * k) (p ^ 2) := by
  rw [pow_two, two_mul]; exact hp.mul hp
theorem sum {α : Type*} (s : Finset α) {f : α → MvPolynomial (PVar n d ι) ℝ}
    (h : ∀ a ∈ s, DegLE k (f a)) : DegLE k (∑ a ∈ s, f a) :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)
theorem C (c : ℝ) : DegLE k (MvPolynomial.C c : MvPolynomial (PVar n d ι) ℝ) := by
  unfold DegLE; rw [totalDegree_C]; omega
theorem C_mul (c : ℝ) (hp : DegLE k p) : DegLE k (MvPolynomial.C c * p) := by
  simpa using (DegLE.C (k := 0) c).mul hp
theorem one : DegLE k (1 : MvPolynomial (PVar n d ι) ℝ) := by
  simpa using DegLE.C (k := k) (n := n) (d := d) (ι := ι) 1
theorem wP (i : Fin n) : DegLE 1 (SparseMean.wP i : MvPolynomial (PVar n d ι) ℝ) := by
  simp [DegLE, SparseMean.wP]
theorem yP (i : Fin n) (a : Fin d) : DegLE 1 (SparseMean.yP i a : MvPolynomial (PVar n d ι) ℝ) := by
  simp [DegLE, SparseMean.yP]

end DegLE

/-! ### The polynomials of the proof -/

/-- `⟨Yᵢ - μ⋆, u⟩`. -/
def xL (u μs : Vec d) (i : Fin n) : MvPolynomial (PVar n d ι) ℝ :=
  ∑ a, C (u a) * (yP i a - C (μs a))

/-- `bᵢ = 1 - w⋆ᵢ wᵢ`. -/
def bP (ws : Fin n → ℝ) (i : Fin n) : MvPolynomial (PVar n d ι) ℝ := 1 - C (ws i) * wP i

/-- `⟨μ - μ⋆, u⟩`. -/
def mP (u μs : Vec d) : MvPolynomial (PVar n d ι) ℝ := ∑ a, C (u a) * (meanP a - C (μs a))

/-- `w⋆ᵢ = 𝟙[Xᵢ = X⋆ᵢ]`. -/
def wStar (X Xs : Fin n → Vec d) (i : Fin n) : ℝ := by
  classical exact if X i = Xs i then 1 else 0

theorem degLE_xL (u μs : Vec d) (i : Fin n) : DegLE 1 (xL (ι := ι) u μs i) :=
  DegLE.sum _ fun a _ => DegLE.C_mul _ ((DegLE.yP i a).sub (DegLE.C _))

theorem degLE_bP (ws : Fin n → ℝ) (i : Fin n) : DegLE 1 (bP (d := d) (ι := ι) ws i) :=
  DegLE.one.sub (DegLE.C_mul _ (DegLE.wP i))

theorem wStar_mul_self (X Xs : Fin n → Vec d) (i : Fin n) :
    wStar X Xs i * wStar X Xs i = wStar X Xs i := by
  unfold wStar; split_ifs <;> norm_num

theorem wStar_nonneg (X Xs : Fin n → Vec d) (i : Fin n) : 0 ≤ wStar X Xs i := by
  unfold wStar; split_ifs <;> norm_num

theorem wStar_le_one (X Xs : Fin n → Vec d) (i : Fin n) : wStar X Xs i ≤ 1 := by
  unfold wStar; split_ifs <;> norm_num

/-! ### Pseudoexpectations satisfying the program -/

section PE

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d} {T : ℕ}
  {E : PseudoExpectation (PVar n d ι) 8} (hE : E.Satisfies (progSystem eqs X T))
include hE

theorem pE_W {r : MvPolynomial (PVar n d ι) ℝ} (hr : DegLE 6 r) (i : Fin n) :
    E (r * (wP i ^ 2 - wP i)) = 0 :=
  hE.2 _ (by simp [progSystem]) r (by
    have : DegLE 2 (wP (d := d) (ι := ι) i ^ 2 - wP i) :=
      ((DegLE.wP i).sq.mono (by norm_num)).sub ((DegLE.wP i).mono (by norm_num))
    unfold DegLE at hr this; omega)

theorem pE_WY {r : MvPolynomial (PVar n d ι) ℝ} (hr : DegLE 6 r) (i : Fin n) (a : Fin d) :
    E (r * (wP i * (yP i a - C (X i a)))) = 0 :=
  hE.2 _ (by simp only [progSystem, Set.mem_union, Set.mem_range]; exact Or.inl (Or.inr ⟨(i, a), rfl⟩))
    r (by
    have : DegLE 2 (wP (d := d) (ι := ι) i * (yP i a - C (X i a))) :=
      (DegLE.wP i).mul ((DegLE.yP i a).sub (DegLE.C _))
    unfold DegLE at hr this; omega)

theorem pE_card {s : MvPolynomial (PVar n d ι) ℝ} (hs : IsSumSq s) (hd : DegLE 7 s) :
    0 ≤ E (s * cardPoly n T) := by
  have := hE.1 {cardPoly n T} (by simp [progSystem]) s hs (by
    simp only [Finset.sum_singleton]
    have := cardPoly_totalDegree_le_one (d := d) (ι := ι) (n := n) T
    unfold DegLE at hd; omega)
  simpa using this

omit hE in
theorem pE_sq_nonneg {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 4 p) : 0 ≤ E (p ^ 2) := by
  rw [pow_two]; exact E.map_mul_self_nonneg (by unfold DegLE at hp; omega)

omit hE in
theorem bP_sq_sub (i : Fin n) :
    bP (d := d) (ι := ι) (wStar X Xs) i ^ 2 - bP (wStar X Xs) i =
      C (wStar X Xs i) * (wP i ^ 2 - wP i) := by
  have h := wStar_mul_self X Xs i
  have hC : C (wStar X Xs i) * C (wStar X Xs i) =
      (C (wStar X Xs i) : MvPolynomial (PVar n d ι) ℝ) := by rw [← C_mul, h]
  unfold bP
  linear_combination (wP i ^ 2) * hC

/-- Lemma 10.22, part 2: `(1 - wᵢw⋆ᵢ)² = 1 - wᵢw⋆ᵢ` modulo `𝒫_{X,T}`. -/
theorem pE_bb {r : MvPolynomial (PVar n d ι) ℝ} (hr : DegLE 6 r) (i : Fin n) :
    E (r * (bP (wStar X Xs) i ^ 2 - bP (wStar X Xs) i)) = 0 := by
  rw [bP_sq_sub, ← mul_assoc]
  exact pE_W hE (DegLE.mul hr (DegLE.C (k := 0) _) |>.mono (by norm_num)) i

/-- Lemma 10.22, part 1: `wᵢ w⋆ᵢ (Yᵢ - X⋆ᵢ) = 0` modulo `𝒫_{X,T}`, along `u`. -/
theorem pE_null {r : MvPolynomial (PVar n d ι) ℝ} (hr : DegLE 6 r) (u μs : Vec d) (i : Fin n) :
    E (r * (C (wStar X Xs i) * (wP i * (xL u μs i - C (inner ℝ (Xs i - μs) u))))) = 0 := by
  classical
  unfold wStar
  split_ifs with h
  · have e : xL (ι := ι) u μs i - C (inner ℝ (Xs i - μs) u) =
        ∑ a, C (u a) * (yP i a - C (X i a)) := by
      rw [xL, h]
      simp only [inner_eq_sum, PiLp.sub_apply, map_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [C_mul, C_sub]; ring
    rw [e, map_one, one_mul, Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : r * (wP i * (C (u a) * (yP i a - C (X i a)))) =
        (r * C (u a)) * (wP i * (yP i a - C (X i a))) := by ring
    rw [this]
    exact pE_WY hE (DegLE.mul hr (DegLE.C (k := 0) _) |>.mono (by norm_num)) i a
  · simp

/-- Lemma 10.22, part 3, times a square: `Ẽ[p² bᵢ] ≥ 0`. -/
theorem pE_sq_mul_b {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    0 ≤ E (p ^ 2 * bP (wStar X Xs) i) := by
  have e : p ^ 2 * bP (wStar X Xs) i = (p * bP (wStar X Xs) i) ^ 2 -
      p ^ 2 * (bP (wStar X Xs) i ^ 2 - bP (wStar X Xs) i) := by ring
  rw [e, map_sub, pE_bb hE (hp.sq.mono (by norm_num)) i, sub_zero]
  exact pE_sq_nonneg (E := E) (hp.mul (degLE_bP _ i))

/-- `Ẽ[p² wᵢ] ≥ 0`. -/
theorem pE_sq_mul_w {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    0 ≤ E (p ^ 2 * wP i) := by
  have e : p ^ 2 * wP i = (p * wP i) ^ 2 - p ^ 2 * (wP i ^ 2 - wP i) := by ring
  rw [e, map_sub, pE_W hE (hp.sq.mono (by norm_num)) i, sub_zero]
  exact pE_sq_nonneg (E := E) (hp.mul (DegLE.wP i))

/-- `Ẽ[p² (1 - wᵢ)] ≥ 0`. -/
theorem pE_sq_mul_one_sub_w {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    0 ≤ E (p ^ 2 * (1 - wP i)) := by
  have e : p ^ 2 * (1 - wP i) = (p * (1 - wP i)) ^ 2 - p ^ 2 * (wP i ^ 2 - wP i) := by ring
  rw [e, map_sub, pE_W hE (hp.sq.mono (by norm_num)) i, sub_zero]
  exact pE_sq_nonneg (E := E) (hp.mul (DegLE.one.sub (DegLE.wP i)))

/-- Lemma 10.22, part 3: `Ẽ[p² (1 - bᵢ)] ≥ 0`. -/
theorem pE_sq_mul_one_sub_b {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    0 ≤ E (p ^ 2 * (1 - bP (wStar X Xs) i)) := by
  have e : p ^ 2 * (1 - bP (wStar X Xs) i) = C (wStar X Xs i) * (p ^ 2 * wP i) := by
    unfold bP; ring
  rw [e, PseudoExpectation.map_C_mul]
  exact mul_nonneg (wStar_nonneg X Xs i) (pE_sq_mul_w hE hp i)

omit hE in
theorem slack_eq :
    (C ((T : ℝ) + ∑ i, (1 - wStar X Xs i)) - ∑ i, bP (d := d) (ι := ι) (wStar X Xs) i) =
      cardPoly n T + ∑ i, C (1 - wStar X Xs i) * (1 - wP i) := by
  have L : (C ((T : ℝ) + ∑ i, (1 - wStar X Xs i)) - ∑ i, bP (d := d) (ι := ι) (wStar X Xs) i) =
      C (T : ℝ) + ∑ i, (C (1 - wStar X Xs i) - bP (wStar X Xs) i) := by
    rw [C_add, map_sum, Finset.sum_sub_distrib]; ring
  have R : cardPoly (d := d) (ι := ι) n T + ∑ i, C (1 - wStar X Xs i) * (1 - wP i) =
      C (T : ℝ) + ∑ i, (wP i - 1 + C (1 - wStar X Xs i) * (1 - wP i)) := by
    unfold cardPoly
    rw [C_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      map_natCast]
    ring
  rw [L, R]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bP
  rw [C_sub, C_1]
  ring

/-- Lemma 10.22, part 4, times a square: with `q = T + ∑ᵢ (1 - w⋆ᵢ)`,
`Ẽ[p² (q - ∑ᵢ bᵢ)] ≥ 0`. -/
theorem pE_sq_mul_slack {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) :
    0 ≤ E (p ^ 2 * (C ((T : ℝ) + ∑ i, (1 - wStar X Xs i)) - ∑ i, bP (wStar X Xs) i)) := by
  rw [slack_eq, mul_add, map_add, Finset.mul_sum, map_sum]
  refine add_nonneg (pE_card hE (IsSumSq.sq p) (hp.sq.mono (by norm_num))) ?_
  refine Finset.sum_nonneg fun i _ => ?_
  have : p ^ 2 * (C (1 - wStar X Xs i) * (1 - wP i)) = C (1 - wStar X Xs i) * (p ^ 2 * (1 - wP i)) := by
    ring
  rw [this, PseudoExpectation.map_C_mul]
  exact mul_nonneg (by linarith [wStar_le_one X Xs i]) (pE_sq_mul_one_sub_w hE hp i)

/-- `Ẽ[bᵢ bⱼ g²] ≥ 0` for `deg g ≤ 1`. -/
theorem pE_bb_sq {g : MvPolynomial (PVar n d ι) ℝ} (hg : DegLE 1 g) (i j : Fin n) :
    0 ≤ E (bP (wStar X Xs) i * bP (wStar X Xs) j * g ^ 2) := by
  set b := bP (d := d) (ι := ι) (wStar X Xs)
  have e : b i * b j * g ^ 2 = (b i * b j * g) ^ 2 -
      (b j ^ 2 * g ^ 2) * (b i ^ 2 - b i) - (b i * g ^ 2) * (b j ^ 2 - b j) := by ring
  rw [e, map_sub, map_sub,
    pE_bb hE (((degLE_bP _ j).sq.mul hg.sq).mono (by norm_num)) i,
    pE_bb hE (((degLE_bP _ i).mul hg.sq).mono (by norm_num)) j, sub_zero, sub_zero]
  exact pE_sq_nonneg (E := E) ((((degLE_bP _ i).mul (degLE_bP _ j)).mul hg).mono (by norm_num))

/-- The sum-of-squares Cauchy–Schwarz inequality with Boolean weights:
`Ẽ[(∑ bᵢ fᵢ)²] ≤ Ẽ[(∑ bᵢ)(∑ bᵢ fᵢ²)]` for `deg fᵢ ≤ 1`. -/
theorem pE_cauchySchwarz (f : Fin n → MvPolynomial (PVar n d ι) ℝ) (hf : ∀ i, DegLE 1 (f i)) :
    E ((∑ i, bP (wStar X Xs) i * f i) ^ 2) ≤
      E ((∑ i, bP (wStar X Xs) i) * ∑ i, bP (wStar X Xs) i * f i ^ 2) := by
  set b := bP (d := d) (ι := ι) (wStar X Xs)
  have hid : (∑ i, b i) * (∑ i, b i * f i ^ 2) - (∑ i, b i * f i) ^ 2 =
      C (1 / 2 : ℝ) * ∑ i, ∑ j, b i * b j * (f i - f j) ^ 2 := by
    have h2 : (C (1 / 2 : ℝ) : MvPolynomial (PVar n d ι) ℝ) * 2 = 1 := by
      rw [mul_comm, two_mul, ← C_add]; norm_num
    have A1 : (∑ i, b i) * (∑ i, b i * f i ^ 2) = ∑ i, ∑ j, b i * (b j * f j ^ 2) :=
      Finset.sum_mul_sum _ _ _ _
    have A2 : (∑ i, b i) * (∑ i, b i * f i ^ 2) = ∑ i, ∑ j, (b i * f i ^ 2) * b j := by
      rw [mul_comm, Finset.sum_mul_sum]
    have A3 : (∑ i, b i * f i) ^ 2 = ∑ i, ∑ j, (b i * f i) * (b j * f j) := by
      rw [sq, Finset.sum_mul_sum]
    have key : C (1 / 2 : ℝ) * ∑ i, ∑ j, b i * b j * (f i - f j) ^ 2 =
        ∑ i, ∑ j, (C (1 / 2 : ℝ) * (b i * (b j * f j ^ 2)) +
          C (1 / 2 : ℝ) * ((b i * f i ^ 2) * b j) -
            (C (1 / 2 : ℝ) * 2) * ((b i * f i) * (b j * f j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [key]
    have step : (∑ i, b i) * (∑ i, b i * f i ^ 2) - (∑ i, b i * f i) ^ 2 =
        C (1 / 2 : ℝ) * ((∑ i, b i) * (∑ i, b i * f i ^ 2)) +
          C (1 / 2 : ℝ) * ((∑ i, b i) * (∑ i, b i * f i ^ 2)) -
            (C (1 / 2 : ℝ) * 2) * (∑ i, b i * f i) ^ 2 := by
      linear_combination ((∑ i, b i * f i) ^ 2 - (∑ i, b i) * ∑ i, b i * f i ^ 2) * h2
    rw [step]
    nth_rewrite 1 [A1]
    rw [A2, A3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  have hnn : 0 ≤ E (C (1 / 2 : ℝ) * ∑ i, ∑ j, b i * b j * (f i - f j) ^ 2) := by
    rw [PseudoExpectation.map_C_mul, map_sum]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
    rw [map_sum]
    exact Finset.sum_nonneg fun j _ => pE_bb_sq hE ((hf i).sub (hf j)) i j
  rw [← hid, map_sub] at hnn
  linarith

end PE

/-! ### Lemma 10.23 -/

/-- A `q`-subset of a finite type whose values dominate all other values. -/
theorem exists_top_finset {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℝ) (q : ℕ)
    (hq : q ≤ Fintype.card α) :
    ∃ B : Finset α, B.card = q ∧ ∀ i ∈ B, ∀ j ∉ B, a j ≤ a i := by
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image (Finset.univ.powersetCard q)
    (fun B => ∑ i ∈ B, a i) (Finset.powersetCard_nonempty.2 (by simpa using hq))
  rw [Finset.mem_powersetCard] at hB
  refine ⟨B, hB.2, fun i hi j hj => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hjB : j ∉ B.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  have hmem : insert j (B.erase i) ∈ Finset.univ.powersetCard q := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hjB, Finset.card_erase_of_mem hi, hB.2]
    have : 1 ≤ q := hB.2 ▸ Finset.card_pos.2 ⟨i, hi⟩
    omega
  have h1 := hmax _ hmem
  rw [Finset.sum_insert hjB] at h1
  have h2 := Finset.add_sum_erase B a hi
  linarith

section Selector

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d} {T : ℕ}
  {E : PseudoExpectation (PVar n d ι) 8} (hE : E.Satisfies (progSystem eqs X T))
include hE

/-- **Lemma 10.23** (`lem:sparse-selector`), in pseudoexpectation form, applied to
`bᵢ = 1 - wᵢw⋆ᵢ` and `q = T + ∑ᵢ (1 - w⋆ᵢ)`: if `aᵢ ≥ 0`, `q < n` and `∑_{i ∈ B} aᵢ ≤ κ` for every
`|B| ≤ q`, then `Ẽ[∑ᵢ aᵢ bᵢ] ≤ κ`. The certificate is the identity (10.13) of the paper with a
dominating `q`-set in place of a sorted order. -/
theorem pE_selector (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (κ : ℝ) (q : ℕ)
    (hq : (q : ℝ) = T + ∑ i, (1 - wStar X Xs i)) (hqn : q < n)
    (hκ : ∀ B : Finset (Fin n), B.card ≤ q → ∑ i ∈ B, a i ≤ κ) :
    E (∑ i, C (a i) * bP (wStar X Xs) i) ≤ κ := by
  classical
  set b := bP (d := d) (ι := ι) (wStar X Xs)
  obtain ⟨B, hBc, hBtop⟩ := exists_top_finset a q (by simpa using hqn.le)
  have hne : (Finset.univ \ B).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := Finset.card_le_card h
    simp [hBc] at this
    omega
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.univ \ B) a hne
  set t := a j₀
  have ht0 : 0 ≤ t := ha j₀
  have hBt : ∀ i ∈ B, t ≤ a i := fun i hi =>
    hBtop i hi j₀ (Finset.mem_sdiff.1 hj₀).2
  have hBct : ∀ j ∉ B, a j ≤ t := fun j hj => hmax j (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj⟩)
  -- the three sum-of-squares terms
  have h1 : 0 ≤ E (C ((T : ℝ) + ∑ i, (1 - wStar X Xs i)) - ∑ i, b i) := by
    simpa using pE_sq_mul_slack hE (p := 1) DegLE.one
  have h2 : ∀ i, 0 ≤ E (1 - b i) := fun i => by
    simpa using pE_sq_mul_one_sub_b hE (p := 1) DegLE.one i
  have h3 : ∀ i, 0 ≤ E (b i) := fun i => by
    simpa using pE_sq_mul_b hE (p := 1) DegLE.one i
  have hκB : ∑ i ∈ B, a i ≤ κ := hκ B hBc.le
  -- the identity (10.13)
  have hlin : E (∑ i, C (a i) * b i) = ∑ i, a i * E (b i) := by
    rw [map_sum]; simp [PseudoExpectation.map_C_mul]
  have hE1 : ∀ i, E (1 - b i) = 1 - E (b i) := fun i => by rw [map_sub, PseudoExpectation.map_one]
  have hslack : E (C ((T : ℝ) + ∑ i, (1 - wStar X Xs i)) - ∑ i, b i) =
      q - ∑ i, E (b i) := by
    rw [map_sub, PseudoExpectation.map_C, map_sum, hq]
  rw [hslack] at h1
  rw [hlin]
  have hsplit : ∀ F : Fin n → ℝ, ∑ i, F i = ∑ i ∈ B, F i + ∑ i ∈ Finset.univ \ B, F i := fun F => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have key : κ - ∑ i, a i * E (b i) =
      t * (q - ∑ i, E (b i)) + ∑ i ∈ B, (a i - t) * (1 - E (b i)) +
        ∑ j ∈ Finset.univ \ B, (t - a j) * E (b j) + (κ - ∑ i ∈ B, a i) := by
    rw [hsplit (fun i => a i * E (b i)), hsplit (fun i => E (b i))]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_one, ← Finset.mul_sum, mul_add]
    rw [Finset.sum_const, hBc, nsmul_eq_mul]
    ring
  have : 0 ≤ κ - ∑ i, a i * E (b i) := by
    rw [key]
    refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg ht0 h1) ?_) ?_) (by linarith)
    · exact Finset.sum_nonneg fun i hi => mul_nonneg (by linarith [hBt i hi]) (by linarith [h2 i, hE1 i])
    · exact Finset.sum_nonneg fun j hj => mul_nonneg (by linarith [hBct j (Finset.mem_sdiff.1 hj).2]) (h3 j)
  linarith

end Selector

end SparseMean
