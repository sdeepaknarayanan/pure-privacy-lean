import SparseMean.Deficit.Oracle
import SparseMean.Deficit.Restrict
import SparseMean.SoS.DK
import SumOfSquaresSolver.Spec

/-!
# The deficit program `𝒫^L_T` as a problem of sos-lean's solver

`DEFICIT.md` §1.2 and §4.1. The program `sys P eqs X T` lives in the variables
`DVar n d (DKAux d k)`; the solver reads problems in the variables `Fin N` with polynomials given as
lists of terms (`SoS.Solver.RawPoly`). With rational data (`QPar`, records `Xq`, threshold `T`,
point `θ`, and a rational `s̄` with `s̄ = 1 + η₀ log(1/η₀)` in place of the constant of `dkEqs`):

* `idx n d k : DVar n d (DKAux d k) ≃ Fin (numVars n d)`: an explicit enumeration (`idx_w`,
  `idx_y`, `idx_aux`, `idx_cand`, `idx_lam`; the monomials of `Mon d t` are numbered by their
  position in the computable list `monsL (d + d) t`, `monEquiv`).
* `ineqR`, `eqR` (with `dkR`, the coefficients of `b - h` at the monomials of degree at most `4`,
  computed by computable arithmetic on raw polynomials, `TPoly`), `defProblem` (objective
  `‖A Ẽ[μ̃] - θ‖²`), `profProblem` (objective `0`): computable functions of the rational inputs.
* Item 3: `system_ineq`, `system_eq` (the equations agree up to the zero equation),
  `approxSatisfies_mkProblem_iff`, `objective_defProblem`.
* Item 4: `valid_defProblem`, `valid_profProblem` (`n ≥ 2`, `d ≥ 1`, `R ≠ 0`, `0 ≤` ball constant).
* Item 5: `solverAnswer_defProblem`, `solverAnswer_profProblem`: a `Correct` output gives
  `SolverAnswer` on `𝒫^L_T` for the pseudoexpectation `readAns` read from it and transported along
  `idx`.

The sparsity `k` of the DKKPP22 encoding (`DKAux d k`, `dkEqs n d k η₀`) is an argument of its own;
the top-`k` constraint uses `Q.k`.
-/

open MvPolynomial SoS SoS.Solver
open scoped BigOperators

namespace SparseMean.TM

/-! ### Raw polynomials: arithmetic on lists of terms -/

/-- The pointwise sum of two exponent lists (missing entries are `0`). -/
def addE : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: addE l l'

theorem getD_addE : ∀ (l l' : List ℕ) (i : ℕ), (addE l l').getD i 0 = l.getD i 0 + l'.getD i 0
  | [], l, i => by simp [addE]
  | a :: l, [], i => by simp [addE]
  | a :: l, b :: l', 0 => by simp [addE]
  | a :: l, b :: l', i + 1 => by
    simp only [addE, List.getD_cons_succ]; exact getD_addE l l' i

/-- The exponent list `e` at the position `v`, `0` elsewhere. -/
def expAt (v e : ℕ) : List ℕ := List.replicate v 0 ++ [e]

theorem getD_expAt (v e i : ℕ) : (expAt v e).getD i 0 = if i = v then e else 0 := by
  induction v generalizing i with
  | zero => cases i <;> simp [expAt]
  | succ v ih =>
    cases i with
    | zero => simp [expAt, List.replicate_succ]
    | succ i =>
      have := ih i
      simp only [expAt, List.replicate_succ, List.cons_append, List.getD_cons_succ] at this ⊢
      rw [this]; simp

/-- The constant `c`. -/
def rC (c : ℚ) : RawPoly := [([], c)]

/-- The variable with index `v`. -/
def rX (v : ℕ) : RawPoly := [(expAt v 1, 1)]

/-- `c p`. -/
def rsmul (c : ℚ) (p : RawPoly) : RawPoly := p.map fun t => (t.1, c * t.2)

/-- `p q`. -/
def rmul (p q : RawPoly) : RawPoly := p.flatMap fun s => q.map fun t => (addE s.1 t.1, s.2 * t.2)

/-- `p - q`. -/
def rsub (p q : RawPoly) : RawPoly := p ++ rsmul (-1) q

section RawLemmas

variable {N : ℕ}

theorem toPoly_nil : RawPoly.toPoly N [] = 0 := by simp [RawPoly.toPoly]

theorem toPoly_append (p q : RawPoly) :
    RawPoly.toPoly N (p ++ q) = RawPoly.toPoly N p + RawPoly.toPoly N q := by
  simp [RawPoly.toPoly]

theorem toPoly_cons (t : List ℕ × ℚ) (p : RawPoly) :
    RawPoly.toPoly N (t :: p) =
      C (t.2 : ℝ) * (∏ i : Fin N, X i ^ t.1.getD i 0) + RawPoly.toPoly N p := by
  simp [RawPoly.toPoly]

theorem toPoly_rC (c : ℚ) : RawPoly.toPoly N (rC c) = C (c : ℝ) := by
  simp [rC, RawPoly.toPoly]

theorem prod_X_pow_expAt (v : Fin N) (e : ℕ) :
    (∏ i : Fin N, (X i : MvPolynomial (Fin N) ℝ) ^ (expAt v e).getD i 0) = X v ^ e := by
  simp_rw [getD_expAt, Fin.val_eq_val, pow_ite, pow_zero]
  simp

theorem toPoly_rX (v : Fin N) : RawPoly.toPoly N (rX v) = X v := by
  rw [rX, toPoly_cons, toPoly_nil, prod_X_pow_expAt]; simp

theorem toPoly_rsmul (c : ℚ) (p : RawPoly) :
    RawPoly.toPoly N (rsmul c p) = C (c : ℝ) * RawPoly.toPoly N p := by
  induction p with
  | nil => simp [rsmul, toPoly_nil]
  | cons t p ih =>
    simp only [rsmul, List.map_cons] at ih ⊢
    rw [toPoly_cons, toPoly_cons, ih]
    push_cast
    rw [C_mul]; ring

theorem toPoly_rsub (p q : RawPoly) :
    RawPoly.toPoly N (rsub p q) = RawPoly.toPoly N p - RawPoly.toPoly N q := by
  rw [rsub, toPoly_append, toPoly_rsmul]; simp [sub_eq_add_neg]

theorem toPoly_flatMap {α : Type*} (l : List α) (g : α → RawPoly) :
    RawPoly.toPoly N (l.flatMap g) = (l.map fun a => RawPoly.toPoly N (g a)).sum := by
  induction l with
  | nil => simp [toPoly_nil]
  | cons a l ih => simp [List.flatMap_cons, toPoly_append, ih]

theorem toPoly_flatMap_finRange {m : ℕ} (g : Fin m → RawPoly) :
    RawPoly.toPoly N ((List.finRange m).flatMap g) = ∑ i, RawPoly.toPoly N (g i) := by
  rw [toPoly_flatMap, Fin.sum_univ_def]

theorem toPoly_mulTerm (s : List ℕ × ℚ) (q : RawPoly) :
    RawPoly.toPoly N (q.map fun t => (addE s.1 t.1, s.2 * t.2)) =
      RawPoly.toPoly N [s] * RawPoly.toPoly N q := by
  induction q with
  | nil => simp [toPoly_nil]
  | cons t q ih =>
    rw [List.map_cons, toPoly_cons, ih, toPoly_cons, toPoly_cons, toPoly_nil]
    simp only [getD_addE, pow_add, Finset.prod_mul_distrib]
    push_cast
    rw [C_mul]; ring

theorem toPoly_rmul (p q : RawPoly) :
    RawPoly.toPoly N (rmul p q) = RawPoly.toPoly N p * RawPoly.toPoly N q := by
  induction p with
  | nil => simp [rmul, toPoly_nil]
  | cons s p ih =>
    simp only [rmul, List.flatMap_cons] at ih ⊢
    rw [toPoly_append, toPoly_mulTerm, ih, toPoly_cons (p := p), toPoly_cons (p := [])]
    rw [toPoly_nil]; ring

end RawLemmas

/-! ### Polynomials in the free variables `F = (v, z)` with raw coefficients

The free variable `inl a` (`v_a`) has position `a`, and `inr a` (`z_a`) has position `d + a`
(`finSumFinEquiv`). -/

/-- Polynomials in `F` with raw coefficients: terms `(exponents of F, coefficient)`. -/
abbrev TPoly := List (List ℕ × RawPoly)

/-- The constant `p`. -/
def tC (p : RawPoly) : TPoly := [([], p)]

/-- The free variable at position `i`. -/
def tX (i : ℕ) : TPoly := [(expAt i 1, rC 1)]

/-- `c p`. -/
def tsmul (c : ℚ) (p : TPoly) : TPoly := p.map fun t => (t.1, rsmul c t.2)

/-- `p q`. -/
def tmul (p q : TPoly) : TPoly := p.flatMap fun s => q.map fun t => (addE s.1 t.1, rmul s.2 t.2)

/-- `p - q`. -/
def tsub (p q : TPoly) : TPoly := p ++ tsmul (-1) q

/-- The coefficient of the monomial with exponents `m` (positions below `D`). -/
def tcoeff (D : ℕ) (p : TPoly) (m : List ℕ) : RawPoly :=
  p.flatMap fun t => if (List.range D).all (fun i => t.1.getD i 0 == m.getD i 0) then t.2 else []

theorem coeff_add'' {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

section TLemmas

variable {N d : ℕ}

/-- The monomial of `F` with exponent list `e`. -/
noncomputable def fmon (d : ℕ) (e : List ℕ) : FVar d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => e.getD (finSumFinEquiv x : ℕ) 0

@[simp] theorem fmon_apply (e : List ℕ) (x : FVar d) :
    fmon d e x = e.getD (finSumFinEquiv x : ℕ) 0 := rfl

theorem fmon_nil : fmon d [] = 0 := by ext x; simp

theorem fmon_addE (e e' : List ℕ) : fmon d (addE e e') = fmon d e + fmon d e' := by
  ext x; rw [fmon_apply, Finsupp.add_apply, fmon_apply, fmon_apply, getD_addE]

theorem fmon_expAt (x : FVar d) : fmon d (expAt (finSumFinEquiv x) 1) = Finsupp.single x 1 := by
  ext y
  rw [fmon_apply, getD_expAt, Finsupp.single_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right, ite_eq_right h]
    intro h'
    exact h (finSumFinEquiv.injective (Fin.ext h')).symm

theorem fmon_eq_iff (e m : List ℕ) :
    fmon d e = fmon d m ↔ (List.range (d + d)).all (fun i => e.getD i 0 == m.getD i 0) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := congrArg (· (finSumFinEquiv.symm ⟨i, List.mem_range.1 hi⟩)) h
    simp only [fmon_apply, Equiv.apply_symm_apply] at this
    simpa using this
  · intro h
    ext x
    have := h (finSumFinEquiv x) (List.mem_range.2 (finSumFinEquiv x).isLt)
    simpa using this

/-- The meaning of a `TPoly`. -/
noncomputable def tPsi (N d : ℕ) (p : TPoly) : MvPolynomial (FVar d) (MvPolynomial (Fin N) ℝ) :=
  (p.map fun t => monomial (fmon d t.1) (RawPoly.toPoly N t.2)).sum

theorem tPsi_nil : tPsi N d [] = 0 := by simp [tPsi]

theorem tPsi_append (p q : TPoly) : tPsi N d (p ++ q) = tPsi N d p + tPsi N d q := by
  simp [tPsi]

theorem tPsi_cons (t : List ℕ × RawPoly) (p : TPoly) :
    tPsi N d (t :: p) = monomial (fmon d t.1) (RawPoly.toPoly N t.2) + tPsi N d p := by
  simp [tPsi]

theorem tPsi_tC (r : RawPoly) : tPsi N d (tC r) = C (RawPoly.toPoly N r) := by
  simp [tC, tPsi, fmon_nil]

theorem tPsi_tX (x : FVar d) : tPsi N d (tX (finSumFinEquiv x)) = X x := by
  simp [tX, tPsi, fmon_expAt, toPoly_rC, X]

theorem tPsi_tsmul (c : ℚ) (p : TPoly) : tPsi N d (tsmul c p) = C (C (c : ℝ)) * tPsi N d p := by
  induction p with
  | nil => simp [tsmul, tPsi_nil]
  | cons t p ih =>
    simp only [tsmul, List.map_cons] at ih ⊢
    rw [tPsi_cons, tPsi_cons, ih, toPoly_rsmul, mul_add, C_mul_monomial]

theorem tPsi_tsub (p q : TPoly) : tPsi N d (tsub p q) = tPsi N d p - tPsi N d q := by
  rw [tsub, tPsi_append, tPsi_tsmul, sub_eq_add_neg]
  simp only [Rat.cast_neg, Rat.cast_one, map_neg, map_one]
  ring

theorem tPsi_flatMap {α : Type*} (l : List α) (g : α → TPoly) :
    tPsi N d (l.flatMap g) = (l.map fun a => tPsi N d (g a)).sum := by
  induction l with
  | nil => simp [tPsi_nil]
  | cons a l ih => simp [List.flatMap_cons, tPsi_append, ih]

theorem tPsi_flatMap_finRange {m : ℕ} (g : Fin m → TPoly) :
    tPsi N d ((List.finRange m).flatMap g) = ∑ i, tPsi N d (g i) := by
  rw [tPsi_flatMap, Fin.sum_univ_def]

theorem tPsi_map_finRange {m : ℕ} (g : Fin m → List ℕ × RawPoly) :
    tPsi N d ((List.finRange m).map g) =
      ∑ i, monomial (fmon d (g i).1) (RawPoly.toPoly N (g i).2) := by
  rw [tPsi, List.map_map, Fin.sum_univ_def]; rfl

theorem tPsi_mulTerm (s : List ℕ × RawPoly) (q : TPoly) :
    tPsi N d (q.map fun t => (addE s.1 t.1, rmul s.2 t.2)) = tPsi N d [s] * tPsi N d q := by
  induction q with
  | nil => simp [tPsi_nil]
  | cons t q ih =>
    rw [List.map_cons, tPsi_cons, ih, tPsi_cons, tPsi_cons, tPsi_nil]
    simp only [fmon_addE, toPoly_rmul, add_zero, ← monomial_mul_monomial]
    ring

theorem tPsi_tmul (p q : TPoly) : tPsi N d (tmul p q) = tPsi N d p * tPsi N d q := by
  induction p with
  | nil => simp [tmul, tPsi_nil]
  | cons s p ih =>
    simp only [tmul, List.flatMap_cons] at ih ⊢
    rw [tPsi_append, tPsi_mulTerm, ih, tPsi_cons (p := p), tPsi_cons (p := []), tPsi_nil]
    ring

theorem coeff_tPsi (p : TPoly) (m : List ℕ) :
    (tPsi N d p).coeff (fmon d m) = RawPoly.toPoly N (tcoeff (d + d) p m) := by
  classical
  induction p with
  | nil => simp [tcoeff, tPsi_nil, toPoly_nil]
  | cons t p ih =>
    simp only [tcoeff, List.flatMap_cons] at ih ⊢
    rw [tPsi_cons, coeff_add'', ih, toPoly_append, coeff_monomial]
    congr 1
    by_cases h : (List.range (d + d)).all (fun i => t.1.getD i 0 == m.getD i 0) = true
    · rw [ite_eq_left ((fmon_eq_iff _ _).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((fmon_eq_iff _ _).1 h')), ite_eq_right h, toPoly_nil]

end TLemmas

/-! ### Monomials of bounded degree as exponent lists -/

/-- The exponent lists of length `D` with sum at most `t`. -/
def monsL : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | D + 1, t => (List.range (t + 1)).flatMap fun e => (monsL D (t - e)).map (e :: ·)

theorem mem_monsL : ∀ {D t : ℕ} {l : List ℕ}, l ∈ monsL D t ↔ l.length = D ∧ l.sum ≤ t
  | 0, t, l => by
    simp only [monsL, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | D + 1, t, l => by
    simp only [monsL, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨e, he, l', hl', rfl⟩
      rw [mem_monsL] at hl'
      simp only [List.length_cons, List.sum_cons]
      omega
    · rintro ⟨hlen, hsum⟩
      cases l with
      | nil => simp at hlen
      | cons e l' =>
        simp only [List.length_cons, List.sum_cons] at hlen hsum
        exact ⟨e, by omega, l', mem_monsL.2 ⟨by omega, by omega⟩, rfl⟩

theorem nodup_monsL : ∀ D t : ℕ, (monsL D t).Nodup
  | 0, t => by simp [monsL]
  | D + 1, t => by
    rw [monsL, List.nodup_flatMap]
    refine ⟨fun e _ => (nodup_monsL D _).map List.cons_injective, ?_⟩
    refine List.Pairwise.imp (fun {a b} hab => ?_) List.nodup_range
    intro x hx hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, h⟩ := List.mem_map.1 hy
    exact hab (List.cons.inj h).1.symm

theorem sum_getD_eq {D : ℕ} (l : List ℕ) (hl : l.length = D) :
    ∑ i : Fin D, l.getD i 0 = l.sum := by
  subst hl
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD]

theorem degree_fmon {d : ℕ} (l : List ℕ) (hl : l.length = d + d) : (fmon d l).degree = l.sum := by
  rw [Finsupp.degree_eq_sum, ← sum_getD_eq l hl]
  exact Fintype.sum_equiv finSumFinEquiv _ _ fun x => by simp

/-- The monomials of degree at most `t` and the exponent lists in `monsL (d + d) t`. -/
noncomputable def monToList (d t : ℕ) : Mon d t ≃ {l // l ∈ monsL (d + d) t} where
  toFun m := ⟨List.ofFn fun i : Fin (d + d) => m.1 (finSumFinEquiv.symm i), mem_monsL.2
    ⟨by simp, by
      rw [List.sum_ofFn, show ∑ i : Fin (d + d), m.1 (finSumFinEquiv.symm i) = m.1.degree by
        rw [Finsupp.degree_eq_sum]; exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ => rfl]
      exact mem_monSet.1 m.2⟩⟩
  invFun l := ⟨fmon d l.1, mem_monSet.2 (by
    rw [degree_fmon _ (mem_monsL.1 l.2).1]; exact (mem_monsL.1 l.2).2)⟩
  left_inv m := Subtype.ext (by
    ext x
    simp [List.getD_eq_getElem?_getD])
  right_inv l := Subtype.ext (by
    have hlen := (mem_monsL.1 l.2).1
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2])

/-- **The enumeration of the monomials of degree at most `t`**, by their position in
`monsL (d + d) t`. -/
noncomputable def monEquiv (d t : ℕ) : Mon d t ≃ Fin (monsL (d + d) t).length :=
  (monToList d t).trans (List.Nodup.getEquiv _ (nodup_monsL _ _)).symm

theorem monEquiv_symm_val (d t : ℕ) (r : Fin (monsL (d + d) t).length) :
    ((monEquiv d t).symm r).1 = fmon d ((monsL (d + d) t).getD r []) := by
  simp [monEquiv, monToList, List.getD_eq_getElem?_getD]

/-! ### The degrees of the axioms of `𝒜_k` -/

/-- The degree of every equality axiom of `𝒜_k`. -/
def axDeg (d : ℕ) : ℕ := if d = 0 then 0 else 2

/-- `(4 - deg g)/2` for `g = k - ∑ zᵢ`. -/
def qd (d : ℕ) : ℕ := if d = 0 then 2 else 1

theorem totalDegree_axPoly {d : ℕ} (l : AxIdx d) : (axPoly l).totalDegree = axDeg d := by
  by_cases hd : d = 0
  · subst hd
    rcases l with i | i | u
    · exact i.elim0
    · exact i.elim0
    · simp [axPoly, axDeg]
  · rw [axDeg, ite_eq_right hd]
    exact le_antisymm (totalDegree_axPoly_le l) (two_le_totalDegree_axPoly (by omega) l)

theorem qdeg'_eq (d k : ℕ) : qdeg' d k = qd d := by
  unfold qdeg' qd
  by_cases hd : d = 0
  · subst hd
    have : gPoly 0 k = C (k : ℝ) := by simp [gPoly]
    rw [this, totalDegree_C]; rfl
  · rw [ite_eq_right hd]
    have h1 := totalDegree_gPoly_le (d := d) k
    have h2 : (gPoly d k).totalDegree ≠ 0 := by
      intro h0
      have hc := totalDegree_eq_zero_iff_eq_C.1 h0
      have e0 := congrArg (eval (fun _ => (0 : ℝ))) hc
      have e1 := congrArg (eval (fun _ => (1 : ℝ))) hc
      simp only [gPoly, zX, map_sub, eval_C, map_sum, eval_X, Finset.sum_const_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at e0 e1
      have : (d : ℝ) = 0 := by linarith
      exact hd (by exact_mod_cast this)
    omega

/-! ### The enumeration of the variables -/

/-- `|Mon (4 - deg aₗ)|`. -/
def L1 (d : ℕ) : ℕ := (monsL (d + d) (4 - axDeg d)).length
/-- `|Mon 2|`. -/
def L2 (d : ℕ) : ℕ := (monsL (d + d) 2).length
/-- `|Mon ((4 - deg g)/2)|`. -/
def L3 (d : ℕ) : ℕ := (monsL (d + d) (qd d)).length

/-- The number of auxiliary variables of the DKKPP22 encoding. -/
def auxCount (d : ℕ) : ℕ := (d + (d + 1)) * L1 d + (L2 d * L2 d + L3 d * L3 d)

/-- The equality axioms of `𝒜_k`, in the order `zᵢ² - zᵢ`, `vᵢzᵢ - vᵢ`, `∑ vᵢ² - 1`. -/
def axEquiv (d : ℕ) : AxIdx d ≃ Fin (d + (d + 1)) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)).trans finSumFinEquiv

/-- The position of an axiom. -/
def axRank {d : ℕ} : AxIdx d → ℕ
  | Sum.inl i => i
  | Sum.inr (Sum.inl i) => d + i
  | Sum.inr (Sum.inr _) => d + d

@[simp] theorem axEquiv_val {d : ℕ} (l : AxIdx d) : (axEquiv d l : ℕ) = axRank l := by
  rcases l with i | i | u <;> simp [axEquiv, axRank]

/-- The list of the axioms, in the order of `axEquiv`. -/
def axList (d : ℕ) : List (AxIdx d) :=
  (List.finRange d).map Sum.inl ++ (List.finRange d).map (fun i => Sum.inr (Sum.inl i)) ++
    [Sum.inr (Sum.inr ())]

theorem sum_axIdx {M : Type*} [AddCommMonoid M] {d : ℕ} (f : AxIdx d → M) :
    ∑ l, f l = ((axList d).map f).sum := by
  simp [axList, Fintype.sum_sum_type, Fin.sum_univ_def, List.map_map]
  rfl

/-- `Mon (4 - deg aₗ)`, numbered. -/
noncomputable def monEquivAx {d : ℕ} (l : AxIdx d) :
    Mon d (4 - (axPoly l).totalDegree) ≃ Fin (L1 d) :=
  (monEquiv d _).trans (finCongr (by rw [L1, totalDegree_axPoly]))

/-- `Mon ((4 - deg g)/2)`, numbered. -/
noncomputable def monEquivQ (d k : ℕ) : Mon d (qdeg' d k) ≃ Fin (L3 d) :=
  (monEquiv d _).trans (finCongr (by rw [L3, qdeg'_eq]))

theorem monEquivAx_symm_val {d : ℕ} (l : AxIdx d) (r : Fin (L1 d)) :
    ((monEquivAx l).symm r).1 = fmon d ((monsL (d + d) (4 - axDeg d)).getD r []) := by
  rw [monEquivAx, Equiv.symm_trans_apply, monEquiv_symm_val, finCongr_symm, finCongr_apply,
    Fin.val_cast, totalDegree_axPoly]

/-- `Mon 2`, numbered. -/
noncomputable def monEquiv2 (d : ℕ) : Mon d 2 ≃ Fin (L2 d) :=
  (monEquiv d 2).trans (finCongr (show (monsL (d + d) 2).length = L2 d from rfl))

theorem monEquiv2_symm_val (d : ℕ) (r : Fin (L2 d)) :
    ((monEquiv2 d).symm r).1 = fmon d ((monsL (d + d) 2).getD r []) :=
  monEquiv_symm_val d 2 r

theorem monEquivQ_symm_val (d k : ℕ) (r : Fin (L3 d)) :
    ((monEquivQ d k).symm r).1 = fmon d ((monsL (d + d) (qd d)).getD r []) := by
  rw [monEquivQ, Equiv.symm_trans_apply, monEquiv_symm_val, finCongr_symm, finCongr_apply,
    Fin.val_cast, qdeg'_eq]

/-- The coefficients of the `pₗ`, numbered. -/
noncomputable def auxEquivP (d : ℕ) :
    (Σ l : AxIdx d, Mon d (4 - (axPoly l).totalDegree)) ≃ Fin ((d + (d + 1)) * L1 d) :=
  (Equiv.sigmaCongrRight monEquivAx).trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodCongr (axEquiv d) (Equiv.refl _)).trans finProdFinEquiv))

/-- The coefficients of the `qⱼ`, numbered. -/
noncomputable def auxEquivQ (d : ℕ) : Mon d 2 × Mon d 2 ≃ Fin (L2 d * L2 d) :=
  (Equiv.prodCongr (monEquiv2 d) (monEquiv2 d)).trans finProdFinEquiv

/-- The coefficients of the `q'ⱼ`, numbered. -/
noncomputable def auxEquivQ' (d k : ℕ) : Mon d (qdeg' d k) × Mon d (qdeg' d k) ≃ Fin (L3 d * L3 d) :=
  (Equiv.prodCongr (monEquivQ d k) (monEquivQ d k)).trans finProdFinEquiv

/-- **The enumeration of the auxiliary variables**: the coefficients of the `pₗ` (axiom-major),
then of the `qⱼ`, then of the `q'ⱼ` (square-major). -/
noncomputable def auxEquiv (d k : ℕ) : DKAux d k ≃ Fin (auxCount d) :=
  ((Equiv.sumCongr (auxEquivP d) ((Equiv.sumCongr (auxEquivQ d) (auxEquivQ' d k)).trans
    finSumFinEquiv)).trans finSumFinEquiv).trans
    (finCongr (show (d + (d + 1)) * L1 d + (L2 d * L2 d + L3 d * L3 d) = auxCount d from rfl))

theorem val_finCongr {a b : ℕ} (h : a = b) (x : Fin a) : (finCongr h x : ℕ) = x := rfl

theorem auxEquiv_p {d k : ℕ} (l : AxIdx d) (r : Fin (L1 d)) :
    (auxEquiv d k (Sum.inl ⟨l, (monEquivAx l).symm r⟩) : ℕ) = r + L1 d * axRank l := by
  simp only [auxEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
  rw [val_finCongr]
  simp [auxEquivP, Equiv.sigmaEquivProd, finProdFinEquiv_apply_val]

theorem auxEquiv_q {d k : ℕ} (j r : Fin (L2 d)) :
    (auxEquiv d k (Sum.inr (Sum.inl ((monEquiv2 d).symm j, (monEquiv2 d).symm r))) : ℕ) =
      (d + (d + 1)) * L1 d + (r + L2 d * j) := by
  simp only [auxEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl]
  rw [val_finCongr]
  simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd, Fin.val_castAdd,
    auxEquivQ, Equiv.trans_apply, finProdFinEquiv_apply_val, Equiv.prodCongr_apply,
    Prod.map, Equiv.apply_symm_apply]

theorem auxEquiv_q' {d k : ℕ} (j r : Fin (L3 d)) :
    (auxEquiv d k (Sum.inr (Sum.inr ((monEquivQ d k).symm j, (monEquivQ d k).symm r))) : ℕ) =
      (d + (d + 1)) * L1 d + (L2 d * L2 d + (r + L3 d * j)) := by
  simp only [auxEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
  rw [val_finCongr]
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd,
    auxEquivQ', Equiv.trans_apply, finProdFinEquiv_apply_val, Equiv.prodCongr_apply,
    Prod.map, Equiv.apply_symm_apply]

/-- The number of variables: `w`, `Y`, the auxiliaries, `μ̃, s, y, t`, `λ`. -/
def numVars (n d : ℕ) : ℕ := n + (n * d + auxCount d) + (4 * d + 1)

/-- The position of the first candidate variable. -/
def cBase (n d : ℕ) : ℕ := n + (n * d + auxCount d)

open SparseMean.Deficit

/-- **The enumeration of the variables** `DVar n d (DKAux d k)`: `wᵢ ↦ i`, `Y_{ia} ↦ n + a + d i`,
the auxiliaries next (`auxEquiv`), then `μ̃, s, y, t` (`cBase + j + d q`), and `λ` last. -/
noncomputable def idx (n d k : ℕ) : DVar n d (DKAux d k) ≃ Fin (numVars n d) :=
  ((Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl (Fin n))
      ((Equiv.sumCongr finProdFinEquiv (auxEquiv d k)).trans finSumFinEquiv)).trans finSumFinEquiv)
    ((Equiv.sumCongr finProdFinEquiv finOneEquiv.symm).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans
    (finCongr (show n + (n * d + auxCount d) + (4 * d + 1) = numVars n d from rfl))

section Idx

variable {n d k : ℕ}

theorem idx_w (i : Fin n) : (idx n d k (Sum.inl (Sum.inl i)) : ℕ) = i := by
  simp only [idx, Equiv.trans_apply]; rw [val_finCongr]; simp

theorem idx_y (i : Fin n) (a : Fin d) :
    (idx n d k (Sum.inl (Sum.inr (Sum.inl (i, a)))) : ℕ) = n + (a + d * i) := by
  simp only [idx, Equiv.trans_apply]; rw [val_finCongr]; simp [finProdFinEquiv_apply_val]

theorem idx_aux (x : DKAux d k) :
    (idx n d k (Sum.inl (Sum.inr (Sum.inr x))) : ℕ) = n + (n * d + auxEquiv d k x) := by
  simp only [idx, Equiv.trans_apply]; rw [val_finCongr]; simp

theorem idx_cand (q : Fin 4) (j : Fin d) :
    (idx n d k (Sum.inr (Sum.inl (q, j))) : ℕ) = cBase n d + (j + d * q) := by
  simp only [idx, Equiv.trans_apply]; rw [val_finCongr]; simp [finProdFinEquiv_apply_val, cBase]

theorem idx_lam : (idx n d k (Sum.inr (Sum.inr ())) : ℕ) = cBase n d + 4 * d := by
  simp only [idx, Equiv.trans_apply]; rw [val_finCongr]; simp [cBase]

end Idx

/-! ### The rational data -/

/-- The public parameters of the deficit with rational entries (`Params` with `ℚ` for `ℝ`). -/
structure QPar (d m : ℕ) where
  k : ℕ
  R : ℚ
  L : ℚ
  psiB : ℚ
  ball : ℚ
  r : ℚ
  nuc : ℚ
  nur : ℚ
  kappa : ℕ
  A : Fin m → Fin d → ℚ

/-- The real parameters of rational ones. -/
def QPar.toParams {d m : ℕ} (Q : QPar d m) : Params d m :=
  ⟨Q.k, Q.R, Q.L, Q.psiB, Q.ball, Q.r, Q.nuc, Q.nur, Q.kappa, fun i j => (Q.A i j : ℝ)⟩

/-- Rational records as points of `ℝ^d`. -/
noncomputable def vecOf {n d : ℕ} (Xq : Fin n → Fin d → ℚ) : Fin n → Vec d :=
  fun i => WithLp.toLp 2 fun a => (Xq i a : ℝ)

/-! ### The raw constraints -/

/-- The position of `Y_{ia}`. -/
def yPos (n d i a : ℕ) : ℕ := n + (a + d * i)

/-- The position of the candidate variable `(q, j)`. -/
def cPos (n d q j : ℕ) : ℕ := cBase n d + (j + d * q)

/-- The position of `λ`. -/
def lamPos (n d : ℕ) : ℕ := cBase n d + 4 * d

/-- The ball `B - ∑ᵥ v²` over all `N` variables. -/
def ballR (N : ℕ) (B : ℚ) : RawPoly := ([], B) :: (List.finRange N).map fun v : Fin N => (expAt v 2, -1)

/-- `∑ᵢ wᵢ - n + T`. -/
def cardR (n : ℕ) (T : ℚ) : RawPoly := (List.finRange n).flatMap (fun i : Fin n => rX i) ++ rC (T - n)

/-- The candidate variable `(q, j)`. -/
def candR (n d q j : ℕ) : RawPoly := rX (cPos n d q j)

/-- `L - ∑ⱼ sⱼ`. -/
def gLR (n d : ℕ) (L : ℚ) : RawPoly :=
  rsub (rC L) ((List.finRange d).flatMap fun j : Fin d => candR n d 1 j)

/-- `R² - ‖μ̃‖²`. -/
def normRR (n d : ℕ) (R : ℚ) : RawPoly :=
  rsub (rC (R ^ 2)) ((List.finRange d).flatMap fun j : Fin d => rmul (candR n d 0 j) (candR n d 0 j))

/-- `(A μ̃)ᵢ`. -/
def sketchR (n d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (i : Fin m) : RawPoly :=
  (List.finRange d).flatMap fun j : Fin d => rsmul (A i j) (candR n d 0 j)

/-- `4R² - ‖A μ̃‖²`. -/
def normAR (n d : ℕ) {m : ℕ} (R : ℚ) (A : Fin m → Fin d → ℚ) : RawPoly :=
  rsub (rC (4 * R ^ 2))
    ((List.finRange m).flatMap fun i => rmul (sketchR n d A i) (sketchR n d A i))

/-- `ψ̄² - kλ - ∑ⱼ tⱼ`. -/
def topKR (n d : ℕ) (psiB : ℚ) (k : ℕ) : RawPoly :=
  rsub (rsub (rC (psiB ^ 2)) (rsmul k (rX (lamPos n d))))
    ((List.finRange d).flatMap fun j : Fin d => candR n d 3 j)

/-- `μⱼ(Y) = (1/n) ∑ᵢ Y_{ij}`. -/
def meanR (n d a : ℕ) : RawPoly :=
  rsmul (1 / (n : ℚ)) ((List.finRange n).flatMap fun i : Fin n => rX (yPos n d i a))

/-- `yⱼ - (μ̃ⱼ - μⱼ(Y))²`. -/
def yyR (n d j : ℕ) : RawPoly :=
  rsub (candR n d 2 j)
    (rmul (rsub (candR n d 0 j) (meanR n d j)) (rsub (candR n d 0 j) (meanR n d j)))

/-- `tⱼ - yⱼ + λ`. -/
def tlR (n d j : ℕ) : RawPoly := rsub (candR n d 3 j) (candR n d 2 j) ++ rX (lamPos n d)

/-- **The inequalities of `𝒫^L_T`**, in the order of `ineqD`. -/
def ineqR (n d : ℕ) {m : ℕ} (Q : QPar d m) (T : ℚ) : List RawPoly :=
  [ballR (numVars n d) Q.ball, cardR n T, gLR n d Q.L, normRR n d Q.R, normAR n d Q.R Q.A,
    topKR n d Q.psiB Q.k] ++
  (List.finRange n).map (fun i : Fin n => rX i) ++
  (List.finRange n).map (fun i : Fin n => rsub (rC 1) (rX i)) ++
  (List.finRange d).map (fun j : Fin d => rsub (candR n d 1 j) (candR n d 0 j)) ++
  (List.finRange d).map (fun j : Fin d => candR n d 1 j ++ candR n d 0 j) ++
  (List.finRange d).map (fun j : Fin d => yyR n d j) ++
  (List.finRange d).map (fun j : Fin d => candR n d 3 j) ++
  (List.finRange d).map (fun j : Fin d => tlR n d j)

/-- **The inequalities of `𝒫^L_T`** as a list of polynomials in `DVar`. -/
noncomputable def ineqD (n d : ℕ) {m : ℕ} (ι : Type) [Fintype ι] (P : Params d m) (T : ℝ) :
    List (MvPolynomial (DVar n d ι) ℝ) :=
  [ballP P.ball, cardD T, gL P.L, normR P.R, normA P.R P.A, topK P.psiB P.k] ++
  (List.finRange n).map (fun i => wD i) ++ (List.finRange n).map (fun i => 1 - wD i) ++
  (List.finRange d).map (fun j => sV j - muT j) ++ (List.finRange d).map (fun j => sV j + muT j) ++
  (List.finRange d).map (fun j => yT j - (muT j - meanD j) ^ 2) ++
  (List.finRange d).map (fun j => tV j) ++ (List.finRange d).map (fun j => tV j - yT j + lamV)

theorem mem_ineqD_iff {n d m : ℕ} {ι : Type} [Fintype ι] (P : Params d m) (T : ℝ)
    (p : MvPolynomial (DVar n d ι) ℝ) : p ∈ ineqD n d ι P T ↔ p ∈ ineqs P T := by
  simp only [ineqD, ineqs, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
    true_and, List.not_mem_nil, or_false, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_range]

/-! ### The raw inequalities stand for the inequalities of `𝒫^L_T` -/

section IneqCorrect

variable {n d k m : ℕ}

local notation "Nv" => numVars n d
local notation "ιk" => DKAux d k

theorem toPoly_rX_idx (v : DVar n d ιk) :
    RawPoly.toPoly Nv (rX (idx n d k v : ℕ)) = rename (idx n d k) (X v) := by
  rw [toPoly_rX, rename_X]

theorem toPoly_w (i : Fin n) :
    RawPoly.toPoly Nv (rX i) = rename (idx n d k) (wD (n := n) (d := d) (ι := ιk) i) := by
  rw [wD, ← toPoly_rX_idx, idx_w]

theorem toPoly_y (i : Fin n) (a : Fin d) :
    RawPoly.toPoly Nv (rX (yPos n d i a)) = rename (idx n d k) (yD (ι := ιk) i a) := by
  rw [yD, ← toPoly_rX_idx, idx_y, yPos]

theorem toPoly_cand (q : Fin 4) (j : Fin d) :
    RawPoly.toPoly Nv (candR n d q j) = rename (idx n d k) (cand (n := n) (ι := ιk) q j) := by
  rw [cand, ← toPoly_rX_idx, idx_cand, candR, cPos]

theorem toPoly_muT (j : Fin d) :
    RawPoly.toPoly Nv (candR n d 0 j) = rename (idx n d k) (muT (n := n) (ι := ιk) j) :=
  toPoly_cand 0 j

theorem toPoly_sV (j : Fin d) :
    RawPoly.toPoly Nv (candR n d 1 j) = rename (idx n d k) (sV (n := n) (ι := ιk) j) :=
  toPoly_cand 1 j

theorem toPoly_yT (j : Fin d) :
    RawPoly.toPoly Nv (candR n d 2 j) = rename (idx n d k) (yT (n := n) (ι := ιk) j) :=
  toPoly_cand 2 j

theorem toPoly_tV (j : Fin d) :
    RawPoly.toPoly Nv (candR n d 3 j) = rename (idx n d k) (tV (n := n) (ι := ιk) j) :=
  toPoly_cand 3 j

theorem toPoly_lam :
    RawPoly.toPoly Nv (rX (lamPos n d)) = rename (idx n d k) (lamV (n := n) (d := d) (ι := ιk)) := by
  rw [lamV, ← toPoly_rX_idx, idx_lam, lamPos]

/-- The raw ball is the ball over the `N` variables. -/
theorem toPoly_mapTerm {N : ℕ} {α : Type} (l : List α) (g : α → List ℕ × ℚ) :
    RawPoly.toPoly N (l.map g) = (l.map fun a => RawPoly.toPoly N [g a]).sum := by
  induction l with
  | nil => simp [toPoly_nil]
  | cons a l ih => rw [List.map_cons, toPoly_cons, ih]; simp [toPoly_cons, toPoly_nil]

theorem toPoly_ballR (N : ℕ) (B : ℚ) :
    RawPoly.toPoly N (ballR N B) = C (B : ℝ) - ∑ v : Fin N, X v ^ 2 := by
  rw [ballR, toPoly_cons, toPoly_mapTerm, ← Fin.sum_univ_def]
  simp only [toPoly_cons, toPoly_nil, prod_X_pow_expAt, List.getD_nil, pow_zero,
    Finset.prod_const_one, mul_one, add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  push_cast; simp

theorem rename_ballP (B : ℝ) :
    rename (idx n d k) (ballP (n := n) (d := d) (ι := ιk) B) = C B - ∑ v : Fin Nv, X v ^ 2 := by
  rw [ballP, map_sub, rename_C, map_sum]
  simp only [map_pow, rename_X]
  rw [Equiv.sum_comp (idx n d k) (fun v => (X v : MvPolynomial (Fin Nv) ℝ) ^ 2)]

theorem toPoly_cardR (T : ℚ) :
    RawPoly.toPoly Nv (cardR n T) = rename (idx n d k) (cardD (n := n) (d := d) (ι := ιk) T) := by
  rw [cardR, cardD, toPoly_append, toPoly_flatMap_finRange, toPoly_rC, map_add, map_sum, rename_C]
  simp only [toPoly_w (k := k)]
  push_cast; rfl

theorem toPoly_gLR (L : ℚ) :
    RawPoly.toPoly Nv (gLR n d L) = rename (idx n d k) (gL (n := n) (d := d) (ι := ιk) L) := by
  rw [gLR, gL, toPoly_rsub, toPoly_flatMap_finRange, toPoly_rC, map_sub, map_sum, rename_C]
  simp only [toPoly_sV (k := k)]

theorem toPoly_normRR (R : ℚ) :
    RawPoly.toPoly Nv (normRR n d R) = rename (idx n d k) (normR (n := n) (d := d) (ι := ιk) R) := by
  rw [normRR, normR, toPoly_rsub, toPoly_flatMap_finRange, toPoly_rC, map_sub, map_sum, rename_C]
  congr 1
  · push_cast; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [toPoly_rmul, toPoly_muT (k := k), map_pow, sq]

theorem toPoly_sketchR (A : Fin m → Fin d → ℚ) (i : Fin m) :
    RawPoly.toPoly Nv (sketchR n d A i) =
      rename (idx n d k) (sketchP (n := n) (ι := ιk) (fun i j => (A i j : ℝ)) i) := by
  rw [sketchR, sketchP, toPoly_flatMap_finRange, map_sum]
  simp only [toPoly_rsmul, toPoly_muT (k := k), map_mul, rename_C]

theorem toPoly_normAR (R : ℚ) (A : Fin m → Fin d → ℚ) :
    RawPoly.toPoly Nv (normAR n d R A) =
      rename (idx n d k) (normA (n := n) (ι := ιk) (R : ℝ) (fun i j => (A i j : ℝ))) := by
  rw [normAR, normA, toPoly_rsub, toPoly_flatMap_finRange, toPoly_rC, map_sub, map_sum, rename_C]
  congr 1
  · push_cast; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [toPoly_rmul, toPoly_sketchR (k := k), map_pow, sq]

theorem toPoly_topKR (psiB : ℚ) (kk : ℕ) :
    RawPoly.toPoly Nv (topKR n d psiB kk) =
      rename (idx n d k) (topK (n := n) (d := d) (ι := ιk) (psiB : ℝ) kk) := by
  rw [topKR, topK, toPoly_rsub, toPoly_rsub, toPoly_flatMap_finRange, toPoly_rC, toPoly_rsmul,
    toPoly_lam (k := k), map_sub, map_sub, map_sum, map_mul, rename_C, rename_C]
  simp only [toPoly_tV (k := k)]
  push_cast; rfl

theorem toPoly_meanR (a : Fin d) :
    RawPoly.toPoly Nv (meanR n d a) = rename (idx n d k) (meanD (n := n) (ι := ιk) a) := by
  rw [meanR, meanD, toPoly_rsmul, toPoly_flatMap_finRange, map_mul, map_sum, rename_C]
  simp only [toPoly_y (k := k)]
  push_cast; rfl

theorem toPoly_yyR (j : Fin d) :
    RawPoly.toPoly Nv (yyR n d j) =
      rename (idx n d k) (yT (n := n) (ι := ιk) j - (muT j - meanD j) ^ 2) := by
  rw [yyR, toPoly_rsub, toPoly_rmul, toPoly_rsub, toPoly_yT (k := k), toPoly_muT (k := k),
    toPoly_meanR (k := k)]
  simp only [map_sub, sq, map_mul]

theorem toPoly_tlR (j : Fin d) :
    RawPoly.toPoly Nv (tlR n d j) = rename (idx n d k) (tV (n := n) (ι := ιk) j - yT j + lamV) := by
  rw [tlR, toPoly_append, toPoly_rsub, toPoly_tV (k := k), toPoly_yT (k := k), toPoly_lam (k := k)]
  simp only [map_add, map_sub]

/-- **The raw inequalities are the inequalities of `𝒫^L_T`, renamed along `idx`.** -/
theorem map_toPoly_ineqR (Q : QPar d m) (T : ℚ) :
    (ineqR n d Q T).map (RawPoly.toPoly Nv) =
      (ineqD n d ιk Q.toParams T).map (rename (idx n d k)) := by
  simp only [ineqR, ineqD, List.map_append, List.map_cons, List.map_nil, List.map_map]
  rw [toPoly_ballR, rename_ballP, toPoly_cardR, toPoly_gLR, toPoly_normRR, toPoly_normAR,
    toPoly_topKR]
  simp only [QPar.toParams]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  · refine List.map_congr_left fun i _ => ?_
    exact toPoly_w (k := k) i
  · refine List.map_congr_left fun i _ => ?_
    simp [toPoly_rsub, toPoly_rC, toPoly_w (k := k)]
  · refine List.map_congr_left fun j _ => ?_
    simp [toPoly_rsub, toPoly_sV (k := k), toPoly_muT (k := k)]
  · refine List.map_congr_left fun j _ => ?_
    simp [toPoly_append, toPoly_sV (k := k), toPoly_muT (k := k)]
  · refine List.map_congr_left fun j _ => ?_
    exact toPoly_yyR j
  · refine List.map_congr_left fun j _ => ?_
    exact toPoly_tV (k := k) j
  · refine List.map_congr_left fun j _ => ?_
    exact toPoly_tlR j

end IneqCorrect

/-! ### The raw equations -/

/-- `wᵢ² - wᵢ`. -/
def boolR (i : ℕ) : RawPoly := rsub (rmul (rX i) (rX i)) (rX i)

/-- `wᵢ (Y_{ia} - X_{ia})`. -/
def dataR (n d : ℕ) (Xq : Fin n → Fin d → ℚ) (i : Fin n) (a : Fin d) : RawPoly :=
  rmul (rX i) (rsub (rX (yPos n d i a)) (rC (Xq i a)))

/-- The covariance entry `(Σ_Y)_{ab}`. -/
def covR (n d a b : ℕ) : RawPoly :=
  rsmul (1 / (n : ℚ)) ((List.finRange n).flatMap fun i : Fin n =>
    rmul (rsub (rX (yPos n d i a)) (meanR n d a)) (rsub (rX (yPos n d i b)) (meanR n d b)))

/-- `b(F, Y) = s̄ - vᵀ Σ_Y v`. -/
def bR (n d : ℕ) (s : ℚ) : TPoly :=
  tsub (tC (rC s)) ((List.finRange d).flatMap fun a : Fin d => (List.finRange d).flatMap
    fun b : Fin d => tmul (tC (covR n d a b)) (tmul (tX a) (tX b)))

/-- The equality axioms of `𝒜_k`, with `vᵢ` at position `i` and `zᵢ` at position `d + i`. -/
def axR (d : ℕ) : AxIdx d → TPoly
  | Sum.inl i => tsub (tmul (tX (d + i)) (tX (d + i))) (tX (d + i))
  | Sum.inr (Sum.inl i) => tsub (tmul (tX i) (tX (d + i))) (tX i)
  | Sum.inr (Sum.inr _) =>
    tsub ((List.finRange d).flatMap fun i : Fin d => tmul (tX i) (tX i)) (tC (rC 1))

/-- `g = k - ∑ zᵢ`. -/
def gR (d k : ℕ) : TPoly := tsub (tC (rC k)) ((List.finRange d).flatMap fun i : Fin d => tX (d + i))

/-- The multiplier `pₗ`. -/
def pR (n d : ℕ) (l : AxIdx d) : TPoly :=
  (List.finRange (L1 d)).map fun r : Fin (L1 d) =>
    ((monsL (d + d) (4 - axDeg d)).getD r [], rX (n + (n * d + (r + L1 d * axRank l))))

/-- The square root `qⱼ`. -/
def qR (n d : ℕ) (j : Fin (L2 d)) : TPoly :=
  (List.finRange (L2 d)).map fun r : Fin (L2 d) =>
    ((monsL (d + d) 2).getD r [], rX (n + (n * d + ((d + (d + 1)) * L1 d + (r + L2 d * j)))))

/-- The square root `q'ⱼ`. -/
def q'R (n d : ℕ) (j : Fin (L3 d)) : TPoly :=
  (List.finRange (L3 d)).map fun r : Fin (L3 d) =>
    ((monsL (d + d) (qd d)).getD r [],
      rX (n + (n * d + ((d + (d + 1)) * L1 d + (L2 d * L2 d + (r + L3 d * j))))))

/-- `h(F) = ∑ₗ aₗ pₗ + ∑ⱼ qⱼ² + g ∑ⱼ q'ⱼ²`. -/
def hR (n d k : ℕ) : TPoly :=
  (axList d).flatMap (fun l => tmul (axR d l) (pR n d l)) ++
    (List.finRange (L2 d)).flatMap (fun j => tmul (qR n d j) (qR n d j)) ++
    tmul (gR d k) ((List.finRange (L3 d)).flatMap fun j => tmul (q'R n d j) (q'R n d j))

/-- `b - h`. -/
def resR (n d k : ℕ) (s : ℚ) : TPoly := tsub (bR n d s) (hR n d k)

/-- **The DKKPP22 equations**: the coefficients of `b - h` at the monomials of degree at most
`4`. -/
def dkR (n d k : ℕ) (s : ℚ) : List RawPoly := (monsL (d + d) 4).map (tcoeff (d + d) (resR n d k s))

/-- **The equations of `𝒫^L_T`**: `wᵢ² - wᵢ`, `wᵢ (Y_{ia} - X_{ia})`, the DKKPP22 equations. -/
def eqR (n d k : ℕ) (Xq : Fin n → Fin d → ℚ) (s : ℚ) : List RawPoly :=
  (List.finRange n).map (fun i : Fin n => boolR i) ++
    (List.finRange n).flatMap (fun i => (List.finRange d).map fun a => dataR n d Xq i a) ++
    dkR n d k s

/-! ### The raw equations stand for the equations of `𝒫^L_T` -/

section EqCorrect

variable {n d k : ℕ}

local notation "Nv" => numVars n d

/-- The renaming of the variables `Y` and the auxiliaries into the solver's variables. -/
noncomputable def rho (n d k : ℕ) (v : DKVar n d k) : Fin (numVars n d) :=
  idx n d k (Sum.inl (Sum.inr v))

/-- The coefficient map `rename ρ`, as a ring homomorphism. -/
noncomputable def rhoHom (n d k : ℕ) :
    MvPolynomial (DKVar n d k) ℝ →+* MvPolynomial (Fin (numVars n d)) ℝ :=
  (rename (rho n d k)).toRingHom

theorem rhoHom_apply (p : MvPolynomial (DKVar n d k) ℝ) : rhoHom n d k p = rename (rho n d k) p :=
  rfl

theorem toPoly_boolR (i : Fin n) :
    RawPoly.toPoly Nv (boolR i) =
      rename (idx n d k) (rename Sum.inl (wP (n := n) (d := d) (ι := DKAux d k) i ^ 2 - wP i)) := by
  rw [boolR, toPoly_rsub, toPoly_rmul, toPoly_w (k := k)]
  simp [wP, wD, sq]

theorem toPoly_dataR (Xq : Fin n → Fin d → ℚ) (i : Fin n) (a : Fin d) :
    RawPoly.toPoly Nv (dataR n d Xq i a) =
      rename (idx n d k) (rename Sum.inl (wP (n := n) (d := d) (ι := DKAux d k) i *
        (yP i a - C (vecOf Xq i a)))) := by
  rw [dataR, toPoly_rmul, toPoly_rsub, toPoly_w (k := k), toPoly_y (k := k), toPoly_rC]
  simp [wP, wD, yP, yD, vecOf]

theorem toPoly_y_rho (i : Fin n) (a : Fin d) :
    RawPoly.toPoly Nv (rX (yPos n d i a)) = rename (rho n d k) (yV i a) := by
  rw [toPoly_y (k := k)]; simp [yD, yV, rho]

theorem toPoly_meanR_rho (a : Fin d) :
    RawPoly.toPoly Nv (meanR n d a) = rename (rho n d k) (meanV (n := n) (ι := DKAux d k) a) := by
  rw [meanR, meanV, toPoly_rsmul, toPoly_flatMap_finRange, map_mul, map_sum, rename_C]
  simp only [toPoly_y_rho (k := k)]
  push_cast; rfl

theorem toPoly_covR (a b : Fin d) :
    RawPoly.toPoly Nv (covR n d a b) = rename (rho n d k) (covV (n := n) (ι := DKAux d k) a b) := by
  rw [covR, covV, toPoly_rsmul, toPoly_flatMap_finRange, map_mul, map_sum, rename_C]
  simp only [toPoly_rmul, toPoly_rsub, toPoly_y_rho (k := k), toPoly_meanR_rho (k := k), map_mul,
    map_sub]
  push_cast; rfl

theorem tPsi_tX_v (a : Fin d) : tPsi Nv d (tX a) = X (Sum.inl a) := by
  have := tPsi_tX (N := Nv) (Sum.inl a : FVar d)
  simpa using this

theorem tPsi_tX_z (a : Fin d) : tPsi Nv d (tX (d + a)) = X (Sum.inr a) := by
  have := tPsi_tX (N := Nv) (Sum.inr a : FVar d)
  simpa [add_comm] using this

theorem tPsi_bR (η : ℝ) (s : ℚ) (hs : (s : ℝ) = 1 + η * Real.log (1 / η)) :
    tPsi Nv d (bR n d s) = map (rhoHom n d k) (bPoly n d k η) := by
  rw [bR, bPoly, tPsi_tsub, tPsi_tC, toPoly_rC, tPsi_flatMap_finRange, map_sub, MvPolynomial.map_C,
    map_sum]
  simp only [tPsi_flatMap_finRange, tPsi_tmul, tPsi_tC, tPsi_tX_v, toPoly_covR (k := k), map_sum,
    map_mul, MvPolynomial.map_C, MvPolynomial.map_X, rhoHom_apply, rename_C, hs]

theorem map_rhoHom_liftP (p : MvPolynomial (FVar d) ℝ) :
    map (rhoHom n d k) (liftP n d k p) = map C p := by
  rw [liftP, map_map, show (rhoHom n d k).comp C = C from
    RingHom.ext fun r => by rw [RingHom.comp_apply, rhoHom_apply, rename_C]]

theorem tPsi_axR (l : AxIdx d) :
    tPsi Nv d (axR d l) = map (rhoHom n d k) (liftP n d k (axPoly l)) := by
  rw [map_rhoHom_liftP]
  rcases l with i | i | u
  · simp [axR, axPoly, zX, tPsi_tsub, tPsi_tmul, tPsi_tX_z, sq]
  · simp [axR, axPoly, zX, vX, tPsi_tsub, tPsi_tmul, tPsi_tX_z, tPsi_tX_v]
  · simp [axR, axPoly, vX, tPsi_tsub, tPsi_tmul, tPsi_tX_v, tPsi_flatMap_finRange, tPsi_tC, toPoly_rC,
      sq]

theorem tPsi_gR : tPsi Nv d (gR d k) = map (rhoHom n d k) (liftP n d k (gPoly d k)) := by
  rw [map_rhoHom_liftP]
  simp [gR, gPoly, zX, tPsi_tsub, tPsi_tX_z, tPsi_flatMap_finRange, tPsi_tC, toPoly_rC]

theorem tPsi_pR (l : AxIdx d) : tPsi Nv d (pR n d l) = map (rhoHom n d k) (pPoly n d k l) := by
  rw [pR, tPsi_map_finRange, pPoly, linComb, map_sum]
  refine Fintype.sum_equiv (monEquivAx l).symm _ _ fun r => ?_
  have hpos : (rho n d k (Sum.inr (Sum.inl ⟨l, (monEquivAx l).symm r⟩)) : ℕ) =
      n + (n * d + (r + L1 d * axRank l)) := by
    rw [rho, idx_aux, auxEquiv_p]
  simp only [map_monomial, rhoHom_apply, auxV, rename_X,
    C_mul_monomial, mul_one]
  rw [← hpos, toPoly_rX, monEquivAx_symm_val]

theorem tPsi_qR (j : Fin (L2 d)) :
    tPsi Nv d (qR n d j) = map (rhoHom n d k) (qPoly n d k ((monEquiv2 d).symm j)) := by
  rw [qR, tPsi_map_finRange, qPoly, linComb, map_sum]
  refine Fintype.sum_equiv (monEquiv2 d).symm _ _ fun r => ?_
  have hpos : (rho n d k (Sum.inr (Sum.inr (Sum.inl ((monEquiv2 d).symm j,
      (monEquiv2 d).symm r)))) : ℕ) =
      n + (n * d + ((d + (d + 1)) * L1 d + (r + L2 d * j))) := by
    rw [rho, idx_aux, auxEquiv_q]
  simp only [map_monomial, rhoHom_apply, auxV, rename_X,
    C_mul_monomial, mul_one]
  rw [← hpos, toPoly_rX, monEquiv2_symm_val]

theorem tPsi_q'R (j : Fin (L3 d)) :
    tPsi Nv d (q'R n d j) = map (rhoHom n d k) (q'Poly n d k ((monEquivQ d k).symm j)) := by
  rw [q'R, tPsi_map_finRange, q'Poly, linComb, map_sum]
  refine Fintype.sum_equiv (monEquivQ d k).symm _ _ fun r => ?_
  have hpos : (rho n d k (Sum.inr (Sum.inr (Sum.inr ((monEquivQ d k).symm j,
      (monEquivQ d k).symm r)))) : ℕ) =
      n + (n * d + ((d + (d + 1)) * L1 d + (L2 d * L2 d + (r + L3 d * j)))) := by
    rw [rho, idx_aux, auxEquiv_q']
  simp only [map_monomial, rhoHom_apply, auxV, rename_X,
    C_mul_monomial, mul_one]
  rw [← hpos, toPoly_rX, monEquivQ_symm_val]

theorem tPsi_hR1 :
    tPsi Nv d ((axList d).flatMap (fun l => tmul (axR d l) (pR n d l))) =
      map (rhoHom n d k) (∑ l, liftP n d k (axPoly l) * pPoly n d k l) := by
  rw [tPsi_flatMap, map_sum, sum_axIdx]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  rw [tPsi_tmul, tPsi_axR, tPsi_pR, map_mul]

theorem tPsi_hR2 :
    tPsi Nv d ((List.finRange (L2 d)).flatMap (fun j => tmul (qR n d j) (qR n d j))) =
      map (rhoHom n d k) (∑ j, qPoly n d k j ^ 2) := by
  rw [tPsi_flatMap_finRange, map_sum]
  refine Fintype.sum_equiv (monEquiv2 d).symm _ _ fun j => ?_
  rw [tPsi_tmul, tPsi_qR, map_pow, sq]

theorem tPsi_hR3 :
    tPsi Nv d ((List.finRange (L3 d)).flatMap fun j => tmul (q'R n d j) (q'R n d j)) =
      map (rhoHom n d k) (∑ j, q'Poly n d k j ^ 2) := by
  rw [tPsi_flatMap_finRange, map_sum]
  refine Fintype.sum_equiv (monEquivQ d k).symm _ _ fun j => ?_
  rw [tPsi_tmul, tPsi_q'R, map_pow, sq]

theorem tPsi_hR : tPsi Nv d (hR n d k) = map (rhoHom n d k) (hPoly n d k) := by
  rw [hR, hPoly, tPsi_append, tPsi_append, tPsi_tmul, tPsi_gR, tPsi_hR1, tPsi_hR2, tPsi_hR3,
    map_add, map_add, map_mul]

theorem tPsi_resR (η : ℝ) (s : ℚ) (hs : (s : ℝ) = 1 + η * Real.log (1 / η)) :
    tPsi Nv d (resR n d k s) = map (rhoHom n d k) (resPoly n d k η) := by
  rw [resR, resPoly, tPsi_tsub, tPsi_bR η s hs, tPsi_hR, map_sub]

/-- The raw DKKPP22 equation at `mL` is the coefficient of `b - h` at `mL`, renamed. -/
theorem toPoly_tcoeff_resR (η : ℝ) (s : ℚ) (hs : (s : ℝ) = 1 + η * Real.log (1 / η))
    (mL : List ℕ) :
    RawPoly.toPoly Nv (tcoeff (d + d) (resR n d k s) mL) =
      rename (rho n d k) ((resPoly n d k η).coeff (fmon d mL)) := by
  rw [← coeff_tPsi, tPsi_resR η s hs, coeff_map, rhoHom_apply]

end EqCorrect

/-! ### The solver's problem -/

/-- The squared terms `(A μ̃)ᵢ - θᵢ` of the deficit objective. -/
def sqR (n d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) : List RawPoly :=
  (List.finRange m).map fun i : Fin m => sketchR n d A i ++ rC (-(θ i))

/-- The problem `(N, 8, (inequalities, equations), (0, qs))` of `𝒫^L_T`. -/
def mkProblem (n d k : ℕ) {m : ℕ} (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ)
    (qs : List RawPoly) : Problem :=
  (numVars n d, 8, (ineqR n d Q T, eqR n d k Xq sb), ([], qs))

/-- **The deficit test's problem** at threshold `T` and point `θ`: objective
`‖A Ẽ[μ̃] - θ‖²`. -/
def defProblem (n d k : ℕ) {m : ℕ} (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ)
    (θ : Fin m → ℚ) : Problem :=
  mkProblem n d k Q Xq T sb (sqR n d Q.A θ)

/-- **The profile test's problem** at threshold `T`: objective `0`. -/
def profProblem (n d k : ℕ) {m : ℕ} (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ) :
    Problem :=
  mkProblem n d k Q Xq T sb []

/-- The constraints of a system renamed along `f`. -/
noncomputable def renSys {σ τ : Type*} (f : σ → τ) (A : System σ) : System τ :=
  ⟨rename f '' A.ineq, rename f '' A.eq⟩

/-- A zero equation is satisfied by every pseudoexpectation, up to every `a`. -/
theorem approxSatisfies_insert_zero_iff {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ)
    (A : System σ) (a : ℝ) :
    E.ApproxSatisfies ⟨A.ineq, insert 0 A.eq⟩ a ↔ E.ApproxSatisfies A a := by
  constructor
  · intro h
    exact ⟨h.1, fun g hg r hr => h.2 g (Set.mem_insert_of_mem _ hg) r hr⟩
  · intro h
    refine ⟨h.1, fun g hg r hr => ?_⟩
    rcases hg with rfl | hg
    · simp
    · exact h.2 g hg r hr

/-- Systems with the same inequalities and the same equations up to `0` are satisfied by the same
pseudoexpectations, up to the same `a`. -/
theorem approxSatisfies_congr_zero {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ)
    {A B : System σ} (hi : A.ineq = B.ineq) (he : insert 0 A.eq = insert 0 B.eq) (a : ℝ) :
    E.ApproxSatisfies A a ↔ E.ApproxSatisfies B a := by
  rw [← approxSatisfies_insert_zero_iff E A, ← approxSatisfies_insert_zero_iff E B, hi, he]

section System

variable {n d k m : ℕ}

theorem mem_dkEqs_rename_iff (η : ℝ) (s : ℚ) (hs : (s : ℝ) = 1 + η * Real.log (1 / η))
    (h : MvPolynomial (Fin (numVars n d)) ℝ) :
    (h ∈ (dkR n d k s).map (RawPoly.toPoly (numVars n d)) ∨ h = 0) ↔
      (h ∈ rename (rho n d k) '' dkEqs n d k η ∨ h = 0) := by
  constructor
  · rintro (h1 | h0)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
      obtain ⟨mL, -, rfl⟩ := List.mem_map.1 he
      exact Or.inl ⟨_, ⟨fmon d mL, rfl⟩, (toPoly_tcoeff_resR η s hs mL).symm⟩
    · exact Or.inr h0
  · rintro (⟨e, he, rfl⟩ | h0)
    · by_cases he0 : e = 0
      · exact Or.inr (by rw [he0, map_zero])
      · obtain ⟨m', hm', rfl⟩ := dkEqs_mem_monSet η he he0
        refine Or.inl (List.mem_map.2 ⟨_, List.mem_map.2 ⟨(monToList d 4 ⟨m', hm'⟩).1,
          (monToList d 4 ⟨m', hm'⟩).2, rfl⟩, ?_⟩)
        rw [toPoly_tcoeff_resR η s hs]
        have := congrArg Subtype.val ((monToList d 4).left_inv ⟨m', hm'⟩)
        simp only [monToList, Equiv.coe_fn_mk] at this ⊢
        rw [this]
    · exact Or.inr h0

theorem mem_eqR_map (Xq : Fin n → Fin d → ℚ) (sb : ℚ) (h : MvPolynomial (Fin (numVars n d)) ℝ) :
    h ∈ (eqR n d k Xq sb).map (RawPoly.toPoly (numVars n d)) ↔
      ((∃ i : Fin n, RawPoly.toPoly (numVars n d) (boolR i) = h) ∨
        ∃ i : Fin n, ∃ a : Fin d, RawPoly.toPoly (numVars n d) (dataR n d Xq i a) = h) ∨
      h ∈ (dkR n d k sb).map (RawPoly.toPoly (numVars n d)) := by
  simp only [eqR, List.map_append, List.mem_append, List.map_map, List.map_flatMap,
    Function.comp_def]
  simp only [List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]

theorem mem_renSys_sys_eq (P : Params d m) (eqs : Set (MvPolynomial (DKVar n d k) ℝ))
    (Xv : Fin n → Vec d) (T : ℝ) (h : MvPolynomial (Fin (numVars n d)) ℝ) :
    h ∈ (renSys (idx n d k) (sys P eqs Xv T)).eq ↔
      ((∃ i : Fin n, rename (idx n d k) (rename Sum.inl
          (wP (n := n) (d := d) (ι := DKAux d k) i ^ 2 - wP i)) = h) ∨
        ∃ i : Fin n, ∃ a : Fin d, rename (idx n d k) (rename Sum.inl
          (wP (n := n) (d := d) (ι := DKAux d k) i * (yP i a - C (Xv i a)))) = h) ∨
      h ∈ rename (rho n d k) '' eqs := by
  have hr : ∀ e : MvPolynomial (DKVar n d k) ℝ,
      rename (idx n d k) (rename Sum.inl (rename Sum.inr e)) = rename (rho n d k) e := by
    intro e; rw [rename_rename, rename_rename]; rfl
  simp only [renSys, sys, progSystem, Set.mem_image, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨_, ((⟨i, rfl⟩ | ⟨⟨i, a⟩, rfl⟩) | ⟨e, he, rfl⟩), rfl⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, a, rfl⟩)
    · exact Or.inr ⟨e, he, (hr e).symm⟩
  · rintro ((⟨i, rfl⟩ | ⟨i, a, rfl⟩) | ⟨e, he, rfl⟩)
    · exact ⟨_, ⟨_, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, Or.inl (Or.inr ⟨(i, a), rfl⟩), rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, Or.inr ⟨e, he, rfl⟩, rfl⟩, hr e⟩

/-- **The inequalities of the problem** are those of `𝒫^L_T`, renamed along `idx`. -/
theorem system_ineq (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ) (qs : List RawPoly)
    (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ DKAux d k) ℝ)) :
    (mkProblem n d k Q Xq T sb qs).system.ineq =
      (renSys (idx n d k) (sys Q.toParams eqs (vecOf Xq) (T : ℝ))).ineq := by
  refine Set.ext fun (f : MvPolynomial (Fin (numVars n d)) ℝ) => ?_
  change f ∈ (ineqR n d Q T).map (RawPoly.toPoly (numVars n d)) ↔ _
  rw [map_toPoly_ineqR (k := k), List.mem_map]
  simp only [renSys, sys]
  exact exists_congr fun p => and_congr_left'
    (mem_ineqD_iff (ι := DKAux d k) Q.toParams (T : ℝ) p)

/-- **The equations of the problem** are those of `𝒫^L_T`, renamed along `idx`, up to the zero
equation. -/
theorem system_eq (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ) (qs : List RawPoly)
    (η : ℝ) (hs : (sb : ℝ) = 1 + η * Real.log (1 / η)) :
    insert 0 (mkProblem n d k Q Xq T sb qs).system.eq =
      insert 0 (renSys (idx n d k) (sys Q.toParams (dkEqs n d k η) (vecOf Xq) (T : ℝ))).eq := by
  refine Set.ext fun (h : MvPolynomial (Fin (numVars n d)) ℝ) => ?_
  change h = 0 ∨ h ∈ (eqR n d k Xq sb).map (RawPoly.toPoly (numVars n d)) ↔ h = 0 ∨ _
  rw [mem_eqR_map, mem_renSys_sys_eq]
  simp only [toPoly_boolR (k := k), toPoly_dataR (k := k)]
  have hdk := mem_dkEqs_rename_iff (n := n) (d := d) (k := k) η sb hs h
  constructor
  · rintro (h0 | hw | hd)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hw)
    · rcases hdk.1 (Or.inl hd) with h' | h0
      · exact Or.inr (Or.inr h')
      · exact Or.inl h0
  · rintro (h0 | hw | hd)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hw)
    · rcases hdk.2 (Or.inl hd) with h' | h0
      · exact Or.inr (Or.inr h')
      · exact Or.inl h0

/-- **Item 3 (constraints).** A pseudoexpectation in the solver's variables satisfies the
problem's system up to `a` iff it satisfies `𝒫^L_T` renamed along `idx` up to `a`. -/
theorem approxSatisfies_mkProblem_iff (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ)
    (qs : List RawPoly) (η : ℝ) (hs : (sb : ℝ) = 1 + η * Real.log (1 / η)) {ℓ : ℕ}
    (E : PseudoExpectation (Fin (numVars n d)) ℓ) (a : ℝ) :
    E.ApproxSatisfies (mkProblem n d k Q Xq T sb qs).system a ↔
      E.ApproxSatisfies (renSys (idx n d k) (sys Q.toParams (dkEqs n d k η) (vecOf Xq) (T : ℝ)))
        a :=
  approxSatisfies_congr_zero E (system_ineq Q Xq T sb qs _) (system_eq Q Xq T sb qs η hs) a

/-! ### The objective -/

theorem toPoly_sqTerm (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (i : Fin m) :
    RawPoly.toPoly (numVars n d) (sketchR n d A i ++ rC (-(θ i))) =
      rename (idx n d k) (sketchP (n := n) (ι := DKAux d k) (fun i j => (A i j : ℝ)) i) -
        C (θ i : ℝ) := by
  rw [toPoly_append, toPoly_sketchR (k := k), toPoly_rC]; push_cast; simp [sub_eq_add_neg]

/-- The objective of `defProblem` at `Ẽ` is `‖A Ẽ'[μ̃] - θ‖²` for `Ẽ' = Ẽ ∘ rename idx`. -/
theorem objective_defProblem (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ) (θ : Fin m → ℚ)
    (E : PseudoExpectation (Fin (numVars n d)) 8) :
    (defProblem n d k Q Xq T sb θ).objective E =
      proxObj Q.toParams (fun i => (θ i : ℝ)) (pERestrict E (idx n d k).injective) := by
  show E (RawPoly.toPoly (numVars n d) []) +
    (((sqR n d Q.A θ).map fun q => E (RawPoly.toPoly (numVars n d) q) ^ 2).sum) = _
  rw [toPoly_nil, map_zero, zero_add, sqR, List.map_map, ← Fin.sum_univ_def, proxObj, proxDist,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, toPoly_sqTerm (k := k), map_sub, PseudoExpectation.map_C, sketchP,
    map_sum, map_mul, rename_C, PseudoExpectation.map_C_mul, meanT, pERestrict_apply,
    QPar.toParams]

end System

/-! ### Distinctness of the inequalities -/

/-- The inequalities of `𝒫^L_T`, by name. -/
inductive Code (n d : ℕ)
  | ball | card | gl | nR | nA | top
  | w (i : Fin n) | w1 (i : Fin n)
  | sm (j : Fin d) | sp (j : Fin d) | yy (j : Fin d) | tt (j : Fin d) | tl (j : Fin d)

/-- The families of inequalities. -/
inductive Tag
  | ball | card | gl | nR | nA | top | w | w1 | sm | sp | yy | tt | tl
  deriving DecidableEq

/-- The family of an inequality. -/
def Code.tag {n d : ℕ} : Code n d → Tag
  | .ball => .ball | .card => .card | .gl => .gl | .nR => .nR | .nA => .nA | .top => .top
  | .w _ => .w | .w1 _ => .w1 | .sm _ => .sm | .sp _ => .sp | .yy _ => .yy | .tt _ => .tt
  | .tl _ => .tl

section Distinct

variable {n d m : ℕ} {ι : Type} [Fintype ι]

/-- The inequality with a given name. -/
noncomputable def codePoly (P : Params d m) (T : ℝ) : Code n d → MvPolynomial (DVar n d ι) ℝ
  | .ball => ballP P.ball | .card => cardD T | .gl => gL P.L | .nR => normR P.R
  | .nA => normA P.R P.A | .top => topK P.psiB P.k
  | .w i => wD i | .w1 i => 1 - wD i
  | .sm j => sV j - muT j | .sp j => sV j + muT j | .yy j => yT j - (muT j - meanD j) ^ 2
  | .tt j => tV j | .tl j => tV j - yT j + lamV

/-- The names, in the order of `ineqD`. -/
def codes (n d : ℕ) : List (Code n d) :=
  [.ball, .card, .gl, .nR, .nA, .top] ++ (List.finRange n).map Code.w ++
    (List.finRange n).map Code.w1 ++ (List.finRange d).map Code.sm ++
    (List.finRange d).map Code.sp ++ (List.finRange d).map Code.yy ++
    (List.finRange d).map Code.tt ++ (List.finRange d).map Code.tl

theorem ineqD_eq_map (P : Params d m) (T : ℝ) :
    ineqD n d ι P T = (codes n d).map (codePoly P T) := by
  simp [ineqD, codes, codePoly, List.map_map, Function.comp_def]

open Classical in
/-- `p(e_v) - p(0)`. -/
noncomputable def dv (v : DVar n d ι) (p : MvPolynomial (DVar n d ι) ℝ) : ℝ :=
  eval (Pi.single v 1) p - eval 0 p

/-- The variables `w_i`, `s_j`, `μ̃_j`, `y_j`, `t_j`, `λ`. -/
abbrev vW (i : Fin n) : DVar n d ι := Sum.inl (Sum.inl i)
abbrev vC (q : Fin 4) (j : Fin d) : DVar n d ι := Sum.inr (Sum.inl (q, j))
abbrev vL : DVar n d ι := Sum.inr (Sum.inr ())

open Classical in
/-- **The decoder**: the family of an inequality, read off from its values at `0` and at the unit
points. -/
noncomputable def decode (n d : ℕ) (ι : Type) (R : ℝ) (p : MvPolynomial (DVar n d ι) ℝ) : Tag :=
  if (∃ i : Fin n, dv (vW i) p = -1) ∧ dv vL p = -1 then .ball
  else if ∃ i i' : Fin n, i ≠ i' ∧ dv (vW i) p = 1 ∧ dv (vW i') p = 1 then .card
  else if ∃ i : Fin n, dv (vW i) p = 1 then .w
  else if ∃ i : Fin n, dv (vW i) p = -1 then .w1
  else if ∃ j : Fin d, dv (vC 1 j) p = -1 then .gl
  else if ∃ j : Fin d, dv (vC 1 j) p = 1 ∧ dv (vC 0 j) p = -1 then .sm
  else if ∃ j : Fin d, dv (vC 1 j) p = 1 then .sp
  else if ∃ j : Fin d, dv (vC 3 j) p = -1 then .top
  else if ∃ j : Fin d, dv (vC 2 j) p = 1 then .yy
  else if (∃ j : Fin d, dv (vC 3 j) p = 1) ∧ dv vL p = 0 then .tt
  else if ∃ j : Fin d, dv (vC 3 j) p = 1 then .tl
  else if eval 0 p = R ^ 2 then .nR else .nA

theorem ite_one_zero_eq_neg_one (p : Prop) [Decidable p] :
    ((if p then (1 : ℝ) else 0) = -1) = False := by
  split_ifs <;> norm_num

theorem neg_ite_one_zero_eq_one (p : Prop) [Decidable p] :
    ((-if p then (1 : ℝ) else 0) = 1) = False := by
  split_ifs <;> norm_num

theorem decode_ball (hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) :
    decode n d ι P.R (codePoly P T (.ball)) = .ball := by
  classical
  have hn0 : n ≠ 0 := by omega
  simp [decode, dv, codePoly, ballP, Pi.single_apply, hn0]

theorem decode_card (hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) :
    decode n d ι P.R (codePoly P T (.card)) = .card := by
  classical
  have hsub : ¬ ∀ x y : Fin n, x = y := fun h =>
    absurd (congrArg Fin.val (h ⟨0, by omega⟩ ⟨1, by omega⟩)) (by simp)
  simp [decode, dv, codePoly, cardD, wD, Pi.single_apply, hsub]

theorem decode_gl (_hn : 2 ≤ n) (hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) :
    decode n d ι P.R (codePoly P T (.gl)) = .gl := by
  classical
  have hd0 : d ≠ 0 := by omega
  simp [decode, dv, codePoly, gL, sV, cand, Pi.single_apply, hd0]

theorem decode_nR (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) :
    decode n d ι P.R (codePoly P T (.nR)) = .nR := by
  classical
  simp [decode, dv, codePoly, normR, muT, cand, Pi.single_apply]

theorem decode_nA (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (hR : P.R ≠ 0) (T : ℝ) :
    decode n d ι P.R (codePoly P T (.nA)) = .nA := by
  classical
  have h4 : ¬ 4 * P.R ^ 2 = P.R ^ 2 := fun h => hR (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  simp [decode, dv, codePoly, normA, sketchP, muT, cand, Pi.single_apply, h4]

theorem decode_top (_hn : 2 ≤ n) (hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) :
    decode n d ι P.R (codePoly P T (.top)) = .top := by
  classical
  have hd0 : d ≠ 0 := by omega
  simp [decode, dv, codePoly, topK, tV, lamV, cand, Pi.single_apply, hd0]

theorem decode_w (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) (i : Fin n) :
    decode n d ι P.R (codePoly P T (.w i)) = .w := by
  classical
  simp [decode, dv, codePoly, wD, Pi.single_apply]

theorem decode_w1 (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) (i : Fin n) :
    decode n d ι P.R (codePoly P T (.w1 i)) = .w1 := by
  classical
  simp [decode, dv, codePoly, wD, Pi.single_apply, neg_ite_one_zero_eq_one]

theorem decode_sm (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) (j : Fin d) :
    decode n d ι P.R (codePoly P T (.sm j)) = .sm := by
  classical
  simp [decode, dv, codePoly, sV, muT, cand, Pi.single_apply, ite_one_zero_eq_neg_one]

theorem decode_sp (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) (j : Fin d) :
    decode n d ι P.R (codePoly P T (.sp j)) = .sp := by
  classical
  simp [decode, dv, codePoly, sV, muT, cand, Pi.single_apply, ite_one_zero_eq_neg_one]

theorem decode_yy (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) (j : Fin d) :
    decode n d ι P.R (codePoly P T (.yy j)) = .yy := by
  classical
  simp [decode, dv, codePoly, yT, muT, meanD, yD, cand, Pi.single_apply]

theorem decode_tt (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) (j : Fin d) :
    decode n d ι P.R (codePoly P T (.tt j)) = .tt := by
  classical
  simp [decode, dv, codePoly, tV, cand, Pi.single_apply, ite_one_zero_eq_neg_one]

theorem decode_tl (_hn : 2 ≤ n) (_hd : 1 ≤ d) (P : Params d m) (_hR : P.R ≠ 0) (T : ℝ) (j : Fin d) :
    decode n d ι P.R (codePoly P T (.tl j)) = .tl := by
  classical
  simp [decode, dv, codePoly, tV, yT, lamV, cand, Pi.single_apply, ite_one_zero_eq_neg_one, neg_ite_one_zero_eq_one]

theorem decode_codePoly (hn : 2 ≤ n) (hd : 1 ≤ d) (P : Params d m) (hR : P.R ≠ 0) (T : ℝ)
    (c : Code n d) : decode n d ι P.R (codePoly P T c) = c.tag := by
  cases c
  · exact decode_ball hn hd P hR T
  · exact decode_card hn hd P hR T
  · exact decode_gl hn hd P hR T
  · exact decode_nR hn hd P hR T
  · exact decode_nA hn hd P hR T
  · exact decode_top hn hd P hR T
  · exact decode_w hn hd P hR T _
  · exact decode_w1 hn hd P hR T _
  · exact decode_sm hn hd P hR T _
  · exact decode_sp hn hd P hR T _
  · exact decode_yy hn hd P hR T _
  · exact decode_tt hn hd P hR T _
  · exact decode_tl hn hd P hR T _

theorem codePoly_w_inj (P : Params d m) (T : ℝ) {i i' : Fin n}
    (h : codePoly (n := n) (ι := ι) P T (.w i) = codePoly P T (.w i')) : i = i' := by
  classical
  have := congrArg (dv (vW i)) h
  simp [dv, codePoly, wD, Pi.single_apply] at this
  exact this.symm

theorem codePoly_w1_inj (P : Params d m) (T : ℝ) {i i' : Fin n}
    (h : codePoly (n := n) (ι := ι) P T (.w1 i) = codePoly P T (.w1 i')) : i = i' := by
  classical
  have := congrArg (dv (vW i)) h
  simp [dv, codePoly, wD, Pi.single_apply] at this
  exact this.symm

theorem codePoly_sm_inj (P : Params d m) (T : ℝ) {j j' : Fin d}
    (h : codePoly (n := n) (ι := ι) P T (.sm j) = codePoly P T (.sm j')) : j = j' := by
  classical
  have := congrArg (dv (vC 1 j)) h
  simp [dv, codePoly, sV, muT, cand, Pi.single_apply] at this
  exact this.symm

theorem codePoly_sp_inj (P : Params d m) (T : ℝ) {j j' : Fin d}
    (h : codePoly (n := n) (ι := ι) P T (.sp j) = codePoly P T (.sp j')) : j = j' := by
  classical
  have := congrArg (dv (vC 1 j)) h
  simp [dv, codePoly, sV, muT, cand, Pi.single_apply] at this
  exact this.symm

theorem codePoly_yy_inj (P : Params d m) (T : ℝ) {j j' : Fin d}
    (h : codePoly (n := n) (ι := ι) P T (.yy j) = codePoly P T (.yy j')) : j = j' := by
  classical
  have := congrArg (dv (vC 2 j)) h
  simp [dv, codePoly, yT, muT, meanD, yD, cand, Pi.single_apply] at this
  exact this.symm

theorem codePoly_tt_inj (P : Params d m) (T : ℝ) {j j' : Fin d}
    (h : codePoly (n := n) (ι := ι) P T (.tt j) = codePoly P T (.tt j')) : j = j' := by
  classical
  have := congrArg (dv (vC 3 j)) h
  simp [dv, codePoly, tV, cand, Pi.single_apply] at this
  exact this.symm

theorem codePoly_tl_inj (P : Params d m) (T : ℝ) {j j' : Fin d}
    (h : codePoly (n := n) (ι := ι) P T (.tl j) = codePoly P T (.tl j')) : j = j' := by
  classical
  have := congrArg (dv (vC 3 j)) h
  simp [dv, codePoly, tV, yT, lamV, cand, Pi.single_apply] at this
  exact this.symm

theorem codePoly_injective (hn : 2 ≤ n) (hd : 1 ≤ d) (P : Params d m) (hR : P.R ≠ 0) (T : ℝ) :
    Function.Injective (codePoly (n := n) (ι := ι) P T) := by
  intro c c' h
  have ht : c.tag = c'.tag := by
    rw [← decode_codePoly (ι := ι) hn hd P hR T c, h, decode_codePoly hn hd P hR T c']
  cases c <;> cases c' <;> simp only [Code.tag, reduceCtorEq, Code.w.injEq, Code.w1.injEq,
    Code.sm.injEq, Code.sp.injEq, Code.yy.injEq, Code.tt.injEq, Code.tl.injEq] at ht ⊢
  · exact codePoly_w_inj P T h
  · exact codePoly_w1_inj P T h
  · exact codePoly_sm_inj P T h
  · exact codePoly_sp_inj P T h
  · exact codePoly_yy_inj P T h
  · exact codePoly_tt_inj P T h
  · exact codePoly_tl_inj P T h

theorem codes_nodup : (codes n d).Nodup := by
  have h1 := (List.nodup_finRange n).map (fun a b h => Code.w.inj h : Function.Injective
    (Code.w : Fin n → Code n d))
  have h2 := (List.nodup_finRange n).map (fun a b h => Code.w1.inj h : Function.Injective
    (Code.w1 : Fin n → Code n d))
  have h3 := (List.nodup_finRange d).map (fun a b h => Code.sm.inj h : Function.Injective
    (Code.sm : Fin d → Code n d))
  have h4 := (List.nodup_finRange d).map (fun a b h => Code.sp.inj h : Function.Injective
    (Code.sp : Fin d → Code n d))
  have h5 := (List.nodup_finRange d).map (fun a b h => Code.yy.inj h : Function.Injective
    (Code.yy : Fin d → Code n d))
  have h6 := (List.nodup_finRange d).map (fun a b h => Code.tt.inj h : Function.Injective
    (Code.tt : Fin d → Code n d))
  have h7 := (List.nodup_finRange d).map (fun a b h => Code.tl.inj h : Function.Injective
    (Code.tl : Fin d → Code n d))
  simp [codes, List.nodup_append, h1, h2, h3, h4, h5, h6, h7, List.mem_map]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (intro a b hb h; subst h; simp at hb)

/-- **The inequalities of `𝒫^L_T` are pairwise distinct**, for `n ≥ 2`, `d ≥ 1`, `R ≠ 0`. -/
theorem ineqD_nodup (hn : 2 ≤ n) (hd : 1 ≤ d) (P : Params d m) (hR : P.R ≠ 0) (T : ℝ) :
    (ineqD n d ι P T).Nodup := by
  rw [ineqD_eq_map]
  exact codes_nodup.map (codePoly_injective hn hd P hR T)

omit [Fintype ι] in
theorem dv_eq_zero_of_totalDegree {v : DVar n d ι} {p : MvPolynomial (DVar n d ι) ℝ}
    (h : p.totalDegree = 0) : dv v p = 0 := by
  classical
  rw [dv, totalDegree_eq_zero_iff_eq_C.1 h, eval_C, eval_C, sub_self]

omit [Fintype ι] in
theorem coeff_zero_eq_eval (p : MvPolynomial (DVar n d ι) ℝ) : p.coeff 0 = eval 0 p := by
  rw [eval_zero, constantCoeff_eq]

/-- No inequality of `𝒫^L_T` is a negative constant. -/
theorem codePoly_const_nonneg (hn : 2 ≤ n) (hd : 1 ≤ d) (P : Params d m) (hB : 0 ≤ P.ball)
    (T : ℝ) (c : Code n d) (h : (codePoly (ι := ι) P T c).totalDegree = 0) :
    0 ≤ (codePoly (ι := ι) P T c).coeff 0 := by
  classical
  rw [coeff_zero_eq_eval]
  cases c with
  | card =>
    have := dv_eq_zero_of_totalDegree (v := vW ⟨0, by omega⟩) h
    simp [dv, codePoly, cardD, wD, Pi.single_apply] at this
  | gl =>
    have := dv_eq_zero_of_totalDegree (v := vC 1 ⟨0, by omega⟩) h
    simp [dv, codePoly, gL, sV, cand, Pi.single_apply] at this
  | ball => simpa [codePoly, ballP] using hB
  | nR => simp [codePoly, normR, muT, cand]; positivity
  | nA => simp [codePoly, normA, sketchP, muT, cand]; positivity
  | top => simp [codePoly, topK, tV, lamV, cand]; positivity
  | w i => simp [codePoly, wD]
  | w1 i => simp [codePoly, wD]
  | sm j => simp [codePoly, sV, muT, cand]
  | sp j => simp [codePoly, sV, muT, cand]
  | yy j => simp [codePoly, yT, muT, meanD, yD, cand]
  | tt j => simp [codePoly, tV, cand]
  | tl j => simp [codePoly, tV, yT, lamV, cand]

end Distinct

/-! ### Validity -/

section Valid

variable {n d k m : ℕ}

theorem ineqList_mkProblem (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ)
    (qs : List RawPoly) :
    (mkProblem n d k Q Xq T sb qs).ineqList =
      ((codes n d).map (codePoly (ι := DKAux d k) Q.toParams (T : ℝ))).map (rename (idx n d k)) := by
  rw [← ineqD_eq_map, ← map_toPoly_ineqR]; rfl

/-- **Item 4.** The problem meets the solver's conditions, for `n ≥ 2`, `d ≥ 1`, `R ≠ 0`, a
nonnegative ball constant, and squared terms of degree at most `8`. -/
theorem valid_mkProblem (hn : 2 ≤ n) (hd : 1 ≤ d) (Q : QPar d m) (hR : Q.R ≠ 0)
    (hB : 0 ≤ Q.ball) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ) (qs : List RawPoly)
    (hqs : ∀ q ∈ qs, (RawPoly.toPoly (numVars n d) q).totalDegree ≤ 8) :
    (mkProblem n d k Q Xq T sb qs).Valid where
  even_degree := ⟨4, rfl⟩
  two_le_degree := by show 2 ≤ 8; omega
  totalDegree_objective_le := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · show (RawPoly.toPoly (numVars n d) []).totalDegree ≤ 8
      rw [toPoly_nil, totalDegree_zero]; omega
    · exact hqs q hq
  ball := ⟨Q.ball, by
    show _ ∈ (ineqR n d Q T).map (RawPoly.toPoly (numVars n d))
    exact List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_cons_self))))))), toPoly_ballR _ _⟩⟩
  nodup := by
    rw [ineqList_mkProblem, ← ineqD_eq_map]
    exact (ineqD_nodup hn hd Q.toParams (by simpa [QPar.toParams] using hR) _).map
      (rename_injective _ (idx n d k).injective)
  const_nonneg := by
    intro f hf hdeg
    rw [ineqList_mkProblem, List.map_map] at hf
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
    have hdeg' : (codePoly (ι := DKAux d k) Q.toParams (T : ℝ) c).totalDegree = 0 := by
      rw [← MvPolynomial.totalDegree_rename_of_injective (idx n d k).injective]; exact hdeg
    show 0 ≤ (rename (idx n d k) (codePoly (ι := DKAux d k) Q.toParams (T : ℝ) c)).coeff 0
    rw [← Finsupp.mapDomain_zero (f := idx n d k), coeff_rename_mapDomain _ (idx n d k).injective]
    exact codePoly_const_nonneg hn hd Q.toParams (by simpa [QPar.toParams] using hB) _ c hdeg'
  numVars_pos := by show 0 < numVars n d; unfold numVars; omega

theorem totalDegree_sketchP_le {ι : Type} (A : Fin m → Fin d → ℝ) (i : Fin m) :
    (sketchP (n := n) (ι := ι) A i).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [muT, cand, totalDegree_X]

theorem valid_defProblem (hn : 2 ≤ n) (hd : 1 ≤ d) (Q : QPar d m) (hR : Q.R ≠ 0)
    (hB : 0 ≤ Q.ball) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ) (θ : Fin m → ℚ) :
    (defProblem n d k Q Xq T sb θ).Valid := by
  refine valid_mkProblem hn hd Q hR hB Xq T sb _ fun q hq => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
  rw [toPoly_sqTerm (k := k)]
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  rw [MvPolynomial.totalDegree_rename_of_injective (idx n d k).injective]
  exact (totalDegree_sketchP_le _ i).trans (by omega)

theorem valid_profProblem (hn : 2 ≤ n) (hd : 1 ≤ d) (Q : QPar d m) (hR : Q.R ≠ 0)
    (hB : 0 ≤ Q.ball) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ) :
    (profProblem n d k Q Xq T sb).Valid :=
  valid_mkProblem hn hd Q hR hB Xq T sb [] fun _ h => absurd h List.not_mem_nil

end Valid

/-! ### Reading the solver's output, and the bridge to `SolverAnswer` -/

/-- Pseudoexpectations with the same pseudo-moments agree on the polynomials of degree at most
`ℓ`. -/
theorem eq_of_hasMoments {N ℓ : ℕ} {E E' : PseudoExpectation (Fin N) ℓ}
    {M : MvPolynomial (Fin N) ℝ} (h : HasMoments E M) (h' : HasMoments E' M)
    {f : MvPolynomial (Fin N) ℝ} (hf : f.totalDegree ≤ ℓ) : E f = E' f := by
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hdeg : v.degree ≤ ℓ := (le_totalDegree hv).trans hf
  rw [show monomial v (f.coeff v) = C (f.coeff v) * monomial v 1 by rw [C_mul_monomial, mul_one],
    PseudoExpectation.map_C_mul, PseudoExpectation.map_C_mul, h.1 v hdeg, h'.1 v hdeg]

/-- Approximate satisfaction depends only on the values in degree at most `ℓ`. -/
theorem approxSatisfies_of_agree {σ : Type*} {ℓ : ℕ} {E E' : PseudoExpectation σ ℓ}
    (hag : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ ℓ → E f = E' f) {A : System σ} {a : ℝ}
    (h : E.ApproxSatisfies A a) : E'.ApproxSatisfies A a := by
  refine ⟨fun S hS s hs hd => ?_, fun g hg r hr => ?_⟩
  · rw [← hag _ ((totalDegree_mul _ _).trans
      ((add_le_add le_rfl (totalDegree_finsetProd S fun p => p)).trans hd))]
    exact h.1 S hS s hs hd
  · rw [← hag _ ((totalDegree_mul _ _).trans hr)]
    exact h.2 g hg r hr

open Classical in
/-- A pseudoexpectation with the pseudo-moments listed in `o`, if there is one. -/
noncomputable def readPE (N : ℕ) (o : RawPoly) : Option (PseudoExpectation (Fin N) 8) :=
  if h : ∃ E : PseudoExpectation (Fin N) 8, HasMoments E (o.toPoly N) then some h.choose else none

/-- **The answer read from the solver's output**, transported along `idx` (`none ↦ none`). -/
noncomputable def readAns (n d k : ℕ) : Output → Option (PseudoExpectation (DVar n d (DKAux d k)) 8)
  | none => none
  | some o => (readPE (numVars n d) o).map fun E => pERestrict E (idx n d k).injective

section Bridge

variable {n d k m : ℕ}

theorem rename_symm_idx (q : MvPolynomial (DVar n d (DKAux d k)) ℝ) :
    rename (idx n d k).symm (rename (idx n d k) q) = q := by
  rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]

theorem pERestrict_symm_idx (E : PseudoExpectation (DVar n d (DKAux d k)) 8) :
    pERestrict (pERestrict E (idx n d k).symm.injective) (idx n d k).injective = E := by
  ext p
  rw [pERestrict_apply, pERestrict_apply, rename_symm_idx]

/-- **The bridge**, for any objective `obj` that the problem's objective computes and that depends
only on the values in degree at most `8`. -/
theorem solverAnswer_mkProblem (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ)
    (qs : List RawPoly) (η₀ : ℝ) (hs : (sb : ℝ) = 1 + η₀ * Real.log (1 / η₀))
    (obj : PseudoExpectation (DVar n d (DKAux d k)) 8 → ℝ)
    (hobj : ∀ E : PseudoExpectation (Fin (numVars n d)) 8,
      (mkProblem n d k Q Xq T sb qs).objective E = obj (pERestrict E (idx n d k).injective))
    (hcongr : ∀ E E' : PseudoExpectation (Fin (numVars n d)) 8,
      (∀ f : MvPolynomial (Fin (numVars n d)) ℝ, f.totalDegree ≤ 8 → E f = E' f) →
        obj (pERestrict E (idx n d k).injective) = obj (pERestrict E' (idx n d k).injective))
    {η γ : ℚ} {out : Output} (h : Correct (mkProblem n d k Q Xq T sb qs) η γ out) :
    SolverAnswer (sys Q.toParams (dkEqs n d k η₀) (vecOf Xq) (T : ℝ)) η γ obj
      (readAns n d k out) := by
  have toSys : ∀ {E : PseudoExpectation (Fin (numVars n d)) 8} {a : ℝ},
      E.ApproxSatisfies (mkProblem n d k Q Xq T sb qs).system a →
        (pERestrict E (idx n d k).injective).ApproxSatisfies
          (sys Q.toParams (dkEqs n d k η₀) (vecOf Xq) (T : ℝ)) a := fun {E a} hE =>
    SparseMean.Deficit.ApproxSatisfies.restrict (idx n d k).injective
      (B := renSys (idx n d k) (sys Q.toParams (dkEqs n d k η₀) (vecOf Xq) (T : ℝ)))
      (fun p hp => ⟨p, hp, rfl⟩) (fun q hq => ⟨q, hq, rfl⟩)
      ((approxSatisfies_mkProblem_iff Q Xq T sb qs η₀ hs E a).1 hE)
  have fromSys : ∀ {E : PseudoExpectation (DVar n d (DKAux d k)) 8} {a : ℝ},
      E.ApproxSatisfies (sys Q.toParams (dkEqs n d k η₀) (vecOf Xq) (T : ℝ)) a →
        (pERestrict E (idx n d k).symm.injective).ApproxSatisfies
          (mkProblem n d k Q Xq T sb qs).system a := fun {E a} hE =>
    (approxSatisfies_mkProblem_iff Q Xq T sb qs η₀ hs _ a).2
      (SparseMean.Deficit.ApproxSatisfies.restrict (idx n d k).symm.injective
        (by rintro _ ⟨q, hq, rfl⟩; rwa [rename_symm_idx])
        (by rintro _ ⟨q, hq, rfl⟩; rwa [rename_symm_idx]) hE)
  cases out with
  | none =>
    intro E' hE'
    exact h _ (fromSys hE')
  | some o =>
    have h' : ∃ E : PseudoExpectation (Fin (numVars n d)) 8,
        HasMoments E (RawPoly.toPoly (numVars n d) o) ∧
        E.ApproxSatisfies (mkProblem n d k Q Xq T sb qs).system ((η : ℝ) + γ) ∧
        ∀ E' : PseudoExpectation (Fin (numVars n d)) 8,
          E'.ApproxSatisfies (mkProblem n d k Q Xq T sb qs).system η →
            (mkProblem n d k Q Xq T sb qs).objective E ≤
              (mkProblem n d k Q Xq T sb qs).objective E' + γ := h
    obtain ⟨E, hM, hsat, hopt⟩ := h'
    have hex : ∃ E : PseudoExpectation (Fin (numVars n d)) 8,
        HasMoments E (RawPoly.toPoly (numVars n d) o) := ⟨E, hM⟩
    have hread : readAns n d k (some o) = some (pERestrict hex.choose (idx n d k).injective) := by
      simp only [readAns, readPE, dite_eq_left hex, Option.map_some]
    rw [hread]
    have hag : ∀ f : MvPolynomial (Fin (numVars n d)) ℝ, f.totalDegree ≤ 8 → E f = hex.choose f :=
      fun f hf => eq_of_hasMoments hM hex.choose_spec hf
    refine ⟨toSys (approxSatisfies_of_agree hag hsat), fun E' hE' => ?_⟩
    have h1 := hopt _ (fromSys hE')
    rw [hobj, hobj, pERestrict_symm_idx] at h1
    rw [← hcongr E _ hag]
    exact h1

/-- **Item 5, the deficit test.** A correct output of the solver on `defProblem` gives the
guarantee `SolverAnswer` on `𝒫^L_T` for the objective `‖A Ẽ[μ̃] - θ‖²`. -/
theorem solverAnswer_defProblem (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ)
    (θ : Fin m → ℚ) (η₀ : ℝ) (hs : (sb : ℝ) = 1 + η₀ * Real.log (1 / η₀)) {η γ : ℚ}
    {out : Output} (h : Correct (defProblem n d k Q Xq T sb θ) η γ out) :
    SolverAnswer (sys Q.toParams (dkEqs n d k η₀) (vecOf Xq) (T : ℝ)) η γ
      (proxObj Q.toParams (fun i => (θ i : ℝ))) (readAns n d k out) := by
  refine solverAnswer_mkProblem Q Xq T sb _ η₀ hs _ (objective_defProblem Q Xq T sb θ)
    (fun E E' hag => ?_) h
  have hm : ∀ j, meanT (pERestrict E (idx n d k).injective) j =
      meanT (pERestrict E' (idx n d k).injective) j := fun j => by
    simp only [meanT, pERestrict_apply]
    refine hag _ ?_
    rw [totalDegree_rename_of_injective (idx n d k).injective]
    simp [muT, cand]
  simp only [proxObj, proxDist, hm]

/-- **Item 5, the profile test.** The same for `profProblem`, with objective `0`. -/
theorem solverAnswer_profProblem (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (T sb : ℚ)
    (η₀ : ℝ) (hs : (sb : ℝ) = 1 + η₀ * Real.log (1 / η₀)) {η γ : ℚ}
    {out : Output} (h : Correct (profProblem n d k Q Xq T sb) η γ out) :
    SolverAnswer (sys Q.toParams (dkEqs n d k η₀) (vecOf Xq) (T : ℝ)) η γ (fun _ => 0)
      (readAns n d k out) := by
  refine solverAnswer_mkProblem Q Xq T sb [] η₀ hs _ (fun E => ?_) (fun _ _ _ => rfl) h
  show E (RawPoly.toPoly (numVars n d) []) +
    ((([] : List RawPoly).map fun q => E (RawPoly.toPoly (numVars n d) q) ^ 2).sum) = 0
  simp [toPoly_nil]

end Bridge

end SparseMean.TM
