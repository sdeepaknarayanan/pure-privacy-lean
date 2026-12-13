import SparseMean.SoS.Encoding

/-!
# (P1) for the encoding: real points satisfying (10.4) extend to solutions of `𝒱_Y`

The analogue of DKKPP22, Fact 39 (the direction the paper uses), for the extended system, with a
norm bound: a certificate of (10.4) in square form, of squared coefficient norm `B`, gives
auxiliary values of squared Euclidean norm exactly `B`. The squares of the certificate are
replaced by `|Mon 2|` (resp. `|Mon ((4 - deg g)/2)|`) squares through a Gram factorization;
the trace of the Gram matrix is the sum of the squared norms of the original squares.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {n d k : ℕ}

/-- `∑ⱼ (∑ₐ φ(c_{ja}) Mₐ)² = ∑ₐ ∑_b φ(∑ⱼ c_{ja} c_{jb}) Mₐ M_b`. -/
theorem sum_sq_lin {R : Type*} [CommRing R] (φ : ℝ →+* R) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (c : ι → κ → ℝ) (M : κ → R) :
    ∑ j, (∑ a, φ (c j a) * M a) ^ 2 = ∑ a, ∑ b, φ (∑ j, c j a * c j b) * (M a * M b) := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]; ring

/-- **Gram step**: squares of polynomials of degree at most `t` are as many squares as there are
monomials of degree at most `t`, with the same total squared coefficient norm. -/
theorem gram_family {t N : ℕ} (q : Fin N → MvPolynomial (FVar d) ℝ)
    (hq : ∀ j, (q j).totalDegree ≤ t) :
    ∃ B : Mon d t → Mon d t → ℝ,
      (∑ j', (∑ a, C (B j' a) * monomial a.1 (1 : ℝ)) ^ 2 = ∑ j, q j ^ 2) ∧
      ∑ j', ∑ a, B j' a ^ 2 = ∑ j, coeffNorm (q j) ^ 2 := by
  set c : Fin N → Mon d t → ℝ := fun j a => (q j).coeff a.1
  set K : Mon d t → Mon d t → ℝ := fun a b => ∑ j, c j a * c j b with hKdef
  have hK : ∀ a b, K a b = K b a := fun a b => by
    simp only [hKdef]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hpos : ∀ x : Mon d t → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b) := fun x => by
    have := sum_sq_lin (RingHom.id ℝ) c x
    simp only [RingHom.id_apply] at this
    rw [← this]; positivity
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg hK hpos
  refine ⟨B, ?_, ?_⟩
  · have h1 := sum_sq_lin (C : ℝ →+* MvPolynomial (FVar d) ℝ) B (fun a => monomial a.1 1)
    have h2 := sum_sq_lin (C : ℝ →+* MvPolynomial (FVar d) ℝ) c (fun a => monomial a.1 1)
    have h3 : ∀ j, (∑ a, C (c j a) * monomial a.1 (1 : ℝ)) = q j := fun j => sum_mon_eq (hq j)
    simp only [h3] at h2
    rw [h1, h2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hB a b]
  · calc ∑ j', ∑ a, B j' a ^ 2 = ∑ a, K a a := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => by rw [hB a a]; simp [sq]
      _ = ∑ j, ∑ a : Mon d t, c j a ^ 2 := by
          simp only [hKdef]; rw [Finset.sum_comm]; simp [sq]
      _ = ∑ j, coeffNorm (q j) ^ 2 := Finset.sum_congr rfl fun j _ => (coeffNorm_sq_eq (hq j)).symm

variable {η : ℝ} {S : Fin d → Fin d → ℝ}

theorem SqCert.deg_q_le (c : SqCert d k η S) (j : Fin c.nq) : (c.q j).totalDegree ≤ 2 := by
  have := c.deg_q j; omega

theorem SqCert.deg_q'_le (c : SqCert d k η S) (j : Fin c.nq') :
    (c.q' j).totalDegree ≤ qdeg' d k := by
  have := c.deg_q' j; unfold qdeg'; omega

theorem SqCert.deg_p_le (c : SqCert d k η S) (l : AxIdx d) :
    (c.p l).totalDegree ≤ 4 - (axPoly l).totalDegree := by
  have := c.deg_p l; omega

/-- The Gram factor of the squares `qⱼ`. -/
def SqCert.gramQ (c : SqCert d k η S) : Mon d 2 → Mon d 2 → ℝ :=
  (gram_family c.q c.deg_q_le).choose

/-- The Gram factor of the squares `q'ⱼ`. -/
def SqCert.gramQ' (c : SqCert d k η S) : Mon d (qdeg' d k) → Mon d (qdeg' d k) → ℝ :=
  (gram_family c.q' c.deg_q'_le).choose

theorem SqCert.gramQ_sq (c : SqCert d k η S) :
    ∑ j', (∑ a, C (c.gramQ j' a) * monomial a.1 (1 : ℝ)) ^ 2 = ∑ j, c.q j ^ 2 :=
  (gram_family c.q c.deg_q_le).choose_spec.1

theorem SqCert.gramQ'_sq (c : SqCert d k η S) :
    ∑ j', (∑ a, C (c.gramQ' j' a) * monomial a.1 (1 : ℝ)) ^ 2 = ∑ j, c.q' j ^ 2 :=
  (gram_family c.q' c.deg_q'_le).choose_spec.1

theorem SqCert.gramQ_norm (c : SqCert d k η S) :
    ∑ j', ∑ a, c.gramQ j' a ^ 2 = ∑ j, coeffNorm (c.q j) ^ 2 :=
  (gram_family c.q c.deg_q_le).choose_spec.2

theorem SqCert.gramQ'_norm (c : SqCert d k η S) :
    ∑ j', ∑ a, c.gramQ' j' a ^ 2 = ∑ j, coeffNorm (c.q' j) ^ 2 :=
  (gram_family c.q' c.deg_q'_le).choose_spec.2

/-- The auxiliary values given by a certificate in square form. -/
def SqCert.assign (c : SqCert d k η S) : DKAux d k → ℝ :=
  Sum.elim (fun x => (c.p x.1).coeff x.2.1)
    (Sum.elim (fun x => c.gramQ x.1 x.2) (fun x => c.gramQ' x.1 x.2))

theorem SqCert.assign_normSq (c : SqCert d k η S) : ∑ x, c.assign x ^ 2 = c.normSq := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [SqCert.assign, Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, c.gramQ_norm, c.gramQ'_norm, SqCert.normSq,
    ← add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun l _ => (coeffNorm_sq_eq (c.deg_p_le l)).symm

section MapEval

variable (y : Fin n → Vec d) (aux : DKAux d k → ℝ)

/-- The evaluation of the coefficients at real points `y` and auxiliary values `aux`. -/
def evY : MvPolynomial (DKVar n d k) ℝ →+* ℝ := eval (yAssign y aux)

theorem map_evY_liftP (p : MvPolynomial (FVar d) ℝ) : map (evY y aux) (liftP n d k p) = p := by
  rw [liftP, map_map]
  have : (evY y aux).comp (C : ℝ →+* MvPolynomial (DKVar n d k) ℝ) = RingHom.id ℝ := by
    ext r; simp [evY]
  rw [this, map_id]

theorem map_evY_linComb {t : ℕ} (x : Mon d t → DKAux d k) :
    map (evY y aux) (linComb n d k fun a => auxV n d k (x a)) =
      ∑ a, C (aux (x a)) * monomial a.1 1 := by
  simp [linComb, map_sum, auxV, evY, yAssign]

theorem evY_covV (a b : Fin d) :
    evY y aux (covV (n := n) (ι := DKAux d k) a b) = covR y a b := by
  simp [evY, covV, meanV, yV, yAssign, covR, meanR, map_sum]

theorem map_evY_bPoly : map (evY y aux) (bPoly n d k η) = certPoly η (covR y) := by
  simp only [bPoly, certPoly, map_sub, map_C, map_sum, map_mul, map_X, evY_covV]
  simp [evY, vX]

end MapEval

/-- **(P1), norm-bounded form**: a certificate of (10.4) in square form for real points `y`
extends to a solution of `𝒱_Y` whose auxiliary values have squared norm equal to that of the
certificate. -/
theorem dk_extend_norm (y : Fin n → Vec d) (c : SqCert d k η (covR y)) :
    ∃ aux : DKAux d k → ℝ, (∀ e ∈ dkEqs n d k η, eval (yAssign y aux) e = 0) ∧
      ∑ x, aux x ^ 2 ≤ c.normSq := by
  refine ⟨c.assign, ?_, (c.assign_normSq).le⟩
  have hres : map (evY y c.assign) (resPoly n d k η) = 0 := by
    rw [resPoly, map_sub, map_evY_bPoly, hPoly]
    simp only [map_add, map_sum, map_mul, map_pow, map_evY_liftP]
    simp only [pPoly, qPoly, q'Poly, map_evY_linComb, SqCert.assign, Sum.elim_inl, Sum.elim_inr]
    rw [c.gramQ_sq, c.gramQ'_sq]
    simp only [show ∀ l, ∑ a : Mon d (4 - (axPoly l).totalDegree),
        C ((c.p l).coeff a.1) * monomial a.1 (1 : ℝ) = c.p l from fun l => sum_mon_eq (c.deg_p_le l)]
    rw [← c.eq, sub_self]
  rintro e ⟨m, rfl⟩
  have := congrArg (fun P => P.coeff m) hres
  simpa [coeff_map, evY] using this

/-- **(P1)**: real points satisfying (10.4) extend to a solution of `𝒱_Y`. -/
theorem dk_extend (y : Fin n → Vec d) (h : CertBounded k η y) :
    ∃ aux : DKAux d k → ℝ, ∀ e ∈ dkEqs n d k η, eval (yAssign y aux) e = 0 := by
  obtain ⟨c⟩ := sqCert_of_certBounded h
  obtain ⟨aux, haux, -⟩ := dk_extend_norm y c
  exact ⟨aux, haux⟩

end SparseMean
