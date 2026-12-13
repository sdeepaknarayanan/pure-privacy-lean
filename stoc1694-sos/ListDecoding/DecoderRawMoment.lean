module

public import ListDecoding.BlockSolver
public import ListDecoding.DecoderMomentTransfer

/-! Coefficient extraction and direction substitution in the block moment equations. -/

@[expose] public section

namespace ListDecoding

open SoS SoS.Solver MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace RawCertificate

/-- The appended direction exponents of a raw polynomial term. -/
def directionExponents (a : Layout) (t : List ℕ × ℚ) : List ℕ :=
  (SoS.Solver.Poly.expo a.extendedSize t.1).drop a.size

/-- The real polynomial obtained by substituting a polynomial direction into a
raw direction monomial. -/
def directionMonomial (a : Layout) (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ)
    (e : List ℕ) : MvPolynomial (Fin a.size) ℝ :=
  ∏ j : Fin a.dimension, v j ^ e.getD j 0

private theorem getD_drop_eq (e : List ℕ) (n i : ℕ) :
    (e.drop n).getD i 0 = e.getD (n + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Substitute the given direction, leaving all internal variables fixed. -/
def substituteDirection (a : Layout) (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    MvPolynomial (Fin (a.size + a.dimension)) ℝ →ₐ[ℝ] MvPolynomial (Fin a.size) ℝ :=
  aeval fun i => if h : i.val < a.size then X ⟨i.val, h⟩
    else v ⟨i.val - a.size, by have hi := i.isLt; omega⟩

@[simp] theorem substituteDirection_internal (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (i : Fin a.size) :
    substituteDirection a v (X (Fin.castAdd a.dimension i)) = X i := by
  rw [substituteDirection, aeval_X]
  simp [i.isLt]

@[simp] theorem substituteDirection_external (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (j : Fin a.dimension) :
    substituteDirection a v (X (Fin.natAdd a.size j)) = v j := by
  rw [substituteDirection, aeval_X]
  simp

theorem substituteDirection_single (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (t : List ℕ × ℚ) :
    substituteDirection a v (RawPoly.toPoly (a.size + a.dimension) [t]) =
      RawPoly.toPoly a.size [(t.1.take a.size, t.2)] *
        directionMonomial a v (directionExponents a t) := by
  have hc (r : ℝ) : substituteDirection a v (C r) = C r := by
    simp [substituteDirection]
  rw [MaxCut.toPoly_single, MaxCut.toPoly_single, map_mul, hc, map_prod]
  change _ * (∏ i : Fin (a.size + a.dimension), _) = _
  rw [Fin.prod_univ_add]
  simp only [map_pow, substituteDirection_internal, substituteDirection_external, Fin.val_castAdd,
    Fin.val_natAdd, directionMonomial, directionExponents]
  rw [mul_assoc]
  congr 2
  · apply prod_congr rfl
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]
  · apply prod_congr rfl
    intro j hj
    have h : a.size + j.val < a.extendedSize := (Fin.natAdd a.size j).isLt
    rw [getD_drop_eq, SoS.Solver.Poly.getD_expo _ h]

/-- A direction-homogeneous polynomial can be reconstructed exactly from its
coefficient rows, then evaluated at an arbitrary polynomial direction. -/
theorem substituteDirection_eq_sum_coefficients (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (p : RawPoly)
    (S : Finset (List ℕ)) (hS : ∀ t ∈ p, directionExponents a t ∈ S) :
    substituteDirection a v (p.toPoly (a.size + a.dimension)) =
      ∑ e ∈ S, (directionCoefficient a e p).toPoly a.size * directionMonomial a v e := by
  classical
  induction p with
  | nil => simp [MaxCut.toPoly_nil, directionCoefficient]
  | cons t p ih =>
    rw [MaxCut.toPoly_cons, map_add, substituteDirection_single,
      ih (fun u hu => hS u (List.mem_cons_of_mem _ hu))]
    have hmem := hS t List.mem_cons_self
    have hterm (e : List ℕ) :
        (directionCoefficient a e (t :: p)).toPoly a.size * directionMonomial a v e =
          (if directionExponents a t = e then
            RawPoly.toPoly a.size [(t.1.take a.size, t.2)] * directionMonomial a v e else 0) +
          (directionCoefficient a e p).toPoly a.size * directionMonomial a v e := by
      by_cases h : directionExponents a t = e
      · have hb : ((SoS.Solver.Poly.expo a.extendedSize t.1).drop a.size == e) = true := by
          simpa [directionExponents] using h
        have hc : directionCoefficient a e (t :: p) =
            (t.1.take a.size, t.2) :: directionCoefficient a e p := by
          simp [directionCoefficient, hb]
        rw [hc, MaxCut.toPoly_cons, ite_eq_left h, add_mul]
      · have hb : ((SoS.Solver.Poly.expo a.extendedSize t.1).drop a.size == e) = false := by
          simpa [directionExponents] using h
        have hc : directionCoefficient a e (t :: p) = directionCoefficient a e p := by
          simp [directionCoefficient, hb]
        rw [hc, ite_eq_right h, zero_add]
    rw [sum_congr rfl fun e _ => hterm e, sum_add_distrib, sum_ite_eq, ite_eq_left hmem]

/-- Characterization of the enumerated homogeneous direction exponents. -/
theorem mem_homogeneousExponents {n d : ℕ} {e : List ℕ} :
    e ∈ homogeneousExponents n d ↔ e.length = n ∧ e.sum = d := by
  rw [homogeneousExponents, List.mem_filter, Mono.mem_all]
  simp only [beq_iff_eq]
  omega

theorem directionExponents_length (a : Layout) (t : List ℕ × ℚ) :
    (directionExponents a t).length = a.dimension := by
  simp [directionExponents, Layout.extendedSize]

theorem direction_exponent_sets_nodup (n d : ℕ) :
    (homogeneousExponents n d).Nodup := (Mono.nodup_all n d).filter _

/-- The sum of the exponents in the appended variables. -/
def directionDegree (a : Layout) (e : List ℕ) : ℕ :=
  ∑ j : Fin a.dimension, e.getD (a.size + j) 0

/-- All raw terms are homogeneous of the declared degree in the direction. -/
def DirectionHomogeneous (a : Layout) (k : ℕ) (p : RawPoly) : Prop :=
  ∀ t ∈ p, directionDegree a t.1 = k

theorem directionExponents_sum (a : Layout) (t : List ℕ × ℚ) :
    (directionExponents a t).sum = directionDegree a t.1 := by
  let e := directionExponents a t
  have hlen : e.length = a.dimension := directionExponents_length a t
  change e.sum = _
  rw [← Mono.sum_getD_eq_sum]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
  dsimp only [e, directionExponents]
  have hj := (finCongr hlen j).isLt
  change j.val < a.dimension at hj
  have h : a.size + j.val < a.extendedSize := by
    change a.size + j.val < a.size + a.dimension
    omega
  rw [getD_drop_eq, SoS.Solver.Poly.getD_expo _ h]
  rfl

theorem DirectionHomogeneous.substitute_eq_sum (a : Layout) {d : ℕ} {p : RawPoly}
    (h : DirectionHomogeneous a d p)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    substituteDirection a v (p.toPoly (a.size + a.dimension)) =
      ∑ e ∈ (homogeneousExponents a.dimension d).toFinset,
        (directionCoefficient a e p).toPoly a.size * directionMonomial a v e := by
  apply substituteDirection_eq_sum_coefficients
  intro t ht
  exact List.mem_toFinset.mpr (mem_homogeneousExponents.mpr
    ⟨directionExponents_length a t, (directionExponents_sum a t).trans (h t ht)⟩)

private theorem getD_indeterminate {n j i : ℕ} (hi : i < n) :
    ((List.range n).map (fun k => if k = j then 1 else 0)).getD i 0 =
      if i = j then 1 else 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_addE {n i : ℕ} (hi : i < n) (e f : List ℕ) :
    (SoS.Solver.Poly.addE n e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  simp [SoS.Solver.Poly.addE, List.getD_eq_getElem?_getD, hi]

theorem directionDegree_addE (a : Layout) (e f : List ℕ) :
    directionDegree a (SoS.Solver.Poly.addE a.extendedSize e f) =
      directionDegree a e + directionDegree a f := by
  unfold directionDegree
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => getD_addE (Fin.natAdd a.size j).isLt e f

theorem directionHomogeneous_constant (a : Layout) (c : ℚ) :
    DirectionHomogeneous a 0 (constant a.extendedSize c) := by
  intro t ht
  simp only [constant, List.mem_singleton] at ht
  subst t
  unfold directionDegree
  exact sum_eq_zero fun j _ => List.getD_replicate 0 (Fin.natAdd a.size j).isLt

theorem directionHomogeneous_internal (a : Layout) (i : ℕ) (hi : i < a.size) :
    DirectionHomogeneous a 0 (indeterminate a.extendedSize i) := by
  intro t ht
  simp only [indeterminate, List.mem_singleton] at ht
  subst t
  unfold directionDegree
  refine sum_eq_zero fun j _ => ?_
  have hj : a.size + j.val < a.extendedSize := (Fin.natAdd a.size j).isLt
  rw [getD_indeterminate hj, ite_eq_right (by omega)]

theorem directionHomogeneous_external (a : Layout) (i : Fin a.dimension) :
    DirectionHomogeneous a 1 (indeterminate a.extendedSize (a.size + i)) := by
  intro t ht
  simp only [indeterminate, List.mem_singleton] at ht
  subst t
  unfold directionDegree
  calc
    _ = ∑ j : Fin a.dimension, if j = i then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      have hj' : a.size + j.val < a.extendedSize := (Fin.natAdd a.size j).isLt
      rw [getD_indeterminate hj']
      simp [Fin.ext_iff]
    _ = 1 := by simp

theorem DirectionHomogeneous.scale {a : Layout} {d : ℕ} {p : RawPoly} (c : ℚ)
    (h : DirectionHomogeneous a d p) : DirectionHomogeneous a d (scale c p) := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  exact h t' ht'

theorem DirectionHomogeneous.sub {a : Layout} {d : ℕ} {p q : RawPoly}
    (hp : DirectionHomogeneous a d p) (hq : DirectionHomogeneous a d q) :
    DirectionHomogeneous a d (sub p q) := by
  intro t ht
  obtain hp' | hq' := List.mem_append.mp ht
  · exact hp t hp'
  · exact (hq.scale (-1)) t hq'

theorem DirectionHomogeneous.mul {a : Layout} {d e : ℕ} {p q : RawPoly}
    (hp : DirectionHomogeneous a d p) (hq : DirectionHomogeneous a e q) :
    DirectionHomogeneous a (d + e) (mul a.extendedSize p q) := by
  intro t ht
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  simp only [directionDegree_addE, hp s hs, hq u hu]

theorem DirectionHomogeneous.pow {a : Layout} {d : ℕ} {p : RawPoly}
    (hp : DirectionHomogeneous a d p) (k : ℕ) :
    DirectionHomogeneous a (d * k) (pow a.extendedSize p k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero, RawCertificate.pow] using directionHomogeneous_constant a 1
  | succ k ih => simpa only [RawCertificate.pow, Nat.mul_succ, Nat.add_comm] using hp.mul ih

theorem DirectionHomogeneous.flatMap {a : Layout} {d : ℕ} {ι : Type*}
    (s : List ι) (f : ι → RawPoly) (h : ∀ i ∈ s, DirectionHomogeneous a d (f i)) :
    DirectionHomogeneous a d (s.flatMap f) := by
  intro t ht
  obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
  exact h i hi t ht

theorem Layout.weight_lt_size (a : Layout) {i : ℕ} (hi : i < a.records) : i < a.size := by
  simp only [Layout.size, Layout.covarianceStart, Layout.gramStart, Layout.mean]
  omega

theorem Layout.mean_lt_size (a : Layout) {j : ℕ} (hj : j < a.dimension) : a.mean j < a.size := by
  simp only [Layout.size, Layout.covarianceStart, Layout.gramStart, Layout.mean]
  omega

theorem Layout.gram_lt_size (a : Layout) {i j : ℕ}
    (hi : i < a.directionBasis.length) (hj : j < a.directionBasis.length) : a.gram i j < a.size := by
  let l := a.directionBasis.length
  have hpart : i * l + j < l ^ 2 := calc
    _ < i * l + l := Nat.add_lt_add_left hj _
    _ = (i + 1) * l := by rw [Nat.add_mul, one_mul]
    _ ≤ l * l := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_two _).symm
  simp only [Layout.gram, Layout.size, Layout.covarianceStart]
  change a.gramStart + i * l + j < a.gramStart + l ^ 2 + a.dimension ^ 2
  omega

private theorem directionDegree_append_replicate (a : Layout) (e : List ℕ)
    (he : e.length = a.dimension) : directionDegree a (List.replicate a.size 0 ++ e) = e.sum := by
  unfold directionDegree
  rw [← Mono.sum_getD_eq_sum]
  refine Fintype.sum_equiv (finCongr he.symm) _ _ fun j => ?_
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem sum_addE {n : ℕ} {e f : List ℕ} (he : e.length = n) (hf : f.length = n) :
    (SoS.Solver.Poly.addE n e f).sum = e.sum + f.sum := by
  have h (p : List ℕ) (hp : p.length = n) :
      p.sum = ∑ j : Fin n, p.getD j 0 := by
    rw [← Mono.sum_getD_eq_sum]
    exact Fintype.sum_equiv (finCongr hp) _ _ fun j => rfl
  rw [h _ (SoS.Solver.Poly.length_addE _ _ _), h e he, h f hf, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => getD_addE j.isLt e f

theorem directionHomogeneous_normPower (a : Layout) (heven : Even a.order) :
    DirectionHomogeneous a a.order (directionNormPower a) := by
  have hn : DirectionHomogeneous a 2 ((List.range a.dimension).flatMap fun j =>
      pow a.extendedSize (indeterminate a.extendedSize (a.size + j)) 2) := by
    apply DirectionHomogeneous.flatMap
    intro i hi
    exact (directionHomogeneous_external a ⟨i, List.mem_range.mp hi⟩).pow 2
  have h := hn.pow (a.order / 2)
  obtain ⟨s, hs⟩ := heven
  have h' : 2 * (a.order / 2) = a.order := by omega
  simpa only [h', directionNormPower] using h

theorem directionHomogeneous_gram (a : Layout) (heven : Even a.order) :
    DirectionHomogeneous a a.order (gramPolynomial a) := by
  unfold gramPolynomial
  apply DirectionHomogeneous.flatMap
  intro i hi
  apply DirectionHomogeneous.flatMap
  intro j hj
  apply DirectionHomogeneous.flatMap
  intro u hu
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have hu' := List.mem_range.mp hu
  have hm (l : ℕ) (hl : l < a.directionBasis.length) :
      (a.directionBasis.getD l []).length = a.dimension ∧
        (a.directionBasis.getD l []).sum = a.order / 2 :=
    mem_homogeneousExponents.mp (by
      rw [List.getD_eq_getElem _ _ hl]
      exact List.getElem_mem hl)
  obtain ⟨hdi, hsi⟩ := hm i hi'
  obtain ⟨hdj, hsj⟩ := hm j hj'
  have hg := (directionHomogeneous_internal a (a.gram i u) (a.gram_lt_size hi' hu')).mul
    (directionHomogeneous_internal a (a.gram j u) (a.gram_lt_size hj' hu'))
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  rw [directionDegree_addE, directionDegree_append_replicate _ _ (SoS.Solver.Poly.length_addE _ _ _),
    sum_addE hdi hdj, hsi, hsj, hg q hq]
  obtain ⟨s, hs⟩ := heven
  omega

theorem toPoly_constant (n : ℕ) (c : ℚ) : (constant n c).toPoly n = C (c : ℝ) := by
  rw [constant, MaxCut.toPoly_single]
  simp only [List.getD_replicate 0 (Fin.isLt _), pow_zero, prod_const_one, mul_one]

theorem toPoly_indeterminate {n : ℕ} (i : Fin n) :
    (indeterminate n i).toPoly n = X i := by
  rw [indeterminate, MaxCut.toPoly_single]
  simp only [Rat.cast_one, map_one, one_mul]
  calc
    _ = ∏ j : Fin n, X j ^ (if j = i then 1 else 0) := by
      apply prod_congr rfl
      intro j hj
      rw [getD_indeterminate j.isLt]
      simp [Fin.ext_iff]
    _ = _ := by simp [pow_ite]

theorem toPoly_scale (n : ℕ) (r : ℚ) (p : RawPoly) :
    (scale r p).toPoly n = C (r : ℝ) * p.toPoly n := by
  rw [scale, MaxCut.toPoly_map, RawPoly.toPoly, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [MaxCut.toPoly_single]
  simp only [Rat.cast_mul, map_mul, mul_assoc]

theorem toPoly_sub (n : ℕ) (p q : RawPoly) :
    (sub p q).toPoly n = p.toPoly n - q.toPoly n := by
  simp [sub, MaxCut.toPoly_append', toPoly_scale, sub_eq_add_neg]

theorem toPoly_mul (n : ℕ) (p q : RawPoly) : (mul n p q).toPoly n = p.toPoly n * q.toPoly n :=
  Coords.toPoly_mulRaw n p q

theorem toPoly_pow (n : ℕ) (p : RawPoly) (k : ℕ) : (pow n p k).toPoly n = p.toPoly n ^ k := by
  induction k with
  | zero => simp [pow, toPoly_constant]
  | succ k ih => rw [pow, toPoly_mul, ih, pow_succ']

theorem substituteDirection_constant (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (r : ℝ) :
    substituteDirection a v (C r) = C r := by
  simp [substituteDirection]

theorem substituteDirection_raw_internal (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (i : ℕ) (hi : i < a.size) :
    substituteDirection a v ((indeterminate (a.size + a.dimension) i).toPoly (a.size + a.dimension)) =
      X ⟨i, hi⟩ := by
  have h : (indeterminate (a.size + a.dimension) i).toPoly (a.size + a.dimension) =
      X (Fin.castAdd a.dimension ⟨i, hi⟩) := toPoly_indeterminate (Fin.castAdd a.dimension ⟨i, hi⟩)
  rw [h, substituteDirection_internal]

theorem substituteDirection_raw_external (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (j : Fin a.dimension) :
    substituteDirection a v ((indeterminate (a.size + a.dimension) (a.size + j)).toPoly
      (a.size + a.dimension)) = v j := by
  have h : (indeterminate (a.size + a.dimension) (a.size + j)).toPoly (a.size + a.dimension) =
      X (Fin.natAdd a.size j) := toPoly_indeterminate (Fin.natAdd a.size j)
  rw [h, substituteDirection_external]

private theorem sum_map_range {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Coords.sum_map_getElem]
  exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp

theorem substituteDirection_normPower (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    substituteDirection a v ((directionNormPower a).toPoly (a.size + a.dimension)) =
      (∑ j : Fin a.dimension, v j ^ 2) ^ (a.order / 2) := by
  change substituteDirection a v ((pow (a.size + a.dimension)
    ((List.range a.dimension).flatMap fun j => pow (a.size + a.dimension)
      (indeterminate (a.size + a.dimension) (a.size + j)) 2) (a.order / 2)).toPoly _) = _
  rw [toPoly_pow, map_pow, MaxCut.toPoly_flatMap, sum_map_range, map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [toPoly_pow, map_pow, substituteDirection_raw_external]

private theorem substituteDirection_shift (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (e : List ℕ) (p : RawPoly) :
    substituteDirection a v ((SoS.Solver.Poly.shift (a.size + a.dimension)
      (List.replicate a.size 0 ++ e) p).toPoly (a.size + a.dimension)) =
      directionMonomial a v e * substituteDirection a v (p.toPoly (a.size + a.dimension)) := by
  rw [SoS.Solver.Poly.toPoly_shift, map_mul]
  congr 1
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), map_mul,
    substituteDirection_constant, map_prod, Fin.prod_univ_add]
  simp only [Mono.toFinsupp_apply, map_pow, substituteDirection_internal,
    substituteDirection_external, Fin.val_castAdd, Fin.val_natAdd, map_one]
  have hi (i : Fin a.size) : (List.replicate a.size 0 ++ e).getD i 0 = 0 := by
    rw [List.getD_append _ _ _ _ (by simp), List.getD_replicate 0 i.isLt]
  have hj (j : Fin a.dimension) : (List.replicate a.size 0 ++ e).getD (a.size + j) 0 = e.getD j 0 := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  simp only [directionMonomial, hi, hj, pow_zero, prod_const_one, one_mul]

private theorem directionMonomial_addE (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (e f : List ℕ) :
    directionMonomial a v (SoS.Solver.Poly.addE a.dimension e f) =
      directionMonomial a v e * directionMonomial a v f := by
  rw [directionMonomial, directionMonomial, directionMonomial, ← Finset.prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [getD_addE j.isLt, pow_add]

/-- The column of the auxiliary Gram factor evaluated at the given direction. -/
def blockGramColumn (a : Layout) (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ)
    (u : Fin a.directionBasis.length) : MvPolynomial (Fin a.size) ℝ :=
  ∑ i : Fin a.directionBasis.length, X ⟨a.gram i u, a.gram_lt_size i.isLt u.isLt⟩ *
    directionMonomial a v (a.directionBasis.getD i [])

theorem substituteDirection_gram (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    substituteDirection a v ((gramPolynomial a).toPoly (a.size + a.dimension)) =
      ∑ u : Fin a.directionBasis.length, (blockGramColumn a v u) ^ 2 := by
  let m := a.directionBasis.length
  let q := fun (i u : Fin m) =>
    (X ⟨a.gram i u, a.gram_lt_size i.isLt u.isLt⟩ : MvPolynomial (Fin a.size) ℝ) *
      directionMonomial a v (a.directionBasis.getD i [])
  calc
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ u : Fin m, q i u * q j u := by
      change substituteDirection a v (RawPoly.toPoly (a.size + a.dimension) ((List.range m).flatMap fun i =>
        (List.range m).flatMap fun j => (List.range m).flatMap fun u =>
          SoS.Solver.Poly.shift (a.size + a.dimension) (List.replicate a.size 0 ++
            SoS.Solver.Poly.addE a.dimension (a.directionBasis.getD i []) (a.directionBasis.getD j []))
              (mul (a.size + a.dimension) (indeterminate (a.size + a.dimension) (a.gram i u))
                (indeterminate (a.size + a.dimension) (a.gram j u))))) = _
      simp only [MaxCut.toPoly_flatMap]
      rw [sum_map_range, map_sum]
      apply sum_congr rfl
      intro i hi
      rw [sum_map_range, map_sum]
      apply sum_congr rfl
      intro j hj
      rw [sum_map_range, map_sum]
      apply sum_congr rfl
      intro u hu
      rw [substituteDirection_shift, directionMonomial_addE, toPoly_mul, map_mul,
        substituteDirection_raw_internal a v _ (a.gram_lt_size i.isLt u.isLt),
        substituteDirection_raw_internal a v _ (a.gram_lt_size j.isLt u.isLt)]
      dsimp [q]
      ring
    _ = ∑ i : Fin m, ∑ u : Fin m, ∑ j : Fin m, q i u * q j u := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = ∑ u : Fin m, ∑ i : Fin m, ∑ j : Fin m, q i u * q j u := sum_comm
    _ = _ := by
      change (∑ u : Fin m, ∑ i : Fin m, ∑ j : Fin m, q i u * q j u) =
        ∑ u : Fin m, (∑ i : Fin m, q i u) ^ 2
      simp only [pow_two, Finset.sum_mul_sum]

end RawCertificate

open RawCertificate

private theorem blockDirectionAt_homogeneous (a : Layout) (X : ℕ → ℕ → ℚ) (i : ℕ) :
    DirectionHomogeneous a 1 (blockDirectionAt a X i) := by
  unfold blockDirectionAt
  apply DirectionHomogeneous.flatMap
  intro j hj
  have hj' := List.mem_range.mp hj
  exact ((directionHomogeneous_constant a (X i j)).sub
    (directionHomogeneous_internal a (a.mean j) (a.mean_lt_size hj'))).mul
    (directionHomogeneous_external a ⟨j, hj'⟩)

/-- The substituted direction appearing in one observation's block moment. -/
def blockDirectionValue (a : Layout) (observations : ℕ → ℕ → ℚ) (i : ℕ)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) : MvPolynomial (Fin a.size) ℝ :=
  ∑ j : Fin a.dimension,
    (C (observations i j : ℝ) - X ⟨a.mean j, a.mean_lt_size j.isLt⟩) * v j

theorem substitute_blockDirectionAt (a : Layout) (observations : ℕ → ℕ → ℚ) (i : ℕ)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    substituteDirection a v ((blockDirectionAt a observations i).toPoly (a.size + a.dimension)) =
      blockDirectionValue a observations i v := by
  change substituteDirection a v (RawPoly.toPoly (a.size + a.dimension) ((List.range a.dimension).flatMap fun j =>
    RawCertificate.mul (a.size + a.dimension)
      (RawCertificate.sub (constant (a.size + a.dimension) (observations i j))
        (indeterminate (a.size + a.dimension) (a.mean j)))
      (indeterminate (a.size + a.dimension) (a.size + j)))) = _
  rw [MaxCut.toPoly_flatMap, sum_map_range, map_sum, blockDirectionValue]
  refine sum_congr rfl fun j _ => ?_
  rw [toPoly_mul, toPoly_sub, toPoly_constant, map_mul, map_sub,
    substituteDirection_constant, substituteDirection_raw_internal a v _ (a.mean_lt_size j.isLt),
    substituteDirection_raw_external]

/-- The polynomial from which the block solver extracts its moment rows. -/
def blockMomentResidualRaw (a : Layout) (k : ℕ) (bound gramScale : ℚ)
    (X : ℕ → ℕ → ℚ) : RawPoly :=
  let moments := (List.range a.records).flatMap fun i =>
    RawCertificate.mul a.extendedSize (indeterminate a.extendedSize i)
      (RawCertificate.pow a.extendedSize (blockDirectionAt a X i) a.order)
  RawCertificate.sub
    (RawCertificate.sub (RawCertificate.scale bound (directionNormPower a))
      (RawCertificate.scale (1 / (k : ℚ)) moments))
    (RawCertificate.scale gramScale (gramPolynomial a))

theorem blockMomentEquationsRaw_eq (a : Layout) (k : ℕ) (bound gramScale : ℚ)
    (X : ℕ → ℕ → ℚ) : blockMomentEquationsRaw a k bound gramScale X =
      (homogeneousExponents a.dimension a.order).map fun e =>
        directionCoefficient a e (blockMomentResidualRaw a k bound gramScale X) := rfl

theorem blockMomentResidualRaw_homogeneous (a : Layout) (k : ℕ) (bound gramScale : ℚ)
    (X : ℕ → ℕ → ℚ) (heven : Even a.order) :
    DirectionHomogeneous a a.order (blockMomentResidualRaw a k bound gramScale X) := by
  have hm : DirectionHomogeneous a a.order ((List.range a.records).flatMap fun i =>
      RawCertificate.mul a.extendedSize (indeterminate a.extendedSize i)
        (RawCertificate.pow a.extendedSize (blockDirectionAt a X i) a.order)) := by
    apply DirectionHomogeneous.flatMap
    intro i hi
    have hw := directionHomogeneous_internal a i (a.weight_lt_size (List.mem_range.mp hi))
    simpa only [Nat.one_mul, Nat.zero_add] using hw.mul ((blockDirectionAt_homogeneous a X i).pow a.order)
  exact (((directionHomogeneous_normPower a heven).scale bound).sub
    (hm.scale (1 / (k : ℚ)))).sub ((directionHomogeneous_gram a heven).scale gramScale)

/-- Evaluating the actual homogeneous block residual is exactly the sum of the
actual solver coefficient equations at the polynomial direction. -/
theorem blockMomentRows_substitute (a : Layout) (k : ℕ) (bound gramScale : ℚ)
    (X : ℕ → ℕ → ℚ) (heven : Even a.order)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    substituteDirection a v ((blockMomentResidualRaw a k bound gramScale X).toPoly (a.size + a.dimension)) =
      ∑ e ∈ (homogeneousExponents a.dimension a.order).toFinset,
        (directionCoefficient a e (blockMomentResidualRaw a k bound gramScale X)).toPoly a.size *
          directionMonomial a v e :=
  (blockMomentResidualRaw_homogeneous a k bound gramScale X heven).substitute_eq_sum a v

/-- The upper directional moment bound minus the moment of the selected observations. -/
def blockChosenMomentGap (a : Layout) (k : ℕ) (bound : ℚ) (observations : ℕ → ℕ → ℚ)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) : MvPolynomial (Fin a.size) ℝ :=
  C (bound : ℝ) * (∑ j : Fin a.dimension, v j ^ 2) ^ (a.order / 2) -
    C ((1 / (k : ℚ) : ℚ) : ℝ) * ∑ i : Fin a.records,
      X ⟨i.val, a.weight_lt_size i.isLt⟩ * blockDirectionValue a observations i v ^ a.order

theorem blockMomentResidual_substitute (a : Layout) (k : ℕ) (bound gramScale : ℚ)
    (observations : ℕ → ℕ → ℚ) (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    substituteDirection a v
      ((blockMomentResidualRaw a k bound gramScale observations).toPoly (a.size + a.dimension)) =
      blockChosenMomentGap a k bound observations v -
        C (gramScale : ℝ) * ∑ u : Fin a.directionBasis.length, (blockGramColumn a v u) ^ 2 := by
  let moment := fun i => RawCertificate.mul (a.size + a.dimension) (indeterminate (a.size + a.dimension) i)
    (RawCertificate.pow (a.size + a.dimension) (blockDirectionAt a observations i) a.order)
  have hm : substituteDirection a v
      (RawPoly.toPoly (a.size + a.dimension) ((List.range a.records).flatMap moment)) =
      ∑ i : Fin a.records, X ⟨i.val, a.weight_lt_size i.isLt⟩ * blockDirectionValue a observations i v ^ a.order := by
    rw [MaxCut.toPoly_flatMap, sum_map_range, map_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp [moment]
    rw [toPoly_mul, toPoly_pow, map_mul, map_pow,
      substituteDirection_raw_internal a v _ (a.weight_lt_size i.isLt), substitute_blockDirectionAt]
  change substituteDirection a v ((RawCertificate.sub (RawCertificate.sub
    (scale bound (directionNormPower a)) (scale (1 / (k : ℚ)) ((List.range a.records).flatMap moment)))
    (scale gramScale (gramPolynomial a))).toPoly (a.size + a.dimension)) = _
  simp only [toPoly_sub, toPoly_scale, map_sub, map_mul, substituteDirection_constant,
    substituteDirection_normPower, substituteDirection_gram, blockChosenMomentGap, hm]

/-- The chosen-moment gap is exactly the auxiliary Gram squares plus the
actual solver rows multiplied by the substituted direction monomials. -/
theorem blockChosenMomentGap_eq_rows (a : Layout) (k : ℕ) (bound gramScale : ℚ)
    (observations : ℕ → ℕ → ℚ) (heven : Even a.order)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) :
    blockChosenMomentGap a k bound observations v =
      (∑ u : Fin a.directionBasis.length, C (gramScale : ℝ) * (blockGramColumn a v u) ^ 2) +
      ∑ e ∈ (homogeneousExponents a.dimension a.order).toFinset,
        (directionCoefficient a e (blockMomentResidualRaw a k bound gramScale observations)).toPoly a.size *
          directionMonomial a v e := by
  have h := blockMomentRows_substitute a k bound gramScale observations heven v
  rw [blockMomentResidual_substitute] at h
  rw [← Finset.mul_sum]
  linear_combination h

/-- The size of a substituted direction monomial is controlled by its total
direction degree, rather than by the ambient number of variables. -/
theorem directionMonomial_bounds (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) (e : List ℕ) {B : ℝ}
    (he : e.length = a.dimension)
    (hd : ∀ j, (v j).totalDegree ≤ 1) (hB : ∀ j, coeffNorm1 (v j) ≤ B) :
    (directionMonomial a v e).totalDegree ≤ e.sum ∧
      coeffNorm1 (directionMonomial a v e) ≤ B ^ e.sum := by
  have hsum : (∑ j : Fin a.dimension, e.getD j 0) = e.sum := by
    rw [← Mono.sum_getD_eq_sum]
    exact Fintype.sum_equiv (finCongr he.symm) _ _ fun j => rfl
  unfold directionMonomial
  constructor
  · rw [← hsum]
    refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun j _ => ?_)
    simpa only [Nat.mul_one] using totalDegree_pow_le_of_le (e.getD j 0) (hd j)
  · refine (coeffNorm1_prod_le _ _).trans ((prod_le_prod₀ (fun j _ => coeffNorm1_nonneg _)
      (fun j _ => coeffNorm1_pow_le_of_le (hB j) _)).trans_eq ?_)
    rw [Finset.prod_pow_eq_pow_sum, hsum]

theorem blockGramColumn_bounds (a : Layout)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ) {B : ℝ}
    (hd : ∀ j, (v j).totalDegree ≤ 1) (hB : ∀ j, coeffNorm1 (v j) ≤ B)
    (u : Fin a.directionBasis.length) :
    (blockGramColumn a v u).totalDegree ≤ 1 + a.order / 2 ∧
      coeffNorm1 (blockGramColumn a v u) ≤ (a.directionBasis.length : ℝ) * B ^ (a.order / 2) := by
  have h (i : Fin a.directionBasis.length) := by
    have hi : a.directionBasis.getD i [] ∈ homogeneousExponents a.dimension (a.order / 2) := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact List.getElem_mem i.isLt
    obtain ⟨hlen, hsum⟩ := mem_homogeneousExponents.mp hi
    simpa only [hsum] using directionMonomial_bounds a v (a.directionBasis.getD i []) hlen hd hB
  constructor
  · unfold blockGramColumn
    apply totalDegree_finsetSum_le
    intro i hi
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_left (h i).1 _
  · unfold blockGramColumn
    have hh (i : Fin a.directionBasis.length) (hi : i ∈ Finset.univ) :
        coeffNorm1 (X ⟨a.gram i u, a.gram_lt_size i.isLt u.isLt⟩ *
          directionMonomial a v (a.directionBasis.getD i [])) ≤ B ^ (a.order / 2) := by
      simpa only [coeffNorm1_X, one_mul] using coeffNorm1_mul_le_of_le
        (le_rfl : coeffNorm1 (X (⟨a.gram i u, a.gram_lt_size i.isLt u.isLt⟩ : Fin a.size) :
          MvPolynomial (Fin a.size) ℝ) ≤ _ ) (h i).2
    simpa only [Finset.card_univ, Fintype.card_fin] using coeffNorm1_sum_le_card_mul _ _ hh

/-- Quantitative transfer of the concrete solver's chosen moment gap from the
paired coefficient rows. -/
theorem blockChosenMomentGap_local_lower (a : Layout) (k D : ℕ) (bound gramScale : ℚ)
    (observations : ℕ → ℕ → ℚ) (heven : Even a.order)
    (v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) (w : MvPolynomial (Fin a.size) ℝ) {δ B : ℝ}
    (hδ : 0 ≤ δ) (hg : 0 ≤ gramScale) (hpos : LocalCertificate L D 1 δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1)
    (hvd : ∀ j, (v j).totalDegree ≤ 1) (hvB : ∀ j, coeffNorm1 (v j) ≤ B)
    (hD : a.order + 4 ≤ D)
    (hrows : ∀ g ∈ blockMomentEquationsRaw a k bound gramScale observations,
      LocalCertificate L D (g.toPoly a.size) δ ∧
      LocalCertificate L D (-(g.toPoly a.size)) δ ∧
      (g.toPoly a.size).totalDegree + 2 * (a.order + 1) ≤ D) :
    -(2 * δ * ((a.directionBasis.length : ℝ) * gramScale *
        ((a.directionBasis.length : ℝ) * B ^ (a.order / 2)) ^ 2) +
      δ * ((homogeneousExponents a.dimension a.order).toFinset.card : ℝ) * (B ^ (2 * a.order) + 1)) ≤
      L (w * blockChosenMomentGap a k bound observations v) := by
  let S := (homogeneousExponents a.dimension a.order).toFinset
  let g := fun e => (directionCoefficient a e (blockMomentResidualRaw a k bound gramScale observations)).toPoly a.size
  have hdir (e : List ℕ) (he : e ∈ S) :
      (directionMonomial a v e).totalDegree ≤ a.order ∧ coeffNorm1 (directionMonomial a v e) ≤ B ^ a.order := by
    obtain ⟨hlen, hsum⟩ := mem_homogeneousExponents.mp (List.mem_toFinset.mp he)
    simpa only [hsum] using directionMonomial_bounds a v e hlen hvd hvB
  have hg' : (0 : ℝ) ≤ gramScale := by exact_mod_cast hg
  have hrow (e : List ℕ) (he : e ∈ S) := hrows _ (by
    rw [blockMomentEquationsRaw_eq]
    exact List.mem_map_of_mem (List.mem_toFinset.mp he) :
      directionCoefficient a e (blockMomentResidualRaw a k bound gramScale observations) ∈
        blockMomentEquationsRaw a k bound gramScale observations)
  have hprec := decoder_local_substituted_moment_lower hδ hpos hbool hbool' hw hw₁
    (Finset.univ : Finset (Fin a.directionBasis.length)) S (fun _ => (gramScale : ℝ))
    (blockGramColumn a v) g (directionMonomial a v)
    (blockChosenMomentGap_eq_rows a k bound gramScale observations heven v)
    (fun u _ => ⟨hg', by
      have hd := (blockGramColumn_bounds a v hvd hvB u).1
      omega⟩)
    (fun e he => ⟨(hrow e he).1, (hrow e he).2.1, by
      have hd := (hrow e he).2.2
      have he' := (hdir e he).1
      change (g e).totalDegree + 2 * (a.order + 1) ≤ D at hd
      omega⟩)
  have hsumGram : (∑ u : Fin a.directionBasis.length, (gramScale : ℝ) * coeffNorm1 (blockGramColumn a v u) ^ 2) ≤
      (a.directionBasis.length : ℝ) * gramScale * ((a.directionBasis.length : ℝ) * B ^ (a.order / 2)) ^ 2 := by
    calc
      _ ≤ ∑ _u : Fin a.directionBasis.length, (gramScale : ℝ) *
          ((a.directionBasis.length : ℝ) * B ^ (a.order / 2)) ^ 2 :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _)
          (blockGramColumn_bounds a v hvd hvB u).2 2) hg'
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hsumRow : (∑ e ∈ S, (coeffNorm1 (directionMonomial a v e) ^ 2 + 1)) ≤
      (S.card : ℝ) * (B ^ (2 * a.order) + 1) := by
    calc
      _ ≤ ∑ _e ∈ S, (B ^ (2 * a.order) + 1) := by
        apply sum_le_sum
        intro e he
        have hh := pow_le_pow_left₀ (coeffNorm1_nonneg _) (hdir e he).2 2
        rw [← pow_mul, mul_comm a.order] at hh
        exact add_le_add_left hh 1
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hG := mul_le_mul_of_nonneg_left hsumGram (show 0 ≤ 2 * δ by positivity)
  have hR := mul_le_mul_of_nonneg_left hsumRow hδ
  change -(2 * δ * _ + δ * (S.card : ℝ) * _) ≤ _
  nlinarith only [hprec, hG, hR]

private def blockInternalDegree (a : Layout) (e : List ℕ) : ℕ :=
  ∑ j : Fin a.size, e.getD j 0

private def BlockInternalDegreeLE (a : Layout) (d : ℕ) (p : RawPoly) : Prop :=
  ∀ t ∈ p, blockInternalDegree a t.1 ≤ d

private theorem blockInternalDegree_addE (a : Layout) (e f : List ℕ) :
    blockInternalDegree a (SoS.Solver.Poly.addE a.extendedSize e f) =
      blockInternalDegree a e + blockInternalDegree a f := by
  unfold blockInternalDegree
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val < a.extendedSize := (Fin.castAdd a.dimension j).isLt
  exact RawCertificate.getD_addE hj e f

private theorem blockInternalDegreeLE_constant (a : Layout) (c : ℚ) :
    BlockInternalDegreeLE a 0 (constant a.extendedSize c) := by
  intro t ht
  simp only [constant, List.mem_singleton] at ht
  subst t
  have hs : blockInternalDegree a (List.replicate a.extendedSize 0) = 0 := by
    unfold blockInternalDegree
    exact sum_eq_zero fun j _ => List.getD_replicate 0 (Fin.castAdd a.dimension j).isLt
  exact hs.le

private theorem blockInternalDegreeLE_indeterminate (a : Layout) (i : ℕ) :
    BlockInternalDegreeLE a (if i < a.size then 1 else 0) (indeterminate a.extendedSize i) := by
  intro t ht
  simp only [indeterminate, List.mem_singleton] at ht
  subst t
  unfold blockInternalDegree
  have h : (∑ j : Fin a.size, ((List.range a.extendedSize).map
      (fun k => if k = i then 1 else 0)).getD j 0) = ∑ j : Fin a.size, if j.val = i then 1 else 0 := by
    refine sum_congr rfl fun j _ => ?_
    have hj : j.val < a.extendedSize := (Fin.castAdd a.dimension j).isLt
    exact RawCertificate.getD_indeterminate hj
  change (∑ j : Fin a.size, ((List.range a.extendedSize).map
      (fun k => if k = i then 1 else 0)).getD j 0) ≤ _
  rw [h]
  by_cases hi : i < a.size
  · rw [ite_eq_left hi]
    have hEq : (∑ j : Fin a.size, if j.val = i then 1 else 0) = 1 := by
      calc
        _ = ∑ j : Fin a.size, if j = ⟨i, hi⟩ then 1 else 0 := by
          apply sum_congr rfl
          intro j hj
          simp [Fin.ext_iff]
        _ = _ := by simp
    exact hEq.le
  · rw [ite_eq_right hi]
    apply (sum_eq_zero fun j _ => ?_).le
    rw [ite_eq_right (by have := j.isLt; omega)]

private theorem BlockInternalDegreeLE.mono {a : Layout} {d e : ℕ} {p : RawPoly}
    (h : BlockInternalDegreeLE a d p) (hde : d ≤ e) : BlockInternalDegreeLE a e p :=
  fun t ht => (h t ht).trans hde

private theorem BlockInternalDegreeLE.scale {a : Layout} {d : ℕ} {p : RawPoly} (r : ℚ)
    (h : BlockInternalDegreeLE a d p) : BlockInternalDegreeLE a d (RawCertificate.scale r p) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact h s hs

private theorem BlockInternalDegreeLE.sub {a : Layout} {d : ℕ} {p q : RawPoly}
    (hp : BlockInternalDegreeLE a d p) (hq : BlockInternalDegreeLE a d q) :
    BlockInternalDegreeLE a d (RawCertificate.sub p q) := by
  intro t ht
  obtain ht' | ht' := List.mem_append.mp ht
  · exact hp t ht'
  · exact hq.scale (-1) t ht'

private theorem BlockInternalDegreeLE.mul {a : Layout} {d e : ℕ} {p q : RawPoly}
    (hp : BlockInternalDegreeLE a d p) (hq : BlockInternalDegreeLE a e q) :
    BlockInternalDegreeLE a (d + e) (RawCertificate.mul a.extendedSize p q) := by
  intro t ht
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  simp only [blockInternalDegree_addE]
  exact Nat.add_le_add (hp s hs) (hq u hu)

private theorem BlockInternalDegreeLE.pow {a : Layout} {d : ℕ} {p : RawPoly}
    (h : BlockInternalDegreeLE a d p) (t : ℕ) : BlockInternalDegreeLE a (d * t) (RawCertificate.pow a.extendedSize p t) := by
  induction t with
  | zero => simpa only [Nat.mul_zero, RawCertificate.pow] using blockInternalDegreeLE_constant a 1
  | succ t ih => simpa only [Nat.mul_succ, Nat.add_comm, RawCertificate.pow] using h.mul ih

private theorem BlockInternalDegreeLE.flatMap {a : Layout} {d : ℕ} {ι : Type*}
    (s : List ι) (f : ι → RawPoly) (h : ∀ i ∈ s, BlockInternalDegreeLE a d (f i)) :
    BlockInternalDegreeLE a d (s.flatMap f) := by
  intro t ht
  obtain ⟨j, hj, ht'⟩ := List.mem_flatMap.mp ht
  exact h j hj t ht'

private theorem BlockInternalDegreeLE.shiftDirection {a : Layout} {d : ℕ} {p : RawPoly}
    (h : BlockInternalDegreeLE a d p) (e : List ℕ) :
    BlockInternalDegreeLE a d (SoS.Solver.Poly.shift a.extendedSize (List.replicate a.size 0 ++ e) p) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have hzero : blockInternalDegree a (List.replicate a.size 0 ++ e) = 0 := by
    unfold blockInternalDegree
    refine sum_eq_zero fun j _ => ?_
    rw [List.getD_append _ _ _ _ (by simp), List.getD_replicate 0 j.isLt]
  change blockInternalDegree a (SoS.Solver.Poly.addE _ _ _) ≤ d
  rw [blockInternalDegree_addE, hzero, zero_add]
  exact h u hu

private theorem blockMomentResidualRaw_internalDegree (a : Layout) (k : ℕ) (bound gramScale : ℚ)
    (observations : ℕ → ℕ → ℚ) (ht : 1 ≤ a.order) :
    BlockInternalDegreeLE a (a.order + 1) (blockMomentResidualRaw a k bound gramScale observations) := by
  have hvar (j : ℕ) : BlockInternalDegreeLE a 1 (indeterminate a.extendedSize j) :=
    (blockInternalDegreeLE_indeterminate a j).mono (by split <;> omega)
  have hdir (j : ℕ) : BlockInternalDegreeLE a 0 (indeterminate a.extendedSize (a.size + j)) := by
    simpa only [ite_eq_right (show ¬ a.size + j < a.size by omega)] using
      blockInternalDegreeLE_indeterminate a (a.size + j)
  have h_norm : BlockInternalDegreeLE a 0 (directionNormPower a) := by
    have h : BlockInternalDegreeLE a 0 ((List.range a.dimension).flatMap fun j =>
        RawCertificate.pow a.extendedSize (indeterminate a.extendedSize (a.size + j)) 2) := by
      apply BlockInternalDegreeLE.flatMap
      intro j hj
      simpa only [Nat.zero_mul] using (hdir j).pow 2
    simpa only [directionNormPower, Nat.zero_mul] using h.pow (a.order / 2)
  have h_gram : BlockInternalDegreeLE a 2 (gramPolynomial a) := by
    unfold gramPolynomial
    apply BlockInternalDegreeLE.flatMap
    intro i hi
    apply BlockInternalDegreeLE.flatMap
    intro j hj
    apply BlockInternalDegreeLE.flatMap
    intro u hu
    exact ((hvar (a.gram i u)).mul (hvar (a.gram j u))).shiftDirection _
  have h_one (i : ℕ) : BlockInternalDegreeLE a 1 (blockDirectionAt a observations i) := by
    unfold blockDirectionAt
    apply BlockInternalDegreeLE.flatMap
    intro j hj
    have h := (blockInternalDegreeLE_constant a (observations i j)).mono (Nat.zero_le 1)
    exact (h.sub (hvar (a.mean j))).mul (hdir j)
  have h_moments : BlockInternalDegreeLE a (a.order + 1) ((List.range a.records).flatMap fun i =>
      RawCertificate.mul a.extendedSize (indeterminate a.extendedSize i)
        (RawCertificate.pow a.extendedSize (blockDirectionAt a observations i) a.order)) := by
    apply BlockInternalDegreeLE.flatMap
    intro i hi
    simpa only [Nat.one_mul, Nat.add_comm] using (hvar i).mul ((h_one i).pow a.order)
  exact (((h_norm.mono (Nat.zero_le _)).scale bound).sub (h_moments.scale (1 / (k : ℚ)))).sub
    ((h_gram.mono (by omega)).scale gramScale)

private theorem directionCoefficient_degree_le_of_internal {a : Layout} {d : ℕ} {p : RawPoly}
    (h : BlockInternalDegreeLE a d p) (e : List ℕ) :
    ((directionCoefficient a e p).toPoly a.size).totalDegree ≤ d := by
  rw [← SoS.Solver.Poly.degree_eq_totalDegree, SoS.Solver.Poly.degree, SoS.Solver.Poly.foldl_max_le_iff]
  refine ⟨Nat.zero_le _, ?_⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have ht' := (List.mem_filter.mp ht).1
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht'
  have hd := h u (List.mem_filter.mp hu).1
  change (SoS.Solver.Poly.expo a.size (u.1.take a.size)).sum ≤ d
  rw [← Mono.degree_toFinsupp (SoS.Solver.Poly.length_expo _ _), SoS.Solver.Poly.toFinsupp_expo,
    Finsupp.degree_eq_sum]
  have heq : (∑ i : Fin a.size, Mono.toFinsupp a.size (u.1.take a.size) i) = blockInternalDegree a u.1 := by
    refine sum_congr rfl fun j _ => ?_
    simp only [Mono.toFinsupp_apply, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt]
  rw [heq]
  exact hd

/-- Each actual moment row has internal degree at most `t+1`; the appended
direction variables are absent from the polynomial given to the solver. -/
theorem blockMomentEquationsRaw_degree_le (a : Layout) (k : ℕ) (bound gramScale : ℚ)
    (observations : ℕ → ℕ → ℚ) (ht : 1 ≤ a.order) :
    ∀ g ∈ blockMomentEquationsRaw a k bound gramScale observations,
      (g.toPoly a.size).totalDegree ≤ a.order + 1 := by
  intro g hg
  rw [blockMomentEquationsRaw_eq] at hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  exact directionCoefficient_degree_le_of_internal
    (blockMomentResidualRaw_internalDegree a k bound gramScale observations ht) e

/-- Each main score moment row uses only the internal variables of the certificate. -/
theorem scoreMomentEquations_degree_le (a : Layout) (m bound gramScale : ℚ)
    (ht : 2 ≤ a.order) (g : RawPoly) (hg : g ∈ momentEquations a m bound gramScale) :
    (g.toPoly a.size).totalDegree ≤ a.order := by
  unfold momentEquations at hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  apply directionCoefficient_degree_le_of_internal
  have hvar (j : ℕ) : BlockInternalDegreeLE a 1 (indeterminate a.extendedSize j) :=
    (blockInternalDegreeLE_indeterminate a j).mono (by split <;> omega)
  have hdir (j : ℕ) : BlockInternalDegreeLE a 0 (indeterminate a.extendedSize (a.size + j)) := by
    simpa only [ite_eq_right (show ¬ a.size + j < a.size by omega)] using
      blockInternalDegreeLE_indeterminate a (a.size + j)
  have h_norm : BlockInternalDegreeLE a 0 (directionNormPower a) := by
    have h : BlockInternalDegreeLE a 0 ((List.range a.dimension).flatMap fun j =>
        RawCertificate.pow a.extendedSize (indeterminate a.extendedSize (a.size + j)) 2) := by
      apply BlockInternalDegreeLE.flatMap
      intro j _
      simpa only [Nat.zero_mul] using (hdir j).pow 2
    simpa only [directionNormPower, Nat.zero_mul] using h.pow (a.order / 2)
  have h_gram : BlockInternalDegreeLE a 2 (gramPolynomial a) := by
    unfold gramPolynomial
    apply BlockInternalDegreeLE.flatMap
    intro i _
    apply BlockInternalDegreeLE.flatMap
    intro j _
    apply BlockInternalDegreeLE.flatMap
    intro u _
    exact ((hvar (a.gram i u)).mul (hvar (a.gram j u))).shiftDirection _
  have h_one (i : ℕ) : BlockInternalDegreeLE a 1 (directionAt a i) := by
    unfold directionAt
    apply BlockInternalDegreeLE.flatMap
    intro j _
    exact ((hvar (a.y i j)).sub (hvar (a.mean j))).mul (hdir j)
  have h_moments : BlockInternalDegreeLE a a.order ((List.range a.records).flatMap fun i =>
      RawCertificate.pow a.extendedSize (directionAt a i) a.order) := by
    apply BlockInternalDegreeLE.flatMap
    intro i _
    simpa only [Nat.one_mul] using (h_one i).pow a.order
  exact (((h_norm.mono (Nat.zero_le _)).scale bound).sub (h_moments.scale _)).sub
    ((h_gram.mono ht).scale gramScale)

end

end ListDecoding
