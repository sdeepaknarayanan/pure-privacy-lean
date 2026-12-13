import SparseMean.Assembly.Concrete
import SparseMean.Assembly.AlgUtility
import SparseMean.Assembly.RadiusUtility
import SparseMean.Assembly.DeficitInstance
import SparseMean.Assembly.DataEvents

/-!
# Utility of the sketch and the radius stages of `alg` (`ASSEMBLY_PLAN.md`, utility chain, steps 4–6)

The hypotheses `hsk` and `hrad` of `alg_outBad_le_half` (`AlgUtility.lean`) for the concrete
components `parts T solve S coinsS` (`Concrete.lean`), on the utility inputs of the frozen
statement: the input `((k, d, R, ε, α, β), ℓ₀, records (π ∘ X))` with `ℓ₀ = meshOf k η̂`,
`η̂ = etaQ c α`, and `X` an `η₀`-corruption (`η₀ ≤ η`) of `X⋆` in the data event.

## Main results (namespace `SparseMean.Assembly.UtilRad`)

* `util_radius`: there are good sketches `G` and bad radii `B sk` with sketch-law mass outside
  `G` at most `β/8`, two-stage radius mass in `B sk` at most `β/8` for `sk ∈ G`, RIP of order
  `2k` (constant `1/10`) for `sk ∈ G`, and for `L ∉ B sk`: `profExact … L ≤ (5/2) η̂ n` and
  `L ≤ ‖μ⋆‖₁ + 4 √k δ̄₀` (the inputs of the sampler side).
* `RadConds`: the conditions on the constants (plain inequalities).
* `sketch_bad_le`: `SparseRIP` (as `SparseRIPWith CA`) at the order `min(2k, d)`, through
  `skLaw_compl_eq_signProb`; the identity sketch when `m = d`.
* `radius_bad_le_concrete`: `Parts.radius_bad_le` with the stages of `radStage_grid`, inner failure
  `β/10` and `e^{2(2τ + a/4 + ζ)} ≤ 5/4`.
* `data_WS`: (W) from the witness (`profile_le_witness'`) and (S) from soundness
  (`l1_le_of_profile_le`) for the profile `Fprof` of the algorithm's records.
* `algData_facts`: the algorithm's real data `vecOf (dataQ n d Y)` is `algData`, an
  `η̂`-corruption of the records `π_{R̄_m}(X⋆)`, which are `η̂`-resilient (`2 C_res + 1`);
  bounds by `RbarQ`.
* `dataEvent_RbMin_compl_le`: the data event at `R̄_m = min(R̄, RbarQ - 1)` fails with probability
  at most `β/2`.

## Deviations

* **The data event is taken at `R̄_m = min(R̄, RbarQ - 1)`, not at `R̄`.** `normRec` zeroes records
  with a coordinate above `RbarQ`, and `π` rounds down, so `|π(x)_j| ≤ R̄ + 2^{-ℓ₀}`. Only
  `R̄ ≤ RbarQ` is known (both bracket `X + 1`), so at `R̄` a good record could be zeroed. At `R̄_m`
  the records satisfy `|π(x)_j| ≤ RbarQ - 1 + 2^{-ℓ₀} ≤ RbarQ`. `R̄_m` is admissible, so
  `dataEvent_compl_le` still gives `β/2`.
* **(W) without `0 < η_c`** (`profile_le_witness'`): `η_c = etaC s̄` is a `Classical.choose`, and
  `1 + η log(1/η) = s̄` also has a negative root, so `InstHyp.hηc0` is not available. The witness
  only needs `η_c log(1/η_c) ≤ 1`.
-/

open scoped ENNReal
open MvPolynomial SoS

noncomputable section

namespace SparseMean.Assembly.UtilRad

open SparseMean SparseMean.Bit SparseMean.TM SparseMean.Deficit

/-! ### The algorithm's records -/

section Records

variable {n d : ℕ}

/-- The record the algorithm works with: the coordinates `z_j 2^{-ℓ₀}` of `z = roundRec ℓ₀ R̄ x`,
replaced by `0` if one of them exceeds the zeroing radius `R̄'` (`normRec`). -/
def algRec (ℓ₀ : ℕ) (Rb Rb' : ℚ) (x : Vec d) : Fin d → ℚ :=
  if ∃ j, Rb' < |((roundRec ℓ₀ Rb x j : ℤ) : ℚ) / 2 ^ ℓ₀| then 0
  else fun a => ((roundRec ℓ₀ Rb x a : ℤ) : ℚ) / 2 ^ ℓ₀

theorem normRec_ofFn (ℓ₀ : ℕ) (Rb' : ℚ) (z : Fin d → ℤ) (a : Fin d) :
    (normRec d ℓ₀ Rb' (List.ofFn z)).getD a 0 =
      if ∃ j, Rb' < |((z j : ℤ) : ℚ) / 2 ^ ℓ₀| then 0 else ((z a : ℤ) : ℚ) / 2 ^ ℓ₀ := by
  have hz : ∀ j : Fin d, (List.ofFn z).getD j 0 = z j := fun j => by
    simp [List.getD_eq_getElem?_getD]
  unfold normRec
  simp only [hz]
  by_cases h : ∃ j, Rb' < |((z j : ℤ) : ℚ) / 2 ^ ℓ₀|
  · have hany : (List.ofFn fun j : Fin d => ((z j : ℤ) : ℚ) / 2 ^ ℓ₀).any
        (fun t => decide (Rb' < |t|)) = true := by
      obtain ⟨j, hj⟩ := h
      rw [List.any_eq_true]
      exact ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, by simpa using hj⟩
    rw [ite_eq_left hany, ite_eq_left h]
    simp [List.getD_eq_getElem?_getD]
  · have hany : (List.ofFn fun j : Fin d => ((z j : ℤ) : ℚ) / 2 ^ ℓ₀).any
        (fun t => decide (Rb' < |t|)) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      rw [List.any_eq_true] at hc
      obtain ⟨t, ht, hdt⟩ := hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
      exact h ⟨j, by simpa using hdt⟩
    rw [ite_eq_right (by simp [hany]), ite_eq_right h]
    simp [List.getD_eq_getElem?_getD]

/-- **The algorithm's data.** On the input `records (π ∘ X)`, the records `dataQ n d Y` read by
the radius stages and the sampler are the `algRec` of the points. -/
theorem dataQ_records (ℓ₀ : ℕ) (Rb Rb' : ℚ) (X : Fin n → Vec d) :
    dataQ n d ((records fun i => roundRec ℓ₀ Rb (X i)).map (normRec d ℓ₀ Rb')) =
      fun i => algRec ℓ₀ Rb Rb' (X i) := by
  funext i a
  have hi : ((records fun i => roundRec ℓ₀ Rb (X i)).map (normRec d ℓ₀ Rb')).getD i [] =
      normRec d ℓ₀ Rb' (List.ofFn (roundRec ℓ₀ Rb (X i))) := by
    simp [records, List.getD_eq_getElem?_getD]
  rw [dataQ, hi, normRec_ofFn]
  unfold algRec
  split_ifs <;> rfl

theorem abs_algRec_le {ℓ₀ : ℕ} {Rb Rb' : ℚ} (h0 : 0 ≤ Rb') (x : Vec d) (a : Fin d) :
    |algRec ℓ₀ Rb Rb' x a| ≤ Rb' := by
  unfold algRec
  split_ifs with h
  · simpa using h0
  · push Not at h
    exact h a

/-- `|⌊x 2^ℓ⌋ 2^{-ℓ}| ≤ |x| + 1`. -/
theorem abs_floor_div_le (x : ℝ) (ℓ : ℕ) : |(⌊x * 2 ^ ℓ⌋ : ℝ) / 2 ^ ℓ| ≤ |x| + 1 := by
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  have h1 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have hf1 := Int.floor_le (x * 2 ^ ℓ)
  have hf2 := Int.lt_floor_add_one (x * 2 ^ ℓ)
  have e1 : (⌊x * 2 ^ ℓ⌋ : ℝ) / 2 ^ ℓ ≤ x := by rw [div_le_iff₀ h2]; linarith
  have e2 : x - 1 ≤ (⌊x * 2 ^ ℓ⌋ : ℝ) / 2 ^ ℓ := by
    rw [le_div_iff₀ h2]
    nlinarith
  rw [abs_le]
  constructor <;> linarith [le_abs_self x, neg_abs_le x]

theorem roundRec_of_le {ℓ₀ : ℕ} {Rb : ℚ} {x : Vec d} (h : ∀ j, |x j| ≤ (Rb : ℝ)) :
    roundRec ℓ₀ Rb x = fun j => ⌊x j * 2 ^ ℓ₀⌋ := by
  unfold roundRec
  rw [ite_eq_right (by push Not; exact h)]

/-- On a point with `‖x‖_∞ ≤ R̄_m ≤ R̄` and `R̄_m + 1 ≤ R̄'`, the algorithm's record is the record
`π(x)` at the radius `R̄_m` (no zeroing happens). -/
theorem algRec_eq {ℓ₀ : ℕ} {Rb Rbm Rb' : ℚ} {x : Vec d} (hx : ∀ j, |x j| ≤ (Rbm : ℝ))
    (hRbm : Rbm ≤ Rb) (hRb' : (Rbm : ℝ) + 1 ≤ Rb') :
    (WithLp.toLp 2 fun a => ((algRec ℓ₀ Rb Rb' x a : ℚ) : ℝ) : Vec d) = recReal ℓ₀ Rbm x := by
  have hRbmR : (Rbm : ℝ) ≤ Rb := by exact_mod_cast hRbm
  have h1 : roundRec ℓ₀ Rb x = fun j => ⌊x j * 2 ^ ℓ₀⌋ :=
    roundRec_of_le fun j => (hx j).trans hRbmR
  have h2 : roundRec ℓ₀ Rbm x = fun j => ⌊x j * 2 ^ ℓ₀⌋ := roundRec_of_le hx
  have hno : ¬ ∃ j, Rb' < |((roundRec ℓ₀ Rb x j : ℤ) : ℚ) / 2 ^ ℓ₀| := by
    rintro ⟨j, hj⟩
    rw [h1] at hj
    have hjR : ((Rb' : ℚ) : ℝ) < |(((⌊x j * 2 ^ ℓ₀⌋ : ℤ) : ℚ) / 2 ^ ℓ₀ : ℚ)| := by
      exact_mod_cast hj
    push_cast at hjR
    have := abs_floor_div_le (x j) ℓ₀
    linarith [hx j]
  unfold algRec
  rw [ite_eq_right hno]
  ext a
  simp only [recReal_apply, h1, h2]
  push_cast
  rfl

/-- The algorithm's data as real points. -/
def algData (ℓ₀ : ℕ) (Rb Rb' : ℚ) (X : Fin n → Vec d) : Fin n → Vec d :=
  vecOf fun i => algRec ℓ₀ Rb Rb' (X i)

theorem algData_bound {ℓ₀ : ℕ} {Rb Rb' : ℚ} (h0 : 0 ≤ Rb') (X : Fin n → Vec d) (i : Fin n)
    (a : Fin d) : |algData ℓ₀ Rb Rb' X i a| ≤ (Rb' : ℝ) := by
  have h := abs_algRec_le (ℓ₀ := ℓ₀) (Rb := Rb) h0 (X i) a
  have : |((algRec ℓ₀ Rb Rb' (X i) a : ℚ) : ℝ)| ≤ (Rb' : ℝ) := by exact_mod_cast h
  exact this

/-- **Corruptions.** For `η₀ ≤ η`, the algorithm's data of an `η₀`-corruption `X` of `X⋆` is an
`η`-corruption of the records `π(X⋆)` at the radius `R̄_m`, when `‖X⋆ᵢ‖_∞ ≤ R̄_m ≤ R̄` and
`R̄_m + 1 ≤ R̄'`. -/
theorem algData_corruption {ℓ₀ : ℕ} {Rb Rbm Rb' : ℚ} {η₀ η : ℝ} (hη : η₀ ≤ η)
    {Xs X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X) (hXs : ∀ i j, |Xs i j| ≤ (Rbm : ℝ))
    (hRbm : Rbm ≤ Rb) (hRb' : (Rbm : ℝ) + 1 ≤ Rb') :
    IsCorruption η (fun i => recReal ℓ₀ Rbm (Xs i)) (algData ℓ₀ Rb Rb' X) := by
  unfold IsCorruption at hX ⊢
  have hsub : (Finset.univ.filter fun i => algData ℓ₀ Rb Rb' X i ≠ recReal ℓ₀ Rbm (Xs i)) ⊆
      Finset.univ.filter fun i => X i ≠ Xs i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hXi
    apply hi
    rw [← algRec_eq (hXs i) hRbm hRb', ← hXi]
    rfl
  have hc : ((Finset.univ.filter fun i => algData ℓ₀ Rb Rb' X i ≠ recReal ℓ₀ Rbm (Xs i)).card : ℝ) ≤
      ((Finset.univ.filter fun i => X i ≠ Xs i).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have : η₀ * n ≤ η * n := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg n)
  linarith

end Records

/-! ### The sketch -/

section Sketch

/-- The body of `SparseRIP` with an explicit constant `C_A`. -/
def SparseRIPWith (CA : ℝ) : Prop :=
  ∀ (s d m : ℕ) (β : ℝ), 1 ≤ s → s ≤ d → 2 ≤ d → 0 < β → β < 1 →
    CA * (s * Real.log d + Real.log (1 / β)) ≤ m →
    signProb m d {σ | ¬ IsRIP s (1 / 10) (matMap (signMatrix σ))} ≤ ENNReal.ofReal β

theorem sparseRIPWith_of (h : SparseRIP) : ∃ CA : ℝ, 2 ≤ CA ∧ SparseRIPWith CA := h

/-- The coin list of a sign pattern: the sign of `(i, j)` at position `j + d i`. -/
def toSk (m d : ℕ) (σ : Fin m → Fin d → Bool) : List Bool :=
  List.ofFn fun t : Fin (m * d) => σ (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

theorem canonSk_eq (c : Cst) (l : List Bool) :
    canonSk c l = toSk c.dp.m c.dp.d (signsOf c.dp.m c.dp.d l) := by
  unfold canonSk toSk signsOf
  congr 1
  funext t
  simp [Nat.mod_add_div]

theorem toSk_getD {m d : ℕ} (σ : Fin m → Fin d → Bool) (i : Fin m) (j : Fin d) :
    (toSk m d σ).getD ((j : ℕ) + d * i) false = σ i j := by
  have hlt : (j : ℕ) + d * i < m * d := by
    have h1 : d * ((i : ℕ) + 1) ≤ d * m := Nat.mul_le_mul_left _ i.isLt
    have h2 := j.isLt
    rw [Nat.mul_comm m]
    nlinarith
  have he : (⟨(j : ℕ) + d * i, hlt⟩ : Fin (m * d)) = finProdFinEquiv (i, j) :=
    Fin.ext (by rw [finProdFinEquiv_apply_val])
  unfold toSk
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, dite_true, Option.getD_some]
  rw [he, Equiv.symm_apply_apply]

theorem ofFn_getD_getD {m d : ℕ} (f : Fin m → Fin d → ℚ) (i : Fin m) (j : Fin d) :
    ((List.ofFn fun i : Fin m => List.ofFn fun j : Fin d => f i j).getD i []).getD j 0 = f i j := by
  simp [List.getD_eq_getElem?_getD]

/-- The real matrix of the sketch rows. -/
def realMat (m d : ℕ) (A : List (List ℚ)) : Fin m → Fin d → ℝ :=
  fun i j => ((matOf m d A i j : ℚ) : ℝ)

theorem norm_matMap_sq {m d : ℕ} (A : Fin m → Fin d → ℝ) (x : Vec d) :
    ‖matMap A x‖ ^ 2 = ∑ i, (∑ j, A i j * x j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

theorem norm_sq_vec {d : ℕ} (x : Vec d) : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- The identity sketch (`m = d`) has RIP of every order with constant `1/10`. -/
theorem isRIP_rowsOf_id {m d : ℕ} (hm : m = d) (l : List Bool) (s : ℕ) :
    IsRIP s (1 / 10) (bpMap (realMat m d (rowsOf m d l))) := by
  subst hm
  have hA : realMat m m (rowsOf m m l) = fun i j => if i = j then 1 else 0 := by
    funext i j
    simp only [realMat, matOf, rowsOf, ↓reduceIte, ofFn_getD_getD]
    by_cases h : i = j
    · simp [h]
    · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      simp [h, h']
  intro x _
  have hn : ‖bpMap (realMat m m (rowsOf m m l)) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [bpMap, norm_matMap_sq, norm_sq_vec, hA]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hn]
  have h0 := sq_nonneg ‖x‖
  constructor <;> linarith

/-- The sign sketch: for `m ≠ d` and `m = q²`, the matrix of `toSk σ` is `signMatrix σ`. -/
theorem realMat_rowsOf_sign {m d q : ℕ} (hm : m ≠ d) (hq : m = q ^ 2)
    (σ : Fin m → Fin d → Bool) : realMat m d (rowsOf m d (toSk m d σ)) = signMatrix σ := by
  funext i j
  have hs : (Nat.sqrt m : ℝ) = Real.sqrt m := by
    rw [hq, Nat.sqrt_eq']
    push_cast
    rw [Real.sqrt_sq (Nat.cast_nonneg q)]
  simp only [realMat, matOf, rowsOf, hm, ↓reduceIte, ofFn_getD_getD, signAt, toSk_getD,
    signMatrix]
  push_cast
  rw [hs]
  split_ifs <;> simp

theorem isRIP_of_min {m d s : ℕ} {δ : ℝ} {A : Vec d →ₗ[ℝ] Vec m} (h : IsRIP (min s d) δ A) :
    IsRIP s δ A := by
  intro x hx
  refine h x (le_min hx ?_)
  have := Finset.card_le_univ (supp x)
  simpa using this

/-- The good sketches of the constants `c`: RIP of order `2k` with constant `1/10`. -/
def Gsk (c : Cst) : Set (List Bool) :=
  {sk | IsRIP (2 * c.dp.k) (1 / 10) (bpMap (realMat c.dp.m c.dp.d (skRows c sk)))}

open Classical in
theorem signProb_empty (m d : ℕ) : signProb m d ∅ = 0 := by
  unfold signProb
  simp

/-- **The sketch fails RIP with probability at most `β`** (`SparseRIP` at the order
`s = min(2k, d)`, the identity sketch when `m = d`). -/
theorem sketch_bad_le (T : Tune) (solve : SoS.Solver.Input → SoS.Solver.Output)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    {CA : ℝ} (hRIP : SparseRIPWith CA) (c : Cst) (hk : 1 ≤ c.dp.k) (hd : 2 ≤ c.dp.d)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hmq : c.dp.m = c.dp.d ∨ ∃ q : ℕ, c.dp.m = q ^ 2)
    (hsize : c.dp.m ≠ c.dp.d →
      CA * ((min (2 * c.dp.k) c.dp.d : ℕ) * Real.log c.dp.d + Real.log (1 / β)) ≤ c.dp.m) :
    ((parts T solve S coinsS).skLaw c c.dp.d).toOuterMeasure (Gsk c)ᶜ ≤ ENNReal.ofReal β := by
  rw [skLaw_compl_eq_signProb (parts T solve S coinsS) c c.dp.d (toSk c.dp.m c.dp.d)
    (fun l => canonSk_eq c l)]
  show signProb c.dp.m c.dp.d {σ | toSk c.dp.m c.dp.d σ ∉ Gsk c} ≤ _
  by_cases hm : c.dp.m = c.dp.d
  · have he : {σ : Fin c.dp.m → Fin c.dp.d → Bool | toSk c.dp.m c.dp.d σ ∉ Gsk c} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact isRIP_rowsOf_id hm _ _
    rw [he, signProb_empty]
    exact zero_le
  · obtain ⟨q, hq⟩ := hmq.resolve_left hm
    have hsub : {σ : Fin c.dp.m → Fin c.dp.d → Bool | toSk c.dp.m c.dp.d σ ∉ Gsk c} ⊆
        {σ | ¬ IsRIP (min (2 * c.dp.k) c.dp.d) (1 / 10) (matMap (signMatrix σ))} := by
      intro σ hσ hrip
      apply hσ
      show IsRIP (2 * c.dp.k) (1 / 10) (bpMap (realMat c.dp.m c.dp.d (rowsOf c.dp.m c.dp.d
        (toSk c.dp.m c.dp.d σ))))
      rw [realMat_rowsOf_sign hm hq σ]
      exact isRIP_of_min hrip
    refine (signProb_mono hsub).trans ?_
    exact hRIP _ _ _ _ (le_min (by omega) (by omega)) (min_le_right _ _) hd hβ0 hβ1 (hsize hm)

/-- On a good sketch, `‖A μ⋆‖² ≤ 4 R²` for `k`-sparse `μ⋆` with `‖μ⋆‖ ≤ R`. -/
theorem sketch_sq_le {m d k : ℕ} {A : Fin m → Fin d → ℝ} (h : IsRIP (2 * k) (1 / 10) (bpMap A))
    {μs : Vec d} (hsp : IsSparse k μs) {R : ℝ} (hμR : ‖μs‖ ≤ R) :
    ∑ i, (∑ j, A i j * μs j) ^ 2 ≤ 4 * R ^ 2 := by
  have h1 := (h μs (isSparse_mono (by omega) hsp)).2
  rw [bpMap, norm_matMap_sq] at h1
  have h2 : ‖μs‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμR 2
  have h3 := sq_nonneg ‖μs‖
  nlinarith

end Sketch

/-! ### (W) without `0 < η_c` -/

section Witness

variable {n d m : ℕ}

/-- **(W)**, as `profile_le_witness` (`DeficitInstance.lean`), with `η_c log(1/η_c) ≤ 1` in place
of `0 < η_c`. The level `η_c = etaC s̄` of the algorithm is a `Classical.choose`, and
`1 + η log(1/η) = s̄` also has a negative root, so `0 < η_c` is not available; the witness only
uses `η_c log(1/η_c) ≤ 1` (in the ball bound). -/
theorem profile_le_witness' {P : Deficit.Params d m} {η ηc η₁ ζ Cres Rinf : ℝ} {μs : Vec d}
    {Xg Xs X : Fin n → Vec d} (hn : 0 < n) (hk1 : 1 ≤ P.k) (hkd : P.k ≤ d) (hη1 : η ≤ 1)
    (hηc1 : ηc * Real.log (1 / ηc) ≤ 1) (hs0 : 0 ≤ sHalf η₁) (hζ : 0 ≤ ζ)
    (hclose : ∀ i a, |Xs i a - Xg i a| ≤ ζ) (hM : MinimaxCert P.k η₁ μs Xg)
    (hlev : sHalf η₁ + P.k * (2 * Real.sqrt 2 * ζ + ζ ^ 2) ≤ 1 / (2 * Real.exp 1))
    (hlevc : 1 + 2 * (sHalf η₁ + P.k * (2 * Real.sqrt 2 * ζ + ζ ^ 2)) ≤
      1 + ηc * Real.log (1 / ηc))
    (hres : Resilient P.k η Cres μs Xs) (hcorr : IsCorruption η Xs X) (hR0 : 0 ≤ Rinf)
    (hbdd : ∀ i a, |Xs i a| ≤ Rinf) (hψ : psi η ≤ P.psiB) (hnorm : ‖μs‖ ≤ P.R)
    (hsk : ∑ i, (∑ j, P.A i j * μs j) ^ 2 ≤ 4 * P.R ^ 2) (hball : ballBound n d Rinf P.R ≤ P.ball)
    (hnuc : 0 ≤ P.nuc) (hL : l1Norm μs ≤ P.L) :
    Deficit.profile P (dkEqs n d P.k ηc) X ≤ (⌊η * n⌋₊ : ℝ) := by
  obtain ⟨aux, haux, hnorm'⟩ := exists_aux_dk hn hk1 hs0 hζ hclose hM hlev hlevc
  have hW : WitHyp Xs X μs P (⌊η * n⌋₊ : ℝ) :=
    ⟨hk1, hkd, card_le_floor hcorr, hL, hnorm, hsk, topk_of_resilient hres hψ⟩
  have hb : ∑ v, witPt Xs X μs aux P.k v ^ 2 ≤ P.ball := by
    have h1 := ptNormSq_le Xs X μs aux P.k
    have h2 := sum_data_sq_le hbdd
    have h3 := sum_meanDev_sq_le hR0 hbdd hnorm
    have h4 := sum_coord_sq_le hnorm
    have h5 := sum_yW_sq_le hR0 hbdd hnorm
    have h3' : (d : ℝ) * ∑ a, meanDev μs Xs a ^ 2 ≤ d * (d * (Rinf + P.R) ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d)
    unfold ballBound at hball
    linarith
  exact profile_le_of_certNP (floor_mem_Icc hη1) (certNP_ofPoint aux hW haux hb hnuc)

end Witness

/-! ### Elementary facts about the constants -/

section ConstFacts

/-- For `0 < c ≤ 1/12` and `0 < α ≤ c`: `0 < η ≤ η̂`, `η̂ ≤ 2η`, `η̂ ≤ 1/64`, with `η = etaOf c α`,
`η̂ = etaQ c α`. -/
theorem etaHat_facts {T : Tune} {α : ℚ} (hc0 : 0 < T.c) (hc : T.c ≤ 1 / 12) (hα0 : 0 < α)
    (hαc : α ≤ T.c) :
    0 < etaOf T.c α ∧ etaOf T.c α ≤ ((etaHat T α : ℚ) : ℝ) ∧
      ((etaHat T α : ℚ) : ℝ) ≤ 2 * etaOf T.c α ∧ ((etaHat T α : ℚ) : ℝ) ≤ 1 / 64 ∧
      0 < etaHat T α := by
  have hcR : (T.c : ℝ) ≤ 1 / 12 := by
    have := (Rat.cast_le (K := ℝ)).2 hc; push_cast at this; exact this
  have hc0R : (0 : ℝ) < T.c := by exact_mod_cast hc0
  have hα0R : (0 : ℝ) < α := by exact_mod_cast hα0
  have hαcR : (α : ℝ) ≤ T.c := by exact_mod_cast hαc
  obtain ⟨h1, h2, h3, -, h5⟩ := etaQ_facts hc0 (by linarith) hα0 hαcR
  have hlog : 1 ≤ Real.log (1 / (α : ℝ)) := one_le_log_inv hα0R (by linarith)
  have hsq : 1 ≤ Real.sqrt (Real.log (1 / (α : ℝ))) := Real.one_le_sqrt.2 hlog
  have hle : etaOf T.c α ≤ (T.c : ℝ) * α := by
    unfold etaOf
    exact div_le_self (mul_pos hc0R hα0R).le hsq
  have hca : (T.c : ℝ) * α ≤ 1 / 144 := by nlinarith
  exact ⟨h1, h2, h3, by unfold etaHat; linarith, h5⟩

theorem two_le_log_inv {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 64) : 2 ≤ Real.log (1 / u) := by
  have h64 : (64 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ hu0]; linarith
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he := Real.exp_one_lt_d9
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have : Real.exp 1 * Real.exp 1 ≤ 3 * 3 :=
    mul_le_mul (by linarith) (by linarith) (Real.exp_pos 1).le (by norm_num)
  linarith

/-- **The rounding level.** With `ζ ≤ η̂/(20k)` and `η̂ ≤ 1/64`, `s₂ = s(η̂/4) + k(2√2ζ + ζ²)` has
`s₂ ≤ 1/(2e)`, `2 s₂ ≤ η̂ log(1/η̂)` and `2 s₂ ≤ 1/3`. -/
theorem level_facts {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 64) {k : ℕ} (hk : 1 ≤ k) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ u / (20 * k)) :
    sHalf (u / 4) + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2) ≤ 1 / (2 * Real.exp 1) ∧
      2 * (sHalf (u / 4) + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2)) ≤ u * Real.log (1 / u) ∧
      2 * (sHalf (u / 4) + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2)) ≤ 1 / 3 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Lu := Real.log (1 / u) with hLu
  have hL2 : 2 ≤ Lu := two_le_log_inv hu0 hu
  have huL : u * Lu ≤ 1 := mul_log_inv_le_one hu0
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hs : sHalf (u / 4) = u / 8 * (Real.log 4 + Lu) := by
    unfold sHalf
    rw [show 1 / (u / 4) = 4 * (1 / u) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    ring
  have hs' : sHalf (u / 4) ≤ u / 8 * (3 + Lu) := by
    rw [hs]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hkζ : (k : ℝ) * ζ ≤ u / 20 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 20 * k)] at hζ
    linarith
  have hζ1 : ζ ≤ 1 := by
    have : (k : ℝ) * ζ ≤ 1 := by linarith
    nlinarith
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have he : (k : ℝ) * (2 * Real.sqrt 2 * ζ + ζ ^ 2) ≤ u / 5 := by
    have h1 : (k : ℝ) * (2 * Real.sqrt 2 * ζ) ≤ 3 * (k * ζ) := by
      have : 2 * Real.sqrt 2 * ζ ≤ 3 * ζ := by nlinarith
      nlinarith
    have h2 : (k : ℝ) * ζ ^ 2 ≤ k * ζ := by
      have : ζ ^ 2 ≤ ζ := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hexp : (1 : ℝ) / 6 ≤ 1 / (2 * Real.exp 1) := by
    have := Real.exp_one_lt_d9
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- `s̄ = sbClamp (sbarQ η̂)` as a real number: `min(1 + η̂ log(1/η̂), 4/3) ≤ s̄ ≤ 1 + 2η̂ log(1/η̂)`,
and `1 ≤ s̄ ≤ 4/3`. -/
theorem sb_facts {x : ℚ} (hx0 : 0 < x) (hx : x ≤ 1 / 8) :
    min (1 + (x : ℝ) * Real.log (1 / (x : ℝ))) (4 / 3) ≤ ((sbClamp (sbarQ x) : ℚ) : ℝ) ∧
      ((sbClamp (sbarQ x) : ℚ) : ℝ) ≤ 1 + 2 * (x : ℝ) * Real.log (1 / (x : ℝ)) ∧
      1 ≤ sbClamp (sbarQ x) ∧ sbClamp (sbarQ x) ≤ 4 / 3 := by
  obtain ⟨h1, h2⟩ := sbarQ_bounds hx0 hx
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx0
  have hl : 0 ≤ Real.log (1 / (x : ℝ)) :=
    Real.log_nonneg (by
      rw [le_div_iff₀ hx']
      have : (x : ℝ) ≤ 1 / 8 := by
        have := (Rat.cast_le (K := ℝ)).2 hx; push_cast at this; exact this
      linarith)
  have hs1 : (1 : ℝ) ≤ ((sbarQ x : ℚ) : ℝ) := by nlinarith
  have hs1q : (1 : ℚ) ≤ sbarQ x := by exact_mod_cast hs1
  have hc : ((sbClamp (sbarQ x) : ℚ) : ℝ) = max 1 (min ((sbarQ x : ℚ) : ℝ) (4 / 3)) := by
    unfold sbClamp; push_cast; rfl
  refine ⟨?_, ?_, le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  · rw [hc]
    exact le_trans (min_le_min_right _ h1) (le_max_right _ _)
  · rw [hc]
    exact max_le (by nlinarith) ((min_le_left _ _).trans h2)

end ConstFacts

/-! ### The two radius stages -/

section Radius

/-- The exact profile of the algorithm (`profExact`) as a function of a real radius `L`. -/
def Fprof (c : Cst) (A Y : List (List ℚ)) (L : ℝ) : ℝ :=
  Deficit.profile { (qpar Cst.dp (c, A, (0 : ℚ))).toParams with L := L }
    (dkEqs c.dp.n c.dp.d c.dp.k (etaC c.dp.sb)) (vecOf (dataQ c.dp.n c.dp.d Y))

theorem profExact_eq_Fprof (c : Cst) (A Y : List (List ℚ)) (L : ℚ) :
    profExact c A Y L = Fprof c A Y L := rfl

/-- **The bad radii** for the sketch `sk`: the radii `L` that fail `RadiusGoodF` for the profile
`Fprof`, i.e. `f(L) > (5/2) η̂ n` or `L > ‖μ⋆‖₁ + 4 √k δ̄₀`. -/
def Brad (c : Cst) (Y : List (List ℚ)) {d : ℕ} (μs : Vec d) (sk : List Bool) : Set ℚ :=
  {L | ¬ RadiusGoodF (Fprof c (skRows c sk) Y) c.dp.k c.dp.n ((c.eta : ℚ) : ℝ)
    (4 * ((c.del0 : ℚ) : ℝ)) μs (L : ℝ)}

/-- `e^{2(2τ + a/4 + ζ)} ≤ 5/4` for `a = ε/18`, `τ = ε/32`, `ζ = ε/64` and `0 < ε ≤ 1`. -/
theorem exp_budget_le {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (2 * (2 * ((ε / 32 : ℚ) : ℝ) + ((ε / 18 : ℚ) : ℝ) / 4 + ((ε / 64 : ℚ) : ℝ))) ≤
      5 / 4 := by
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hε1' : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  set x := 2 * (2 * ((ε / 32 : ℚ) : ℝ) + ((ε / 18 : ℚ) : ℝ) / 4 + ((ε / 64 : ℚ) : ℝ)) with hx
  have hxe : x = 53 * (ε : ℝ) / 288 := by rw [hx]; push_cast; ring
  have hx0 : 0 ≤ x := by rw [hxe]; positivity
  have hx1 : x ≤ 1 / 5 := by rw [hxe]; linarith
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; linarith)
  have h' := (abs_le.1 h).2
  nlinarith

/-- **The two radius stages of the concrete algorithm**, for one sketch `sk` and the records `Y`:
from (W) and (S) for the profile `Fprof` (with the slack `C₀ = T.C0`), the radius `L̂` is bad
(`Brad`) with probability at most `β/8`. The inner failure is `β/10`, and
`e^{2(2τ + a/4 + ζ)} β/10 ≤ β/8`. -/
theorem radius_bad_le_concrete (T : Tune) {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : SolverCorrect solve) (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) {k d : ℕ} {R ε α β : ℚ} {n ℓ₀ : ℕ} {c : Cst}
    (hcdef : c = cstOf T (k, d, R, ε, α, β) ℓ₀ n) (hv : ValidIn T (k, d, R, ε, α, β) n)
    (hc0 : 0 < T.c) (hc : T.c ≤ 1 / 12) (hCrob : 0 < T.Crob) (hC0 : 0 ≤ T.C0)
    (htc : (Real.log ((⌈R⌉₊ : ℝ) + 1) + Real.log (20 / (β : ℝ))) / ((ε : ℝ) / 18) ≤ n / 128)
    (htf : (Real.log (((⌈2 * (1 + T.C0) / del0Hat T α⌉₊ + 1 : ℕ) : ℝ) + 1) +
      Real.log (20 / (β : ℝ))) / ((ε : ℝ) / 18) ≤ ((etaHat T α : ℚ) : ℝ) * n / 2)
    (Y : List (List ℚ)) {μs : Vec d} (hsp : IsSparse k μs) (hμR : ‖μs‖ ≤ R) (sk : List Bool)
    (hW : ∀ L : ℝ, l1Norm μs ≤ L → Fprof c (skRows c sk) Y L ≤ ((etaHat T α : ℚ) : ℝ) * n)
    (hS : ∀ L : ℝ, 0 ≤ L → Fprof c (skRows c sk) Y L ≤ n / 32 + n / 128 →
      l1Norm μs ≤ L + (T.C0 : ℝ) * Real.sqrt k) :
    (((parts T solve S coinsS).law₁ c Y sk).bind fun j₁ =>
        ((parts T solve S coinsS).law₂ c Y sk j₁).map
          ((parts T solve S coinsS).Lhat c j₁)).toOuterMeasure (Brad c Y μs sk) ≤
      ENNReal.ofReal (β / 8) := by
  subst hcdef
  set c := cstOf T (k, d, R, ε, α, β) ℓ₀ n with hc_def
  set C := parts T solve S coinsS with hC
  have hok : CstOK c := cstOK_of_valid T k d R ε α β ℓ₀ n hv
  obtain ⟨hk1, -, -, hε0, hε1, hβ0, hβ1, hα0, hαc, hR2, -⟩ := hv
  obtain ⟨-, -, -, hη64, hηq⟩ := etaHat_facts hc0 hc hα0 hαc
  set η : ℝ := ((etaHat T α : ℚ) : ℝ) with hη
  have hηq' : 0 < etaHat T α := hηq
  have hη0 : 0 < η := by rw [hη]; exact_mod_cast hηq'
  -- `δ̄₀ > 0`
  have h7 : 7 * etaHat T α ≤ 1 / 4 := by
    have : (7 : ℝ) * η ≤ 1 / 4 := by linarith
    have h' : ((7 * etaHat T α : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'
  have hδb := (delta0Q_bounds hCrob.le hηq' h7).1
  have hpsi : 0 < psi (7 * η) := psi_pos (by positivity) (by linarith)
  have hδ0 : (0 : ℝ) < ((c.del0 : ℚ) : ℝ) := by
    have : 0 < delta0 (T.Crob : ℝ) η := by
      unfold delta0
      exact mul_pos (by exact_mod_cast hCrob) hpsi
    exact this.trans_le hδb
  have hδ0q : 0 < c.del0 := by exact_mod_cast hδ0
  have hh : 0 ≤ c.h := stepQ_nonneg k
  have hδ : 0 ≤ c.del0 := hδ0q.le
  have ha : 0 < c.a := by show 0 < ε / 18; positivity
  have hτ : 0 < c.tau := by show 0 < ε / 32; positivity
  have hζ : 0 < c.zeta := by show 0 < ε / 64; positivity
  have hζ2 : c.zeta ≤ 2 := by show ε / 64 ≤ 2; linarith
  have hβ0' : (0 : ℝ) < β := by exact_mod_cast hβ0
  have hβ1' : (β : ℝ) < 1 := by
    have : β < 1 := lt_trans hβ1 (by norm_num)
    exact_mod_cast this
  have h₁ : ∃ nb δ' γ p₀ : ℝ, RadStage (fun _ _ : Unit => False) (C.J₁ c) (C.L₁ c) (C.thr₁ c)
      (C.w₁ c) (C.q₁ c) (C.b₁ c) (fun x => C.prof₁ c sk ((fun _ : Unit => Y) x))
      (fun _ j => profExact c (skRows c sk) Y (coarseGridQ c.h j)) nb δ' γ
      ((c.a : ℚ) : ℝ) ((c.tau : ℚ) : ℝ) ((c.zeta : ℚ) : ℝ) p₀ :=
    ⟨_, _, _, _, radStage_grid hsolve c hok (skRows c sk) (fun _ : Unit => Y)
      (fun _ _ h => h.elim) (coarseGridQ c.h) (coarseGridQ_nonneg hh) (coarseGridQ_mono hh) c.Jc
      (thrc c) c.a c.tau c.zeta ha hτ hζ hζ2⟩
  have h₂ : ∀ j₁, j₁ ≤ C.J₁ c → ∃ nb δ' γ p₀ : ℝ, RadStage (fun _ _ : Unit => False) (C.J₂ c)
      (C.L₂ c) (C.thr₂ c) (C.w₂ c) (C.q₂ c) (C.b₂ c)
      (fun x => C.prof₂ c sk j₁ ((fun _ : Unit => Y) x))
      ((fun j₁ _ j => profExact c (skRows c sk) Y (fineGridQ c.h c.del0 (coarseGridQ c.h j₁) j)) j₁)
      nb δ' γ ((c.a : ℚ) : ℝ) ((c.tau : ℚ) : ℝ) ((c.zeta : ℚ) : ℝ) p₀ := fun j₁ _ =>
    ⟨_, _, _, _, radStage_grid hsolve c hok (skRows c sk) (fun _ : Unit => Y)
      (fun _ _ h => h.elim) (fineGridQ c.h c.del0 (coarseGridQ c.h j₁)) (fineGridQ_nonneg hh hδ _)
      (fineGridQ_mono hh hδ _) c.Jf (thrf c) c.a c.tau c.zeta ha hτ hζ hζ2⟩
  have hf₁ : ∀ i, i ≤ C.J₁ c → (fun (_ : Unit) j => profExact c (skRows c sk) Y
      (coarseGridQ c.h j)) () i = Fprof c (skRows c sk) Y (coarseGridH c.h i) := fun i _ => by
    show profExact c (skRows c sk) Y (coarseGridQ c.h i) = _
    rw [profExact_eq_Fprof, coarseGridQ_cast]
  have hf₂ : ∀ j₁ i, j₁ ≤ C.J₁ c → i ≤ C.J₂ c →
      (fun j₁ (_ : Unit) j => profExact c (skRows c sk) Y
        (fineGridQ c.h c.del0 (coarseGridQ c.h j₁) j)) j₁ () i =
        Fprof c (skRows c sk) Y (fineGridH c.h c.del0 (coarseGridH c.h j₁) i) := fun j₁ i _ _ => by
    show profExact c (skRows c sk) Y (fineGridQ c.h c.del0 (coarseGridQ c.h j₁) i) = _
    rw [profExact_eq_Fprof, fineGridQ_cast]
  have hthr₁ : ((C.thr₁ c : ℚ) : ℝ) = (n : ℝ) / 32 := by
    show (((n : ℚ) / 32 : ℚ) : ℝ) = _
    push_cast; ring
  have hthr₂ : ((C.thr₂ c : ℚ) : ℝ) = 2 * η * n := by
    show ((2 * etaHat T α * (n : ℚ) : ℚ) : ℝ) = _
    push_cast; ring
  have hL : ∀ j₁ j₂, j₁ ≤ C.J₁ c → j₂ ≤ C.J₂ c →
      C.Lhat c j₁ j₂ = fineGridQ c.h c.del0 (coarseGridQ c.h j₁) j₂ := fun j₁ j₂ h1 h2 => by
    show fineGridQ c.h c.del0 (coarseGridQ c.h (min j₁ c.Jc)) (min j₂ c.Jf) = _
    rw [min_eq_left (show j₁ ≤ c.Jc from h1), min_eq_left (show j₂ ≤ c.Jf from h2)]
  have hJf : (1 + (T.C0 : ℝ)) / ((c.del0 : ℚ) : ℝ) + 1 ≤ ((C.J₂ c : ℕ) : ℝ) := by
    show _ ≤ (((⌈2 * (1 + T.C0) / del0Hat T α⌉₊ + 1 : ℕ)) : ℝ)
    have h1 : 2 * (1 + T.C0) / del0Hat T α ≤ (⌈2 * (1 + T.C0) / del0Hat T α⌉₊ : ℚ) :=
      Nat.le_ceil _
    have h1' : (((2 * (1 + T.C0) / del0Hat T α : ℚ)) : ℝ) ≤
        ((⌈2 * (1 + T.C0) / del0Hat T α⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    have hC0R : (0 : ℝ) ≤ T.C0 := by exact_mod_cast hC0
    have h2 : (1 + (T.C0 : ℝ)) / ((c.del0 : ℚ) : ℝ) ≤
        (((2 * (1 + T.C0) / del0Hat T α : ℚ)) : ℝ) := by
      show _ ≤ (((2 * (1 + T.C0) / c.del0 : ℚ)) : ℝ)
      push_cast
      rw [mul_div_assoc]
      have : 0 ≤ (1 + (T.C0 : ℝ)) / ((c.del0 : ℚ) : ℝ) := by positivity
      linarith
    push_cast
    linarith
  have hJc : l1Norm μs ≤ coarseGrid k (C.J₁ c) := by
    show l1Norm μs ≤ ((⌈R⌉₊ : ℕ) : ℝ) * Real.sqrt k
    have h1 := l1Norm_le_sqrt_mul_norm hsp
    have h2 : (R : ℝ) ≤ ((⌈R⌉₊ : ℕ) : ℝ) := by
      have : R ≤ (⌈R⌉₊ : ℚ) := Nat.le_ceil R
      exact_mod_cast this
    have h3 := Real.sqrt_nonneg (k : ℝ)
    nlinarith
  have hlog : Real.log (1 / ((β : ℝ) / 10 / 2)) = Real.log (20 / (β : ℝ)) := by
    congr 1; field_simp; ring
  have ea : ((c.a : ℚ) : ℝ) = (ε : ℝ) / 18 := by show ((ε / 18 : ℚ) : ℝ) = _; push_cast; ring
  have hτc : (Real.log (((C.J₁ c : ℕ) : ℝ) + 1) + Real.log (1 / ((β : ℝ) / 10 / 2))) /
      ((c.a : ℚ) : ℝ) ≤ n / 128 := by
    rw [hlog, ea]; exact htc
  have hτf : (Real.log (((C.J₂ c : ℕ) : ℝ) + 1) + Real.log (1 / ((β : ℝ) / 10 / 2))) /
      ((c.a : ℚ) : ℝ) ≤ η * n / 2 := by
    rw [hlog, ea]; exact htf
  have key := Parts.radius_bad_le C c sk (fun _ : Unit => Y) () (k := k) (n := n)
    (F := Fprof c (skRows c sk) Y) (μs := μs) (η := η) (β := (β : ℝ) / 10)
    (δ0 := ((c.del0 : ℚ) : ℝ)) (C0 := (T.C0 : ℝ)) h₁ h₂ hf₁ hf₂ hthr₁ hthr₂ hL hη0 hη64
    (by positivity) (by linarith) hδ0 (by exact_mod_cast hC0) (sqrt_le_stepQ k)
    (stepQ_le_two_sqrt hk1) le_rfl (by linarith) hJf hJc hW hS hτc hτf
  refine le_trans key (ENNReal.ofReal_le_ofReal ?_)
  have hb := exp_budget_le hε0 hε1
  have e : Real.exp (2 * (2 * ((c.tau : ℚ) : ℝ) + ((c.a : ℚ) : ℝ) / 4 + ((c.zeta : ℚ) : ℝ))) =
      Real.exp (2 * (2 * ((ε / 32 : ℚ) : ℝ) + ((ε / 18 : ℚ) : ℝ) / 4 + ((ε / 64 : ℚ) : ℝ))) := rfl
  rw [e]
  nlinarith

end Radius

/-! ### The data event, (W) and (S) -/

section Data

/-- The radius of the data event: `R̄_m = min(R̄, R̄_alg)` with `R̄_alg = RbarQ - 1`. On
`‖X⋆ᵢ‖_∞ ≤ R̄_m` the records `π(X⋆ᵢ)` have `‖·‖_∞ ≤ R̄_alg + 2^{-ℓ₀} ≤ RbarQ`, so the zeroing of
`normRec` at `RbarQ` does not touch them. (At `R̄` alone this can fail: `R̄ ≤ R̄_alg + 1` only.) -/
def RbMin (R : ℚ) (n d : ℕ) (β Rb : ℚ) : ℚ := min Rb (RbarQ R n d β - 1)

theorem rbarOK_RbMin {R : ℚ} {n d : ℕ} {β Rb : ℚ} (hn : 1 ≤ n) (hβ0 : 0 < β) (hβ : β ≤ 8)
    (hRb : RbarOK R n d β Rb) : RbarOK R n d β (RbMin R n d β Rb) := by
  obtain ⟨h1, h2⟩ := RbarQ_sub_one_admissible R d hn hβ0 hβ
  have e : ((RbMin R n d β Rb : ℚ) : ℝ) = min (Rb : ℝ) (((RbarQ R n d β : ℚ) : ℝ) - 1) := by
    unfold RbMin; push_cast; rfl
  unfold RbarOK at hRb ⊢
  rw [e]
  exact ⟨le_min hRb.1 h1, (min_le_left _ _).trans hRb.2⟩

/-- **The data event at `R̄_m`** has failure probability at most `β/2` (`dataEvent_compl_le`). -/
theorem dataEvent_RbMin_compl_le {C Cres : ℝ} (hG : GaussianCoreWith C Cres) (hC : 0 < C)
    {n d k : ℕ} {c α β : ℚ} {R Rb : ℚ} (μs : Vec d) (hk : 1 ≤ k) (hkd : k ≤ d)
    (hd : 2 ≤ d) (hc0 : 0 < c) (hc : (c : ℝ) ≤ 1 / 4) (hα0 : 0 < α) (hαc : (α : ℝ) ≤ c)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 10) (hμR : ‖μs‖ ≤ R) (hRb : RbarOK R n d β Rb) (hn1 : 1 ≤ n)
    (hn : 16 * C * (k ^ 2 * Real.log d + Real.log (4 / β)) / psi (etaOf c α) ^ 2 ≤ n) :
    sampleLaw μs n (dataEvent n k c α Cres μs (RbMin R n d β Rb))ᶜ ≤ ENNReal.ofReal (β / 2) :=
  dataEvent_compl_le hG hC μs hk hkd hd hc0 hc hα0 hαc hβ0 hβ1 hμR
    (rbarOK_RbMin hn1 hβ0 (by linarith) hRb) hn

/-- The error term of (S) for the constants: `radC0` (`DeficitInstance.lean`) at `η̂`,
`η_c = etaC s̄`, the constant `2 C_res + 1`, `R∞ = RbarQ` and `a₀ = ν₀`. It depends on the sketch
only through `ψ̄` and `k`, so the empty sketch is used. -/
def radErr (T : Tune) (Cres : ℝ) (k d : ℕ) (R ε α β : ℚ) (n : ℕ) : ℝ :=
  radC0 (qpar Cst.dp (mkCst T k d R ε α β 0 n, ([] : List (List ℚ)), (0 : ℚ))).toParams n
    ((etaHat T α : ℚ) : ℝ) (etaC (sbClamp (sbarQ (etaHat T α)))) (2 * Cres + 1)
    ((RbarQ R n d β : ℚ) : ℝ) R ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ)

/-- **The conditions on the constants used by the radius stages.** Plain inequalities, to be
discharged from the sample-size condition and the choice of the absolute constants:
* `c ≤ 1/12` (so `η̂ ≤ 1/64`), `C_rob > 0` (so `δ̄₀ > 0`), `C₀ ≥ 0`;
* `tau_c`, `tau_f`: the stage sizes of `radius_select_rat` at the inner failure `β/10`
  (`log(1/((β/10)/2)) = log(20/β)`), with `a = ε/18`, `J_c = ⌈R⌉`,
  `J_f = ⌈2(1 + C₀)/δ̄₀⌉ + 1`;
* `C0_big`: the slack `C₀` of (S) absorbs the soundness error `radErr` and the solver-slack term
  `ν₀ (√(d + kR²) + 4d)` of `l1_le_of_profile_le` (`ν₀` small, `C₀` large). -/
structure RadConds (T : Tune) (Cres : ℝ) (k d : ℕ) (R ε α β : ℚ) (n : ℕ) : Prop where
  c_pos : 0 < T.c
  c_le : T.c ≤ 1 / 12
  Crob_pos : 0 < T.Crob
  C0_nonneg : 0 ≤ T.C0
  tau_c : (Real.log ((⌈R⌉₊ : ℝ) + 1) + Real.log (20 / (β : ℝ))) / ((ε : ℝ) / 18) ≤ n / 128
  tau_f : (Real.log (((⌈2 * (1 + T.C0) / del0Hat T α⌉₊ + 1 : ℕ) : ℝ) + 1) +
      Real.log (20 / (β : ℝ))) / ((ε : ℝ) / 18) ≤ ((etaHat T α : ℚ) : ℝ) * n / 2
  C0_big : radErr T Cres k d R ε α β n +
      ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) *
        (Real.sqrt (d + k * (R : ℝ) ^ 2) + 4 * d) ≤ T.C0

/-- The slack of the program at `T ∈ [0, n]` is at most `ν₀` (`ν_c = ν₀ 2^{-(κn + 1)}`,
`F(T) ≤ 2^{κT + 1}`). -/
theorem slack_le_nu0 (T : Tune) {k d : ℕ} {R ε α β : ℚ} {n ℓ₀ : ℕ} (A : List (List ℚ)) (L : ℝ)
    (t : ℝ) (ht : t ≤ n) :
    slack { (qpar Cst.dp (cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, (0 : ℚ))).toParams with L := L } t ≤
      ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) := by
  set ν : ℚ := nu0Q T n d (RbarQ R n d β) (del0Hat T α) with hν
  have hν0 : (0 : ℝ) ≤ ν := by
    have : (0 : ℚ) ≤ ν := by rw [hν]; unfold nu0Q; positivity
    exact_mod_cast this
  show ((nucQ 128 n ν : ℚ) : ℝ) * slackF 128 t ≤ ν
  have h1 := slackF_le 128 t
  have h2 : (2 : ℝ) ^ ((128 : ℕ) * t + 1) ≤ (2 : ℝ) ^ (((128 * n + 1 : ℕ) : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  rw [Real.rpow_natCast] at h2
  have e : ((nucQ 128 n ν : ℚ) : ℝ) = (ν : ℝ) / 2 ^ (128 * n + 1) := by
    unfold nucQ; push_cast; rfl
  rw [e]
  have hp : (0 : ℝ) < 2 ^ (128 * n + 1) := by positivity
  calc (ν : ℝ) / 2 ^ (128 * n + 1) * slackF 128 t
      ≤ (ν : ℝ) / 2 ^ (128 * n + 1) * 2 ^ (128 * n + 1) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = ν := by field_simp

/-- Absorbing the solver-slack term of (S′) into `C₀`: for `L ≥ 0` and `‖μ⋆‖₁ ≤ √k R`. -/
theorem l1_absorb {l L a₀ rad C0 R : ℝ} {d k : ℕ} (hL0 : 0 ≤ L) (ha₀ : 0 ≤ a₀) (hk : 1 ≤ k)
    (hC0 : 0 ≤ C0)
    (hl1 : l ≤ L + a₀ * (Real.sqrt (d + L ^ 2) + 4 * d) + rad * Real.sqrt k)
    (hlR : l ≤ Real.sqrt k * R)
    (hbig : rad + a₀ * (Real.sqrt (d + k * R ^ 2) + 4 * d) ≤ C0) :
    l ≤ L + C0 * Real.sqrt k := by
  have hsqk : (1 : ℝ) ≤ Real.sqrt k := Real.one_le_sqrt.2 (by exact_mod_cast hk)
  by_cases hLl : l ≤ L
  · nlinarith
  · push Not at hLl
    have hLsq : L ^ 2 ≤ k * R ^ 2 := by
      have h1 : L ≤ Real.sqrt k * R := by linarith
      have h2 : (Real.sqrt k * R) ^ 2 = k * R ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      nlinarith
    have hsq : Real.sqrt (d + L ^ 2) ≤ Real.sqrt (d + k * R ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    set E := a₀ * (Real.sqrt (d + k * R ^ 2) + 4 * d) with hE
    have hE0 : 0 ≤ E := by positivity
    have h1 : a₀ * (Real.sqrt (d + L ^ 2) + 4 * d) ≤ E :=
      mul_le_mul_of_nonneg_left (by linarith) ha₀
    have h2 : E ≤ E * Real.sqrt k := by nlinarith
    have h3 : (rad + E) * Real.sqrt k ≤ C0 * Real.sqrt k :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    nlinarith

/-- **The algorithm's data on the data event.** For `X⋆` in the data event at `R̄_m` and an
`η₀`-corruption `X` (`η₀ ≤ η`), the records `Y` of `π(X)` normalized by the algorithm satisfy:
the real data `vecOf (dataQ n d Y)` is `algData` and an `η̂`-corruption of the records
`X_r = π_{R̄_m}(X⋆)`; `X_r` is `η̂`-resilient with `2 C_res + 1`; both are bounded by `RbarQ`; and
`X_r` is within `2^{-ℓ₀}` of `X⋆` entrywise. -/
theorem algData_facts {T : Tune} {Cres : ℝ} {k d : ℕ} {R ε α β : ℚ} {n : ℕ}
    (hv : ValidIn T (k, d, R, ε, α, β) n) (hc0 : 0 < T.c) (hc : T.c ≤ 1 / 12) {μs : Vec d}
    {Rb : ℚ} {Xs : Fin n → Vec d}
    (hXs : Xs ∈ dataEvent n k T.c α Cres μs (RbMin R n d β Rb)) {η₀ : ℝ}
    (hη₀ : η₀ ≤ etaOf T.c α) {X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X) :
    vecOf (dataQ n d ((records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i)).map
        (normRec d (meshOf k (etaQ T.c α)) (RbarQ R n d β)))) =
      algData (meshOf k (etaQ T.c α)) Rb (RbarQ R n d β) X ∧
    IsCorruption ((etaHat T α : ℚ) : ℝ)
      (fun i => recReal (meshOf k (etaQ T.c α)) (RbMin R n d β Rb) (Xs i))
      (algData (meshOf k (etaQ T.c α)) Rb (RbarQ R n d β) X) ∧
    Resilient k (etaHat T α) (2 * Cres + 1) μs
      (fun i => recReal (meshOf k (etaQ T.c α)) (RbMin R n d β Rb) (Xs i)) ∧
    (∀ i a, |algData (meshOf k (etaQ T.c α)) Rb (RbarQ R n d β) X i a| ≤
      ((RbarQ R n d β : ℚ) : ℝ)) ∧
    (∀ i a, |recReal (meshOf k (etaQ T.c α)) (RbMin R n d β Rb) (Xs i) a| ≤
      ((RbarQ R n d β : ℚ) : ℝ)) ∧
    (∀ i a, |recReal (meshOf k (etaQ T.c α)) (RbMin R n d β Rb) (Xs i) a - Xs i a| ≤
      (1 / 2 : ℝ) ^ meshOf k (etaQ T.c α)) ∧
    0 ≤ ((RbarQ R n d β : ℚ) : ℝ) := by
  obtain ⟨hk1, hkd, -, -, -, hβ0, hβ1, hα0, hαc, hR2, hn64, -⟩ := hv
  have hk1' : 1 ≤ k := hk1
  have hβ0' : 0 < β := hβ0
  have hβ8 : β ≤ 8 := by have : β < 1 / 10 := hβ1; linarith
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn64
  obtain ⟨hη0, hηη, -, -, -⟩ := etaHat_facts hc0 hc hα0 hαc
  set ℓ := meshOf k (etaQ T.c α) with hℓ
  set Rbm := RbMin R n d β Rb with hRbm
  set Rb' := RbarQ R n d β with hRb'
  have hcR : (T.c : ℝ) ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc; push_cast at this; linarith
  have hαcR : (α : ℝ) ≤ T.c := by exact_mod_cast hαc
  have hXsb : ∀ i j, |Xs i j| ≤ (Rbm : ℝ) := dataEvent_bound hXs
  have hRbmRb : Rbm ≤ Rb := min_le_left _ _
  have hRbm' : (Rbm : ℝ) + 1 ≤ Rb' := by
    have : Rbm ≤ Rb' - 1 := min_le_right _ _
    have h' : ((Rbm : ℚ) : ℝ) ≤ ((Rb' - 1 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hRb'0 : (0 : ℝ) ≤ Rb' := by
    have h := (RbarQ_bounds R d hn1 hβ0' hβ8).1
    have hR : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    have := Real.sqrt_nonneg (d : ℝ)
    have := Real.sqrt_nonneg (2 * Real.log (8 * (n : ℝ) / (β : ℝ)))
    linarith
  have hRb'0q : 0 ≤ Rb' := by exact_mod_cast hRb'0
  have hn0 : 0 < n := by omega
  have hclose : ∀ i a, |recReal ℓ Rbm (Xs i) a - Xs i a| ≤ (1 / 2 : ℝ) ^ ℓ :=
    fun i a => recReal_close (hXsb i) a
  refine ⟨?_, algData_corruption (hη₀.trans hηη) hX hXsb hRbmRb hRbm',
    dataEvent_resilient hn0 hk1' hkd hc0 hcR hα0 hαcR hXs,
    fun i a => algData_bound hRb'0q X i a, fun i a => ?_, hclose, hRb'0⟩
  · unfold algData
    rw [dataQ_records]
  · have h1 := hclose i a
    have h2 := hXsb i a
    have h3 : (1 / 2 : ℝ) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 := abs_sub_abs_le_abs_sub (recReal ℓ Rbm (Xs i) a) (Xs i a)
    linarith

/-- **(W) and (S) for the concrete profile.** On the data event at `R̄_m`, for an
`η₀`-corruption `X` (`η₀ ≤ η`) and a sketch with RIP of order `2k`, the profile `Fprof` of the
algorithm's records `Y` satisfies
* (W) `f(L) ≤ η̂ n` for every `L ≥ ‖μ⋆‖₁` (`profile_le_witness'`), and
* (S) `f(L) ≤ n/32 + n/128 → ‖μ⋆‖₁ ≤ L + C₀ √k` for `L ≥ 0` (`l1_le_of_profile_le`, `C0_big`). -/
theorem data_WS (T : Tune) {Cres : ℝ} (hCres : 0 ≤ Cres) {k d : ℕ} {R ε α β : ℚ} {n : ℕ}
    {c : Cst} (hcdef : c = cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n)
    (hv : ValidIn T (k, d, R, ε, α, β) n) (hRC : RadConds T Cres k d R ε α β n) {μs : Vec d}
    (hsp : IsSparse k μs) (hμR : ‖μs‖ ≤ R) {Rb : ℚ}
    {Xs : Fin n → Vec d} (hXs : Xs ∈ dataEvent n k T.c α Cres μs (RbMin R n d β Rb)) {η₀ : ℝ}
    (hη₀ : η₀ ≤ etaOf T.c α) {X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X) (sk : List Bool)
    (hsk : sk ∈ Gsk c) :
    (∀ L : ℝ, l1Norm μs ≤ L →
      Fprof c (skRows c sk) ((records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i)).map
        (normRec d (meshOf k (etaQ T.c α)) (RbarQ R n d β))) L ≤ ((etaHat T α : ℚ) : ℝ) * n) ∧
    (∀ L : ℝ, 0 ≤ L →
      Fprof c (skRows c sk) ((records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i)).map
        (normRec d (meshOf k (etaQ T.c α)) (RbarQ R n d β))) L ≤ n / 32 + n / 128 →
      l1Norm μs ≤ L + (T.C0 : ℝ) * Real.sqrt k) := by
  subst hcdef
  have hok := cstOK_of_valid T k d R ε α β (meshOf k (etaQ T.c α)) n hv
  obtain ⟨hXd, hcorr, hres, hXdb, hXrb, hclose, hRb'0⟩ :=
    algData_facts hv hRC.c_pos hRC.c_le hXs hη₀ hX
  obtain ⟨hk1, hkd, -, -, -, -, -, hα0, hαc, -, hn64, -⟩ := hv
  obtain ⟨-, -, -, hη64, hηq⟩ := etaHat_facts hRC.c_pos hRC.c_le hα0 hαc
  set c := cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n with hc_def
  set ℓ := meshOf k (etaQ T.c α) with hℓ
  set Y := (records fun i => roundRec ℓ Rb (X i)).map (normRec d ℓ (RbarQ R n d β)) with hY
  set u : ℝ := ((etaHat T α : ℚ) : ℝ) with hu
  have hηq' : 0 < etaHat T α := hηq
  have hu0 : 0 < u := by rw [hu]; exact_mod_cast hηq'
  have hu8 : etaHat T α ≤ 1 / 8 := by
    have h' : ((etaHat T α : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'
  have hu4 : etaHat T α ≤ 1 / 4 := le_trans hu8 (by norm_num)
  obtain ⟨hsb1, hsb2, hsbq1, hsbq2⟩ := sb_facts hηq' hu8
  have hspec := etaC_spec hsbq1 hsbq2
  set ηc := etaC (sbClamp (sbarQ (etaHat T α))) with hηc
  have hψ := psiQ_bounds hηq' hu4
  have hn0 : 0 < n := by omega
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn64
  have hsk' : IsRIP (2 * k) (1 / 10) (bpMap (realMat c.dp.m c.dp.d (skRows c sk))) := hsk
  set Xd := algData ℓ Rb (RbarQ R n d β) X with hXd_def
  set Xr := fun i => recReal ℓ (RbMin R n d β Rb) (Xs i) with hXr
  have hF : ∀ L : ℝ, Fprof c (skRows c sk) Y L = Deficit.profile
      { (qpar Cst.dp (c, skRows c sk, (0 : ℚ))).toParams with L := L }
      (dkEqs n d k (etaC c.dp.sb)) Xd := fun L => by
    show Deficit.profile _ _ (vecOf (dataQ n d Y)) = _
    rw [hXd]
    rfl
  have hnuc : (0 : ℝ) ≤ ((c.dp.nuc : ℚ) : ℝ) := by exact_mod_cast hok.2.2.2.1.le
  refine ⟨fun L hL => ?_, fun L hL0 hprof => ?_⟩
  · -- (W)
    rw [hF]
    have hζ : (1 / 2 : ℝ) ^ ℓ ≤ u / (20 * k) := mesh_le hk1 hηq'
    obtain ⟨hlev, hlevc, hlev3⟩ := level_facts hu0 hη64 hk1 (by positivity) hζ
    have hlevc' : 1 + 2 * (sHalf (u / 4) + k * (2 * Real.sqrt 2 * (1 / 2 : ℝ) ^ ℓ +
        ((1 / 2 : ℝ) ^ ℓ) ^ 2)) ≤ 1 + ηc * Real.log (1 / ηc) := by
      rw [← hspec]
      refine le_trans ?_ hsb1
      exact le_min (by linarith) (by linarith)
    have hηc1 : ηc * Real.log (1 / ηc) ≤ 1 := by
      have : ((sbClamp (sbarQ (etaHat T α)) : ℚ) : ℝ) ≤ 4 / 3 := by
        have h' := (Rat.cast_le (K := ℝ)).2 hsbq2; push_cast at h'; exact h'
      linarith
    have hcore := dataEvent_core hXs
    have hball : ballBound n d ((RbarQ R n d β : ℚ) : ℝ) (R : ℝ) ≤
        ((ballQ n d (RbarQ R n d β) R : ℚ) : ℝ) := by
      unfold ballBound ballQ; push_cast; exact le_rfl
    have hW := profile_le_witness'
      (P := { (qpar Cst.dp (c, skRows c sk, (0 : ℚ))).toParams with L := L })
      (η := u) (ηc := ηc) (η₁ := u / 4) (ζ := (1 / 2 : ℝ) ^ ℓ) (Cres := 2 * Cres + 1)
      (Rinf := ((RbarQ R n d β : ℚ) : ℝ)) (μs := μs) (Xg := Xs) (Xs := Xr) (X := Xd)
      hn0 hk1 hkd (by linarith) hηc1 (sHalf_nonneg (by positivity) (by linarith))
      (by positivity) hclose hcore.2.2.2 hlev hlevc' hres hcorr hRb'0 hXrb hψ.1 hμR
      (sketch_sq_le hsk' hsp hμR) hball hnuc hL
    refine hW.trans ?_
    exact Nat.floor_le (by positivity)
  · -- (S)
    rw [hF] at hprof
    have hprof' : Deficit.profile { (qpar Cst.dp (c, skRows c sk, (0 : ℚ))).toParams with L := L }
        (dkEqs n d k ηc) Xd ≤ 5 * n / 128 := by
      refine hprof.trans (le_of_eq ?_); ring
    have hρ : u + (5 * n / 128 + 2) / n ≤ 1 / 8 := by
      have e : (5 * (n : ℝ) / 128 + 2) / n = 5 / 128 + 2 / n := by field_simp
      have h2 : (2 : ℝ) / n ≤ 2 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
      rw [e]; linarith
    have hηc2 : ηc * Real.log (1 / ηc) ≤ 2 * (u * Real.log (1 / u)) := by
      have := hsb2; rw [hspec] at this; linarith
    have hpsi0 : 0 < psi u := psi_pos hu0 (by linarith)
    have hl1 := l1_le_of_profile_le
      (P := { (qpar Cst.dp (c, skRows c sk, (0 : ℚ))).toParams with L := L })
      (ηc := ηc) (η := u) (Cres := 2 * Cres + 1) (Rinf := ((RbarQ R n d β : ℚ) : ℝ))
      (R := R) (a₀ := ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ)) (μs := μs) (X := Xd)
      (Xs := Xr) (by omega) hkd hnuc (fun t _ ht => slack_le_nu0 T _ L t ht) hprof' hu0 hρ
      (by linarith) hres hcorr hηc2 hRb'0 hXdb hXrb hμR (le_trans hpsi0.le hψ.1) hψ.2 hsp
    have hl1' : l1Norm μs ≤ L + ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) *
        (Real.sqrt (d + L ^ 2) + 4 * d) + radErr T Cres k d R ε α β n * Real.sqrt k := hl1
    have ha₀0 : (0 : ℝ) ≤ ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ nu0Q T n d (RbarQ R n d β) (del0Hat T α) := by unfold nu0Q; positivity
      exact_mod_cast this
    exact l1_absorb hL0 ha₀0 hk1 (by exact_mod_cast hRC.C0_nonneg) hl1'
      ((l1Norm_le_sqrt_mul_norm hsp).trans
        (mul_le_mul_of_nonneg_left hμR (Real.sqrt_nonneg _))) hRC.C0_big

end Data

/-! ### The hypotheses `hsk` and `hrad` of `alg_outBad_le_half` -/

section Main

/-- The constants of `alg` on `records Z` with `n` records are `cstOf T p ℓ₀ n`. -/
theorem parts_cst_records (T : Tune) (solve : SoS.Solver.Input → SoS.Solver.Output)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (p : Params) (ℓ₀ : ℕ) {n d : ℕ} (Z : Data n d) :
    (parts T solve S coinsS).cst p ℓ₀ (records Z).length = cstOf T p ℓ₀ n := by
  simp [parts, records]

/-- **The sketch and radius budgets of the concrete algorithm.** For valid parameters, the
conditions `RadConds` on the constants, the `SparseRIP` size condition on `m` (when `m ≠ d`),
a `k`-sparse `μ⋆` with `‖μ⋆‖ ≤ R`, an admissible `R̄`, `X⋆` in the data event at
`R̄_m = min(R̄, RbarQ - 1)` (`dataEvent_RbMin_compl_le`), and an `η₀`-corruption `X` of `X⋆`
(`η₀ ≤ η`), with `c` the constants and `Y` the normalized records of `alg` on
`((k, d, R, ε, α, β), ℓ₀, records (π ∘ X))`, `ℓ₀ = meshOf k η̂`, there are a set `G` of sketches
and sets `B sk` of radii with
1. sketch law mass outside `G` at most `β/8` (`hsk` of `alg_outBad_le_half`);
2. for `sk ∈ G`, the two radius stages land in `B sk` with mass at most `β/8` (`hrad`);
3. every `sk ∈ G` has RIP of order `2k` with constant `1/10` (its real matrix `realMat`, which is
   the matrix `P.A` of the deficit parameters `(qpar Cst.dp (c, skRows c sk, L)).toParams`);
4. for `sk ∈ G` and `L ∉ B sk`: `profExact c (skRows c sk) Y L ≤ (5/2) η̂ n` and
   `L ≤ ‖μ⋆‖₁ + 4 √k δ̄₀`. -/
theorem util_radius (T : Tune) {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : SolverCorrect solve) (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) {CA Cres : ℝ} (hRIP : SparseRIPWith CA)
    (hCres : 0 ≤ Cres) {n d k : ℕ} {R ε α β : ℚ} (hv : ValidIn T (k, d, R, ε, α, β) n)
    (hRC : RadConds T Cres k d R ε α β n)
    (hm : mQ T.CA d k β ≠ d →
      CA * ((min (2 * k) d : ℕ) * Real.log d + Real.log (1 / ((β : ℝ) / 8))) ≤ mQ T.CA d k β)
    {μs : Vec d} (hsp : IsSparse k μs) (hμR : ‖μs‖ ≤ R) {Rb : ℚ}
    {Xs : Fin n → Vec d} (hXs : Xs ∈ dataEvent n k T.c α Cres μs (RbMin R n d β Rb))
    {η₀ : ℝ} (hη₀ : η₀ ≤ etaOf T.c α) {X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X)
    (c : Cst) (hc : c = cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n)
    (Y : List (List ℚ))
    (hY : Y = (records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i)).map
      ((parts T solve S coinsS).norm c)) :
    ∃ (G : Set (List Bool)) (B : List Bool → Set ℚ),
      ((parts T solve S coinsS).skLaw c d).toOuterMeasure Gᶜ ≤ ENNReal.ofReal ((β : ℝ) / 8) ∧
      (∀ sk ∈ G, (((parts T solve S coinsS).law₁ c Y sk).bind fun j₁ =>
          ((parts T solve S coinsS).law₂ c Y sk j₁).map
            ((parts T solve S coinsS).Lhat c j₁)).toOuterMeasure (B sk) ≤
        ENNReal.ofReal ((β : ℝ) / 8)) ∧
      (∀ sk ∈ G, IsRIP (2 * k) (1 / 10) (bpMap (realMat c.dp.m d (skRows c sk)))) ∧
      (∀ sk ∈ G, ∀ L : ℚ, L ∉ B sk →
        profExact c (skRows c sk) Y L ≤ 5 / 2 * ((etaHat T α : ℚ) : ℝ) * n ∧
        (L : ℝ) ≤ l1Norm μs + 4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ)) := by
  subst hc
  set c := cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n with hc_def
  have hY' : (records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i)).map
      (normRec d (meshOf k (etaQ T.c α)) (RbarQ R n d β)) = Y := hY.symm
  have hk1 : 1 ≤ k := hv.1
  have hd : 2 ≤ d := hv.2.2.1
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast hv.2.2.2.2.2.1
  have hβ1 : (β : ℝ) < 1 := by
    have : β < 1 := lt_trans hv.2.2.2.2.2.2.1 (by norm_num)
    exact_mod_cast this
  refine ⟨Gsk c, Brad c Y μs, ?_, fun sk hsk => ?_, fun sk hsk => hsk, fun sk _ L hL => ?_⟩
  · exact sketch_bad_le T solve S coinsS hRIP c hk1 hd (by positivity) (by linarith)
      (mQ_eq_or_sq T.CA d k β) hm
  · obtain ⟨hW, hS⟩ := data_WS T hCres rfl hv hRC hsp hμR hXs hη₀ hX sk hsk
    rw [hY'] at hW hS
    exact radius_bad_le_concrete T hsolve S coinsS rfl hv hRC.c_pos hRC.c_le hRC.Crob_pos
      hRC.C0_nonneg hRC.tau_c hRC.tau_f Y hsp hμR sk hW hS
  · unfold Brad at hL
    simp only [Set.mem_ofPred_eq, not_not] at hL
    obtain ⟨h1, h2⟩ := hL
    refine ⟨h1, ?_⟩
    have e : Real.sqrt (k : ℝ) * (4 * ((c.del0 : ℚ) : ℝ)) =
        4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ) := by
      show Real.sqrt (k : ℝ) * (4 * ((del0Hat T α : ℚ) : ℝ)) = _
      ring
    rw [← e]
    exact h2

end Main

end SparseMean.Assembly.UtilRad
