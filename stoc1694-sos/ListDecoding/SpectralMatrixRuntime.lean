module

public import ListDecoding.SpectralBisectionRuntime
public import ListDecoding.ProjectionRuntime
public import ListDecoding.RecoveryCodecRuntime

/-! Dense rational matrix operations and exact fixed-order pivot selection. -/

@[expose] public section

namespace ListDecoding.SpectralDecode

open Matrix Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 1600000

abbrev Rows := List (List ℚ)
abbrev encRows : Rows ↪ List Bool := encList (encList encRat)

def rowsOf {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℚ) : Rows :=
  List.ofFn fun i : Fin d => List.ofFn (A i)

def atEntry (A : Rows) (i j : ℕ) : ℚ := (A.getD i []).getD j 0

@[simp] theorem atEntry_rowsOf {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℚ) (i : Fin d) (j : Fin k) :
    atEntry (rowsOf A) i.val j.val = A i j := by
  simp only [atEntry, rowsOf, getD_ofFn_val]

@[fun_prop] theorem atEntry_polyTime {A : Type} {encA : A ↪ List Bool}
    {R : A → Rows} {i j : A → ℕ} (hR : ComputableInPolyTime R encA encRows)
    (hi : ComputableInPolyTime i encA encUnary) (hj : ComputableInPolyTime j encA encUnary) :
    ComputableInPolyTime (fun x => atEntry (R x) (i x) (j x)) encA encRat :=
  ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.listGetDWithInput hR hi []) hj 0

@[fun_prop] private theorem absRat_polyTime {A : Type} {encA : A ↪ List Bool}
    {f : A → ℚ} (hf : ComputableInPolyTime f encA encRat) :
    ComputableInPolyTime (fun a => |f a|) encA encRat := by
  have h := ComputableInPolyTime.ite_decide (ComputableInPolyTime.rat_le' (.const 0) hf)
    hf (ComputableInPolyTime.rat_neg.comp hf)
  refine h.of_enc_eq fun a => congrArg encRat ?_
  by_cases ha : 0 ≤ f a
  · rw [abs_of_nonneg ha, ite_eq_left ha]
  · rw [abs_of_neg (lt_of_not_ge ha), ite_eq_right ha]
    rfl

def oneRows (d : ℕ) : Rows :=
  (List.range d).map fun i => (List.range d).map fun j => if i = j then 1 else 0

def transposeRows (d : ℕ) (A : Rows) : Rows :=
  (List.range d).map fun j => (List.range d).map fun i => atEntry A i j

def mulRows (d : ℕ) (A B : Rows) : Rows :=
  (List.range d).map fun i => (List.range d).map fun j =>
    ((List.range d).map fun k => atEntry A i k * atEntry B k j).sum

def squareEnergyRows (d : ℕ) (A : Rows) : ℚ :=
  ((List.range d).map fun i => ((List.range d).map fun j => atEntry A i j ^ 2).sum).sum

theorem oneRows_eq (d : ℕ) : oneRows d = rowsOf (1 : Matrix (Fin d) (Fin d) ℚ) := by
  unfold oneRows rowsOf
  rw [← ofFn_val]
  congr 1
  funext i
  rw [← ofFn_val]
  congr 1
  funext j
  simp [Matrix.one_apply, Fin.ext_iff]

theorem transposeRows_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    transposeRows d (rowsOf A) = rowsOf Aᵀ := by
  unfold transposeRows
  rw [← ofFn_val]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext j
  rw [← ofFn_val]
  simp only [atEntry_rowsOf]
  rfl

theorem mulRows_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℚ) :
    mulRows d (rowsOf A) (rowsOf B) = rowsOf (A * B) := by
  unfold mulRows
  rw [← ofFn_val]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  rw [← ofFn_val]
  congr 1
  funext j
  rw [← ofFn_val, List.sum_ofFn, Matrix.mul_apply]
  simp

theorem squareEnergyRows_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    squareEnergyRows d (rowsOf A) = squareEnergy A := by
  unfold squareEnergyRows squareEnergy
  rw [← ofFn_val, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ofFn_val, List.sum_ofFn]
  simp

@[fun_prop] theorem oneRows_polyTime {A : Type} {encA : A ↪ List Bool} {d : A → ℕ}
    (hd : ComputableInPolyTime d encA encUnary) :
    ComputableInPolyTime (fun x => oneRows (d x)) encA encRows := by
  unfold oneRows encRows
  polytime

@[fun_prop] theorem transposeRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {d : A → ℕ} {R : A → Rows} (hd : ComputableInPolyTime d encA encUnary)
    (hR : ComputableInPolyTime R encA encRows) :
    ComputableInPolyTime (fun x => transposeRows (d x) (R x)) encA encRows := by
  unfold transposeRows encRows
  polytime

@[fun_prop] theorem mulRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {d : A → ℕ} {R S : A → Rows} (hd : ComputableInPolyTime d encA encUnary)
    (hR : ComputableInPolyTime R encA encRows) (hS : ComputableInPolyTime S encA encRows) :
    ComputableInPolyTime (fun x => mulRows (d x) (R x) (S x)) encA encRows := by
  unfold mulRows encRows
  polytime

@[fun_prop] theorem squareEnergyRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {d : A → ℕ} {R : A → Rows} (hd : ComputableInPolyTime d encA encUnary)
    (hR : ComputableInPolyTime R encA encRows) :
    ComputableInPolyTime (fun x => squareEnergyRows (d x) (R x)) encA encRat := by
  unfold squareEnergyRows
  polytime

abbrev PivotIndices := ℕ × ℕ
abbrev encPivotIndices : PivotIndices ↪ List Bool := encPair encUnary encUnary

def pairsRows (d : ℕ) : List PivotIndices :=
  ((List.range d).flatMap fun i => (List.range d).map fun j => (i, j)).filter fun p => decide (p.1 ≠ p.2)

def castIndices {d : ℕ} (x : Fin d × Fin d) : PivotIndices := (x.1.val, x.2.val)

private theorem pairsRows_eq (d : ℕ) : (offDiagonalPairs d).map castIndices = pairsRows d := by
  unfold pairsRows offDiagonalPairs
  have hp : (fun p : Fin d × Fin d => decide (p.1 ≠ p.2)) =
      (fun p : PivotIndices => decide (p.1 ≠ p.2)) ∘ castIndices := by
    funext p
    simp [castIndices, Fin.ext_iff]
    rfl
  rw [hp, ← List.filter_map, List.map_flatMap]
  simp only [List.map_map, Function.comp_def, castIndices]
  rw [← flatMap_finRange]
  congr 2
  funext i
  rw [map_finRange]

def pivotRowsStep (A : Rows) (old : Option PivotIndices) (candidate : PivotIndices) : Option PivotIndices :=
  old.elim (some candidate) fun p =>
    if |atEntry A p.1 p.2| < |atEntry A candidate.1 candidate.2| then some candidate else some p

def selectPivotRows (d : ℕ) (A : Rows) : Option PivotIndices :=
  (pairsRows d).foldl (pivotRowsStep A) none

private theorem pivotRowsStep_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (o : Option (Fin d × Fin d)) (p : Fin d × Fin d) :
    pivotRowsStep (rowsOf A) (o.map castIndices) (castIndices p) =
      (List.argAux (fun b c : Fin d × Fin d => |A c.1 c.2| < |A b.1 b.2|) o p).map castIndices := by
  cases o with
  | none => rfl
  | some x =>
    simp only [pivotRowsStep, Option.map_some, Option.elim_some, List.argAux, castIndices,
      atEntry_rowsOf]
    split <;> rfl

theorem selectPivotRows_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    selectPivotRows d (rowsOf A) = (selectPivot A).map castIndices := by
  unfold selectPivotRows selectPivot List.argmax
  rw [← pairsRows_eq]
  generalize offDiagonalPairs d = l
  have h (o : Option (Fin d × Fin d)) :
      (l.map castIndices).foldl (pivotRowsStep (rowsOf A)) (o.map castIndices) =
      (l.foldl (List.argAux fun b c => |A c.1 c.2| < |A b.1 b.2|) o).map castIndices := by
    induction l generalizing o with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [pivotRowsStep_eq, ih]
  exact h none

private theorem pivotRowsStep_polyTime :
    ComputableInPolyTime (fun p : (Rows × Option PivotIndices) × PivotIndices => pivotRowsStep p.1.1 p.1.2 p.2)
      (encPair (encPair encRows (encOption encPivotIndices)) encPivotIndices) (encOption encPivotIndices) := by
  let enc := encPair (encPair encRows (encOption encPivotIndices)) encPivotIndices
  have hopt : ComputableInPolyTime (fun p : (Rows × Option PivotIndices) × PivotIndices => p.1.2) enc
      (encOption encPivotIndices) := by unfold enc encPivotIndices; fun_prop
  have hf : ComputableInPolyTime (fun x : (Rows × Option PivotIndices) × PivotIndices => some x.2)
      enc (encOption encPivotIndices) := by unfold enc encPivotIndices; fun_prop
  have hb : ComputableInPolyTime (fun x : ((Rows × Option PivotIndices) × PivotIndices) × PivotIndices =>
      if |atEntry x.1.1.1 x.2.1 x.2.2| < |atEntry x.1.1.1 x.1.2.1 x.1.2.2| then some x.1.2 else some x.2)
      (encPair enc encPivotIndices) (encOption encPivotIndices) := by
    unfold enc encPivotIndices
    polytime
  exact hopt.optionElimWithInput hf hb

theorem selectPivotRows_polyTime :
    ComputableInPolyTime (fun p : ℕ × Rows => selectPivotRows p.1 p.2)
      (encPair encUnary encRows) (encOption encPivotIndices) := by
  unfold selectPivotRows
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (par := fun p : ℕ × Rows => p.2) (encA := encPivotIndices) (encL := encList encPivotIndices)
    (by fun_prop) ?_ (ComputableInPolyTime.const none) pivotRowsStep_polyTime
    (growth := fun p => 3 * p.1 + 2) ?_ ?_
  · unfold pairsRows encPivotIndices
    polytime
  · have hd : PolyBounded (fun p : ℕ × Rows => (encPair encUnary encRows p).length) Prod.fst :=
      PolyBounded.self.mono fun p => by
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
    exact ((PolyBounded.const 3).mul hd).add (PolyBounded.const 2)
  · intro p old candidate h
    have hc : (encOption encPivotIndices (some candidate)).length ≤ 3 * p.1 + 2 := by
      have hm := List.mem_filter.mp h |>.1
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hm
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp he
      subst candidate
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      simp only [encPivotIndices, encOption_some, List.length_cons, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    cases old with
    | none => simp only [pivotRowsStep, Option.elim_none]; exact hc.trans (Nat.le_add_left _ _)
    | some a =>
      unfold pivotRowsStep
      simp only [Option.elim_some]
      split
      · exact hc.trans (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _

def rotateAtRows (d i j : ℕ) (q : ℚ) : Rows :=
  (List.range d).map fun k => (List.range d).map fun l =>
    if (k = i ∧ l = i) ∨ (k = j ∧ l = j) then rotationCos q
    else if k = i ∧ l = j then -rotationSin q
    else if k = j ∧ l = i then rotationSin q
    else if k = l then 1 else 0

theorem rotateAtRows_eq {d : ℕ} (i j : Fin d) (h : i ≠ j) (q : ℚ) :
    rotateAtRows d i.val j.val q = rowsOf (pivotRotation i j h q) := by
  unfold rotateAtRows
  rw [← ofFn_val]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext k
  rw [← ofFn_val]
  congr 1
  funext l
  have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      simp [pivotRotation, pivotEquiv, blockRotation, rotation]
    by_cases hl' : l = j
    · subst l
      simp [pivotRotation, pivotEquiv, blockRotation, rotation, h.symm, hn.symm, hn]
    · have hv₁ : l.val ≠ i.val := fun he => hl (Fin.ext he)
      have hv₂ : l.val ≠ j.val := fun he => hl' (Fin.ext he)
      simp [pivotRotation, pivotEquiv, blockRotation, rotation, hl, hl', hn, hv₁, hv₂, hv₁.symm]
  · by_cases hk' : k = j
    · subst k
      by_cases hl : l = i
      · subst l
        simp [pivotRotation, pivotEquiv, blockRotation, rotation, h.symm, hn, hn.symm]
      by_cases hl' : l = j
      · subst l
        simp [pivotRotation, pivotEquiv, blockRotation, rotation, h.symm, hn.symm]
      · have hv₁ : l.val ≠ i.val := fun he => hl (Fin.ext he)
        have hv₂ : l.val ≠ j.val := fun he => hl' (Fin.ext he)
        simp [pivotRotation, pivotEquiv, blockRotation, rotation, h.symm, hn.symm, hl, hl', hv₁, hv₂, hv₂.symm]
    · have hv₁ : k.val ≠ i.val := fun he => hk (Fin.ext he)
      have hv₂ : k.val ≠ j.val := fun he => hk' (Fin.ext he)
      by_cases hl : l = i
      · subst l
        simp [pivotRotation, pivotEquiv, blockRotation, rotation, hk, hk', hv₁, hv₂]
      by_cases hl' : l = j
      · subst l
        simp [pivotRotation, pivotEquiv, blockRotation, rotation, hk, hk', hv₁, hv₂, h.symm]
      · by_cases hkl : k = l
        · subst l
          simp [pivotRotation, pivotEquiv, blockRotation, rotation, hk, hk', hv₁, hv₂]
        · have hkl' : k.val ≠ l.val := fun he => hkl (Fin.ext he)
          simp [pivotRotation, pivotEquiv, blockRotation, rotation, hk, hk', hv₁, hv₂, hl, hl',
            hkl, hkl']

@[fun_prop] theorem rotateAtRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {d i j : A → ℕ} {q : A → ℚ} (hd : ComputableInPolyTime d encA encUnary)
    (hi : ComputableInPolyTime i encA encUnary) (hj : ComputableInPolyTime j encA encUnary)
    (hq : ComputableInPolyTime q encA encRat) :
    ComputableInPolyTime (fun x => rotateAtRows (d x) (i x) (j x) (q x)) encA encRows := by
  unfold rotateAtRows rotationCos rotationSin encRows
  polytime

def selectedRotationRows (d : ℕ) (A : Rows) (τ : ℚ) (p : ℕ) : Rows :=
  (selectPivotRows d A).elim (oneRows d) fun ij =>
    if ij.1 ≠ ij.2 then
      if τ < |atEntry A ij.1 ij.2| then
        rotateAtRows d ij.1 ij.2
          (bisectedParameter (atEntry A ij.1 ij.1) (atEntry A ij.1 ij.2) (atEntry A ij.2 ij.2) p)
      else oneRows d
    else oneRows d

theorem selectedRotationRows_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ) (p : ℕ) :
    selectedRotationRows d (rowsOf A) τ p = rowsOf (selectedRotation A τ p) := by
  unfold selectedRotationRows selectedRotation
  rw [selectPivotRows_eq]
  cases h : selectPivot A with
  | none => simpa using oneRows_eq d
  | some ij =>
    simp only [Option.map_some, Option.elim_some, castIndices, atEntry_rowsOf]
    by_cases hij : ij.1 = ij.2
    · simp [hij, oneRows_eq]
    · have hv : ij.1.val ≠ ij.2.val := fun he => hij (Fin.ext he)
      rw [ite_eq_left hv, dite_eq_left hij]
      split
      · exact rotateAtRows_eq ij.1 ij.2 hij _
      · exact oneRows_eq d

abbrev RotationRowsInput := ℕ × (Rows × (ℚ × ℕ))
abbrev encRotationRowsInput : RotationRowsInput ↪ List Bool :=
  encPair encUnary (encPair encRows (encPair encRat encUnary))

theorem selectedRotationRows_polyTime :
    ComputableInPolyTime (fun x : RotationRowsInput => selectedRotationRows x.1 x.2.1 x.2.2.1 x.2.2.2)
      encRotationRowsInput encRows := by
  have hpack : ComputableInPolyTime (fun x : RotationRowsInput => (x.1, x.2.1))
      encRotationRowsInput (encPair encUnary encRows) := by unfold encRotationRowsInput; fun_prop
  have hf : ComputableInPolyTime (fun x : RotationRowsInput => oneRows x.1) encRotationRowsInput encRows := by
    unfold encRotationRowsInput
    fun_prop
  have hb : ComputableInPolyTime (fun x : RotationRowsInput × PivotIndices =>
    if x.2.1 ≠ x.2.2 then
      if x.1.2.2.1 < |atEntry x.1.2.1 x.2.1 x.2.2| then
        rotateAtRows x.1.1 x.2.1 x.2.2
          (bisectedParameter (atEntry x.1.2.1 x.2.1 x.2.1) (atEntry x.1.2.1 x.2.1 x.2.2)
            (atEntry x.1.2.1 x.2.2 x.2.2) x.1.2.2.2)
      else oneRows x.1.1
    else oneRows x.1.1) (encPair encRotationRowsInput encPivotIndices) encRows := by
    unfold encRotationRowsInput encPivotIndices
    polytime
  exact (selectPivotRows_polyTime.comp hpack).optionElimWithInput hf hb

end ListDecoding.SpectralDecode
