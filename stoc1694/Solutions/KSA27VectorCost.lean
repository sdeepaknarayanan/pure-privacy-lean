import Solutions.KSA24QueryCost
import Solutions.KSA24MatCost

set_option autoImplicit false

/-! Polynomial-time vector operations used by the A.27 score and chart evaluators. -/

namespace PurePrivacy1694.KST81.A27

open PolyComputable
open scoped BigOperators

abbrev vec := runVecCodec
abbrev grid := A24.runGridCodec

def getRat (xs : List ℚ) (i : ℕ) : ℚ := xs[i]?.getD 0

theorem pc_getRat : PolyComputable (vec.prod Codec.nat) ratCodec
    (fun x => getRat x.1 x.2) := list_getD 0

@[simp] theorem getRat_ofFn {n : ℕ} (f : Fin n → ℚ) (i : Fin n) :
    getRat (List.ofFn f) i.val = f i := A24.a24GetD_ofFn f i 0

def getGrid (xs : List (List ℚ)) (i j : ℕ) : ℚ :=
  getRat (xs[i]?.getD []) j

theorem pc_getGrid : PolyComputable (grid.prod (Codec.nat.prod Codec.nat)) ratCodec
    (fun x => getGrid x.1 x.2.1 x.2.2) :=
  pc_getRat.comp (((list_getD (c := vec) []).comp (fst.pair (fst.comp snd))).pair
    (snd.comp snd))

@[simp] theorem getGrid_ofFn {n m : ℕ} (X : Fin n → Fin m → ℚ) (i : Fin n) (j : Fin m) :
    getGrid (List.ofFn fun u => List.ofFn (X u)) i.val j.val = X i j := by
  rw [getGrid, A24.a24GetD_ofFn]
  exact getRat_ofFn (X i) j

def dot (xs ys : List ℚ) : ℚ := (xs.mapIdx fun i x => x * getRat ys i).sum

theorem pc_dot : PolyComputable (vec.prod vec) ratCodec (fun x => dot x.1 x.2) := by
  have hr : PolyComputable (vec.prod (Codec.nat.prod ratCodec)) ratCodec
      (fun x => getRat x.1 x.2.1) := pc_getRat.comp (fst.pair (fst.comp snd))
  have he : PolyComputable (vec.prod (Codec.nat.prod ratCodec)) ratCodec
      (fun x => x.2.2 * getRat x.1 x.2.1) :=
    ratArithContract.mul.comp ((snd.comp snd).pair hr)
  exact A24.pc_a24SumRat.comp ((list_mapWithIndex he).comp (snd.pair fst))

theorem dot_ofFn {n : ℕ} (x y : Fin n → ℚ) :
    dot (List.ofFn x) (List.ofFn y) = ∑ i, x i * y i := by
  rw [dot, ← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hl hr
  have hi : i < n := by simpa using hr
  simp only [List.getElem_mapIdx, List.getElem_ofFn]
  exact congrArg (x ⟨i, hi⟩ * ·) (getRat_ofFn y ⟨i, hi⟩)

def matVec (X : List (List ℚ)) (z : List ℚ) : List ℚ :=
  X.map (fun row => dot row z)

theorem pc_matVec : PolyComputable (grid.prod vec) vec (fun x => matVec x.1 x.2) :=
  (pc_map (g := fun z row => dot row z) (pc_dot.comp (snd.pair fst))).comp (snd.pair fst)

theorem matVec_ofFn {m n : ℕ} (X : Fin m → Fin n → ℚ) (z : Fin n → ℚ) :
    matVec (List.ofFn fun i => List.ofFn (X i)) (List.ofFn z) =
      List.ofFn (fun i => ∑ j, X i j * z j) := by
  simp [matVec, List.map_ofFn, Function.comp_def, dot_ofFn]

def vecSub (x y : List ℚ) : List ℚ := runVecAdd x (runVecScale (-1) y)

theorem pc_vecSub : PolyComputable (vec.prod vec) vec (fun x => vecSub x.1 x.2) :=
  pc_runVecAdd.comp (fst.pair (pc_runVecScale.comp ((const (-1)).pair snd)))

theorem vecSub_ofFn {n : ℕ} (x y : Fin n → ℚ) :
    vecSub (List.ofFn x) (List.ofFn y) = List.ofFn (x - y) := by
  rw [vecSub, runVecScale_ofFn, runVecAdd_ofFn]
  exact congrArg List.ofFn (funext fun i => by simp [Pi.sub_apply, sub_eq_add_neg])

def absSum (x : List ℚ) : ℚ := (x.map abs).sum

theorem pc_absSum : PolyComputable vec ratCodec absSum := by
  have h : PolyComputable ratCodec ratCodec (fun q => |q|) := by
    refine (cond (ratArithContract.le.comp ((const 0).pair id)) id pc_runNeg).congr ?_
    intro q
    by_cases hp : 0 ≤ q <;> simp [hp, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have hm := pc_map (g := fun (_ : Bool) q => |q|) (h.comp (snd (cα := Codec.bool)))
  exact A24.pc_a24SumRat.comp (hm.comp ((const false).pair id))

theorem absSum_ofFn {n : ℕ} (x : Fin n → ℚ) :
    absSum (List.ofFn x) = ∑ i, |x i| := by
  simp [absSum, List.map_ofFn, Function.comp_def, List.sum_ofFn]

theorem pc_ratLt : PolyComputable (ratCodec.prod ratCodec) Codec.bool
    (fun x => decide (x.1 < x.2)) := by
  refine (pc_not (ratArithContract.le.comp (snd.pair fst))).congr ?_
  intro x
  by_cases h : x.1 < x.2
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

theorem pc_ratMin : PolyComputable (ratCodec.prod ratCodec) ratCodec
    (fun x => min x.1 x.2) := by
  refine (cond ratArithContract.le fst snd).congr ?_
  intro x
  by_cases h : x.1 ≤ x.2 <;> simp [h, min_eq_left, min_eq_right, le_of_not_ge]

theorem pc_ratMax : PolyComputable (ratCodec.prod ratCodec) ratCodec
    (fun x => max x.1 x.2) := by
  refine (cond ratArithContract.le snd fst).congr ?_
  intro x
  by_cases h : x.1 ≤ x.2 <;> simp [h, max_eq_left, max_eq_right, le_of_not_ge]

theorem pc_natSquare : PolyComputable unaryCodec unaryCodec (fun n => n * n) :=
  pc_unaryMul.comp (id.pair id)

end PurePrivacy1694.KST81.A27
