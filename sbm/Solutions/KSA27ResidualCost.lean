import Solutions.KSA27Residual
import Solutions.KSA27MatrixLayout
import Solutions.KSSketchRational

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A27

open KSA37 PolyComputable
open scoped BigOperators

/-- Reshape a row-major vector. -/
def gridOfVec (n : ℕ) (v : List ℚ) : List (List ℚ) :=
  A24.rectTabulate n n (A24.runtimeEnt n v)

theorem pc_gridOfVec :
    PolyComputable (unaryCodec.prod vec) grid (fun x => gridOfVec x.1 x.2) := by
  let c := unaryCodec.prod vec
  have hn : PolyComputable c unaryCodec Prod.fst := fst
  have hi : PolyComputable c (c.prod (unaryCodec.prod unaryCodec))
      (fun x => (x, x.1, x.1)) := id.pair (hn.pair hn)
  exact (A24.pc_rectTabulate (f := fun e i j => A24.runtimeEnt e.1 e.2 i j)
    A24.pc_runtimeEnt).comp hi

theorem gridOfVec_ofFn {m : ℕ} (v : Fin (A24.dimA m) → ℚ) :
    gridOfVec (m + 1) (List.ofFn v) =
      List.ofFn (fun i : Fin (m + 1) =>
        List.ofFn (fun j : Fin (m + 1) => v (A24.slot m i j))) := by
  simp only [gridOfVec, A24.rectTabulate_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  exact A24.runtimeEnt_ofFn v i j

def runtimeResidual (n : ℕ) (S : List (List ℚ)) (z q : List ℚ) : List ℚ :=
  vecSub (matVec S (flattenGrid n (A24.runtimeMatOf n q))) z

abbrev residualCodec := unaryCodec.prod (grid.prod (vec.prod vec))

theorem pc_runtimeResidual :
    PolyComputable residualCodec vec (fun x => runtimeResidual x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hn : PolyComputable residualCodec unaryCodec Prod.fst := fst
  have hs : PolyComputable residualCodec grid (fun x => x.2.1) := fst.comp snd
  have hz : PolyComputable residualCodec vec (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hq : PolyComputable residualCodec vec (fun x => x.2.2.2) := snd.comp (snd.comp snd)
  have hx := pc_flattenGrid.comp (hn.pair (A24.pc_matOf.comp (hn.pair hq)))
  exact pc_vecSub.comp ((pc_matVec.comp (hs.pair hx)).pair hz)

theorem applySketchMatrix_eq_finSum {m s : ℕ}
    (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (k : Fin s) :
    applySketchMatrix S X k =
      ∑ j, S k j * X (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 := by
  rw [applySketchMatrix, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ (by simp [A24.slot])

theorem runtimeResidual_ofFn {m s : ℕ}
    (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ) (z : Fin s → ℚ)
    (q : Fin (A24.dimA m) → ℚ) :
    runtimeResidual (m + 1) (List.ofFn fun i => List.ofFn (S i)) (List.ofFn z) (List.ofFn q) =
      List.ofFn (residualVector S z q) := by
  let X := A24.matOf q
  let Xflat : Fin (A24.dimA m) → ℚ := fun k =>
    X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  rw [runtimeResidual, A24.runtimeMatOf_ofFn, flattenGrid_ofFn]
  change vecSub (matVec (List.ofFn (fun i => List.ofFn (S i))) (List.ofFn Xflat))
    (List.ofFn z) = List.ofFn (residualVector S z q)
  rw [matVec_ofFn (fun i j => S i j) Xflat, vecSub_ofFn]
  have he : (fun i => ∑ j, S i j * Xflat j) = applySketchMatrix S X :=
    funext fun i => (applySketchMatrix_eq_finSum S X i).symm
  rw [he] <;> rfl

def runtimeTangent (m : ℕ) (Strans : List (List ℚ)) (res : List ℚ) : List ℚ :=
  runVecScale 2 (A24.runtimeCoef m (gridOfVec (m + 1) (matVec Strans res)))

theorem pc_runtimeTangent :
    PolyComputable (unaryCodec.prod (grid.prod vec)) vec
      (fun x => runtimeTangent x.1 x.2.1 x.2.2) := by
  let a := unaryCodec.prod (grid.prod vec)
  have hm : PolyComputable a unaryCodec Prod.fst := fst
  have hm1 := pc_unarySucc.comp hm
  have hprod := pc_matVec.comp (snd (cα := unaryCodec))
  have hg := pc_gridOfVec.comp (hm1.pair hprod)
  exact pc_runVecScale.comp ((const 2).pair (A24.pc_runtimeCoef.comp (hm.pair hg)))

theorem runtimeTangent_ofFn {m s : ℕ}
    (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ) (z : Fin s → ℚ) (q : Fin (A24.dimA m) → ℚ) :
    runtimeTangent m (List.ofFn fun i => List.ofFn (S.transpose i)) (List.ofFn (residualVector S z q)) =
      List.ofFn (residualTangent S z q) := by
  let res := residualVector S z q
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    fun i j => ∑ k, S k (A24.slot m i j) * res k
  have he : W = residualMatrix S res := by
    ext i j
    simp only [W, residualMatrix, Matrix.of_apply, mul_comm]
  rw [runtimeTangent, matVec_ofFn (fun i k => S.transpose i k) res, gridOfVec_ofFn]
  change runVecScale 2 (A24.runtimeCoef m (List.ofFn (fun i => List.ofFn (W i)))) = _
  rw [he, A24.runtimeCoef_ofFn, runVecScale_ofFn] <;> rfl

theorem sketchFlatRat_applySketchMatrix (CT : ℕ) {m : ℕ}
    (T : SignSketch CT (m + 1)) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i : Fin (KSParams.sketchDim CT (m + 1))) :
    (KSGlue.signSketchCLM T (KS1694RIP.flat X)) i =
      applySketchMatrix ((sketchFlatRat CT (m + 1) T).map (fun q : ℚ => (q : ℝ))) X i := by
  rw [signSketchCLM_sketchRat CT (m + 1) T]
  change (∑ ij : Fin (m + 1) × Fin (m + 1), (sketchRat CT (m + 1) T i ij : ℝ) *
    X ij.1 ij.2) = _
  rw [Fintype.sum_prod_type]
  simp [applySketchMatrix, sketchFlatRat, A24.slot]

end PurePrivacy1694.KST81.A27
