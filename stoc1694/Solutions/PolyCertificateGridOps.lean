import Solutions.PolyMatrixPower

set_option autoImplicit false

/-!
# Indexed grid computations for the rational certificate

The grid map applies one polynomial bit-time rule at each entry, with access
to the row index, column index, and a shared encoded argument.
-/

namespace PurePrivacy1694.PolyCertificate

open PolyComputable

variable {σ α β : Type}

/-- Apply a rule to every entry without changing the input grid's shape. -/
def gridMap (f : σ × ℕ × ℕ × α → β) (s : σ) (g : List (List α)) : List (List β) :=
  g.mapIdx (fun i row => row.mapIdx (fun j a => f (s, i, j, a)))

theorem mapIdx_ofFn {n : ℕ} (f : ℕ → α → β) (a : Fin n → α) :
    (List.ofFn a).mapIdx f = List.ofFn (fun i => f i.val (a i)) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_mapIdx, List.getElem_ofFn]

theorem gridMap_ofFn {m n : ℕ} (f : σ × ℕ × ℕ × α → β) (s : σ)
    (a : Fin m → Fin n → α) :
    gridMap f s (List.ofFn (fun i => List.ofFn (a i))) =
      List.ofFn (fun i => List.ofFn (fun j => f (s, i.val, j.val, a i j))) := by
  unfold gridMap
  rw [mapIdx_ofFn]
  congr 1
  funext i
  exact mapIdx_ofFn _ _

set_option maxHeartbeats 1500000 in
theorem poly_gridMap {cs : Codec σ} {ca : Codec α} {cb : Codec β} {f : σ × ℕ × ℕ × α → β}
    (hf : PolyComputable (cs.prod (Codec.nat.prod (Codec.nat.prod ca))) cb f) :
    PolyComputable (cs.prod (Codec.list (Codec.list ca))) (Codec.list (Codec.list cb))
      (fun x : σ × List (List α) => gridMap f x.1 x.2) := by
  let cn := Codec.nat
  let pairIndex := cs.prod cn
  let elem := pairIndex.prod (cn.prod ca)
  have p0 : PolyComputable elem cs (fun z => z.1.1) := fst.comp fst
  have p1 : PolyComputable elem cn (fun z => z.1.2) := snd.comp fst
  have p2 : PolyComputable elem (cn.prod ca) (fun z => z.2) := snd
  have inner : PolyComputable elem cb (fun z => f (z.1.1, z.1.2, z.2.1, z.2.2)) :=
    hf.comp (p0.pair (p1.pair p2))
  have row := list_mapWithIndex inner
  let outer := cs.prod (cn.prod (Codec.list ca))
  have ctx : PolyComputable outer pairIndex (fun z => (z.1, z.2.1)) :=
    fst.pair (fst.comp snd)
  have values : PolyComputable outer (Codec.list ca) (fun z => z.2.2) := snd.comp snd
  exact list_mapWithIndex (row.comp (ctx.pair values))

theorem nat_eq_pc :
    PolyComputable (Codec.nat.prod Codec.nat) Codec.bool (fun z => decide (z.1 = z.2)) := by
  have leSwap : PolyComputable (Codec.nat.prod Codec.nat) Codec.bool
      (fun z => decide (z.2 ≤ z.1)) := nat_le.comp (snd.pair fst)
  refine ((bool_fun₂ Bool.and).comp (nat_le.pair leSwap)).congr ?_
  intro z
  simp [le_antisymm_iff]

end PurePrivacy1694.PolyCertificate
