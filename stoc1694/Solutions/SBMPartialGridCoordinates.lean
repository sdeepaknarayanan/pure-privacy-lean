import Solutions.SBMPartialGridRows
import Solutions.KSRunWalk
import Solutions.PolyListOps

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Grid

open PolyComputable KST81

set_option maxHeartbeats 1500000

abbrev vertexCodec := Codec.list Codec.nat

/-- A vertex is represented by its coordinate indices in numerical order. -/
def encodeVertex {k M : ℕ} (v : Vertex k M) : List ℕ := List.ofFn fun i => (v i).val

@[simp] theorem encodeVertex_length {k M : ℕ} (v : Vertex k M) :
    (encodeVertex v).length = k := by simp [encodeVertex]

/-- Advance one rational-grid coordinate index within the public bounds. -/
def stepCoordinate (M x : ℕ) (forward : Bool) : ℕ :=
  if forward then (if x < M then x + 1 else x) else x - 1

/-- A numeric direction changes at most one coordinate. At an out-of-range
index `List.set` leaves the list unchanged, including the residual ticket. -/
def moveVertex (M : ℕ) (v : List ℕ) (dir : ℕ) : List ℕ :=
  let i := dir / 2
  v.set i (stepCoordinate M (v[i]?.getD 0) (decide (dir % 2 = 1)))

private theorem poly_stepCoordinate :
    PolyComputable (Codec.nat.prod (Codec.nat.prod Codec.bool)) Codec.nat
      (fun p : ℕ × ℕ × Bool => stepCoordinate p.1 p.2.1 p.2.2) := by
  have x : PolyComputable (Codec.nat.prod (Codec.nat.prod Codec.bool)) Codec.nat
      (fun p => p.2.1) := fst.comp snd
  have fw : PolyComputable (Codec.nat.prod (Codec.nat.prod Codec.bool)) Codec.bool
      (fun p => p.2.2) := snd.comp snd
  have lt := nat_le.comp ((nat_succ.comp x).pair fst)
  refine (cond fw (cond lt (nat_succ.comp x) x) (nat_sub.comp (x.pair (const 1)))).congr ?_
  rintro ⟨m, u, forward⟩
  have hs : u + 1 ≤ m ↔ u < m := by omega
  cases forward <;> simp [stepCoordinate, hs]

private theorem poly_directionForward : PolyComputable Codec.nat Codec.bool
    (fun j => decide (j % 2 = 1)) := by
  have idx := nat_div.comp (id.pair (const 2))
  have bot := nat_mul.comp ((const 2).pair idx)
  have h := nat_le.comp ((nat_succ.comp bot).pair id)
  refine h.congr ?_
  intro j
  have hd := Nat.div_add_mod j 2
  have hm := Nat.mod_lt j (show 0 < 2 by decide)
  have hiff : 2 * (j / 2) + 1 ≤ j ↔ j % 2 = 1 := by omega
  simp [hiff]

theorem poly_moveVertex : PolyComputable (Codec.nat.prod (vertexCodec.prod Codec.nat)) vertexCodec
    (fun p : ℕ × List ℕ × ℕ => moveVertex p.1 p.2.1 p.2.2) := by
  have v : PolyComputable (Codec.nat.prod (vertexCodec.prod Codec.nat)) vertexCodec
      (fun p => p.2.1) := fst.comp snd
  have j : PolyComputable (Codec.nat.prod (vertexCodec.prod Codec.nat)) Codec.nat
      (fun p => p.2.2) := snd.comp snd
  have i := nat_div.comp (j.pair (const 2))
  have x := (list_getD 0).comp (v.pair i)
  have value := poly_stepCoordinate.comp (fst.pair (x.pair (poly_directionForward.comp j)))
  exact (list_set.comp (v.pair (i.pair value))).congr fun _ => rfl

private theorem stepCoordinate_next {k M : ℕ} (v : Vertex k M) (dir : Fin k × Bool) :
    stepCoordinate M (v dir.1).val dir.2 = (next v dir dir.1).val := by
  rcases dir with ⟨i, b⟩
  have h : (v i).val < M ↔ (v i).val + 1 < M + 1 := by omega
  cases b
  · by_cases hz : 0 < (v i).val
    · simp [stepCoordinate, next, hz]
    · have h0 : (v i).val = 0 := by omega
      simp [stepCoordinate, next, hz, h0]
  · by_cases hi : (v i).val < M
    · have h' := h.mp hi
      simp only [stepCoordinate, next, Prod.fst, Prod.snd, if_true, if_pos hi, dif_pos h',
        Function.update_self]
    · have h' := mt h.mpr hi
      simp only [stepCoordinate, next, Prod.fst, Prod.snd, if_true, if_neg hi, dif_neg h']

theorem moveVertex_eq {k M : ℕ} (v : Vertex k M) (j : Fin (2 * k)) :
    moveVertex M (encodeVertex v) j.val = encodeVertex (directionNext v j) := by
  let d := direction j
  have hd : d.1.val = j.val / 2 := rfl
  have hf : d.2 = decide (j.val % 2 = 1) := rfl
  have hi : d.1.val < (encodeVertex v).length := by simp
  unfold moveVertex
  dsimp only
  rw [← hd, ← hf, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  have hv : (encodeVertex v)[d.1.val] = (v d.1).val := by simp [encodeVertex]
  rw [hv, stepCoordinate_next]
  change (encodeVertex v).set d.1.val (next v d d.1).val = encodeVertex (next v d)
  apply List.ext_getElem (by simp)
  intro i hiL hiR
  have hk : i < k := by simpa using hiR
  let a : Fin k := ⟨i, hk⟩
  by_cases hh : i = d.1.val
  · have ha : a = d.1 := Fin.ext hh
    subst i
    rw [List.getElem_set_self]
    simp [encodeVertex]
  · rw [List.getElem_set_ne (Ne.symm hh)]
    have ha : a ≠ d.1 := fun he => hh (congrArg Fin.val he)
    simpa only [encodeVertex, List.getElem_ofFn] using congrArg Fin.val (next_of_other v d ha).symm

theorem moveVertex_residual {k M : ℕ} (v : Vertex k M) :
    moveVertex M (encodeVertex v) (2 * k) = encodeVertex v := by
  unfold moveVertex
  have h : 2 * k / 2 = k := by omega
  apply List.set_eq_of_length_le
  simp [h]

/-- Exact rational coordinates for an encoded mesh vertex. -/
def rationalPoint (M : ℕ) (R : ℚ) (v : List ℕ) : List ℚ :=
  v.map fun i : ℕ => -R + (i : ℚ) * (2 * R / (M : ℚ))

theorem poly_rationalPoint :
    PolyComputable ((Codec.nat.prod ratCodec).prod vertexCodec) (Codec.list ratCodec)
      (fun p : (ℕ × ℚ) × List ℕ => rationalPoint p.1.1 p.1.2 p.2) := by
  let c := (Codec.nat.prod ratCodec).prod (Codec.nat.prod Codec.nat)
  have m : PolyComputable c ratCodec (fun p => (p.1.1 : ℚ)) :=
    pc_runNatRat.comp (fst.comp fst)
  have r : PolyComputable c ratCodec (fun p => p.1.2) := snd.comp fst
  have i : PolyComputable c ratCodec (fun p => (p.2.2 : ℚ)) :=
    pc_runNatRat.comp (snd.comp snd)
  have width := ratArithContract.div.comp ((ratArithContract.mul.comp ((const 2).pair r)).pair m)
  have step := ratArithContract.mul.comp (i.pair width)
  refine (list_mapWithIndex (ratArithContract.add.comp ((pc_runNeg.comp r).pair step))).congr ?_
  intro p
  apply List.ext_getElem (by simp [rationalPoint])
  intro j hj h'
  simp only [rationalPoint, List.getElem_mapIdx, List.getElem_map]

@[simp] theorem rationalPoint_eq {k M : ℕ} (R : ℚ) (v : Vertex k M) :
    rationalPoint M R (encodeVertex v) = List.ofFn (fun i : Fin k =>
      -R + ((v i).val : ℚ) * (2 * R / (M : ℚ))) := by
  rw [rationalPoint, encodeVertex, List.map_ofFn]
  rfl

end PurePrivacy1694.SBMPartial.Grid
