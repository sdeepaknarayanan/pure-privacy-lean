import Solutions.PolyMatrixMultiply

set_option autoImplicit false

/-!
# Exact matrix powers with a unary step count

The state keeps the original square matrix, the remaining unary fuel, and a
running product. One step multiplies on the right by the original matrix.
-/

namespace PurePrivacy1694.PolyMatrix

open PolyElimination (Grid gridCodec)

abbrev PowerState := Grid × List Bool × Grid
abbrev powerInputCodec := gridCodec.prod (Codec.list Codec.bool)
abbrev powerStateCodec := gridCodec.prod ((Codec.list Codec.bool).prod gridCodec)

private abbrev rowCodec := Codec.list PolyRational.citedCodec

private def identityRow (a : Grid) (i : ℕ) : List ℚ :=
  a.mapIdx (fun j _ => if i = j then 1 else 0)

private def runtimeIdentity (a : Grid) : Grid :=
  a.mapIdx (fun i _ => identityRow a i)

private def width (a : Grid) : List Bool := List.replicate a.length true

/-- Initialize the running product at the identity of the input dimension. -/
def powerStart (w : Grid × List Bool) : PowerState :=
  (w.1, w.2, runtimeIdentity w.1)

/-- Spend one fuel bit and right-multiply the product, or stop if fuel is empty. -/
def powerStep (s : PowerState) : PowerState :=
  bif s.2.1.isEmpty then s else
    (s.1, s.2.1.tail, runtimeMul s.2.2 s.1 (width s.1))

open PolyComputable

private theorem eqNat_pc : PolyComputable (Codec.nat.prod Codec.nat) Codec.bool
    (fun t : ℕ × ℕ => decide (t.1 = t.2)) :=
  ((bool_fun₂ Bool.and).comp (nat_le.pair (nat_le.comp (snd.pair fst)))).congr
    (fun t => by simp [le_antisymm_iff])

private theorem identityRow_pc : PolyComputable (gridCodec.prod Codec.nat) rowCodec
    (fun t : Grid × ℕ => identityRow t.1 t.2) := by
  let c := Codec.nat.prod (Codec.nat.prod rowCodec)
  have test : PolyComputable c Codec.bool (fun t => decide (t.1 = t.2.1)) :=
    eqNat_pc.comp (fst.pair (fst.comp snd))
  have entry : PolyComputable c PolyRational.citedCodec
      (fun t => if t.1 = t.2.1 then (1 : ℚ) else 0) :=
    (cond test (const (1 : ℚ)) (const 0)).congr (fun t => by
      by_cases h : t.1 = t.2.1 <;> simp [h])
  exact (list_mapWithIndex entry).comp (snd.pair fst)

private theorem identity_pc : PolyComputable gridCodec gridCodec runtimeIdentity := by
  have row : PolyComputable (gridCodec.prod (Codec.nat.prod rowCodec)) rowCodec
      (fun t : Grid × ℕ × List ℚ => identityRow t.1 t.2.1) :=
    identityRow_pc.comp (fst.pair (fst.comp snd))
  exact (list_mapWithIndex row).comp (id.pair id)

private theorem width_pc : PolyComputable gridCodec (Codec.list Codec.bool) width := by
  have entry : PolyComputable (Codec.bool.prod (Codec.nat.prod rowCodec)) Codec.bool
      (fun _ => true) := const true
  refine ((list_mapWithIndex entry).comp ((const false).pair id)).congr ?_
  intro a
  apply List.ext_getElem <;> simp [width]

/-- Initializing the matrix-power state has a PolyBit implementation. -/
theorem poly_powerStart : PolyComputable powerInputCodec powerStateCodec powerStart :=
  fst.pair (snd.pair (identity_pc.comp fst))

/-- A single matrix-power step has a PolyBit implementation. -/
theorem poly_powerStep : PolyComputable powerStateCodec powerStateCodec powerStep := by
  have original : PolyComputable powerStateCodec gridCodec (fun s => s.1) := fst
  have fuel : PolyComputable powerStateCodec (Codec.list Codec.bool) (fun s => s.2.1) :=
    fst.comp snd
  have current : PolyComputable powerStateCodec gridCodec (fun s => s.2.2) :=
    snd.comp snd
  have product := poly_runtimeMul.comp (current.pair (original.pair (width_pc.comp original)))
  exact cond (list_isEmpty.comp fuel) id (original.pair ((list_tail.comp fuel).pair product))

variable {n : ℕ}

private theorem identity_encode (M : Matrix (Fin n) (Fin n) ℚ) :
    runtimeIdentity (encodeRect M) = encodeRect (1 : Matrix (Fin n) (Fin n) ℚ) := by
  apply List.ext_getElem
  · simp [runtimeIdentity, encodeRect]
  · intro i hi hi'
    simp only [runtimeIdentity, List.getElem_mapIdx, identityRow, encodeRect, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_mapIdx, List.getElem_ofFn, Matrix.one_apply, Fin.mk.injEq]

private theorem width_encode (M : Matrix (Fin n) (Fin n) ℚ) :
    width (encodeRect M) = List.replicate n true := by
  simp [width, encodeRect]

/-- After `j` steps, the product is the exact power with exponent `min j k`
and its remaining fuel has length `k - j`. -/
theorem powerStep_encode (M : Matrix (Fin n) (Fin n) ℚ) (k j : ℕ) :
    powerStep^[j] (powerStart (encodeRect M, List.replicate k true)) =
      (encodeRect M, List.replicate (k - j) true, encodeRect (M ^ min j k)) := by
  induction j with
  | zero => simp [powerStart, identity_encode]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : j < k
    · have h₁ : min j k = j := Nat.min_eq_left h.le
      have h₂ : min (j + 1) k = j + 1 := Nat.min_eq_left (Nat.succ_le_of_lt h)
      have h₃ : k - j = (k - (j + 1)) + 1 := by omega
      rw [h₁, h₂, h₃]
      simp only [powerStep, List.replicate_succ, List.isEmpty_cons, Bool.cond_false,
        List.tail_cons, width_encode]
      rw [runtimeMul_encode, pow_succ]
    · have h₁ : min j k = k := Nat.min_eq_right (by omega)
      have h₂ : min (j + 1) k = k := Nat.min_eq_right (by omega)
      have h₃ : k - j = 0 := by omega
      have h₄ : k - (j + 1) = 0 := by omega
      simp [powerStep, h₁, h₂, h₃, h₄]

end PurePrivacy1694.PolyMatrix
