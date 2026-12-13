module

public import ListDecoding.Statement
public import Mathlib.Data.List.Sort

/-!
# The finite random-key partition

The numerical implementation of Algorithm 11.46 uses independent binary keys, with
record indices for ties. The following definitions act on a supplied coin list.
-/

@[expose] public section

namespace ListDecoding

/-- The least bit length used by the paper's random keys. -/
def partitionKeyWidth (n : ℕ) (β : ℚ) : ℕ :=
  Nat.clog 2 ⌈(8 : ℚ) * (n : ℚ) ^ 2 / β⌉₊

/-- Read the block of bits assigned to one index. -/
def partitionKey (width : ℕ) (coins : List Bool) (index : ℕ) : ℕ :=
  Nat.ofBits fun i : Fin width => coins.getD (index * width + i) false

/-- Sort the keys lexicographically with the record index as the tiebreaker. -/
def randomKeyOrder (n width : ℕ) (coins : List Bool) : List ℕ :=
  let indexed := (List.range n).map fun i => (partitionKey width coins i, i)
  let before := fun a b : ℕ × ℕ =>
    decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))
  (indexed.mergeSort before).map Prod.snd

theorem randomKeyOrder_perm (n width : ℕ) (coins : List Bool) :
    (randomKeyOrder n width coins).Perm (List.range n) := by
  unfold randomKeyOrder
  dsimp only
  simpa [List.map_map, Function.comp_def] using
    (List.mergeSort_perm ((List.range n).map fun i => (partitionKey width coins i, i))
      (fun a b : ℕ × ℕ => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))).map Prod.snd

/-- Take equal-sized consecutive slices, starting with the first index. -/
def partitionSlices {A : Type} : ℕ → ℕ → List A → List (List A)
  | 0, _, _ => []
  | blocks + 1, size, order => order.take size :: partitionSlices blocks size (order.drop size)

theorem partitionSlices_length {A : Type} (blocks size : ℕ) (order : List A) :
    (partitionSlices blocks size order).length = blocks := by
  induction blocks generalizing order with
  | zero => rfl
  | succ blocks ih => simp [partitionSlices, ih]

/-- The slices exhaust the prescribed prefix of the ordering. -/
theorem partitionSlices_flatten {A : Type} (blocks size : ℕ) (order : List A) :
    (partitionSlices blocks size order).flatten = order.take (blocks * size) := by
  induction blocks generalizing order with
  | zero => simp [partitionSlices]
  | succ blocks ih =>
    simp only [partitionSlices, List.flatten_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm (blocks * size) size, List.take_add]

theorem partitionSlices_length_of_mem {A : Type} {blocks size : ℕ} {order x : List A}
    (hlen : blocks * size ≤ order.length) (hx : x ∈ partitionSlices blocks size order) :
    x.length = size := by
  induction blocks generalizing order with
  | zero => simp [partitionSlices] at hx
  | succ blocks ih =>
    have hsize : size ≤ order.length := by rw [Nat.succ_mul] at hlen; omega
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.length_take_of_le hsize
    · apply ih _ hx
      rw [List.length_drop, Nat.succ_mul] at *
      omega

/-- Draw the ordering from the given tape, form the prescribed slices, and read the records. -/
def partitionRecords (dimension blocks width : ℕ) (data : Output)
    (coins : List Bool) : List Output :=
  let order := randomKeyOrder data.length width coins
  let slices := partitionSlices blocks (data.length / blocks) order
  slices.map (List.map fun i => data.getD i (List.replicate dimension 0))

theorem partitionRecords_length (dimension blocks width : ℕ) (data : Output)
    (coins : List Bool) :
    (partitionRecords dimension blocks width data coins).length = blocks := by
  simp [partitionRecords, partitionSlices_length]

/-- For a block count dividing the number of records, every record appears once after flattening. -/
theorem partitionRecords_flatten_perm (dimension blocks width : ℕ) (data : Output)
    (coins : List Bool) (hdiv : blocks ∣ data.length) :
    (partitionRecords dimension blocks width data coins).flatten.Perm data := by
  let read := fun i => data.getD i (List.replicate dimension 0)
  have hperm := (randomKeyOrder_perm data.length width coins).map read
  have htotal : blocks * (data.length / blocks) = data.length := Nat.mul_div_cancel' hdiv
  have hread : (List.range data.length).map read = data := by
    apply List.ext_get
    · simp
    · intro i hi hid
      simp [read, List.getD, List.getElem?_eq_getElem hid]
  have hflat (L : List (List ℕ)) : (L.map (List.map read)).flatten = L.flatten.map read := by
    induction L <;> simp_all
  change ((partitionSlices blocks (data.length / blocks)
    (randomKeyOrder data.length width coins)).map (List.map read)).flatten.Perm data
  rw [hflat, partitionSlices_flatten, htotal,
    List.take_of_length_le (by rw [(randomKeyOrder_perm data.length width coins).length_eq,
      List.length_range])]
  simpa only [hread] using hperm

end ListDecoding
