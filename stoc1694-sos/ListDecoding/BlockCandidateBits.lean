module

public import ListDecoding.AffineBlocksRuntime
public import ListDecoding.BlockSolverIntegration
public import ListDecoding.ScoreResourceBounds
public import MaxCut.TM.RatSum

/-! Encoded size of the installed block solver's readback and its radial candidates. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem length_encRat_abs_eq (x : ℚ) : (encRat |x|).length = (encRat x).length := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), length_encRat_neg]

theorem length_encRat_sum_le (xs : List ℚ) :
    (encRat xs.sum).length ≤ 3 * ((xs.map fun x => (encRat x).length).sum + 1) + 3 := by
  simpa only [List.take_length] using MaxCut.TM.length_sum_take_le xs xs.length

private theorem encRat_natCast_length_le_size (s : ℕ) : (encRat (s : ℚ)).length ≤ 2 * s.size + 4 := by
  rw [length_encRat]
  simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_one]
  omega

theorem radialSteps_length_bound {d E : ℕ} (τ : ℚ) (x : QPoint d)
    (hx : ∀ j, (encRat (x j)).length ≤ E) :
    radialSteps τ x ≤ 3 * (d * E + 1) + 3 + 3 * (encRat (1 : ℚ)).length + 2 * (encRat τ).length := by
  let values := List.ofFn fun j => |x j|
  have hsum : (values.map fun x => (encRat x).length).sum ≤ d * E := by
    rw [List.map_ofFn, List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin d, E := Finset.sum_le_sum (fun i _ => by simpa only [Function.comp_apply, length_encRat_abs_eq] using hx i)
      _ = _ := by simp
  have hDiv := length_encRat_div_le (radialMagnitude x) τ
  have hclog := scoreClogQ_le_ratBits (radialMagnitude x / τ)
  rw [radialSteps_eq_clog]
  change MaxCut.clogQ (radialMagnitude x / τ) ≤ _
  have hAll := length_encRat_sum_le ((1 : ℚ) :: values)
  simp only [List.sum_cons, List.map_cons] at hAll
  change (encRat (radialMagnitude x)).length ≤ _ at hAll
  change MaxCut.clogQ (radialMagnitude x / τ) ≤ (encRat (radialMagnitude x / τ)).length at hclog
  omega

/-- A bound on the raw rational candidate values and on the radial accuracy gives
a bound on the released coordinate words, uniformly over the projection radius. -/
theorem rationalRadialProjection_length_le {d E : ℕ} (R τ : ℚ) (x : QPoint d)
    (hx : ∀ j, (encRat (x j)).length ≤ E) (j : Fin d) :
    (encRat (rationalRadialProjection R τ x j)).length ≤
      E + 6 * (3 * (d * E + 1) + 3 + 3 * (encRat (1 : ℚ)).length + 2 * (encRat τ).length) + 16 := by
  let k := radialSteps τ x
  have hk := radialSteps_length_bound τ x hx
  have hscale : (encRat (radialScale R τ x)).length ≤ 6 * k + 16 := by
    unfold radialScale
    dsimp only
    split
    · have : (encRat (1 : ℚ)).length ≤ 16 := by decide
      omega
    · let test := fun s : ℚ => decide (s ^ 2 * rationalNormSq x ≤ R ^ 2)
      change (encRat ((radialBisectNum test k : ℚ) / (2 : ℚ) ^ k)).length ≤ _
      have hnum := (encRat_natCast_length_le_size (radialBisectNum test k)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (radialBisect_bitLength test k).1) 4)
      have hden := encRat_natCast_length_le_size (2 ^ k)
      rw [(radialBisect_bitLength test k).2] at hden
      have h := length_encRat_div_le (radialBisectNum test k : ℚ) ((2 ^ k : ℕ) : ℚ)
      push_cast at h hden
      omega
  unfold rationalRadialProjection
  have h := length_encRat_mul_le (radialScale R τ x) (x j)
  have hc := hx j
  change k ≤ _ at hk
  omega

/-- The encoded affine rows that the verified solver receives at a block's threshold. -/
def blockAffineRequest {n : ℕ} (radius tolerance : ℚ) (B : List (SizedBlock n)) : ℕ × (ℚ × (ℚ × List AffineBlockRows)) :=
  (n, radius, tolerance, B.map affineBlockRows)

abbrev encBlockAffineRequest : (ℕ × (ℚ × (ℚ × List AffineBlockRows))) ↪ List Bool :=
  encPair encUnary (encPair encRat (encPair encRat (encList encAffineBlockRows)))

/-- Verified runtime bounds every extracted affine moment by a fixed polynomial
in the complete encoded request size, including malformed or infeasible branches. -/
theorem affineMomentBits_of_verifiedSolver {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ∃ K D : ℕ, ∀ {n : ℕ} (radius tolerance : ℚ) (B : List (SizedBlock n))
      (y : Fin n → ℚ), solveAffineBlocks solve radius tolerance B = some y →
      ∀ i, (encRat (y i)).length ≤ K * ((encBlockAffineRequest (blockAffineRequest radius tolerance B)).length + 1) ^ D := by
  obtain ⟨K, D, hBound⟩ := (solveAffineBlocksRows_polyTime hC hsolver).polyBounded_length.exists_le
  refine ⟨K, D, ?_⟩
  intro n radius tolerance B y hy i
  have h := hBound (blockAffineRequest radius tolerance B)
  change (encOption (encList encRat) (solveAffineBlocksRows solve n radius tolerance (B.map affineBlockRows))).length ≤
    K * ((encBlockAffineRequest (blockAffineRequest radius tolerance B)).length + 1) ^ D at h
  rw [solveAffineBlocksRows_eq, hy, Option.map_some, encOption_some, List.length_cons] at h
  exact (length_le_encList_of_mem encRat (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans (by omega)

private theorem rawCoeff_single_unit (n : ℕ) (e m : List ℕ) :
    SoS.Solver.Poly.coeff n [(e, (1 : ℚ))] m = 0 ∨ SoS.Solver.Poly.coeff n [(e, (1 : ℚ))] m = 1 := by
  unfold SoS.Solver.Poly.coeff
  by_cases h : SoS.Solver.Poly.expo n e = m <;> simp [h]

def affineMomentReadbackBitBound (m E : ℕ) : ℕ :=
  let C := max (encRat (0 : ℚ)).length (encRat (1 : ℚ)).length
  3 * (C + 3 * (m * (E + C) + 1) + 3)

private theorem blockAffineReadback_length {m E : ℕ} (y : Fin m → ℚ) (hy : ∀ i, (encRat (y i)).length ≤ E)
    (a : AffineScalar m) (hC : a.constant = 0 ∨ a.constant = 1) (hL : ∀ i, a.linear i = 0 ∨ a.linear i = 1) :
    (encRat (evalAffineScalar a y)).length ≤ affineMomentReadbackBitBound m E := by
  let C := max (encRat (0 : ℚ)).length (encRat (1 : ℚ)).length
  let l := (List.finRange m).map fun i => a.linear i * y i
  have hlen : l.length = m := by simp [l]
  have hCL (x : ℚ) (hx : x = 0 ∨ x = 1) : (encRat x).length ≤ C := by
    rcases hx with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hBits (x : ℚ) (hx : x ∈ l) : (encRat x).length ≤ E + C := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (length_encRat_mul_le _ _).trans (by have := hCL (a.linear i) (hL i); have := hy i; omega)
  have hsum : (l.map fun x => (encRat x).length).sum ≤ m * (E + C) := by
    calc
      _ ≤ (l.map fun _ => E + C).sum := List.sum_le_sum hBits
      _ = _ := by simp [hlen]
  have hs := length_encRat_sum_le l
  have ha := length_encRat_add_le a.constant l.sum
  have hc := hCL a.constant hC
  change (encRat (a.constant + l.sum)).length ≤ 3 * (C + 3 * (m * (E + C) + 1) + 3)
  omega

theorem blockReadback_coordinate_bits (p : BlockSolverParams) (y : Fin p.moments → ℚ) (E : ℕ)
    (hy : ∀ i, (encRat (y i)).length ≤ E) :
    (∀ i, (encRat ((blockReadback p y).weight i)).length ≤ affineMomentReadbackBitBound p.moments E) ∧
    (∀ i j, (encRat ((blockReadback p y).numerator i j)).length ≤ affineMomentReadbackBitBound p.moments E) := by
  have hsingle (l : List ℕ) : (encRat (evalAffineScalar (rawAffine p.layout.size p.degree [(l, 1)]) y)).length ≤
      affineMomentReadbackBitBound p.moments E :=
    blockAffineReadback_length y hy _ (rawCoeff_single_unit _ _ _) (fun _ => rawCoeff_single_unit _ _ _)
  constructor
  · intro i
    exact hsingle _
  · intro i j
    change (encRat (evalAffineScalar (rawAffine _ _ (RawCertificate.mul _ _ _)) y)).length ≤ _
    simpa only [RawCertificate.mul, RawCertificate.indeterminate, SoS.Solver.Coords.mulRaw,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, mul_one] using
      hsingle (SoS.Solver.Poly.addE p.layout.size
        ((List.range p.layout.size).map (fun k => if k = i.val then 1 else 0))
        ((List.range p.layout.size).map (fun k => if k = p.layout.mean j.val then 1 else 0)))

/-- The successful decoder reads both coordinate arrays from the same bounded
affine request at its executable bisection endpoint. -/
theorem blockMoments_bits_of_request_bound {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ∃ K D : ℕ, ∀ (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (delta : ℚ)
      (M : BlockMoments p.layout.records p.layout.dimension), solveBlockMoments solve p X delta = some M →
      let req := blockAffineRequest p.momentRadius (blockSearchTolerance p delta)
        (blockSolverRows p X (blockSearchThreshold solve p X delta) (blockSearchSlack delta))
      let E := affineMomentReadbackBitBound p.moments (K * ((encBlockAffineRequest req).length + 1) ^ D)
      (∀ i, (encRat (M.weight i)).length ≤ E) ∧ (∀ i j, (encRat (M.numerator i j)).length ≤ E) := by
  obtain ⟨K, D, hKV⟩ := affineMomentBits_of_verifiedSolver hC hsolver
  refine ⟨K, D, ?_⟩
  intro p X delta M hM req E
  obtain ⟨y, _, _, hy, rfl⟩ := solveBlockMoments_extract p X delta hM
  exact blockReadback_coordinate_bits p y _ (hKV _ _ _ y hy)

def blockCandidateCoordinateBound (q E : ℕ) (τ : ℚ) : ℕ :=
  max (encRat (0 : ℚ)).length
    (3 * E + 6 * (3 * (q * (3 * E) + 1) + 3 + 3 * (encRat (1 : ℚ)).length + 2 * (encRat τ).length) + 16)

private theorem drawFromCandidateTable_zero_or_mem {q : ℕ} (width : ℕ) (table : List (ℚ × QPoint q)) (bits : List Bool) :
    drawFromCandidateTable width table bits = 0 ∨
      ∃ a ∈ table, drawFromCandidateTable width table bits = a.2 := by
  cases table with
  | nil => exact Or.inl rfl
  | cons first rest =>
    right
    cases he : finiteCategorical width first.1 (fun i : Fin rest.length => rest[i.val].1) bits with
    | none => exact ⟨first, List.mem_cons_self, by simp [drawFromCandidateTable, he]⟩
    | some i =>
      exact ⟨rest[i.val], List.mem_cons_of_mem _ (List.getElem_mem i.isLt), by simp [drawFromCandidateTable, he]⟩

/-- The readout, categorical table and projection preserve the explicit bit bound
for every released coordinate, including empty and infeasible runs. -/
theorem blockReadout_coordinate_bound {m q E : ℕ} (M : Option (BlockMoments m q)) (threshold R τ : ℚ)
    (S width : ℕ) (tape : List Bool)
    (h : ∀ A, M = some A → (∀ i, (encRat (A.weight i)).length ≤ E) ∧
      (∀ i j, (encRat (A.numerator i j)).length ≤ E)) :
    ∀ y ∈ blockReadout M threshold R τ S width tape, ∀ x ∈ y, (encRat x).length ≤ blockCandidateCoordinateBound q E τ := by
  intro y hy x hx
  obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp hy
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  let table := (M.map (fun moments => blockCandidateTable moments threshold R τ)).getD []
  let bits := (tape.drop (slot.val * width)).take width
  change (encRat (drawFromCandidateTable width table bits j)).length ≤ _
  obtain hzero | ⟨a, ha, he⟩ := drawFromCandidateTable_zero_or_mem width table bits
  · rw [hzero]
    exact le_max_left _ _
  · cases hM : M with
    | none => simp [table, hM] at ha
    | some A =>
      obtain ⟨hw, hn⟩ := h A hM
      simp only [table, hM, Option.map_some, Option.getD_some] at ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rw [he]
      have hc (j : Fin q) : (encRat (A.numerator i j / A.weight i)).length ≤ 3 * E :=
        (length_encRat_div_le _ _).trans (by have := hw i; have := hn i j; omega)
      exact (rationalRadialProjection_length_le R τ _ hc j).trans (le_max_right _ _)

theorem runBlockDecoder_coordinate_bound {solve : SoS.Solver.Input → SoS.Solver.Output}
    (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (threshold R τ : ℚ) (S width E : ℕ) (tape : List Bool)
    (h : ∀ A, solveBlockMoments solve p X (threshold ^ 2) = some A →
      (∀ i, (encRat (A.weight i)).length ≤ E) ∧ (∀ i j, (encRat (A.numerator i j)).length ≤ E)) :
    ∀ y ∈ runBlockDecoder solve p X threshold R τ S width tape, ∀ x ∈ y,
      (encRat x).length ≤ blockCandidateCoordinateBound p.layout.dimension E τ :=
  blockReadout_coordinate_bound _ threshold R τ S width tape h

end ListDecoding
