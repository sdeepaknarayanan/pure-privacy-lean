module

public import ListDecoding.FinitePreciseAccuracy
public import ListDecoding.AggregationBudget
public import ListDecoding.ProjectionRuntime
public import ListDecoding.ScoreResourceBounds
public import ListDecoding.FiniteStagesRuntime

/-! The full encoded DensestBall request and its public coin budget. -/

@[expose] public section

open Turing.MultiTapeTM
open scoped Matrix

namespace ListDecoding

theorem encRat_div_length_le (x y : ℚ) :
    (encRat (x / y)).length ≤ 3 * ((encRat x).length + (encRat y).length) + 3 := by
  exact (length_encRat_div_le x y).trans (by omega)

set_option maxHeartbeats 800000 in
theorem densestInput_length_eq_header_add (p : AggregationParameters) (Y : Output) :
    (Cited.encDensestBallInput (p.densestInput Y)).length =
      (Cited.encDensestBallInput (p.densestInput [])).length + (encOutput (Y.map (List.map (· / p.bound)))).length := by
  let y := Y.map (List.map (· / p.bound))
  let encRow := SoS.Solver.Encoding.encList SoS.Solver.Encoding.encRat
  have hs : (Multiset.sort (y : Multiset (List ℚ))).Perm y := Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  have hl : (encOutput (Multiset.sort (y : Multiset (List ℚ)))).length = (encOutput y).length := by
    change (encList encRow (Multiset.sort (y : Multiset (List ℚ)))).length = (encList encRow y).length
    rw [length_encList, length_encList]
    exact (hs.map _).sum_eq
  unfold Cited.encDensestBallInput AggregationParameters.densestInput
  dsimp only
  change (encPair _ (encPair _ (encPair _ (encPair _ (encList encRow))))
      (p.dimension, p.radius / p.bound, p.ε / (4 * (p.candidatesPerBlock : ℚ) ^ 2), p.β / (2 * (p.candidatesPerBlock : ℚ)),
        Multiset.sort (y : Multiset (List ℚ)))).length =
    (encPair _ (encPair _ (encPair _ (encPair _ (encList encRow))))
      (p.dimension, p.radius / p.bound, p.ε / (4 * (p.candidatesPerBlock : ℚ) ^ 2), p.β / (2 * (p.candidatesPerBlock : ℚ)),
        Multiset.sort (0 : Multiset (List ℚ)))).length +
      (encOutput y).length
  have hl' : (encList encRow (Multiset.sort (y : Multiset (List ℚ)))).length = (encOutput y).length := hl
  simp only [length_encPair, hl', Multiset.sort_zero]
  have he : (encList encRow []).length = 0 := rfl
  omega

set_option maxHeartbeats 800000 in
theorem densestInputHeader_length_eq (p : AggregationParameters) :
    let a := p.densestInput []
    (Cited.encDensestBallInput a).length = 2 * ((encNat a.dimension).length + (encRat a.radius).length +
      (encRat a.epsilon).length + (encRat a.beta).length) + 4 := by
  intro a
  have hempty : a.points = 0 := rfl
  unfold Cited.encDensestBallInput
  dsimp only
  change (encPair _ (encPair _ (encPair _ (encPair _ (encList (SoS.Solver.Encoding.encList SoS.Solver.Encoding.encRat)))))
      (a.dimension, a.radius, a.epsilon, a.beta, a.points.sort)).length = _
  rw [hempty, Multiset.sort_zero]
  simp only [length_encPair]
  change 2 * (encNat a.dimension).length + 1 + (2 * (encRat a.radius).length + 1 +
    (2 * (encRat a.epsilon).length + 1 + (2 * (encRat a.beta).length + 1 + 0))) = _
  omega

set_option maxHeartbeats 800000 in
theorem preciseInput_ratFieldBits {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) :
    let ell := (encInput (mkInput p T X)).length
    (encRat p.α).length ≤ ell ∧ (encRat p.ε).length ≤ ell ∧ (encRat p.β).length ≤ ell ∧ (encRat p.R).length ≤ ell ∧
      (encOutput (List.ofFn (fun i => List.ofFn (X i)))).length ≤ ell := by
  intro ell
  change _ ≤ (encInput (mkInput p T X)).length ∧ _ ≤ (encInput (mkInput p T X)).length ∧
    _ ≤ (encInput (mkInput p T X)).length ∧ _ ≤ (encInput (mkInput p T X)).length ∧
    _ ≤ (encInput (mkInput p T X)).length
  have h : (encInput (mkInput p T X)).length =
      ((encPair encNat (encPair encBool (encPair encNat (encPair encNat (encPair encRat (encPair encRat
        (encPair encRat (encPair encRat encOutput))))))))
        (d, decide (p.model = .strong), p.t, T, p.α, p.ε, p.β, p.R,
          List.ofFn (fun i => List.ofFn (X i)))).length := rfl
  rw [h]
  simp only [length_encPair]
  omega

theorem densestInput_length_le_of_coordinate_bound (p : AggregationParameters) (Y : Output)
    (q E : ℕ) (hrows : ∀ y ∈ Y, y.length ≤ q) (hcoord : ∀ y ∈ Y, ∀ x ∈ y, (encRat x).length ≤ E) :
    (Cited.encDensestBallInput (p.densestInput Y)).length ≤
      (Cited.encDensestBallInput (p.densestInput [])).length +
        Y.length * (2 * (q * (2 * (3 * (E + (encRat p.bound).length) + 3) + 1)) + 1) := by
  let y := Y.map (List.map (· / p.bound))
  let P := 3 * (E + (encRat p.bound).length) + 3
  have hRow (z : List ℚ) (hz : z ∈ y) : (encList encRat z).length ≤ q * (2 * P + 1) := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    have hRat : ∀ x ∈ w.map (· / p.bound), (encRat x).length ≤ P := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact (encRat_div_length_le v p.bound).trans (by dsimp only [P]; gcongr; exact hcoord w hw v hv)
    refine (length_encList_le encRat _ hRat).trans ?_
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ (hrows w hw)
  rw [densestInput_length_eq_header_add]
  apply Nat.add_le_add_left
  change (encList (encList encRat) y).length ≤ _
  simpa only [y, List.length_map, P] using length_encList_le (encList encRat) y hRow

theorem finiteAggregationSlots_le_n {p : Parameters} {n T : ℕ} (hα : 0 < p.α) (hα₁ : p.α ≤ 1)
    (hShape : BlockShape p n T) : aggregationSlots p.α ≤ 81 * n := by
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast hShape.1
  have h1r : (1 : ℝ) ≤ (p.α : ℝ) * n := by linarith only [hT, hShape.2.2]
  have h1 : (1 : ℚ) ≤ p.α * n := by exact_mod_cast h1r
  have hn : (1 : ℚ) / p.α ≤ n := (div_le_iff₀ hα).mpr (by simpa only [mul_comm] using h1)
  have h := twice_aggregationSlots_le hα hα₁
  have hp := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℚ) ≤ 162)
  have hh : (aggregationSlots p.α : ℚ) ≤ 81 * (n : ℚ) := by
    push_cast at h
    rw [mul_one_div] at hp
    linarith only [h, hp]
  exact_mod_cast hh

theorem finiteAggregation_inverseBeta_bound (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hα : 0 < p.α) (hα₁ : p.α ≤ 1) (hβ : 0 < p.β) (hShape : BlockShape p n T) (Y : Output) :
    let f := chooseFiniteParameters c p n d T ell
    (Rat.ceil (1 / (f.aggregation.densestInput Y).beta)).toNat + 1 ≤
      (648 * n + 1) * (⌈(1 : ℚ) / p.β⌉₊ + 1) := by
  intro f
  let S := aggregationSlots p.α
  let V := ⌈(1 : ℚ) / p.β⌉₊
  have hS : 0 < S := aggregationSlots_pos hα
  have hsq : (S : ℚ) ≠ 0 := by dsimp only [S]; exact_mod_cast hS.ne'
  have hBetaEq : 1 / (f.aggregation.densestInput Y).beta = (8 : ℚ) * S * (1 / p.β) := by
    change 1 / (p.β / 4 / (2 * (S : ℚ))) = _
    field_simp
    norm_num
  have hV : (1 : ℚ) / p.β ≤ V := Nat.le_ceil _
  have hceil : (Rat.ceil (1 / (f.aggregation.densestInput Y).beta)).toNat ≤ (8 * S) * V := by
    let q := 1 / (f.aggregation.densestInput Y).beta
    have hq : q.ceil = ⌈q⌉ := Rat.ceil_eq_neg_floor_neg q
    change q.ceil.toNat ≤ _
    rw [hq, Int.ceil_toNat]
    apply Nat.ceil_le.mpr
    change 1 / (f.aggregation.densestInput Y).beta ≤ _
    rw [hBetaEq]
    push_cast
    exact mul_le_mul_of_nonneg_left hV (by positivity)
  have hSV : 8 * S ≤ 648 * n := by
    have h := Nat.mul_le_mul_left 8 (finiteAggregationSlots_le_n hα hα₁ hShape)
    simpa only [← Nat.mul_assoc, show 8 * 81 = 648 by decide] using h
  calc
    _ ≤ 8 * S * V + 1 := Nat.add_le_add_right hceil 1
    _ ≤ (648 * n) * V + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hSV) _
    _ ≤ (648 * n + 1) * (V + 1) := by nlinarith only [Nat.zero_le (648 * n), Nat.zero_le V]

private theorem decodeSlices_length_and_mem (solve : SoS.Solver.Input → SoS.Solver.Output)
    (f : FiniteStageParameters) (tape : List Bool) (read : ℕ → List ℚ) (slices : List (List ℕ)) (start : ℕ) :
    let Y := decodeSlices (finiteBlockDecoder solve f tape) read start slices
    Y.length = slices.length * f.aggregation.candidatesPerBlock ∧
      ∀ y ∈ Y, ∃ (i : ℕ) (rows : List ℕ), rows ∈ slices ∧
        y ∈ finiteBlockDecoder solve f tape i (rows.map read) := by
  intro Y
  induction slices generalizing start with
  | nil => simp [Y, decodeSlices]
  | cons x xs ih =>
    obtain ⟨hLen, hMem⟩ := ih (start + 1)
    change (finiteBlockDecoder solve f tape start (x.map read) ++
      decodeSlices (finiteBlockDecoder solve f tape) read (start + 1) xs).length = _ ∧ _
    constructor
    · rw [List.length_append, finiteBlockDecoder_length, hLen, List.length_cons, Nat.succ_mul, Nat.add_comm]
    · intro y hy
      change y ∈ finiteBlockDecoder solve f tape start (x.map read) ++
        decodeSlices (finiteBlockDecoder solve f tape) read (start + 1) xs at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨start, x, List.mem_cons_self, hy⟩
      · obtain ⟨i, s, hs, hy⟩ := hMem y hy
        exact ⟨i, s, List.mem_cons_of_mem _ hs, hy⟩

/-- A header cap and a coordinate bit cap give a concrete padding requirement on the
entire unpruned table and on every adaptive sublist, for all valid block shapes. -/
theorem finiteTailPadding_of_coordinate_bound (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hp : p.Valid n d 1) (hShape : BlockShape p n T)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (K D : ℕ)
    (U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ) (data : Output)
    (E : ℕ)
    (hCoord : let f := chooseFiniteParameters c p n d T ell
      let read := fun i => List.ofFn (clipPoint f.Rbar (U.transpose *ᵥ listPoint d (data.getD i [])))
      ∀ dt pt i rows, rows ∈ partitionSlices T (n / T) (randomKeyOrder n (partitionKeyWidth n p.β) pt) →
        ∀ z ∈ finiteBlockDecoder solve f dt i (rows.map read), ∀ x ∈ z, (encRat x).length ≤ E)
    (hWidth : let f := chooseFiniteParameters c p n d T ell
      let A := (Cited.encDensestBallInput (f.aggregation.densestInput [])).length
      let P := 3 * (E + (encRat f.aggregation.bound).length) + 3
      K * (A + (81 * n ^ 2) * (2 * (d * (2 * P + 1)) + 1) + d + 1) ^ D *
        ((648 * n + 1) * (⌈(1 : ℚ) / p.β⌉₊ + 1)) ^ D ≤ f.aggregationWidth) :
    FiniteTailPadding solve (Cited.densestBallBudget K D) (chooseFiniteParameters c p n d T ell) U n T p.β data := by
  let f := chooseFiniteParameters c p n d T ell
  let A := (Cited.encDensestBallInput (f.aggregation.densestInput [])).length
  let P := 3 * (E + (encRat f.aggregation.bound).length) + 3
  have hα := hp.2.2.2.2.1
  have hα₁ := hp.2.2.2.2.2.1
  have hβ := hp.2.2.2.2.2.2.2.2.1
  have hR := hp.2.2.2.2.2.2.2.2.2.2.1
  have hbound : 0 ≤ f.aggregation.bound := (by norm_num : (0 : ℚ) ≤ 1).trans hR
  have hτ : 0 < f.radialAccuracy := by change (0 : ℚ) < (2 : ℚ) ^ (-((n + 20 : ℕ) : ℤ)); positivity
  have hSlots : f.aggregation.candidatesPerBlock ≤ 81 * n := finiteAggregationSlots_le_n hα hα₁ hShape
  have hT : T ≤ n := Nat.le_of_dvd hp.1 hShape.2.1
  intro dt pt Z
  let read := fun i => List.ofFn (clipPoint f.Rbar (U.transpose *ᵥ listPoint d (data.getD i [])))
  let slices := partitionSlices T (n / T) (randomKeyOrder n (partitionKeyWidth n p.β) pt)
  let Y := decodeSlices (finiteBlockDecoder solve f dt) read 0 slices
  change Z.Sublist Y → Cited.densestBallBudget K D (f.aggregation.densestInput Z) ≤ f.aggregationWidth
  intro hZY
  refine (densestBallBudget_le_of_sublist f.aggregation K D hZY).trans ?_
  obtain ⟨hLen, hMem⟩ := decodeSlices_length_and_mem solve f dt read slices 0
  have hLenY : Y.length ≤ 81 * n ^ 2 := by
    change Y.length = slices.length * f.aggregation.candidatesPerBlock at hLen
    rw [hLen, partitionSlices_length]
    calc
      _ ≤ n * (81 * n) := Nat.mul_le_mul hT hSlots
      _ = _ := by ring
  have hRows : ∀ y ∈ Y, y.length ≤ d := by
    intro y hy
    obtain ⟨i, rows, _, hw⟩ := hMem y hy
    obtain ⟨q, rfl, _⟩ := finiteBlockDecoder_candidate solve f dt i (rows.map read) hbound hτ y hw
    exact List.length_ofFn.trans_le (min_le_right _ _)
  have hCoordY : ∀ y ∈ Y, ∀ x ∈ y, (encRat x).length ≤ E := by
    intro y hy
    obtain ⟨i, rows, hRows, hy⟩ := hMem y hy
    exact hCoord dt pt i rows hRows y hy
  have hReq : (Cited.encDensestBallInput (f.aggregation.densestInput Y)).length ≤
      A + (81 * n ^ 2) * (2 * (d * (2 * P + 1)) + 1) :=
    (densestInput_length_le_of_coordinate_bound f.aggregation Y d E hRows hCoordY).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLenY) _)
  have hd : (f.aggregation.densestInput Y).dimension ≤ d := min_le_right _ _
  have hβinv := finiteAggregation_inverseBeta_bound c p n d T ell hα hα₁ hβ hShape Y
  exact (show Cited.densestBallBudget K D (f.aggregation.densestInput Y) ≤
      K * (A + (81 * n ^ 2) * (2 * (d * (2 * P + 1)) + 1) + d + 1) ^ D *
        ((648 * n + 1) * (⌈(1 : ℚ) / p.β⌉₊ + 1)) ^ D by
    unfold Cited.densestBallBudget
    gcongr).trans hWidth

/-- The verified projection supplies a polynomial bit bound for every clipped
record from a cap on the encoded columns and on the input records. -/
theorem clippedRecordBits_of_frame_bound :
    ∃ K D : ℕ, ∀ {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℚ) (Rbar : ℚ)
      (row : List ℚ) (Umax Rmax Xmax : ℕ),
      (encOutput (projectionColumns U)).length ≤ Umax → (encRat Rbar).length ≤ Rmax →
      (encList encRat row).length ≤ Xmax →
      (encList encRat (List.ofFn (clipPoint Rbar (Uᵀ *ᵥ listPoint d row)))).length ≤
        K * (2 * d + 2 * Rmax + 2 * Umax + Xmax + 6) ^ D := by
  obtain ⟨K, D, hBound⟩ := projectedRecord_polyTime.polyBounded_length.exists_le
  refine ⟨K, D, ?_⟩
  intro d q U Rbar row Umax Rmax Xmax hU hR hX
  have h := hBound (d, Rbar, projectionColumns U, row)
  change (encList encRat (projectedRecord d Rbar (projectionColumns U) row)).length ≤
    K * ((encRecordProjectionInput (d, Rbar, projectionColumns U, row)).length + 1) ^ D at h
  have hp : projectedRecord d Rbar (projectionColumns U) row =
      List.ofFn (clipPoint Rbar (Uᵀ *ᵥ listPoint d row)) := projectedRecord_eq U Rbar row
  rw [hp] at h
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  simp only [encRecordProjectionInput, length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- Polynomial absorption for the component counts and request coding overhead. -/
theorem aggregationPadding_formula_le {K D H E R n d M V : ℕ}
    (hM : 1 ≤ M) (hH : H ≤ M) (hE : E ≤ M) (hR : R ≤ M) (hn : n ≤ M) (hd : d ≤ M) :
    K * (H + (81 * n ^ 2) * (2 * (d * (2 * (3 * (E + R) + 3) + 1)) + 1) + d + 1) ^ D *
      ((648 * n + 1) * V) ^ D ≤ (K * (3200 * 650) ^ D) * M ^ (5 * D) * V ^ D := by
  have hP : 3 * (E + R) + 3 ≤ 9 * M := by omega
  have hPoint : 2 * (d * (2 * (3 * (E + R) + 3) + 1)) + 1 ≤ 39 * M ^ 2 := by
    have h : 2 * (3 * (E + R) + 3) + 1 ≤ 19 * M := by omega
    have hmul := Nat.mul_le_mul hd h
    have hs : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 2 * (M * (19 * M)) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmul) _
      _ = 38 * M ^ 2 + 1 := by ring
      _ ≤ _ := by omega
  have hTable : (81 * n ^ 2) * (2 * (d * (2 * (3 * (E + R) + 3) + 1)) + 1) ≤ 3159 * M ^ 4 := by
    calc
      _ ≤ (81 * M ^ 2) * (39 * M ^ 2) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)) hPoint
      _ = _ := by ring
  have hm4 : M ≤ M ^ 4 := le_self_pow₀ hM (by decide)
  have hWord : H + (81 * n ^ 2) * (2 * (d * (2 * (3 * (E + R) + 3) + 1)) + 1) + d + 1 ≤ 3200 * M ^ 4 := by
    omega
  have hInv : (648 * n + 1) * V ≤ (650 * M) * V :=
    Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ K * (3200 * M ^ 4) ^ D * (650 * M * V) ^ D := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow (650 * M), mul_pow 650, mul_pow 3200, ← pow_mul,
        show 5 * D = 4 * D + D by omega, pow_add]
      ring

end ListDecoding
