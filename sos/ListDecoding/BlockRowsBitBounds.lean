module

public import ListDecoding.BlockCandidateBits
public import ListDecoding.CertificateRawMoment

/-! Bounds on the exact expanded polynomials and dense rows passed to the block solver. -/

@[expose] public section

open Turing.MultiTapeTM SoS.Solver

namespace ListDecoding

open RawCertificate

structure RawWordBound (g : RawPoly) (count coeff : ℕ) : Prop where
  length_le : g.length ≤ count
  coeff_le : ∀ x ∈ g, (encRat x.2).length ≤ coeff

private theorem rawWord_mono {g : RawPoly} {n L n' L' : ℕ} (h : RawWordBound g n L)
    (hn : n ≤ n') (hL : L ≤ L') : RawWordBound g n' L' :=
  ⟨h.length_le.trans hn, fun x hx => (h.coeff_le x hx).trans hL⟩

private theorem rawWord_constant (n : ℕ) (c : ℚ) : RawWordBound (RawCertificate.constant n c) 1 (encRat c).length := by
  refine ⟨rfl.le, ?_⟩
  intro x hx
  simp only [RawCertificate.constant, List.mem_singleton] at hx
  subst x
  exact le_rfl

private theorem rawWord_indeterminate (n i : ℕ) : RawWordBound (RawCertificate.indeterminate n i) 1 (encRat (1 : ℚ)).length := by
  refine ⟨rfl.le, ?_⟩
  intro x hx
  simp only [RawCertificate.indeterminate, List.mem_singleton] at hx
  subst x
  exact le_rfl

private theorem rawWord_flatMap {A : Type} (xs : List A) (f : A → RawPoly) {U L : ℕ}
    (h : ∀ x ∈ xs, RawWordBound (f x) U L) : RawWordBound (xs.flatMap f) (xs.length * U) L := by
  refine ⟨?_, ?_⟩
  · rw [List.length_flatMap]
    calc
      _ ≤ (xs.map fun _ => U).sum := List.sum_le_sum (fun x hx => (h x hx).length_le)
      _ = _ := by simp
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    exact (h x hx).coeff_le y hy

private theorem rawWord_scale (c : ℚ) {g : RawPoly} {N B : ℕ} (h : RawWordBound g N B) :
    RawWordBound (RawCertificate.scale c g) N ((encRat c).length + B) := by
  refine ⟨by simpa only [RawCertificate.scale, List.length_map] using h.length_le, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (length_encRat_mul_le c y.2).trans (Nat.add_le_add_left (h.coeff_le y hy) _)

private theorem rawWord_append {g h : RawPoly} {N M B C : ℕ} (hg : RawWordBound g N B)
    (hh : RawWordBound h M C) : RawWordBound (g ++ h) (N + M) (max B C) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add hg.length_le hh.length_le, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (hg.coeff_le x hx).trans (le_max_left _ _)
  · exact (hh.coeff_le x hx).trans (le_max_right _ _)

private theorem rawWord_sub {g h : RawPoly} {N M B C : ℕ} (hg : RawWordBound g N B)
    (hh : RawWordBound h M C) : RawWordBound (RawCertificate.sub g h) (N + M) (max B ((encRat (-1 : ℚ)).length + C)) :=
  rawWord_append hg (rawWord_scale (-1) hh)

private theorem rawWord_mul (n : ℕ) {g h : RawPoly} {N M B C : ℕ} (hg : RawWordBound g N B)
    (hh : RawWordBound h M C) : RawWordBound (RawCertificate.mul n g h) (N * M) (B + C) := by
  change RawWordBound (g.flatMap fun s => h.map fun t => (SoS.Solver.Poly.addE n s.1 t.1, s.2 * t.2)) _ _
  refine rawWord_mono (rawWord_flatMap g _ (fun s hs => ?_)) (Nat.mul_le_mul_right _ hg.length_le) le_rfl
  refine ⟨by simpa only [List.length_map] using hh.length_le, ?_⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact (length_encRat_mul_le s.2 t.2).trans (Nat.add_le_add (hg.coeff_le s hs) (hh.coeff_le t ht))

private theorem rawWord_pow (n : ℕ) {g : RawPoly} {N B : ℕ} (h : RawWordBound g N B) (k : ℕ) :
    RawWordBound (RawCertificate.pow n g k) (N ^ k) (k * B + (encRat (1 : ℚ)).length) := by
  induction k with
  | zero => simpa only [RawCertificate.pow, pow_zero, Nat.zero_mul, Nat.zero_add] using rawWord_constant n 1
  | succ k ih =>
    rw [RawCertificate.pow, pow_succ', Nat.succ_mul]
    convert rawWord_mul n h ih using 1
    omega

private theorem rawWord_shift (n : ℕ) (m : List ℕ) {g : RawPoly} {N B : ℕ} (hg : RawWordBound g N B) :
    RawWordBound (SoS.Solver.Poly.shift n m g) N B := by
  refine ⟨by simpa only [SoS.Solver.Poly.shift, List.length_map] using hg.length_le, ?_⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact hg.coeff_le t ht

private theorem rawWord_directionCoefficient (a : Layout) (e : List ℕ) {g : RawPoly} {N B : ℕ} (hg : RawWordBound g N B) :
    RawWordBound (directionCoefficient a e g) N B := by
  refine ⟨(by rw [directionCoefficient, List.length_map]; exact (List.length_filter_le _ _).trans hg.length_le), ?_⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact hg.coeff_le t (List.mem_filter.mp ht).1

private theorem rawWord_coeff (n : ℕ) (m : List ℕ) {g : RawPoly} {N B : ℕ} (hg : RawWordBound g N B) :
    (encRat (SoS.Solver.Poly.coeff n g m)).length ≤ 3 * (N * B + 1) + 3 := by
  let xs := g.filter fun t => SoS.Solver.Poly.expo n t.1 = m
  let values := xs.map Prod.snd
  have hn : xs.length ≤ N := (List.length_filter_le _ _).trans hg.length_le
  have hs : (values.map fun x => (encRat x).length).sum ≤ N * B := by
    rw [List.map_map]
    calc
      _ ≤ (xs.map fun _ => B).sum := List.sum_le_sum (fun x hx => hg.coeff_le x (List.mem_filter.mp hx).1)
      _ = xs.length * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hn
  exact (length_encRat_sum_le values).trans (by omega)

private theorem rawWord_unit {H : ℕ} (h : (encRat (1 : ℚ)).length ≤ H) (n i : ℕ) :
    RawWordBound (indeterminate n i) 1 H := rawWord_mono (rawWord_indeterminate n i) le_rfl h

private theorem rawWord_squared_variables {H : ℕ} (n N : ℕ) (index : ℕ → ℕ)
    (h : (encRat (1 : ℚ)).length ≤ H) :
    RawWordBound ((List.range N).flatMap fun j => RawCertificate.pow n (indeterminate n (index j)) 2) N (3 * H) := by
  have hs (j) : RawWordBound (RawCertificate.pow n (indeterminate n (index j)) 2) 1 (3 * H) :=
    rawWord_mono (rawWord_pow n (rawWord_unit h n (index j)) 2) (by decide) (by omega)
  simpa only [List.length_range, Nat.mul_one] using rawWord_flatMap (List.range N) _ (fun j _ => hs j)

private theorem blockDirection_rawWordBound (a : Layout) (X : ℕ → ℕ → ℚ) (i H : ℕ)
    (h1 : (encRat (1 : ℚ)).length ≤ H) (hNeg : (encRat (-1 : ℚ)).length ≤ H)
    (hX : ∀ j < a.dimension, (encRat (X i j)).length ≤ H) :
    RawWordBound (blockDirectionAt a X i) (2 * a.dimension) (3 * H) := by
  unfold blockDirectionAt
  refine rawWord_mono (rawWord_flatMap (List.range a.dimension) _ (U := 2) (L := 3 * H) (fun j hj => ?_))
    (by simp only [List.length_range]; omega) le_rfl
  have hc := rawWord_mono (rawWord_constant a.extendedSize (X i j)) le_rfl (hX j (List.mem_range.mp hj))
  have hi := rawWord_unit h1 a.extendedSize (a.mean j)
  have hdir := rawWord_mono (rawWord_sub hc hi) le_rfl (max_le (by omega) (by omega) : max H _ ≤ 2 * H)
  exact rawWord_mono (rawWord_mul _ hdir (rawWord_unit h1 _ (a.size + j))) (by decide) (by omega)

private theorem blockGram_rawWordBound (a : Layout) {H : ℕ} (h1 : (encRat (1 : ℚ)).length ≤ H) :
    RawWordBound (gramPolynomial a) (a.directionBasis.length ^ 3) (2 * H) := by
  let B := a.directionBasis.length
  let I := List.range B
  let f i j u := SoS.Solver.Poly.shift a.extendedSize
    (List.replicate a.size 0 ++ SoS.Solver.Poly.addE a.dimension (a.directionBasis.getD i []) (a.directionBasis.getD j []))
      (RawCertificate.mul a.extendedSize (indeterminate a.extendedSize (a.gram i u))
        (indeterminate a.extendedSize (a.gram j u)))
  have hf i j u : RawWordBound (f i j u) 1 (2 * H) :=
    rawWord_mono (rawWord_shift _ _ (rawWord_mul _ (rawWord_unit h1 _ _) (rawWord_unit h1 _ _))) (by decide) (by omega)
  have h := rawWord_flatMap I _ (fun i _ => rawWord_flatMap I _
    (fun j _ => rawWord_flatMap I _ (fun u _ => hf i j u)))
  change RawWordBound (I.flatMap fun i => I.flatMap fun j => I.flatMap (f i j)) (I.length * (I.length * (I.length * 1))) (2 * H) at h
  change RawWordBound (I.flatMap fun i => I.flatMap fun j => I.flatMap (f i j)) (B ^ 3) (2 * H)
  convert h using 1
  simp only [I, List.length_range]
  ring

def blockMomentRawTermBound (a : Layout) : ℕ :=
  a.dimension ^ (a.order / 2) + a.records * (2 * a.dimension) ^ a.order + a.directionBasis.length ^ 3

theorem blockMomentRows_rawWordBound (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (H : ℕ)
    (h1 : (encRat (1 : ℚ)).length ≤ H) (hNeg : (encRat (-1 : ℚ)).length ≤ H)
    (hIn : (encRat (p.inliers : ℚ)).length ≤ H) (hMoment : (encRat p.momentUpper).length ≤ H)
    (hGram : (encRat p.momentGramScale).length ≤ H)
    (hX : ∀ i < p.layout.records, ∀ j < p.layout.dimension, (encRat (X i j)).length ≤ H)
    (g : RawPoly) (hg : g ∈ blockMomentEquationsRaw p.layout p.inliers p.momentUpper p.momentGramScale X) :
    RawWordBound g (blockMomentRawTermBound p.layout) ((5 * p.layout.order + 10) * H) := by
  let a := p.layout
  let q := a.dimension
  let t := a.order
  let moments := (List.range a.records).flatMap fun i =>
    RawCertificate.mul a.extendedSize (indeterminate a.extendedSize i)
      (RawCertificate.pow a.extendedSize (blockDirectionAt a X i) t)
  have hMomentList : RawWordBound moments (a.records * (2 * q) ^ t) ((3 * t + 2) * H) := by
    have hTerm (i : ℕ) (hi : i < a.records) : RawWordBound
        (RawCertificate.mul a.extendedSize (indeterminate a.extendedSize i)
          (RawCertificate.pow a.extendedSize (blockDirectionAt a X i) t)) ((2 * q) ^ t) ((3 * t + 2) * H) := by
      have hBase := blockDirection_rawWordBound a X i H h1 hNeg (hX i hi)
      refine rawWord_mono (rawWord_mul _ (rawWord_unit h1 _ _) (rawWord_pow _ hBase t)) (by simp [q]) ?_
      rw [show (3 * t + 2) * H = t * (3 * H) + H + H by ring]
      omega
    simpa only [moments, List.length_range] using
      rawWord_flatMap (List.range a.records) _ (fun i hi => hTerm i (List.mem_range.mp hi))
  have hNorm : RawWordBound (directionNormPower a) (q ^ (t / 2)) ((3 * t + 1) * H) := by
    unfold directionNormPower
    have hBase := rawWord_squared_variables a.extendedSize q (fun j => a.size + j) h1
    refine rawWord_mono (rawWord_pow _ hBase (t / 2)) le_rfl ?_
    rw [show (3 * t + 1) * H = t * (3 * H) + H by ring]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)) h1
  have hInv : (encRat (1 / (p.inliers : ℚ))).length ≤ 3 * H :=
    (length_encRat_div_le _ _).trans (by omega)
  let residual := RawCertificate.sub
    (RawCertificate.sub (RawCertificate.scale p.momentUpper (directionNormPower a))
      (RawCertificate.scale (1 / (p.inliers : ℚ)) moments))
    (RawCertificate.scale p.momentGramScale (gramPolynomial a))
  have hResidual : RawWordBound residual (blockMomentRawTermBound a) ((5 * t + 10) * H) := by
    refine rawWord_mono
      (rawWord_sub (rawWord_sub (rawWord_scale _ hNorm) (rawWord_scale _ hMomentList))
        (rawWord_scale _ (blockGram_rawWordBound a h1))) le_rfl ?_
    apply max_le _ (by nlinarith only [hNeg, hGram, Nat.zero_le (t * H)])
    apply max_le <;> nlinarith only [hMoment, hNeg, hInv, Nat.zero_le (t * H)]
  change g ∈ (homogeneousExponents a.dimension a.order).map (fun e => directionCoefficient a e residual) at hg
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
  exact rawWord_directionCoefficient a e hResidual

def blockFixedRawTermBound (a : Layout) : ℕ :=
  (a.size + 1) * (a.directionBasis.length ^ 2 + 1) + a.records + 2 + blockMomentRawTermBound a

theorem blockFixedRows_rawWordBound (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (H : ℕ)
    (h1 : (encRat (1 : ℚ)).length ≤ H) (hNeg : (encRat (-1 : ℚ)).length ≤ H)
    (hIn : (encRat (p.inliers : ℚ)).length ≤ H) (hMoment : (encRat p.momentUpper).length ≤ H)
    (hGram : (encRat p.momentGramScale).length ≤ H)
    (hBall : (encRat ((p.layout.records : ℚ) + p.Rbar ^ 2 + 1)).length ≤ H)
    (hX : ∀ i < p.layout.records, ∀ j < p.layout.dimension, (encRat (X i j)).length ≤ H)
    (g : RawPoly) (hg : g ∈ blockFixedPolynomials p X) :
    RawWordBound g (blockFixedRawTermBound p.layout) ((5 * p.layout.order + 11) * H) := by
  let a := p.layout
  let W := blockFixedRawTermBound a
  let E := (5 * a.order + 10) * H
  have hE : 8 * H ≤ E := by
    dsimp only [E]
    calc
      _ ≤ 10 * H := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hBallP : RawWordBound (blockSolverBall p) (a.size + 1) (4 * H) := by
    refine rawWord_mono
      (rawWord_sub (rawWord_mono (rawWord_constant a.size _) le_rfl hBall)
        (rawWord_squared_variables a.size a.size id h1)) (by omega) ?_
    exact max_le (by omega) (by omega)
  have hGramP : RawWordBound (gramRadius a) (a.directionBasis.length ^ 2 + 1) (4 * H) := by
    refine rawWord_mono
      (rawWord_sub (rawWord_mono (rawWord_constant a.size 1) le_rfl h1)
        (rawWord_squared_variables a.size (a.directionBasis.length ^ 2) (fun j => a.gramStart + j) h1))
      (by omega) ?_
    exact max_le (by omega) (by omega)
  have hProduct : RawWordBound (RawCertificate.mul a.size (blockSolverBall p) (gramRadius a))
      ((a.size + 1) * (a.directionBasis.length ^ 2 + 1)) (8 * H) :=
    rawWord_mono (rawWord_mul _ hBallP hGramP) le_rfl (by omega)
  have hWprod : (a.size + 1) * (a.directionBasis.length ^ 2 + 1) ≤ W := by dsimp only [W, blockFixedRawTermBound]; omega
  have hWBall : a.size + 1 ≤ W :=
    (le_mul_of_one_le_right (Nat.zero_le _) (Nat.succ_le_succ (Nat.zero_le _))).trans hWprod
  have hWGram : a.directionBasis.length ^ 2 + 1 ≤ W :=
    (le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_le_succ (Nat.zero_le _))).trans hWprod
  have hWrec : a.records + 2 ≤ W := by dsimp only [W, blockFixedRawTermBound]; omega
  have hEq (v : RawPoly) (hv : v ∈ blockEqualities p X) : RawWordBound v W E := by
    rw [blockEqualities, List.mem_cons, List.mem_append, List.mem_append] at hv
    rcases hv with rfl | (hBool | hMean) | hM
    · have hsum := rawWord_flatMap (List.range a.records) (indeterminate a.size) (fun i _ => rawWord_unit h1 _ i)
      simp only [List.length_range, Nat.mul_one] at hsum
      unfold blockCardinalRow weightSum
      refine rawWord_mono (rawWord_sub hsum (rawWord_mono (rawWord_constant a.size _) le_rfl hIn))
        ((by omega : a.records + 1 ≤ a.records + 2).trans hWrec) ?_
      exact (max_le (by omega) (by omega : _ ≤ 8 * H)).trans hE
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hBool
      have hi := rawWord_unit h1 a.size i
      have hs := rawWord_pow a.size hi 2
      refine rawWord_mono (rawWord_sub hs hi) ?_ ?_
      · exact (by omega : (1 : ℕ) ^ 2 + 1 ≤ a.records + 2).trans hWrec
      · exact (max_le (by omega) (by omega : _ ≤ 8 * H)).trans hE
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hMean
      have hj' : j < a.dimension := List.mem_range.mp hj
      have hTerm (i : ℕ) (hi : i ∈ List.range a.records) :
          RawWordBound (RawCertificate.scale (X i j) (indeterminate a.size i)) 1 (2 * H) :=
        rawWord_mono (rawWord_scale _ (rawWord_unit h1 _ _)) le_rfl (by have := hX i (List.mem_range.mp hi) j hj'; omega)
      have hm := rawWord_flatMap (List.range a.records) _ hTerm
      simp only [List.length_range, Nat.mul_one] at hm
      refine rawWord_mono (rawWord_sub hm (rawWord_scale (p.inliers : ℚ) (rawWord_unit h1 _ _)))
        ((by omega : a.records + 1 ≤ a.records + 2).trans hWrec) ?_
      exact (max_le (by omega) (by omega : _ ≤ 8 * H)).trans hE
    · refine rawWord_mono (blockMomentRows_rawWordBound p X H h1 hNeg hIn hMoment hGram hX v hM) ?_ le_rfl
      dsimp only [W, blockFixedRawTermBound, a]
      omega
  have hEB : E + H = (5 * a.order + 11) * H := by dsimp only [E]; ring
  change g ∈ [constant a.size 1, blockSolverBall p, gramRadius a,
    RawCertificate.mul a.size (blockSolverBall p) (gramRadius a)] ++
    (blockEqualities p X).flatMap (fun g => [g, RawCertificate.scale (-1) g]) at hg
  change RawWordBound g W ((5 * a.order + 11) * H)
  rw [← hEB]
  rcases List.mem_append.mp hg with hg | hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact rawWord_mono (rawWord_constant a.size 1) (by omega) (by omega)
    · exact rawWord_mono hBallP hWBall (by omega)
    · exact rawWord_mono hGramP hWGram (by omega)
    · exact rawWord_mono hProduct hWprod (by omega)
  · obtain ⟨u, hu, hgu⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgu
    rcases hgu with rfl | rfl
    · exact rawWord_mono (hEq g hu) le_rfl (by omega)
    · exact rawWord_mono (rawWord_scale (-1) (hEq u hu)) le_rfl (by omega)

def AffineEntryBitBound {n d : ℕ} (A : AffineBlock n d) (B : ℕ) : Prop :=
  (∀ i j, (encRat (A.constant i j)).length ≤ B) ∧
  (∀ t i j, (encRat (A.linear t i j)).length ≤ B)

private theorem arrowBlock_bit_bound {m q B : ℕ} (head body : ℚ) (f : Fin q → AffineScalar m)
    (hhead : (encRat head).length ≤ B) (hbody : (encRat body).length ≤ B) (hzero : (encRat (0 : ℚ)).length ≤ B)
    (hf : ∀ j, (encRat (f j).constant).length ≤ B ∧ ∀ t, (encRat ((f j).linear t)).length ≤ B) :
    AffineEntryBitBound (arrowBlock head body f) B := by
  let entry : Fin (q + 1) → Fin (q + 1) → AffineScalar m :=
    Fin.cases (Fin.cases ⟨head, 0⟩ f) (fun i => Fin.cases (f i) (fun j => ⟨if i = j then body else 0, 0⟩))
  have hg (i j : Fin (q + 1)) : (encRat (entry i j).constant).length ≤ B ∧
      ∀ t, (encRat ((entry i j).linear t)).length ≤ B := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [entry, Fin.cases_zero, Pi.zero_apply] using And.intro hhead (fun _ : Fin m => hzero)
      · simpa only [entry, Fin.cases_zero, Fin.cases_succ] using hf j
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [entry, Fin.cases_zero, Fin.cases_succ] using hf i
      · simp only [entry, Fin.cases_succ, Pi.zero_apply]
        exact ⟨by split <;> assumption, fun _ => hzero⟩
  exact ⟨fun i j => (hg i j).1, fun t i j => (hg i j).2 t⟩

def blockAffineWidthBound (p : BlockSolverParams) : ℕ :=
  (p.layout.size + 1) ^ p.degree + p.layout.records + 3

def blockAffineEntryBound (p : BlockSolverParams) (H : ℕ) : ℕ :=
  3 * (3 * (blockFixedRawTermBound p.layout * ((5 * p.layout.order + 11) * H) + 1) + 3 + H)

private theorem momentDimension_le_power (n D : ℕ) : momentDimension n D ≤ (n + 1) ^ D :=
  (List.length_filter_le _ _).trans (Mono.length_all_le _ _)

private theorem blockFixedRows_number (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) :
    (blockFixedPolynomials p X).length =
      4 + (1 + (p.layout.records + (p.layout.dimension + (homogeneousExponents p.layout.dimension p.layout.order).length))) * 2 := by
  simp [blockFixedPolynomials, List.length_flatMap, blockEqualities, booleanEquations,
    blockMeanEquations, blockMomentEquationsRaw, Function.comp_def, Nat.add_assoc]
  omega

theorem blockSolverRows_number (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (T slack : ℚ) :
    (blockSolverRows p X T slack).length =
      6 + (1 + (p.layout.records + (p.layout.dimension + (homogeneousExponents p.layout.dimension p.layout.order).length))) * 2 := by
  rw [blockSolverRows_eq_cons, blockFixedRows_eq_cons_map, List.length_cons, List.length_cons]
  change ((blockFixedPolynomials p X).map (fun g => blockSolverLocal (n := p.layout.size) p.degree g slack)).length + 1 + 1 = _
  have h := List.length_map (as := blockFixedPolynomials p X)
    (fun g => blockSolverLocal (n := p.layout.size) p.degree g slack)
  rw [blockFixedRows_number] at h
  omega

set_option maxHeartbeats 1200000 in
/-- Every encoded affine row has uniformly bounded dimension and coefficient words,
by the sizes of the raw block polynomials and public scalar words. -/
theorem blockSolverRows_entry_bits (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (T slack : ℚ) (H : ℕ)
    (hScalar : ∀ z ∈ ([0, 1, -1, (p.inliers : ℚ), p.momentUpper, p.momentGramScale,
      (p.layout.records : ℚ) + p.Rbar ^ 2 + 1, p.momentRadius, T, slack] : List ℚ), (encRat z).length ≤ H)
    (hX : ∀ i < p.layout.records, ∀ j < p.layout.dimension, (encRat (X i j)).length ≤ H)
    (A : SizedBlock p.moments) (hA : A ∈ blockSolverRows p X T slack) :
    A.1 ≤ blockAffineWidthBound p ∧ AffineEntryBitBound A.2 (blockAffineEntryBound p H) := by
  let a := p.layout
  let L := blockAffineWidthBound p
  let E := blockAffineEntryBound p H
  let N := blockFixedRawTermBound a
  let C := (5 * a.order + 11) * H
  have hm := momentDimension_le_power a.size p.degree
  have h0 := hScalar 0 (by simp)
  have h1 := hScalar 1 (by simp)
  have hNeg := hScalar (-1) (by simp)
  have hR := hScalar p.momentRadius (by simp)
  have hT := hScalar T (by simp)
  have hS := hScalar slack (by simp)
  have hHE : H ≤ E := by dsimp [E, blockAffineEntryBound]; omega
  have hUnit : 3 * (1 * H + 1) + 3 ≤ E := by
    dsimp only [E, blockAffineEntryBound]
    omega
  rw [blockSolverRows_eq_cons, blockFixedRows_eq_cons_map, List.mem_cons, List.mem_cons] at hA
  rcases hA with rfl | rfl | hA
  · refine ⟨(by dsimp [blockObjectiveRow, L, blockAffineWidthBound]; omega), ?_⟩
    change AffineEntryBitBound (arrowBlock T 1 (fun i : Fin a.records => rawAffine a.size p.degree (indeterminate a.size i.val))) E
    refine arrowBlock_bit_bound _ _ _ (hT.trans hHE) (h1.trans hHE) (h0.trans hHE) (fun i => ?_)
    have hi := rawWord_unit h1 a.size i.val
    exact ⟨(rawWord_coeff _ _ hi).trans hUnit, fun t => (rawWord_coeff _ _ hi).trans hUnit⟩
  · refine ⟨?_, ?_⟩
    · change p.moments + 2 ≤ L
      change p.moments ≤ (a.size + 1) ^ p.degree at hm
      dsimp [L, blockAffineWidthBound, a] at hm ⊢
      omega
    · let rf : Fin (p.moments + 1) → AffineScalar p.moments := Fin.cases ⟨1, 0⟩
        (fun r : Fin p.moments => ⟨0, fun j => if r = j then 1 else 0⟩)
      have hrf (i : Fin (p.moments + 1)) : (encRat (rf i).constant).length ≤ E ∧
          ∀ t, (encRat ((rf i).linear t)).length ≤ E := by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨h1.trans hHE, fun _ => h0.trans hHE⟩
        · refine ⟨h0.trans hHE, fun t => ?_⟩
          change (encRat (if i = t then (1 : ℚ) else 0)).length ≤ E
          split <;> first | exact h0.trans hHE | exact h1.trans hHE
      exact arrowBlock_bit_bound _ _ rf (hR.trans hHE) (hR.trans hHE) (h0.trans hHE) hrf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    have hraw : RawWordBound g N C := blockFixedRows_rawWordBound p X H h1 hNeg
      (hScalar p.inliers (by simp)) (hScalar p.momentUpper (by simp)) (hScalar p.momentGramScale (by simp))
      (hScalar ((p.layout.records : ℚ) + p.Rbar ^ 2 + 1) (by simp)) hX g hg
    refine ⟨?_, ?_⟩
    · change testDimension a.size p.degree g ≤ L
      unfold testDimension
      have hdeg : (p.degree - SoS.Solver.Poly.degree a.size g) / 2 ≤ p.degree :=
        (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      refine (Mono.length_all_le _ _).trans ((Nat.pow_le_pow_right (Nat.succ_pos a.size) hdeg).trans ?_)
      dsimp [L, blockAffineWidthBound, a]
      omega
    · change AffineEntryBitBound (localizingProgram a.size p.degree g slack) E
      constructor
      · intro i j
        have hc := rawWord_coeff a.size (List.replicate a.size 0)
          (rawWord_shift a.size (SoS.Solver.Poly.addE a.size (testExponent a.size p.degree g i) (testExponent a.size p.degree g j)) hraw)
        change (encRat (SoS.Solver.Poly.coeff a.size (localizedRaw a.size p.degree g i j) _ +
          if i = j then slack else 0)).length ≤ E
        refine (length_encRat_add_le _ _).trans ?_
        have he : (encRat (if i = j then slack else 0)).length ≤ H := by split <;> assumption
        change (encRat (SoS.Solver.Poly.coeff a.size (localizedRaw a.size p.degree g i j) _)).length ≤ _ at hc
        dsimp only [E, blockAffineEntryBound, N, C, a] at hc ⊢
        omega
      · intro t i j
        change (encRat (SoS.Solver.Poly.coeff a.size (localizedRaw a.size p.degree g i j)
          (momentExponents a.size p.degree)[t.val])).length ≤ E
        have h := rawWord_coeff a.size (momentExponents a.size p.degree)[t.val]
          (rawWord_shift a.size (SoS.Solver.Poly.addE a.size (testExponent a.size p.degree g i) (testExponent a.size p.degree g j)) hraw)
        exact h.trans (by dsimp only [E, blockAffineEntryBound, N, C, a]; omega)

private theorem matrixWord_length_bound {d E : ℕ} (M : Fin d → Fin d → ℚ)
    (hM : ∀ i j, (encRat (M i j)).length ≤ E) :
    (encList (encList encRat) (List.ofFn fun i => List.ofFn (M i))).length ≤
      d * (2 * (d * (2 * E + 1)) + 1) := by
  have hRow (i : Fin d) : (encList encRat (List.ofFn (M i))).length ≤ d * (2 * E + 1) := by
    have h := length_encList_le encRat (List.ofFn (M i)) (b := E) (fun v hv => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact hM i j)
    simpa only [List.length_ofFn] using h
  have h := length_encList_le (encList encRat) (List.ofFn fun i => List.ofFn (M i))
    (b := d * (2 * E + 1)) (fun xs hxs => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxs; exact hRow i)
  simpa only [List.length_ofFn] using h

def affineMatrixWordBound (d E : ℕ) : ℕ := d * (2 * (d * (2 * E + 1)) + 1)

def affineBlockWordBound (m d E : ℕ) : ℕ :=
  2 * d + 2 * affineMatrixWordBound d E + m * (2 * affineMatrixWordBound d E + 1) + 2

private theorem affineBlockRows_encoded_length_le {m : ℕ} (A : SizedBlock m) (L E : ℕ)
    (hd : A.1 ≤ L) (hBits : AffineEntryBitBound A.2 E) :
    (encAffineBlockRows (affineBlockRows A)).length ≤ affineBlockWordBound m L E := by
  let d := A.1
  let k := affineMatrixWordBound L E
  have hconst : (encList (encList encRat) (List.ofFn fun i => List.ofFn (A.2.constant i))).length ≤ k :=
    (matrixWord_length_bound A.2.constant hBits.1).trans (by dsimp only [k, affineMatrixWordBound]; gcongr)
  have hlinear (r : Fin m) :
      (encList (encList encRat) (List.ofFn fun i => List.ofFn (A.2.linear r i))).length ≤ k :=
    (matrixWord_length_bound (A.2.linear r) (hBits.2 r)).trans (by dsimp only [k, affineMatrixWordBound]; gcongr)
  have hlinearList := length_encList_le (encList (encList encRat))
    (List.ofFn fun r => List.ofFn fun i => List.ofFn (A.2.linear r i)) (b := k) (fun X hX => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hX
      exact hlinear r)
  simp only [List.length_ofFn] at hlinearList
  change (encPair encUnary (encPair (encList (encList encRat)) (encList (encList (encList encRat))))
    (d, List.ofFn (fun i => List.ofFn (A.2.constant i)), List.ofFn (fun r => List.ofFn (fun i => List.ofFn (A.2.linear r i))))).length ≤
       2 * L + 2 * k + m * (2 * k + 1) + 2
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

def blockAffineRequestWordBound (p : BlockSolverParams) (H counts : ℕ) : ℕ :=
  2 * p.moments + 4 * H + 3 + counts * (2 * affineBlockWordBound p.moments (blockAffineWidthBound p)
    (blockAffineEntryBound p H) + 1)

/-- The actual dense affine request has an explicit size bound. The same estimate
applies at any bisection endpoint with its scalar word accounted for. -/
theorem blockAffineRequest_length_le (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (T slack tol : ℚ) (H : ℕ)
    (hScalar : ∀ z ∈ ([0, 1, -1, (p.inliers : ℚ), p.momentUpper, p.momentGramScale,
      (p.layout.records : ℚ) + p.Rbar ^ 2 + 1, p.momentRadius, T, slack] : List ℚ), (encRat z).length ≤ H)
    (htol : (encRat tol).length ≤ H)
    (hX : ∀ i < p.layout.records, ∀ j < p.layout.dimension, (encRat (X i j)).length ≤ H) :
    let B := blockSolverRows p X T slack
    (encBlockAffineRequest (blockAffineRequest p.momentRadius tol B)).length ≤
      blockAffineRequestWordBound p H B.length := by
  intro B
  let E := affineBlockWordBound p.moments (blockAffineWidthBound p) (blockAffineEntryBound p H)
  have hOne (row : AffineBlockRows) (hrow : row ∈ B.map affineBlockRows) : (encAffineBlockRows row).length ≤ E := by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨hd, hBits⟩ := blockSolverRows_entry_bits p X T slack H hScalar hX A hA
    exact affineBlockRows_encoded_length_le A _ _ hd hBits
  have hList := length_encList_le encAffineBlockRows (B.map affineBlockRows) (b := E) hOne
  rw [List.length_map] at hList
  have hR := hScalar p.momentRadius (by simp)
  change (encPair encUnary (encPair encRat (encPair encRat (encList encAffineBlockRows)))
    (p.moments, p.momentRadius, tol, B.map affineBlockRows)).length ≤ 2 * p.moments + 4 * H + 3 + B.length * (2 * E + 1)
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

end ListDecoding
