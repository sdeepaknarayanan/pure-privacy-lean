module

public import ListDecoding.BlockSolverIntegration
public import ListDecoding.CategoricalDistance
public import ListDecoding.DecoderTape

/-! The finite table uses the same probability weights as the retained decoder indices. -/

@[expose] public section

open Finset Cslib.Probability
open scoped BigOperators ENNReal

namespace ListDecoding

def retainedIndexList {n d : ℕ} (M : BlockMoments n d) (h : ℚ) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (h ≤ M.weight i)

@[simp] theorem mem_retainedIndexList {n d : ℕ} (M : BlockMoments n d) (h : ℚ) (i : Fin n) :
    i ∈ retainedIndexList M h ↔ i ∈ blockReturnedRetained M h := by
  simp [retainedIndexList, List.mem_finRange]

theorem retainedIndexList_length_le {n d : ℕ} (M : BlockMoments n d) (h : ℚ) :
    (retainedIndexList M h).length ≤ n := by
  have h := List.length_filter_le (p := fun i => decide (h ≤ M.weight i)) (List.finRange n)
  simpa only [retainedIndexList, List.length_finRange] using h

def candidateSourceIndex {n m : ℕ} (first : Fin n) (rest : List (Fin n)) (hm : m = rest.length) :
    Option (Fin m) → Fin n
  | none => first
  | some i => rest[(i.cast hm).val]

def candidateProjectedPoint {n d : ℕ} (M : BlockMoments n d) (R τ : ℚ) (i : Fin n) : QPoint d :=
  rationalRadialProjection R τ (fun j => M.numerator i j / M.weight i)

private theorem list_sum_map_nodup {ι A : Type*} [DecidableEq ι] [AddCommMonoid A]
    (l : List ι) (hl : l.Nodup) (f : ι → A) : (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨hn, hrest⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.sum_cons, ih hrest, List.toFinset_cons, sum_insert (by simpa)]

private theorem sum_candidateSourceIndex {n m : ℕ} {A : Type*} [AddCommMonoid A]
    (first : Fin n) (rest : List (Fin n)) (hm : m = rest.length) (f : Fin n → A) :
    (∑ i, f (candidateSourceIndex first rest hm i)) = ((first :: rest).map f).sum := by
  subst m
  rw [Fintype.sum_option, List.map_cons, List.sum_cons]
  change f first + (∑ i : Fin rest.length, f rest[i.val]) = _
  rw [Fin.sum_univ_fun_getElem rest f]

private theorem retainedIndexList_toFinset {n d : ℕ} (M : BlockMoments n d) (h : ℚ) :
    (retainedIndexList M h).toFinset = blockReturnedRetained M h := by
  ext i
  rw [List.mem_toFinset, mem_retainedIndexList]

theorem blockCandidateTable_cons_draw {n d : ℕ} (M : BlockMoments n d) (h R τ : ℚ)
    (first : Fin n) (rest : List (Fin n)) (hlist : retainedIndexList M h = first :: rest)
    (width : ℕ) (bits : List Bool) :
    let entry := fun i => (M.weight i, candidateProjectedPoint M R τ i)
    let hLen : (rest.map entry).length = rest.length := List.length_map entry
    drawFromCandidateTable width (blockCandidateTable M h R τ) bits =
      candidateProjectedPoint M R τ (candidateSourceIndex first rest hLen
        (finiteCategorical width (M.weight first)
          (fun i : Fin (rest.map entry).length => M.weight rest[(i.cast hLen).val]) bits)) := by
  intro entry hLen
  change drawFromCandidateTable width ((retainedIndexList M h).map entry) bits = _
  rw [hlist, List.map_cons]
  simp only [drawFromCandidateTable, List.getElem_map, entry, Fin.val_cast]
  split <;> rename_i he <;> rw [he] <;> rfl

theorem candidateCategorical_ideal_event {n d m : ℕ} (M : BlockMoments n d) (h : ℚ)
    (first : Fin n) (rest : List (Fin n)) (hlist : retainedIndexList M h = first :: rest)
    (hm : m = rest.length) (hbase : 0 < M.weight first)
    (hother : ∀ i : Fin m, 0 ≤ M.weight rest[(i.cast hm).val])
    (G : Set (Fin n)) [DecidablePred fun i => i ∈ G] :
    ((categoricalIdealLaw hbase hother).toOuterMeasure (candidateSourceIndex first rest hm ⁻¹' G)).toReal =
      (∑ i ∈ (blockReturnedRetained M h).filter (fun i => i ∈ G), (M.weight i : ℝ)) /
        (∑ i ∈ blockReturnedRetained M h, (M.weight i : ℝ)) := by
  let J := blockReturnedRetained M h
  let src := candidateSourceIndex first rest hm
  let weights : Fin m → ℚ := fun i => M.weight rest[(i.cast hm).val]
  let Q := categoricalIdealLaw (weights := weights) hbase hother
  let D := (categoricalTotal (M.weight first) weights : ℝ)
  have hnd : (first :: rest).Nodup := by
    rw [← hlist]
    exact List.Nodup.filter _ (List.nodup_finRange _)
  have hto : (first :: rest).toFinset = J := hlist ▸ retainedIndexList_toFinset M h
  have hsum (f : Fin n → ℝ) : (∑ u, f (src u)) = ∑ i ∈ J, f i := by
    rw [sum_candidateSourceIndex, list_sum_map_nodup _ hnd, hto]
  have hD : D = ∑ i ∈ J, (M.weight i : ℝ) := by
    rw [← hsum, Fintype.sum_option]
    simp only [D, categoricalTotal_eq, Rat.cast_add, Rat.cast_sum, src, candidateSourceIndex, weights]
  have hmass (i : Option (Fin m)) : (Q i).toReal = (M.weight (src i) : ℝ) / D := by
    rw [categoricalIdealLaw_mass]
    cases i with
    | none => exact categorical_ideal_baseline hbase hother
    | some i => exact Rat.cast_div _ _
  have hset : src ⁻¹' G = (↑(univ.filter fun i => src i ∈ G) : Set (Option (Fin m))) := by
    ext i
    simp
  change (Q.toOuterMeasure (src ⁻¹' G)).toReal = _
  rw [hset, PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun i _ => Q.apply_ne_top i), ← hD]
  simp_rw [hmass, ← Finset.sum_div, sum_filter]
  rw [hsum (fun i => if i ∈ G then (M.weight i : ℝ) else 0)]

/-- The actual candidate tape has the promised local failure probability once the
returned moments meet the three numerical estimates and each good atom is close. -/
theorem blockReadout_miss_lt {m d n t : ℕ} (M : BlockMoments m d) (threshold R τ : ℚ)
    (hn : 0 < n) (ht : 2 ≤ t) (hh : 0 < threshold) {B E a K : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (han : 1 / (n : ℝ) ≤ a) (hK : 1 ≤ K)
    (hB : (n : ℝ) ≤ B) (hE : E ≤ 1 / (100 * B ^ 2))
    (I : Finset (Fin m)) (hI : I.Nonempty)
    (μ θ : Vec d) (Δ : ℝ) (S width : ℕ) (hSa : (10 : ℝ) ≤ (S : ℝ) * a)
    (hτ₀ : 0 ≤ τ) (hτ' : (τ : ℝ) ≤ 1 / 1000)
    (hTV : ∀ l : ℕ, l + 1 ≤ m → ((l + 1 : ℝ) ^ 2 * (2 ^ width : ℝ)⁻¹) ≤ (τ : ℝ) / S)
    (hW : |(∑ i ∈ blockReturnedRetained M threshold, (M.weight i : ℝ)) - (I.card : ℝ)| ≤ E)
    (hIn : a * (I.card : ℝ) - E ≤ ∑ i ∈ I ∩ blockReturnedRetained M threshold, (M.weight i : ℝ))
    (hMom : (∑ i ∈ I ∩ blockReturnedRetained M threshold, (M.weight i : ℝ) *
      ‖ofRat (fun j => M.numerator i j / M.weight i) - μ‖ ^ t) ≤ (2 * K) ^ t * I.card + E)
    (hGood : ∀ i : Fin m, ‖ofRat (fun j => M.numerator i j / M.weight i) - μ‖ ≤
      4 * K * a ^ (-(1 : ℝ) / (t : ℝ)) → ‖ofRat (candidateProjectedPoint M R τ i) - θ‖ ≤ Δ) :
    (((MaxCut.coins (S * width)).map (blockReadout (some M) threshold R τ S width)).toOuterMeasure
      {Y | ¬ Hits Y θ Δ}).toReal < (1 / 100 : ℝ) := by
  classical
  let J := blockReturnedRetained M threshold
  let r := fun i : Fin m => ‖ofRat (fun j => M.numerator i j / M.weight i) - μ‖
  let G : Set (Fin m) := {i | r i ≤ 4 * K * a ^ (-(1 : ℝ) / (t : ℝ))}
  have hk : (1 : ℝ) ≤ I.card := by exact_mod_cast hI.card_pos
  have hpos (i : Fin m) (hi : i ∈ J) : 0 < M.weight i := hh.trans_le (mem_blockReturnedRetained.mp hi)
  have hv (i : Fin m) (hi : i ∈ J) : 0 ≤ M.weight i := (hpos i hi).le
  have htotal := decoder_retained_sum_pos hn ha₁ han hk hB hE J M.weight hW
  obtain ⟨first, rest, hlist⟩ : ∃ first rest, retainedIndexList M threshold = first :: rest := by
    cases he : retainedIndexList M threshold with
    | nil =>
      have hEmpty : J = ∅ := by simp [J, ← retainedIndexList_toFinset, he]
      rw [hEmpty, sum_empty] at htotal
      exact False.elim (lt_irrefl _ htotal)
    | cons first rest => exact ⟨first, rest, rfl⟩
  have hmem (i : Fin m) (hi : i ∈ first :: rest) : i ∈ J := by
    apply (mem_retainedIndexList M threshold i).mp
    rwa [hlist]
  have hbase : 0 < M.weight first := hpos first (hmem first List.mem_cons_self)
  let tail := rest.map (fun i => (M.weight i, candidateProjectedPoint M R τ i))
  have hLen : tail.length = rest.length := List.length_map _
  let w := fun i : Fin tail.length => M.weight rest[(i.cast hLen).val]
  have hw (i : Fin tail.length) : 0 ≤ w i :=
    hv _ (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem (i.cast hLen).isLt)))
  let src := candidateSourceIndex first rest hLen
  let P := categoricalIdealLaw hbase hw
  let Q := (MaxCut.coins width).map (finiteCategorical width (M.weight first) w)
  let good := src ⁻¹' G
  have hlen : tail.length + 1 ≤ m := by
    rw [hLen, ← List.length_cons, ← hlist]
    exact retainedIndexList_length_le M threshold
  have hClose : CloseTo Q P (ENNReal.ofReal ((τ : ℝ) / S)) :=
    (finiteCategorical_close width hbase hw).mono (ENNReal.ofReal_le_ofReal (hTV _ hlen))
  have hP : (7 / 10 : ℝ) * a ≤ (P.toOuterMeasure good).toReal := by
    have hG := candidateCategorical_ideal_event M threshold first rest hlist hLen hbase hw G
    have hg : J.filter (fun i => i ∈ G) = decoderGoodIndices J r (4 * K * a ^ (-(1 : ℝ) / (t : ℝ))) := by
      ext i
      simp only [mem_filter, decoderGoodIndices, G, Set.mem_ofPred_eq]
    change (P.toOuterMeasure good).toReal = _ at hG
    rw [hG, hg]
    have htotR : 0 < ∑ i ∈ J, (M.weight i : ℝ) := by exact_mod_cast htotal
    apply (le_div_iff₀ htotR).mpr
    exact (decoder_goodWeight_gt hn ht ha ha₁ han hk hK hB hE I J M.weight r hv
      (fun i _ => norm_nonneg _) hW hIn hMom).le
  let pnt := candidateProjectedPoint M R τ ∘ src
  have hLaw : (MaxCut.coins (S * width)).map (blockReadout (some M) threshold R τ S width) =
      (decoderDrawsLaw Q S).map (List.map fun i => List.ofFn (pnt i)) := by
    rw [blockReadout_law, decoderDrawsLaw_map, PMF.map_comp]
    have he : (fun bits => List.ofFn (drawFromCandidateTable width (blockCandidateTable M threshold R τ) bits)) =
        (fun i => List.ofFn (pnt i)) ∘ finiteCategorical width (M.weight first) w := by
      funext bits
      rw [blockCandidateTable_cons_draw M threshold R τ first rest hlist]
      rfl
    exact congrArg (fun f => decoderDrawsLaw ((MaxCut.coins width).map f) S) he
  rw [hLaw]
  have hτR : (0 : ℝ) ≤ τ := by exact_mod_cast hτ₀
  exact decoderDrawsLaw_hits_failure_lt good ha ha₁ hSa hP hτR hτ' hClose pnt θ Δ
    (fun i hi => hGood (src i) hi)

end ListDecoding
