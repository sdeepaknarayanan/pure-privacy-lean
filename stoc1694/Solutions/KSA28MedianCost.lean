import Solutions.KSA24QueryCost
import Solutions.KSLogIntegral

set_option autoImplicit false

/-! Exact rational medians and clamping for the amplified log-integral estimate. -/

namespace PurePrivacy1694.KST81.A28

open PolyComputable Polynomial A24

private def countStep (x : ℚ) (k : ℕ) (v : ℚ) : ℕ :=
  if v ≤ x then k + 1 else k

private theorem pc_countStep :
    PolyComputable (ratCodec.prod (unaryCodec.prod ratCodec)) unaryCodec
      (fun s => countStep s.1 s.2.1 s.2.2) := by
  let c := ratCodec.prod (unaryCodec.prod ratCodec)
  have hv : PolyComputable c ratCodec (fun s => s.2.2) := snd.comp snd
  have h := ratArithContract.le.comp (hv.pair fst)
  refine (cond h (pc_unarySucc.comp (fst.comp snd)) (fst.comp snd)).congr ?_
  intro s
  by_cases hs : s.2.2 ≤ s.1 <;> simp [countStep, hs]

private theorem fold_countStep (x : ℚ) (l : List ℚ) (k : ℕ) :
    l.foldl (countStep x) k = k + l.countP (fun v => decide (v ≤ x)) := by
  induction l generalizing k with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    by_cases h : v ≤ x
    all_goals simp [countStep, h]
    omega

private theorem pc_countLE :
    PolyComputable (ratCodec.prod runVecCodec) Codec.nat
      (fun s => s.2.countP (fun v => decide (v ≤ s.1))) := by
  have hf := pc_foldl pc_countStep X (by
    intro x a l k hk
    rw [fold_countStep]
    have hc := List.countP_le_length
      (p := fun v : ℚ => decide (v ≤ x)) (l := l.take k)
    have ht := List.length_take_le k l
    have hl := Codec.list_encode_length ratCodec l
    simp only [unaryCodec_encode, List.length_replicate, Codec.prod_encode_length, eval_X]
    omega)
  exact (pc_unaryToNat.comp (hf.comp (fst.pair ((const 0).pair snd)))).congr (fun s => by
    simp only [fold_countStep, zero_add])

private def medianCandidate (l : List ℚ) (q : ℚ) : Bool :=
  decide (l.length / 2 + 1 ≤ l.countP (fun v => decide (v ≤ q)))

private theorem pc_medianCandidate :
    PolyComputable (runVecCodec.prod ratCodec) Codec.bool
      (fun s => medianCandidate s.1 s.2) := by
  have hlen := pc_unaryToNat.comp (pc_a24ListLength ratCodec)
  exact nat_le.comp
    (((nat_succ.comp (nat_div2.comp hlen)).comp fst).pair (pc_countLE.comp (snd.pair fst)))

private abbrev medStateCodec := Codec.bool.prod ratCodec

private def medianUpdate (l : List ℚ) (a : Bool × ℚ) (x : ℚ) : Bool × ℚ :=
  if medianCandidate l x then
    if a.1 then
      if x < a.2 then (true, x) else a
    else (true, x)
  else a

private theorem pc_medianUpdate :
    PolyComputable (runVecCodec.prod (medStateCodec.prod ratCodec)) medStateCodec
      (fun s => medianUpdate s.1 s.2.1 s.2.2) := by
  let c := runVecCodec.prod (medStateCodec.prod ratCodec)
  have ha : PolyComputable c medStateCodec (fun s => s.2.1) := fst.comp snd
  have hx : PolyComputable c ratCodec (fun s => s.2.2) := snd.comp snd
  have hr : PolyComputable c medStateCodec (fun s => (true, s.2.2)) := (const true).pair hx
  have hlt := pc_not (ratArithContract.le.comp ((snd.comp ha).pair hx))
  have hc := pc_medianCandidate.comp (fst.pair hx)
  refine (cond hc (cond (fst.comp ha) (cond hlt hr ha) hr) ha).congr ?_
  intro s
  by_cases h : s.2.2 < s.2.1.2
  all_goals cases hc : medianCandidate s.1 s.2.2 <;> cases ha : s.2.1.1 <;>
    simp [medianUpdate, hc, ha, h, not_le.mpr, not_lt.mp]

private theorem medianUpdate_eq_or (l : List ℚ) (a : Bool × ℚ) (x : ℚ) :
    medianUpdate l a x = a ∨ (medianCandidate l x = true ∧ medianUpdate l a x = (true, x)) := by
  cases hx : medianCandidate l x <;> cases ha : a.1 <;>
    by_cases hlt : x < a.2 <;> simp [medianUpdate, hx, ha, hlt]

private theorem fold_medianUpdate_mem (l s : List ℚ) (a : Bool × ℚ) :
    s.foldl (medianUpdate l) a = a ∨
      ∃ x ∈ s, medianCandidate l x = true ∧ s.foldl (medianUpdate l) a = (true, x) := by
  induction s generalizing a with
  | nil => exact Or.inl rfl
  | cons v s ih =>
    rw [List.foldl_cons]
    rcases ih (medianUpdate l a v) with h | ⟨x, hx, he, h⟩
    · rcases medianUpdate_eq_or l a v with huv | ⟨hve, huv⟩
      · exact Or.inl (h.trans huv)
      · exact Or.inr ⟨v, List.mem_cons_self, hve, h.trans huv⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, he, h⟩

private theorem medianUpdate_le_old (l : List ℚ) (a : Bool × ℚ) (x : ℚ) (ha : a.1 = true) :
    (medianUpdate l a x).1 = true ∧ (medianUpdate l a x).2 ≤ a.2 := by
  cases hx : medianCandidate l x <;> by_cases h : x < a.2 <;>
    simp [medianUpdate, hx, ha, h, le_of_lt]

private theorem medianUpdate_le_new (l : List ℚ) (a : Bool × ℚ) (x : ℚ)
    (hx : medianCandidate l x = true) :
    (medianUpdate l a x).1 = true ∧ (medianUpdate l a x).2 ≤ x := by
  cases ha : a.1 <;> by_cases h : x < a.2 <;> simp [medianUpdate, hx, ha, h, le_of_not_gt]

private theorem fold_medianUpdate_le_old (l s : List ℚ) (a : Bool × ℚ) (ha : a.1 = true) :
    (s.foldl (medianUpdate l) a).1 = true ∧ (s.foldl (medianUpdate l) a).2 ≤ a.2 := by
  induction s generalizing a with
  | nil => simp [ha]
  | cons v s ih =>
    rw [List.foldl_cons]
    obtain ⟨hu, he⟩ := medianUpdate_le_old l a v ha
    obtain ⟨hf, h⟩ := ih _ hu
    exact ⟨hf, h.trans he⟩

private theorem fold_medianUpdate_le_new (l s : List ℚ) (a : Bool × ℚ) {x : ℚ}
    (hx : x ∈ s) (he : medianCandidate l x = true) :
    (s.foldl (medianUpdate l) a).1 = true ∧ (s.foldl (medianUpdate l) a).2 ≤ x := by
  induction s generalizing a with
  | nil => simp at hx
  | cons v s ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst v
      obtain ⟨hu, hl⟩ := medianUpdate_le_new l a x he
      obtain ⟨hf, h⟩ := fold_medianUpdate_le_old l s _ hu
      exact ⟨hf, h.trans hl⟩
    · exact ih _ h

/-- The least entry with at least half plus one entries less than or equal to it.
The empty list returns zero. -/
def rationalMedian (l : List ℚ) : ℚ :=
  (l.foldl (medianUpdate l) (false, 0)).2

theorem pc_rationalMedian : PolyComputable runVecCodec ratCodec rationalMedian := by
  have hf := pc_foldl pc_medianUpdate (2 * X + 4) (by
    intro l a s k hk
    rcases fold_medianUpdate_mem l (s.take k) a with h | ⟨x, hx, _, h⟩
    · rw [h]
      simp only [eval_add, eval_mul, eval_X, eval_ofNat, Codec.prod_encode_length]
      omega
    · have hs := list_encode_mem_le ratCodec (List.mem_of_mem_take hx)
      rw [h]
      simp only [eval_add, eval_mul, eval_X, eval_ofNat, medStateCodec,
        Codec.prod_encode_length, Codec.bool_encode, List.length_cons, List.length_nil]
      omega)
  exact snd.comp (hf.comp (id.pair ((const (false, 0)).pair id)))

private theorem countLE_ofFn_cast {n : ℕ} (f : Fin n → ℚ) (q : ℚ) :
    (List.ofFn f).countP (fun v => decide (v ≤ q)) =
      (Finset.univ.filter (fun i => (f i : ℝ) ≤ (q : ℝ))).card := by
  have h := (List.nodup_finRange n).card_eq_countP (P := fun i => (f i : ℝ) ≤ (q : ℝ))
  simpa only [List.toFinset_finRange, List.ofFn_eq_map, List.countP_map, Function.comp_def,
    Rat.cast_le] using h.symm

theorem rationalMedian_ofFn_cast {k : ℕ} (f : Fin (2 * k + 1) → ℚ) :
    (rationalMedian (List.ofFn f) : ℝ) = KSLogInt.median (fun i => (f i : ℝ)) := by
  classical
  let s := (Finset.univ.filter fun i : Fin (2 * k + 1) =>
    k + 1 ≤ (Finset.univ.filter fun j => (f j : ℝ) ≤ (f i : ℝ)).card).image
      (fun i => (f i : ℝ))
  have hCandidate (i : Fin (2 * k + 1)) :
      medianCandidate (List.ofFn f) (f i) = true ↔
        k + 1 ≤ (Finset.univ.filter fun j => (f j : ℝ) ≤ (f i : ℝ)).card := by
    simp only [medianCandidate, decide_eq_true_eq, List.length_ofFn, countLE_ofFn_cast]
    have he : (2 * k + 1) / 2 = k := by omega
    rw [he]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (f i : ℝ))
    Finset.univ_nonempty
  have hAll : (Finset.univ.filter (fun j => (f j : ℝ) ≤ (f i : ℝ))) = Finset.univ :=
    Finset.filter_true_of_mem hi
  have hcard : k + 1 ≤ (Finset.univ.filter fun j => (f j : ℝ) ≤ (f i : ℝ)).card := by
    rw [hAll, Finset.card_univ, Fintype.card_fin]
    omega
  have hs : s.Nonempty :=
    ⟨(f i : ℝ), Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, rfl⟩⟩
  change (rationalMedian (List.ofFn f) : ℝ) = s.min' hs
  obtain ⟨i0, hi0, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  have hGood := (hCandidate i0).mpr (Finset.mem_filter.mp hi0).2
  have h := fold_medianUpdate_le_new (List.ofFn f) (List.ofFn f) (false, 0)
    (List.mem_ofFn.mpr ⟨i0, rfl⟩) hGood
  apply le_antisymm
  · rw [← hmin]
    exact_mod_cast h.2
  · rcases fold_medianUpdate_mem (List.ofFn f) (List.ofFn f) (false, 0) with h0 | ⟨x, hx, he, hval⟩
    · rw [h0] at h
      cases h.1
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have hMem : (f j : ℝ) ∈ s := Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hCandidate j).mp he⟩, rfl⟩
      simpa only [rationalMedian, hval] using Finset.min'_le s (f j : ℝ) hMem

/-- The median lies between any common lower and upper bounds on the entries. -/
theorem rationalMedian_ofFn_bounds {k : ℕ} (f : Fin (2 * k + 1) → ℚ) {lo hi : ℚ}
    (hl : ∀ i, lo ≤ f i) (hu : ∀ i, f i ≤ hi) :
    lo ≤ rationalMedian (List.ofFn f) ∧ rationalMedian (List.ofFn f) ≤ hi := by
  have h := KSLogInt.median_isMedian (fun i => (f i : ℝ))
  rw [← rationalMedian_ofFn_cast f] at h
  rcases h with ⟨h₁, h₂⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_succ k) h₁)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_succ k) h₂)
  exact ⟨(hl i).trans (Rat.cast_le.mp (Finset.mem_filter.mp hi).2),
    (Rat.cast_le.mp (Finset.mem_filter.mp hj).2).trans (hu j)⟩

/-- Rational version of the bounded log estimate's clamp. -/
def rationalClamp (lo hi x : ℚ) : ℚ := max lo (min hi x)

private theorem pc_ratMin :
    PolyComputable (ratCodec.prod ratCodec) ratCodec (fun p => min p.1 p.2) := by
  exact (cond ratArithContract.le fst snd).congr (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)])

private theorem pc_ratMax :
    PolyComputable (ratCodec.prod ratCodec) ratCodec (fun p => max p.1 p.2) := by
  exact (cond ratArithContract.le snd fst).congr (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)])

theorem pc_rationalClamp :
    PolyComputable (ratCodec.prod (ratCodec.prod ratCodec)) ratCodec
      (fun s : ℚ × ℚ × ℚ => rationalClamp s.1 s.2.1 s.2.2) := by
  obtain ⟨F, hF, eF⟩ := pc_ratMin
  obtain ⟨G, hG, eG⟩ := pc_ratMax
  refine ⟨fun w => G (bitPair (bitFst w) (F (bitSnd w))),
    PolyBit.comp hG (PolyBit.pair PolyBit.fst (PolyBit.comp hF PolyBit.snd)), ?_⟩
  rintro ⟨lo, hi, x⟩
  have hmin := eF (hi, x)
  have hmax := eG (lo, min hi x)
  simp only [Codec.prod_encode, Prod.fst, Prod.snd] at hmin hmax
  simp only [Codec.prod_encode, bitFst_bitPair, bitSnd_bitPair, Prod.fst, Prod.snd,
    hmin, hmax, rationalClamp]

theorem rationalClamp_cast (lo hi x : ℚ) :
    (rationalClamp lo hi x : ℝ) = KSLogInt.clamp (lo : ℝ) (hi : ℝ) (x : ℝ) := by
  have h : Monotone (fun q : ℚ => (q : ℝ)) := fun _ _ h => Rat.cast_le.mpr h
  exact (h.map_max (a := lo) (b := min hi x)).trans
    (congrArg (max (lo : ℝ)) (h.map_min (a := hi) (b := x)))

theorem rationalClamp_bounds {lo hi : ℚ} (h : lo ≤ hi) (x : ℚ) :
    lo ≤ rationalClamp lo hi x ∧ rationalClamp lo hi x ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

end PurePrivacy1694.KST81.A28
