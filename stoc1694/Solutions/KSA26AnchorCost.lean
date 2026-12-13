import Solutions.KSA24MatCost
import Solutions.KSA24QueryCost
import Solutions.PolyMatrixPower
import Solutions.PolyContractCertQ
import Solutions.PolyEvalArithmetic
import Solutions.KSLocalization

set_option autoImplicit false

/-! The exact rational anchor of Lemma A.26 in the polynomial bit model. -/

namespace PurePrivacy1694.KST81.A26

open PolyComputable Polynomial A24

section Exponent

private abbrev exponentCodec := unaryCodec.prod unaryCodec

private def exponentGood (r : ℚ) (n k : ℕ) : Bool :=
  decide ((1 / 2 : ℚ) ^ k * (32000 * n) ≤ r)

private theorem pc_exponentGood (r : ℚ) :
    PolyComputable exponentCodec Codec.bool (fun p => exponentGood r p.1 p.2) := by
  have hn : PolyComputable exponentCodec ratCodec (fun p => (p.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp fst)
  have hk : PolyComputable exponentCodec Codec.bits (fun p => unary p.2) :=
    (pc_runEncode unaryCodec).comp snd
  have hpow : PolyComputable exponentCodec ratCodec (fun p => (2 : ℚ) ^ p.2) :=
    (pc_runNatRat.comp (PolyEval.poly_pow2Unary.comp hk)).congr fun p => by
      simp [PolyEval.pow2Unary, unary]
  have hb := ratArithContract.mul.comp ((const 32000).pair hn)
  have he := ratArithContract.div.comp (hb.pair hpow)
  refine (ratArithContract.le.comp (he.pair (const r))).congr ?_
  rintro ⟨n, k⟩
  unfold exponentGood
  congr 1
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]

private def exponentStep (r : ℚ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (s.1, bif exponentGood r s.1 s.2 then s.2 else s.2 + 1)

private theorem pc_exponentStep (r : ℚ) :
    PolyComputable exponentCodec exponentCodec (exponentStep r) :=
  fst.pair (cond (pc_exponentGood r) snd (pc_unarySucc.comp snd))

private theorem exponentStep_growth (r : ℚ) (s : ℕ × ℕ) (j : ℕ) :
    ((exponentStep r)^[j] s).1 = s.1 ∧
      ((exponentStep r)^[j] s).2 ≤ s.2 + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · exact ih.1
    · set p := (exponentStep r)^[j] s
      cases h : exponentGood r p.1 p.2
      · simp only [exponentStep, h, Bool.cond_false]
        omega
      · simp only [exponentStep, h, Bool.cond_true]
        exact ih.2.trans (Nat.le_succ _)

private theorem exponentStep_iterate (r : ℚ) (hr : 0 < r) (n j : ℕ) :
    (exponentStep r)^[j] (n, 0) = (n, min j (KSLocal.anchorExponent r n)) := by
  have hex := KSLocal.exists_anchorExponent r hr n
  have hfind : KSLocal.anchorExponent r n = Nat.find hex := by
    simp only [KSLocal.anchorExponent, dif_pos hr]
  have hgood : exponentGood r n (KSLocal.anchorExponent r n) = true := by
    rw [hfind, exponentGood, decide_eq_true_eq]
    exact Nat.find_spec hex
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hj : j < KSLocal.anchorExponent r n
    · have hn : ¬ (1 / 2 : ℚ) ^ j * (32000 * (n : ℚ)) ≤ r := by
        intro hp
        have h := Nat.find_min' hex hp
        omega
      have hb : exponentGood r n j = false := by
        unfold exponentGood
        rw [decide_eq_false_iff_not]
        exact hn
      simp only [min_eq_left hj.le, exponentStep, hb, Bool.cond_false,
        min_eq_left (Nat.succ_le_of_lt hj)]
    · have hj' := Nat.le_of_not_gt hj
      simp only [min_eq_right hj', exponentStep, hgood, Bool.cond_true,
        min_eq_right (hj'.trans (Nat.le_succ j))]

private theorem anchorExponent_bound (r : ℚ) (hr : 0 < r) (K n : ℕ)
    (hK : (1 / 2 : ℚ) ^ K * 32000 ≤ r) :
    KSLocal.anchorExponent r n ≤ K + n := by
  have hn : (n : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hn' : (1 / 2 : ℚ) ^ n * n ≤ 1 := by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), one_mul]
    exact hn
  have hp : (1 / 2 : ℚ) ^ (K + n) * (32000 * (n : ℚ)) ≤ r := by
    calc
      _ = ((1 / 2 : ℚ) ^ K * 32000) * ((1 / 2 : ℚ) ^ n * n) := by rw [pow_add]; ring
      _ ≤ ((1 / 2 : ℚ) ^ K * 32000) * 1 := mul_le_mul_of_nonneg_left hn' (by positivity)
      _ ≤ r := by simpa using hK
  rw [KSLocal.anchorExponent, dif_pos hr]
  exact Nat.find_min' (KSLocal.exists_anchorExponent r hr n) hp

/-- The least exponent in the frozen anchor definition is computable in unary. -/
theorem pc_anchorExponent (r : ℚ) : PolyComputable unaryCodec unaryCodec (KSLocal.anchorExponent r) := by
  by_cases hr : 0 < r
  · obtain ⟨K, hK⟩ := KSLocal.exists_anchorExponent r hr 1
    have hK' : (1 / 2 : ℚ) ^ K * 32000 ≤ r := by simpa using hK
    have hi := pc_unaryIter (pc_exponentStep r) X (fun s j => by
      obtain ⟨h₁, h₂⟩ := exponentStep_growth r s j
      simp only [exponentCodec, Codec.prod_encode_length, unaryCodec_length, eval_X, h₁]
      omega)
    have hcount : PolyComputable unaryCodec unaryCodec (fun n => K + n) :=
      pc_unaryAdd.comp ((const K).pair id)
    refine (snd.comp (hi.comp (hcount.pair (id.pair (const 0))))).congr ?_
    intro n
    change ((exponentStep r)^[K + n] (n, 0)).2 = _
    rw [exponentStep_iterate r hr, min_eq_right (anchorExponent_bound r hr K n hK')]
  · exact (const 0).congr (fun n => by simp [KSLocal.anchorExponent, hr])

end Exponent

section Bisection

private abbrev indexCodec := Codec.nat.prod Codec.nat
private abbrev bisectStateCodec := ratCodec.prod indexCodec

private def dyadicInterval (p : ℕ × ℕ) : ℚ × ℚ :=
  ((p.1 : ℚ) / p.2, ((p.1 : ℚ) + 1) / p.2)

private theorem pc_dyadicInterval :
    PolyComputable indexCodec (ratCodec.prod ratCodec) dyadicInterval := by
  have ha : PolyComputable indexCodec ratCodec (fun p => (p.1 : ℚ)) := pc_runNatRat.comp fst
  have hb : PolyComputable indexCodec ratCodec (fun p => (p.2 : ℚ)) := pc_runNatRat.comp snd
  exact (ratArithContract.div.comp (ha.pair hb)).pair
    (ratArithContract.div.comp ((ratArithContract.add.comp (ha.pair (const 1))).pair hb))

private def strictMidpoint (p : ℕ × ℕ) : ℚ := (dyadicInterval (2 * p.1, 2 * p.2)).2

private def bisectStep (s : ℚ × ℕ × ℕ) : ℚ × ℕ × ℕ :=
  let a := 2 * s.2.1
  let mid := strictMidpoint s.2
  (s.1, if mid * mid < s.1 then a + 1 else a, 2 * s.2.2)

private theorem pc_bisectStep : PolyComputable bisectStateCodec bisectStateCodec bisectStep := by
  have hs : PolyComputable bisectStateCodec ratCodec Prod.fst := fst
  have ha : PolyComputable bisectStateCodec Codec.nat (fun s => 2 * s.2.1) :=
    nat_mul.comp ((const 2).pair (fst.comp snd))
  have hb : PolyComputable bisectStateCodec Codec.nat (fun s => 2 * s.2.2) :=
    nat_mul.comp ((const 2).pair (snd.comp snd))
  have hm : PolyComputable bisectStateCodec ratCodec (fun s => strictMidpoint s.2) :=
    snd.comp (pc_dyadicInterval.comp (ha.pair hb))
  have hsq := ratArithContract.mul.comp (hm.pair hm)
  have htest : PolyComputable bisectStateCodec Codec.bool
      (fun s => decide (strictMidpoint s.2 * strictMidpoint s.2 < s.1)) :=
    (pc_not (ratArithContract.le.comp (hs.pair hsq))).congr (fun _ => by simp only [← decide_not, not_le])
  exact (hs.pair ((cond htest (nat_succ.comp ha) ha).pair hb)).congr fun s => by
    simp [bisectStep, Bool.cond_eq_ite]

private theorem bisectStep_growth (s : ℚ × ℕ × ℕ) (j : ℕ) :
    let t := bisectStep^[j] s
    t.1 = s.1 ∧ t.2.1 + 1 ≤ 2 ^ j * (s.2.1 + 1) ∧ t.2.2 = 2 ^ j * s.2.2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    let t := bisectStep^[j] s
    change t.1 = s.1 ∧ t.2.1 + 1 ≤ 2 ^ j * (s.2.1 + 1) ∧ t.2.2 = 2 ^ j * s.2.2 at ih
    rw [Function.iterate_succ_apply', pow_succ']
    have hm := Nat.mul_le_mul_left 2 ih.2.1
    refine ⟨ih.1, ?_, ?_⟩
    · change (if strictMidpoint t.2 * strictMidpoint t.2 < t.1 then 2 * t.2.1 + 1
        else 2 * t.2.1) + 1 ≤ (2 * 2 ^ j) * (s.2.1 + 1)
      rw [Nat.mul_assoc]
      split <;> omega
    · change 2 * t.2.2 = _
      rw [ih.2.2, Nat.mul_assoc]

private theorem bisectStep_size (s : ℚ × ℕ × ℕ) (j : ℕ) :
    (bisectStateCodec.encode (bisectStep^[j] s)).length ≤
      (3 * X : Polynomial ℕ).eval ((bisectStateCodec.encode s).length + j) := by
  let t := bisectStep^[j] s
  obtain ⟨e, ha, hb⟩ := bisectStep_growth s j
  change t.1 = s.1 at e
  change t.2.1 + 1 ≤ 2 ^ j * (s.2.1 + 1) at ha
  change t.2.2 = 2 ^ j * s.2.2 at hb
  have h₁ : t.2.1.size ≤ j + s.2.1.size := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact Nat.lt_of_lt_of_le (by omega : t.2.1 < 2 ^ j * (s.2.1 + 1))
      (Nat.mul_le_mul_left _ (Nat.lt_size_self s.2.1))
  have h₂ : t.2.2.size ≤ j + s.2.2.size := by
    apply Nat.size_le.mpr
    rw [hb, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self s.2.2) (by positivity)
  change (bisectStateCodec.encode t).length ≤ _
  simp only [bisectStateCodec, indexCodec, Codec.prod_encode_length, Codec.nat_encode_length,
    eval_mul, eval_X, eval_ofNat, e]
  omega

private def runtimeBisect (s : ℚ) (j : ℕ) : ℚ × ℚ :=
  dyadicInterval (bisectStep^[j] (s, 0, 1)).2

private theorem runtimeBisect_eq (s : ℚ) (j : ℕ) :
    runtimeBisect s j = KSLocal.sqrtBisect s j := by
  induction j with
  | zero => norm_num [runtimeBisect, dyadicInterval, KSLocal.sqrtBisect]
  | succ j ih =>
    let t := bisectStep^[j] (s, 0, 1)
    obtain ⟨hval, -, hden⟩ := bisectStep_growth (s, 0, 1) j
    change t.1 = s at hval
    change t.2.2 = 2 ^ j * 1 at hden
    have hd : (t.2.2 : ℚ) ≠ 0 := by simp [hden]
    have hm : strictMidpoint t.2 = ((dyadicInterval t.2).1 + (dyadicInterval t.2).2) / 2 := by
      simp only [strictMidpoint, dyadicInterval, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    rw [runtimeBisect, Function.iterate_succ_apply', KSLocal.sqrtBisect, ← ih]
    change dyadicInterval (bisectStep t).2 =
      (let p := dyadicInterval t.2
       let c := (p.1 + p.2) / 2
       if c * c < s then (c, p.2) else (p.1, c))
    simp only [← hm, bisectStep, hval]
    split_ifs <;> apply Prod.ext
    all_goals simp only [dyadicInterval, strictMidpoint, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    all_goals field_simp
    all_goals ring

/-- Exact bisection from Lemma A.26, including the strict comparison at the midpoint. -/
theorem pc_sqrtBisect :
    PolyComputable (ratCodec.prod unaryCodec) (ratCodec.prod ratCodec)
      (fun x => KSLocal.sqrtBisect x.1 x.2) := by
  have hi := pc_unaryIter pc_bisectStep (3 * X) bisectStep_size
  refine (pc_dyadicInterval.comp (snd.comp (hi.comp (snd.pair (fst.pair (const (0, 1))))))).congr ?_
  intro x
  exact runtimeBisect_eq x.1 x.2

end Bisection


section Column

private abbrev columnEnv := unaryCodec.prod runGridCodec

private def column (n : ℕ) (P : List (List ℚ)) (j : ℕ) : List ℚ :=
  (List.range n).map (fun i => runtimeQuadEntry P i j)

private theorem pc_column : PolyComputable (columnEnv.prod Codec.nat) runVecCodec
    (fun x => column x.1.1 x.1.2 x.2) := by
  let c := columnEnv.prod Codec.nat
  have hentry : PolyComputable (c.prod Codec.nat) ratCodec
      (fun x => runtimeQuadEntry x.1.1.2 x.2 x.1.2) :=
    pc_runtimeQuadEntry.comp ((snd.comp (fst.comp fst)).pair (snd.pair (snd.comp fst)))
  have hi : PolyComputable c (Codec.list Codec.nat) (fun x => List.range x.1.1) :=
    pc_a24Indices.comp (fst.comp fst)
  exact (pc_map (g := fun e i => runtimeQuadEntry e.1.2 i e.2) hentry).comp (id.pair hi)

private theorem column_ofFn {n : ℕ} (P : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    column n (List.ofFn fun i => List.ofFn (P i)) j.val = List.ofFn (fun i => P i j) := by
  rw [column, a24Range_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => runtimeQuadEntry_ofFn P i j)

private def vectorSquareSum (v : List ℚ) : ℚ := (v.map (fun a => a ^ 2)).sum

private theorem pc_vectorSquareSum : PolyComputable runVecCodec ratCodec vectorSquareSum := by
  have h : PolyComputable (Codec.bool.prod ratCodec) ratCodec (fun x => x.2 ^ 2) :=
    (ratArithContract.mul.comp (snd.pair snd)).congr (fun x => by simp [pow_two])
  exact pc_a24SumRat.comp ((pc_map (g := fun (_ : Bool) (v : ℚ) => v ^ 2) h).comp
    ((const false).pair id))

private theorem vectorSquareSum_ofFn {n : ℕ} (v : Fin n → ℚ) :
    vectorSquareSum (List.ofFn v) = ∑ i, v i ^ 2 := by
  simp only [vectorSquareSum, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private abbrev candidateCodec := ratCodec.prod Codec.nat
private abbrev bestCodec := Codec.bool.prod candidateCodec
private abbrev Best := Bool × ℚ × ℕ

private def columnCandidates (n : ℕ) (P : List (List ℚ)) : List (ℚ × ℕ) :=
  (List.range n).map fun j => (vectorSquareSum (column n P j), j)

private theorem pc_columnCandidates :
    PolyComputable columnEnv (Codec.list candidateCodec)
      (fun x => columnCandidates x.1 x.2) := by
  have h : PolyComputable (columnEnv.prod Codec.nat) candidateCodec
      (fun x => (vectorSquareSum (column x.1.1 x.1.2 x.2), x.2)) :=
    (pc_vectorSquareSum.comp pc_column).pair snd
  exact (pc_map (g := fun e j => (vectorSquareSum (column e.1 e.2 j), j)) h).comp
    (id.pair (pc_a24Indices.comp fst))

private theorem columnCandidates_ofFn {n : ℕ} (P : Matrix (Fin n) (Fin n) ℚ) :
    columnCandidates n (List.ofFn fun i => List.ofFn (P i)) =
      (List.finRange n).map (fun j => (KSLocal.colNormSq P j, j.val)) := by
  rw [columnCandidates, a24Range_ofFn, List.map_ofFn, List.ofFn_eq_map]
  congr 1
  funext j
  simp only [Function.comp_apply, column_ofFn, vectorSquareSum_ofFn, KSLocal.colNormSq]

private def updateBest (a : Best) (x : ℚ × ℕ) : Best :=
  if a.1 then
    if a.2.1 < x.1 then (true, x) else a
  else (true, x)

private theorem pc_updateBest :
    PolyComputable (bestCodec.prod candidateCodec) bestCodec (fun x => updateBest x.1 x.2) := by
  let c := bestCodec.prod candidateCodec
  have hstatus : PolyComputable c Codec.bool (fun x => x.1.1) := fst.comp fst
  have hcur : PolyComputable c ratCodec (fun x => x.1.2.1) := fst.comp (snd.comp fst)
  have hnew : PolyComputable c ratCodec (fun x => x.2.1) := fst.comp snd
  have hlt := pc_not (ratArithContract.le.comp (hnew.pair hcur))
  have h : PolyComputable c bestCodec (fun x => (true, x.2)) := (const true).pair snd
  exact (cond hstatus (cond hlt h fst) h).congr fun x => by
    by_cases hl : x.1.2.1 < x.2.1
    all_goals simp [updateBest, Bool.cond_eq_ite, hl, not_le.mpr, not_lt.mp]

private theorem updateBest_eq_or (a : Best) (x : ℚ × ℕ) :
    updateBest a x = a ∨ updateBest a x = (true, x) := by
  unfold updateBest
  split_ifs <;> simp

private theorem fold_best_mem (l : List (ℚ × ℕ)) (a : Best) :
    l.foldl updateBest a = a ∨ ∃ x ∈ l, l.foldl updateBest a = (true, x) := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    rw [List.foldl_cons]
    rcases ih (updateBest a x) with h | ⟨y, hy, h⟩
    · rcases updateBest_eq_or a x with h₁ | h₁
      · exact Or.inl (h.trans h₁)
      · exact Or.inr ⟨x, List.mem_cons_self, h.trans h₁⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

private theorem pc_foldBest : PolyComputable (Codec.list candidateCodec) bestCodec
    (fun l => l.foldl updateBest (false, 0, 0)) := by
  have h : PolyComputable (Codec.bool.prod (bestCodec.prod candidateCodec)) bestCodec
      (fun x => updateBest x.2.1 x.2.2) := pc_updateBest.comp snd
  have hfold := pc_foldl (f := fun (_ : Bool) => updateBest) h (X + 3) (by
    intro b a l k hk
    rcases fold_best_mem (l.take k) a with ha | ⟨x, hx, he⟩
    · rw [ha]
      simp only [eval_add, eval_X, eval_ofNat, Codec.prod_encode_length, Codec.bool_encode]
      omega
    · have hm : x ∈ l := List.mem_of_mem_take hx
      have hlen := list_encode_mem_le candidateCodec hm
      simp only [candidateCodec, Codec.prod_encode_length] at hlen
      rw [he]
      simp only [bestCodec, candidateCodec, Codec.prod_encode_length, Codec.bool_encode,
        List.length_cons, List.length_nil, eval_add, eval_X, eval_ofNat]
      omega)
  exact hfold.comp ((const false).pair ((const (false, 0, 0)).pair id))

private def bestOfOption {n : ℕ} (f : Fin n → ℚ) (a : Option (Fin n)) : Best :=
  match a with
  | none => (false, 0, 0)
  | some k => (true, f k, k.val)

private theorem updateBest_encoded {n : ℕ} (f : Fin n → ℚ) (a : Option (Fin n)) (b : Fin n) :
    updateBest (bestOfOption f a) (f b, b.val) =
      bestOfOption f (List.argAux (fun b c => f c < f b) a b) := by
  cases a with
  | none => rfl
  | some k =>
    by_cases h : f k < f b <;> simp [updateBest, bestOfOption, List.argAux, h]

private theorem foldBest_encoded {n : ℕ} (f : Fin n → ℚ) (l : List (Fin n))
    (a : Option (Fin n)) :
    (l.map (fun j => (f j, j.val))).foldl updateBest (bestOfOption f a) =
      bestOfOption f (l.foldl (List.argAux (fun b c => f c < f b)) a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, updateBest_encoded, ih]

private def runtimeMaxColumn (n : ℕ) (P : List (List ℚ)) : List ℚ :=
  column n P ((columnCandidates n P).foldl updateBest (false, 0, 0)).2.2

private theorem pc_runtimeMaxColumn :
    PolyComputable columnEnv runVecCodec (fun x => runtimeMaxColumn x.1 x.2) :=
  pc_column.comp (id.pair (snd.comp (snd.comp (pc_foldBest.comp pc_columnCandidates))))

private theorem runtimeMaxColumn_ofFn {n : ℕ} (P : Matrix (Fin n) (Fin n) ℚ) :
    runtimeMaxColumn n (List.ofFn fun i => List.ofFn (P i)) = List.ofFn (KSLocal.maxColumn P) := by
  have hbest :
      ((List.finRange n).map (fun j => (KSLocal.colNormSq P j, j.val))).foldl
        updateBest (false, 0, 0) =
        bestOfOption (KSLocal.colNormSq P) ((List.finRange n).argmax (KSLocal.colNormSq P)) :=
    foldBest_encoded _ _ none
  rw [runtimeMaxColumn, columnCandidates_ofFn, hbest, KSLocal.maxColumn]
  cases h : (List.finRange n).argmax (KSLocal.colNormSq P) with
  | none =>
    have he := congrArg List.length (List.argmax_eq_none.mp h)
    simp only [List.length_finRange, List.length_nil] at he
    subst n
    rfl
  | some j => exact column_ofFn P j

end Column

section Assembly

private abbrev anchorCodec := unaryCodec.prod runGridCodec

private def normalizeColumn (k : ℕ) (v : List ℚ) : List ℚ :=
  runVecScale (1 / (KSLocal.sqrtBisect (vectorSquareSum v) (2 * k)).2) v

private theorem pc_normalizeColumn :
    PolyComputable (unaryCodec.prod runVecCodec) runVecCodec (fun x => normalizeColumn x.1 x.2) := by
  let c := unaryCodec.prod runVecCodec
  have hk : PolyComputable c unaryCodec (fun x => 2 * x.1) :=
    pc_unaryMul.comp ((const 2).pair fst)
  have hv : PolyComputable c runVecCodec Prod.snd := snd
  have ho := snd.comp (pc_sqrtBisect.comp ((pc_vectorSquareSum.comp hv).pair hk))
  exact pc_runVecScale.comp ((ratArithContract.div.comp ((const 1).pair ho)).pair hv)

private theorem normalizeColumn_ofFn {n : ℕ} (k : ℕ) (v : Fin n → ℚ) :
    normalizeColumn k (List.ofFn v) = List.ofFn fun i =>
      v i / (KSLocal.sqrtBisect (∑ j, v j ^ 2) (2 * k)).2 := by
  rw [normalizeColumn, vectorSquareSum_ofFn, runVecScale_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [div_eq_mul_inv, one_mul, mul_comm]

private def powerWord (r : ℚ) (x : ℕ × List (List ℚ)) : List Bool :=
  bitPair (runGridCodec.encode x.2)
    ((Codec.list Codec.bool).encode (List.replicate (KSLocal.anchorExponent r x.1) true))

private theorem pc_powerWord (r : ℚ) : PolyComputable anchorCodec Codec.bits (powerWord r) := by
  have hg : PolyComputable anchorCodec Codec.bits (fun x => runGridCodec.encode x.2) :=
    (pc_runEncode runGridCodec).comp snd
  have hk := (pc_a24Replicate Codec.bool true).comp ((pc_anchorExponent r).comp
    (fst : PolyComputable anchorCodec unaryCodec Prod.fst))
  have hw := (pc_runEncode (Codec.list Codec.bool)).comp hk
  exact (pc_runEncode (Codec.bits.prod Codec.bits)).comp (hg.pair hw)

private theorem powerWord_ofFn (r : ℚ) {n : ℕ} (Xbar : Matrix (Fin n) (Fin n) ℚ) :
    powerWord r (n, List.ofFn fun i => List.ofFn (Xbar i)) =
      PolyMatrix.powerInputCodec.encode
        (PolyMatrix.encodeRect Xbar, List.replicate (KSLocal.anchorExponent r n) true) := by
  simp only [powerWord, PolyMatrix.powerInputCodec, Codec.prod_encode, runGridCodec_ofFn,
    gridCodec_encodeRect_eq_encQMat]

/-- The normalized maximal column of the exact frozen matrix power is uniformly computable. -/
theorem poly_rationalAnchor (r : ℚ) :
    ∃ f : ℕ × List (List ℚ) → List ℚ, PolyComputable anchorCodec runVecCodec f ∧
      ∀ (n : ℕ) (Xbar : Matrix (Fin n) (Fin n) ℚ),
        f (n, List.ofFn fun i => List.ofFn (Xbar i)) = List.ofFn (KSLocal.rationalAnchor Xbar r) := by
  obtain ⟨powQ, hpow, epow⟩ := PolyMatrix.poly_matrix_pow
  have hP := pc_readGrid.comp ((pc_runBits hpow).comp (pc_powerWord r))
  have hn : PolyComputable anchorCodec unaryCodec Prod.fst := fst
  have hk := (pc_anchorExponent r).comp hn
  have hcol := pc_runtimeMaxColumn.comp (hn.pair hP)
  refine ⟨_, pc_normalizeColumn.comp (hk.pair hcol), ?_⟩
  intro n Xbar
  change normalizeColumn (KSLocal.anchorExponent r n)
    (runtimeMaxColumn n (readGrid (powQ (powerWord r (n, List.ofFn fun i => List.ofFn (Xbar i)))))) = _
  rw [powerWord_ofFn, epow, gridCodec_encodeRect_eq_encQMat, readGrid_encQMat,
    runtimeMaxColumn_ofFn, normalizeColumn_ofFn]
  rfl

/-- The raw bit interface for the exact anchor on a unary dimension and quoted matrix. -/
theorem poly_rationalAnchorWord (r : ℚ) :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ (n : ℕ) (Xbar : Matrix (Fin n) (Fin n) ℚ),
        f (bitPair (unary n) (encQMat Xbar)) = encQVec (KSLocal.rationalAnchor Xbar r) := by
  obtain ⟨g, hg, eg⟩ := poly_rationalAnchor r
  obtain ⟨f, hf, ef⟩ := hg
  refine ⟨f, hf, fun n Xbar => ?_⟩
  have e := ef (n, List.ofFn fun i => List.ofFn (Xbar i))
  simpa only [anchorCodec, Codec.prod_encode, unaryCodec_encode, unary,
    runGridCodec_ofFn, eg n Xbar, runVecCodec_ofFn] using e

end Assembly

end PurePrivacy1694.KST81.A26
