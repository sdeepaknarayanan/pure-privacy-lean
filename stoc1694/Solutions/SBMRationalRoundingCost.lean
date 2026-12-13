import Solutions.SBMSpectralPower
import Solutions.KSA26AnchorCost
import Solutions.KSA27VectorCost

/-! Polynomial bit cost of the exact rational power-column algorithm. -/

namespace PurePrivacy1694.SBMPartial

open KST81 KST81.A24 KST81.A27 PolyComputable Polynomial
open scoped Matrix

private abbrev inputCodec := (unaryCodec.prod ratCodec).prod grid

private theorem pc_spectralExponent :
    PolyComputable (unaryCodec.prod ratCodec) unaryCodec (fun x => spectralExponent x.1 x.2) := by
  have hn := pc_runNatRat.comp (pc_unaryToNat.comp
    (fst : PolyComputable (unaryCodec.prod ratCodec) unaryCodec Prod.fst))
  have hfour := ratArithContract.mul.comp ((const (4 : ℚ)).pair hn)
  have hdiv := ratArithContract.div.comp (hfour.pair snd)
  have hceil := pc_runNatCeil.comp hdiv
  have hpred := (nat_sub.comp (id.pair (const 1))).comp hceil
  have hsize : PolyComputable Codec.nat unaryCodec Nat.size :=
    (pc_runBitsToUnary.comp nat_toBits).congr Nat.size_eq_bits_len
  exact hsize.comp hpred

private def powerInput (x : (ℕ × ℚ) × List (List ℚ)) : List Bool :=
  bitPair (grid.encode x.2)
    ((Codec.list Codec.bool).encode (List.replicate (spectralExponent x.1.1 x.1.2) true))

private theorem pc_powerInput : PolyComputable inputCodec Codec.bits powerInput :=
  (pc_runEncode (Codec.bits.prod Codec.bits)).comp
    (((pc_runEncode grid).comp snd).pair
      ((pc_runEncode (Codec.list Codec.bool)).comp
        ((pc_a24Replicate Codec.bool true).comp (pc_spectralExponent.comp fst))))

private theorem powerInput_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (α : ℚ) :
    powerInput ((n, α), PolyMatrix.encodeRect X) =
      PolyMatrix.powerInputCodec.encode
        (PolyMatrix.encodeRect X, List.replicate (spectralExponent n α) true) := by
  have hg : grid.encode (PolyMatrix.encodeRect X) = KST81.encQMat X := runGridCodec_ofFn X
  simp only [powerInput, PolyMatrix.powerInputCodec, Codec.prod_encode, hg,
    gridCodec_encodeRect_eq_encQMat]

private abbrev ColumnsEnv := ℕ × List (List ℚ) × List (List ℚ)
private abbrev columnsEnvCodec := unaryCodec.prod (grid.prod grid)

private def column (n : ℕ) (P : List (List ℚ)) (j : ℕ) : List ℚ :=
  (List.range n).map (fun i => getGrid P i j)

private theorem column_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    column n (PolyMatrix.encodeRect M) j.val = List.ofFn (fun i => M i j) := by
  rw [column, a24Range_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => getGrid_ofFn M i j)

private theorem pc_column :
    PolyComputable ((unaryCodec.prod grid).prod Codec.nat) vec
      (fun x => column x.1.1 x.1.2 x.2) := by
  let c := (unaryCodec.prod grid).prod Codec.nat
  have hentry : PolyComputable (c.prod Codec.nat) ratCodec
      (fun x => getGrid x.1.1.2 x.2 x.1.2) :=
    pc_getGrid.comp ((snd.comp (fst.comp fst)).pair (snd.pair (snd.comp fst)))
  have hi : PolyComputable c (Codec.list Codec.nat) (fun x => List.range x.1.1) :=
    pc_a24Indices.comp (fst.comp fst)
  exact (pc_map (g := fun e i => getGrid e.1.2 i e.2) hentry).comp (id.pair hi)

private abbrev Candidate := Bool × ℚ × List ℚ
private abbrev candidateCodec := Codec.bool.prod (ratCodec.prod vec)

private def candidate (X : List (List ℚ)) (y : List ℚ) : Candidate :=
  let den := dot y y
  (decide (0 < den), dot y (matVec X y) / den, y)

private theorem pc_candidate :
    PolyComputable (grid.prod vec) candidateCodec (fun x => candidate x.1 x.2) := by
  have hden := pc_dot.comp
    ((snd : PolyComputable (grid.prod vec) vec Prod.snd).pair snd)
  have hpos := pc_ratLt.comp ((const (0 : ℚ)).pair hden)
  have hnum := pc_dot.comp ((snd : PolyComputable (grid.prod vec) vec Prod.snd).pair pc_matVec)
  exact hpos.pair ((ratArithContract.div.comp (hnum.pair hden)).pair snd)

private theorem candidate_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    candidate (PolyMatrix.encodeRect X) (List.ofFn y) =
      (decide (0 < spectralSqNorm y), spectralRayleigh X y, List.ofFn y) := by
  simp only [candidate, PolyMatrix.encodeRect]
  rw [matVec_ofFn (fun i j => X i j) y]
  simp only [dot_ofFn, pow_two, spectralSqNorm, spectralRayleigh, Matrix.mulVec, dotProduct]

private def candidates (x : ColumnsEnv) : List Candidate :=
  (List.range x.1).map (fun j => candidate x.2.1 (column x.1 x.2.2 j))

private abbrev oneCandidateCodec := columnsEnvCodec.prod Codec.nat

private theorem pc_candidateColumn :
    PolyComputable oneCandidateCodec vec (fun x => column x.1.1 x.1.2.2 x.2) := by
  have hn : PolyComputable oneCandidateCodec unaryCodec (fun x => x.1.1) := fst.comp fst
  have hp : PolyComputable oneCandidateCodec grid (fun x => x.1.2.2) := snd.comp (snd.comp fst)
  have hi : PolyComputable oneCandidateCodec Codec.nat Prod.snd := snd
  exact pc_column.comp ((hn.pair hp).pair hi)

private theorem pc_oneCandidate :
    PolyComputable oneCandidateCodec candidateCodec
      (fun x => candidate x.1.2.1 (column x.1.1 x.1.2.2 x.2)) := by
  have hm : PolyComputable oneCandidateCodec grid (fun x => x.1.2.1) := fst.comp (snd.comp fst)
  have hp : PolyComputable oneCandidateCodec (grid.prod vec)
      (fun x => (x.1.2.1, column x.1.1 x.1.2.2 x.2)) := hm.pair pc_candidateColumn
  exact (pc_candidate.comp hp).congr (fun _ => rfl)

private theorem pc_mapCandidates :
    PolyComputable (columnsEnvCodec.prod (Codec.list Codec.nat))
      (Codec.list candidateCodec) (fun x => x.2.map
        (fun j => candidate x.1.2.1 (column x.1.1 x.1.2.2 j))) :=
  pc_map (g := fun (x : ColumnsEnv) j => candidate x.2.1 (column x.1 x.2.2 j))
    pc_oneCandidate

private theorem pc_candidates :
    PolyComputable columnsEnvCodec (Codec.list candidateCodec) candidates := by
  have harg : PolyComputable columnsEnvCodec (columnsEnvCodec.prod (Codec.list Codec.nat))
      (fun x => (x, List.range x.1)) := id.pair (pc_a24Indices.comp fst)
  exact (pc_mapCandidates.comp harg).congr (fun _ => rfl)

private def updateBest (a b : Candidate) : Candidate :=
  if b.1 then
    if a.1 then if a.2.1 < b.2.1 then b else a
    else b
  else a

private theorem pc_updateBest :
    PolyComputable (candidateCodec.prod candidateCodec) candidateCodec (fun x => updateBest x.1 x.2) := by
  let c := candidateCodec.prod candidateCodec
  have ha : PolyComputable c Codec.bool (fun x => x.1.1) := fst.comp fst
  have hb : PolyComputable c Codec.bool (fun x => x.2.1) := fst.comp snd
  have hlt : PolyComputable c Codec.bool (fun x => decide (x.1.2.1 < x.2.2.1)) :=
    pc_ratLt.comp ((fst.comp (snd.comp fst)).pair (fst.comp (snd.comp snd)))
  exact (cond hb (cond ha (cond hlt snd fst) snd) fst).congr fun x => by
    simp only [updateBest, Bool.cond_eq_ite, decide_eq_true_eq]

private theorem foldBest_mem (l : List Candidate) (a : Candidate) :
    l.foldl updateBest a = a ∨ l.foldl updateBest a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    rw [List.foldl_cons]
    rcases ih (updateBest a x) with h | h
    · have hs : updateBest a x = a ∨ updateBest a x = x := by
        unfold updateBest
        split_ifs <;> simp
      rcases hs with ha | hx
      · exact Or.inl (h.trans ha)
      · exact Or.inr (by rw [h, hx]; simp)
    · exact Or.inr (List.mem_cons_of_mem _ h)

private def emptyCandidate : Candidate := (false, 0, [])

private theorem pc_foldBest : PolyComputable (Codec.list candidateCodec) candidateCodec
    (fun l => l.foldl updateBest emptyCandidate) := by
  have h : PolyComputable (Codec.bool.prod (candidateCodec.prod candidateCodec)) candidateCodec
      (fun x => updateBest x.2.1 x.2.2) := pc_updateBest.comp snd
  have hfold := pc_foldl (f := fun (_ : Bool) => updateBest) h (X + 3) (by
    intro b a l k hk
    rcases foldBest_mem (l.take k) a with ha | hm
    · rw [ha]
      simp only [eval_add, eval_X, eval_ofNat, Codec.prod_encode_length, Codec.bool_encode]
      omega
    · have hlen := list_encode_mem_le candidateCodec (List.mem_of_mem_take hm)
      have hlist : ((Codec.list candidateCodec).encode l).length ≤
          ((Codec.bool.prod (candidateCodec.prod (Codec.list candidateCodec))).encode (b, a, l)).length := by
        simp only [Codec.prod_encode_length]
        omega
      simp only [eval_add, eval_X, eval_ofNat]
      exact hlen.trans (hlist.trans (Nat.le_add_right _ _)))
  exact hfold.comp ((const false).pair ((const emptyCandidate).pair id))

private def signs (v : List ℚ) : List Bool := v.map (fun q => decide (0 ≤ q))

private theorem pc_signs : PolyComputable vec (Codec.list Codec.bool) signs := by
  have hs : PolyComputable (Codec.bool.prod ratCodec) Codec.bool (fun x => decide (0 ≤ x.2)) :=
    ratArithContract.le.comp ((const 0).pair snd)
  exact (pc_map (g := fun (_ : Bool) q => decide (0 ≤ q)) hs).comp ((const false).pair id)

private def runSigns (n : ℕ) (a : Candidate) : List Bool :=
  if a.1 then signs a.2.2 else List.replicate n true

private theorem pc_runSigns : PolyComputable (unaryCodec.prod candidateCodec) Codec.bits
    (fun x => runSigns x.1 x.2) := by
  have hstatus := fst.comp (snd : PolyComputable (unaryCodec.prod candidateCodec) candidateCodec Prod.snd)
  have hsigns := pc_signs.comp (snd.comp (snd.comp
    (snd : PolyComputable (unaryCodec.prod candidateCodec) candidateCodec Prod.snd)))
  exact (pc_runBoolWord.comp (cond hstatus hsigns
    ((pc_a24Replicate Codec.bool true).comp fst))).congr (fun _ => by
      simp only [runSigns, Bool.cond_eq_ite])

private def asCandidate {n : ℕ} (X P : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) : Candidate :=
  let y := fun i => P i j
  (decide (0 < spectralSqNorm y), spectralRayleigh X y, List.ofFn y)

private def fromIndex {n : ℕ} (X P : Matrix (Fin n) (Fin n) ℚ) : Option (Fin n) → Candidate
  | none => emptyCandidate
  | some j => asCandidate X P j

private theorem updateBest_eq {n : ℕ} (X P : Matrix (Fin n) (Fin n) ℚ)
    (a : Option (Fin n)) (j : Fin n)
    (ha : ∀ k ∈ a, 0 < spectralSqNorm (fun i => P i k)) :
    updateBest (fromIndex X P a) (asCandidate X P j) =
      fromIndex X P (if 0 < spectralSqNorm (fun i => P i j) then
        List.argAux (fun b c => spectralRayleigh X (fun i => P i c) <
          spectralRayleigh X (fun i => P i b)) a j else a) := by
  by_cases hj : 0 < spectralSqNorm (fun i => P i j)
  · cases a with
    | none => simp [fromIndex, updateBest, asCandidate, List.argAux, hj, emptyCandidate]
    | some k =>
      have hk := ha k (by simp)
      by_cases hr : spectralRayleigh X (fun i => P i k) < spectralRayleigh X (fun i => P i j)
      all_goals simp [fromIndex, updateBest, asCandidate, List.argAux, hj, hk, hr]
  · simp [updateBest, asCandidate, hj]

private theorem foldBest_eq {n : ℕ} (X P : Matrix (Fin n) (Fin n) ℚ)
    (l : List (Fin n)) (a : Option (Fin n))
    (ha : ∀ k ∈ a, 0 < spectralSqNorm (fun i => P i k)) :
    (l.map (asCandidate X P)).foldl updateBest (fromIndex X P a) =
      fromIndex X P ((l.filter fun j => 0 < spectralSqNorm (fun i => P i j)).foldl
        (List.argAux (fun b c => spectralRayleigh X (fun i => P i c) <
          spectralRayleigh X (fun i => P i b))) a) := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.foldl_cons, updateBest_eq X P a j ha, List.filter_cons]
    by_cases hj : 0 < spectralSqNorm (fun i => P i j)
    · simp only [hj, if_true, decide_true, List.foldl_cons]
      apply ih
      intro k hk
      cases a with
      | none =>
        have hmem : k ∈ some j := by simpa [List.argAux] using hk
        simpa [Option.mem_some_iff.mp hmem] using hj
      | some a =>
        change k ∈ (if spectralRayleigh X (fun i => P i a) <
          spectralRayleigh X (fun i => P i j) then some j else some a) at hk
        split at hk
        · have hjk : j = k := Option.mem_some_iff.mp hk
          simpa [← hjk] using hj
        · exact ha k hk
    · simpa only [hj, if_false, decide_false, Bool.false_eq_true] using ih a ha

private theorem runSigns_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (α : ℚ) :
    let k := spectralExponent n α
    runSigns n ((candidates (n, PolyMatrix.encodeRect X, PolyMatrix.encodeRect (X ^ k))).foldl
      updateBest emptyCandidate) = List.ofFn (spectralRound X α) := by
  let k := spectralExponent n α
  let P := X ^ k
  change runSigns n ((candidates (n, PolyMatrix.encodeRect X, PolyMatrix.encodeRect P)).foldl
      updateBest emptyCandidate) = _
  have hc : candidates (n, PolyMatrix.encodeRect X, PolyMatrix.encodeRect P) =
      (List.finRange n).map (asCandidate X P) := by
    rw [candidates, a24Range_ofFn, List.map_ofFn, List.ofFn_eq_map]
    congr 1
    funext j
    rw [Function.comp_apply, column_eq, candidate_eq]
    rfl
  have hfold := foldBest_eq X P (List.finRange n) none (by simp)
  rw [hc, show emptyCandidate = fromIndex X P none by rfl, hfold]
  change runSigns n (fromIndex X P (spectralIndex X k)) =
    List.ofFn (match spectralIndex X k with
      | none => fun _ => true
      | some j => fun i => decide (0 ≤ P i j))
  cases hj : spectralIndex X k with
  | none => simp [runSigns, fromIndex, emptyCandidate, List.ofFn_const]
  | some j =>
    have hpos : 0 < spectralSqNorm (fun i => P i j) := (spectralIndex_spec X k hj).1
    simp only [runSigns, fromIndex, asCandidate, hpos, decide_true, if_true, signs,
      List.map_ofFn, Function.comp_def]

/-- Uniform deterministic bit-complexity for Corollary A.20. The input contains
the unary dimension, the canonical rational accuracy, and the matrix. -/
theorem poly_spectralRound :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (α : ℚ),
        f (bitPair (bitPair (List.replicate n true) (Cited.encRat α)) (KST81.encQMat X)) =
          List.ofFn (spectralRound X α) := by
  obtain ⟨pow, hp, ep⟩ := PolyMatrix.poly_matrix_pow
  have hP := pc_readGrid.comp ((pc_runBits hp).comp pc_powerInput)
  have hn : PolyComputable inputCodec unaryCodec (fun x => x.1.1) := fst.comp fst
  have hX : PolyComputable inputCodec grid Prod.snd := snd
  have h := pc_runSigns.comp
    (hn.pair (pc_foldBest.comp (pc_candidates.comp (hn.pair (hX.pair hP)))))
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, fun {n} X α => ?_⟩
  have e := he ((n, α), PolyMatrix.encodeRect X)
  dsimp only [Function.comp_def] at e
  rw [powerInput_eq, ep, gridCodec_encodeRect_eq_encQMat, readGrid_encQMat] at e
  change f (inputCodec.encode ((n, α), PolyMatrix.encodeRect X)) =
    runSigns n ((candidates (n, PolyMatrix.encodeRect X,
      PolyMatrix.encodeRect (X ^ spectralExponent n α))).foldl updateBest emptyCandidate) at e
  rw [runSigns_eq X α] at e
  have hg : grid.encode (PolyMatrix.encodeRect X) = KST81.encQMat X := runGridCodec_ofFn X
  simpa only [inputCodec, Codec.prod_encode, unaryCodec_encode, hg, ratCodec_encode] using e

end PurePrivacy1694.SBMPartial
