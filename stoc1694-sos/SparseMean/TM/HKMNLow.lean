import SparseMean.TM.HKMNEval

/-!
# The low-ball center of the deficit score in polynomial time (`hLo`)

`Lo Cst.dp solve` (`TM/HKMNInstance.lean`) runs the profile search with the solver on
`profProblem`, and reads the center from the solver's output at the upper end `T_hi`. Its
restatement `LoR C solve` is extensionally equal to it on **every** input (`LoR_eq`) and computable
in polynomial time (`LoR_polyTime`), for every `solve` computed within `timeBound C`, as for the
evaluator (`TM/HKMNEval.lean`): the solver calls go through `solve8 C solve`, equal to `solve` on the
degree-8 profile programs (`profGen_degree`); the slack is the capped one, equal to the slack at
every threshold the search queries and at `T_hi ∈ [0, n]` (`bsearchLH_snd_mem`); the center is
`centerListL` (`centerList_eq`). The search has `⌈log₂ ⌈2n⌉⌉` halvings.

**`comp_Lo`**: `Lo Cst.dp solve` runs within `K (|(p, Y)| + size p + 1)^E` on every input, the form
of `HKMNScore.Hyp.lowBall`.
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Assembly SparseMean.Bit

namespace SparseMean.TM

/-- The low-ball function's inputs `(p, Y)`. -/
abbrev LoIn := SP Cst × List (List ℚ)

/-- Its input encoding, in cslib-frontier's encodings. -/
abbrev encLoIn' : LoIn ↪ List Bool := encPair encSP (encList (encList encRat))

theorem encLoIn_eq : encSIn encSP encRec = encLoIn' := by ext a; rfl

/-- The profile program at the threshold `T`, as a solver input. -/
def profGenL (b : LoIn) (T : ℚ) : Input :=
  profGen ((((Cst.dp b.1.1).n, (Cst.dp b.1.1).d, (Cst.dp b.1.1).k, (Cst.dp b.1.1).m,
      (Cst.dp b.1.1).k),
    ((Cst.dp b.1.1).R, b.1.2.2, (Cst.dp b.1.1).psiB, (Cst.dp b.1.1).ball),
    (b.1.2.1, b.2), (T, (Cst.dp b.1.1).sb),
    (slackC (Cst.dp b.1.1).nuc (Cst.dp b.1.1).kappa (Cst.dp b.1.1).n T,
      (Cst.dp b.1.1).nuc / (2 * ((Cst.dp b.1.1).kappa : ℚ)))))

/-- **The profile test**, with the cut-off solver and the capped slack. -/
def profTestL (C : ℕ) (solve : Input → Output) (b : LoIn) (T : ℚ) : Bool :=
  (solve8 C solve (profGenL b T)).isSome

/-- The upper end `T_hi` of the profile search. -/
def loThrL (C : ℕ) (solve : Input → Output) (b : LoIn) : ℚ :=
  (bLH (profTestL C solve) (b, ((Cst.dp b.1.1).n, Deficit.bsearchSteps (Cst.dp b.1.1).n 1))).2

/-- **The restated low-ball function.** -/
def LoR (C : ℕ) (solve : Input → Output) (b : LoIn) : List ℚ :=
  if (validB b.1 && decide (b.2.length = (Cst.dp b.1.1).n)) = true then
    if profTestL C solve b (Cst.dp b.1.1).n = true then
      centerListL (Cst.dp b.1.1).n (Cst.dp b.1.1).d (Cst.dp b.1.1).m b.1.2.1
        (solve8 C solve (profGenL b (loThrL C solve b)))
    else List.replicate (Cst.dp b.1.1).m 0
  else List.replicate (Cst.dp b.1.1).m 0

/-! ### The restatement is the low-ball function -/

theorem profGen_eqL (C : ℕ) (solve : Input → Output) (b : LoIn) {T : ℚ} (h0 : 0 ≤ T)
    (h1 : T ≤ (Cst.dp b.1.1).n) :
    solve (profProblem (Cst.dp b.1.1).n (Cst.dp b.1.1).d (Cst.dp b.1.1).k (qpar Cst.dp b.1)
        (dataQ (Cst.dp b.1.1).n (Cst.dp b.1.1).d b.2) T (Cst.dp b.1.1).sb,
        slackQ (qpar Cst.dp b.1) T, gsLo (qpar Cst.dp b.1)) =
      solve8 C solve (profGenL b T) := by
  rw [profGen_eq (qpar Cst.dp b.1) (Xq := dataQ (Cst.dp b.1.1).n (Cst.dp b.1.1).d b.2)
    (k := (Cst.dp b.1.1).k) T (Cst.dp b.1.1).sb (slackQ (qpar Cst.dp b.1) T) (gsLo (qpar Cst.dp b.1))
    (AL := b.1.2.1) (XL := b.2) (fun _ _ => rfl) (fun _ _ => rfl),
    ← solve8_eq C solve (profGen_degree _),
    slackQ_eq_slackC (qpar Cst.dp b.1) (Cst.dp b.1.1).n h0 h1]
  rfl

theorem profTest_eqL (C : ℕ) (solve : Input → Output) (b : LoIn) {T : ℚ} (h0 : 0 ≤ T)
    (h1 : T ≤ (Cst.dp b.1.1).n) :
    profTest solve (Cst.dp b.1.1).n (Cst.dp b.1.1).d (Cst.dp b.1.1).k (qpar Cst.dp b.1)
        (dataQ (Cst.dp b.1.1).n (Cst.dp b.1.1).d b.2) (Cst.dp b.1.1).sb T =
      profTestL C solve b T := by
  unfold profTest profTestL
  rw [profGen_eqL C solve b h0 h1]

theorem loThr_eqL (C : ℕ) (solve : Input → Output) (b : LoIn) :
    loThr solve (Cst.dp b.1.1).n (Cst.dp b.1.1).d (Cst.dp b.1.1).k (qpar Cst.dp b.1)
        (dataQ (Cst.dp b.1.1).n (Cst.dp b.1.1).d b.2) (Cst.dp b.1.1).sb = loThrL C solve b := by
  unfold loThr loThrL bLH
  rw [bsearchLH_congr (fun T h0 h1 => profTest_eqL C solve b h0 h1)]

/-- **The restated low-ball function is the low-ball function**, on every input. -/
theorem LoR_eq (C : ℕ) (solve : Input → Output) (b : LoIn) : LoR C solve b = Lo Cst.dp solve b := by
  unfold LoR Lo
  rw [ite_validLen]
  congr 1
  unfold loCenter
  rw [profTest_eqL C solve b (Nat.cast_nonneg _) le_rfl]
  congr 1
  have hmem : 0 ≤ loThr solve (Cst.dp b.1.1).n (Cst.dp b.1.1).d (Cst.dp b.1.1).k (qpar Cst.dp b.1)
        (dataQ (Cst.dp b.1.1).n (Cst.dp b.1.1).d b.2) (Cst.dp b.1.1).sb ∧
      loThr solve (Cst.dp b.1.1).n (Cst.dp b.1.1).d (Cst.dp b.1.1).k (qpar Cst.dp b.1)
        (dataQ (Cst.dp b.1.1).n (Cst.dp b.1.1).d b.2) (Cst.dp b.1.1).sb ≤ (Cst.dp b.1.1).n :=
    bsearchLH_snd_mem _ _ _
  rw [profGen_eqL C solve b hmem.1 hmem.2, loThr_eqL C solve b,
    centerList_eq (Cst.dp b.1.1).n (Cst.dp b.1.1).d (A := (qpar Cst.dp b.1).A) (AL := b.1.2.1)
      (fun _ _ => rfl)]

/-! ### Polynomial time -/

section Cert

variable {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
  (hs : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
    (fun x ↦ timeBound C x + (encInput x).length))
include hC hs

omit hC hs in
theorem profGenL_polyTime :
    ComputableInPolyTime (fun q : LoIn × ℚ => profGenL q.1 q.2) (encPair encLoIn' encRat) encInS := by
  have hp : ComputableInPolyTime (fun q : LoIn × ℚ => q.1.1) (encPair encLoIn' encRat) encSP := by
    polytime
  have hY : ComputableInPolyTime (fun q : LoIn × ℚ => q.1.2) (encPair encLoIn' encRat)
      (encList (encList encRat)) := by polytime
  have hT : ComputableInPolyTime (fun q : LoIn × ℚ => q.2) (encPair encLoIn' encRat) encRat := by
    polytime
  have hn : ComputableInPolyTime (fun q : LoIn × ℚ => (Cst.dp q.1.1.1).n) (encPair encLoIn' encRat)
      encUnary := by polytime
  have hd : ComputableInPolyTime (fun q : LoIn × ℚ => (Cst.dp q.1.1.1).d) (encPair encLoIn' encRat)
      encUnary := by polytime
  have hk : ComputableInPolyTime (fun q : LoIn × ℚ => (Cst.dp q.1.1.1).k) (encPair encLoIn' encRat)
      encUnary := by polytime
  have hm : ComputableInPolyTime (fun q : LoIn × ℚ => (Cst.dp q.1.1.1).m) (encPair encLoIn' encRat)
      encUnary := by polytime
  have hκ : ComputableInPolyTime (fun q : LoIn × ℚ => (Cst.dp q.1.1.1).kappa)
      (encPair encLoIn' encRat) encUnary := by polytime
  have hκq := unaryCastQ_polyTime' hκ
  have hsl := slackC_polyTime' (nuc := fun q : LoIn × ℚ => (Cst.dp q.1.1.1).nuc) (by polytime)
    hκ hn hT
  have hx : ComputableInPolyTime (fun q : LoIn × ℚ =>
      ((((Cst.dp q.1.1.1).n, (Cst.dp q.1.1.1).d, (Cst.dp q.1.1.1).k, (Cst.dp q.1.1.1).m,
          (Cst.dp q.1.1.1).k),
        ((Cst.dp q.1.1.1).R, q.1.1.2.2, (Cst.dp q.1.1.1).psiB, (Cst.dp q.1.1.1).ball),
        (q.1.1.2.1, q.1.2), (q.2, (Cst.dp q.1.1.1).sb),
        (slackC (Cst.dp q.1.1.1).nuc (Cst.dp q.1.1.1).kappa (Cst.dp q.1.1.1).n q.2,
          (Cst.dp q.1.1.1).nuc / (2 * ((Cst.dp q.1.1.1).kappa : ℚ)))) : DefIn))
      (encPair encLoIn' encRat) encDefIn := by
    polytime
  exact profGen_polyTime.comp hx

theorem profTestL_polyTime :
    ComputableInPolyTime (fun q : LoIn × ℚ => profTestL C solve q.1 q.2) (encPair encLoIn' encRat)
      encBool := by
  have hout := solve8_polyTime' hC hs profGenL_polyTime
  unfold profTestL
  polytime

theorem LoR_polyTime : ComputableInPolyTime (LoR C solve) encLoIn' (encList encRat) := by
  have hp : ComputableInPolyTime (fun b : LoIn => b.1) encLoIn' encSP := by polytime
  have hn : ComputableInPolyTime (fun b : LoIn => (Cst.dp b.1.1).n) encLoIn' encUnary := by polytime
  have hd : ComputableInPolyTime (fun b : LoIn => (Cst.dp b.1.1).d) encLoIn' encUnary := by polytime
  have hm : ComputableInPolyTime (fun b : LoIn => (Cst.dp b.1.1).m) encLoIn' encUnary := by polytime
  have hA : ComputableInPolyTime (fun b : LoIn => b.1.2.1) encLoIn' (encList (encList encRat)) := by
    polytime
  have hlen : ComputableInPolyTime (fun b : LoIn => b.2.length) encLoIn' encUnary := by polytime
  have hv : ComputableInPolyTime (fun b : LoIn => validB b.1 && decide (b.2.length =
      (Cst.dp b.1.1).n)) encLoIn' encBool := by
    have h1 := validB_polyTime' hp
    have h2 := ComputableInPolyTime.unary_eq' hlen hn
    polytime
  have hsteps : ComputableInPolyTime (fun b : LoIn => Deficit.bsearchSteps (Cst.dp b.1.1).n 1)
      encLoIn' encUnary := by
    unfold Deficit.bsearchSteps
    have hc : ComputableInPolyTime (fun b : LoIn => ⌈2 * ((Cst.dp b.1.1).n : ℚ) / 1⌉₊)
        encLoIn' encNat := MaxCut.TM.natCeil_polyTime' (by have := unaryCastQ_polyTime' hn; polytime)
    exact ComputableInPolyTime.binary_clog_two.comp hc
  have ht := profTestL_polyTime hC hs
  have hthr : ComputableInPolyTime (loThrL C solve) encLoIn' encRat :=
    (ComputableInPolyTime.snd encRat encRat).comp
      ((bLH_polyTime ht).comp (ComputableInPolyTime.id'.prod (hn.prod hsteps)))
  have hpair : ComputableInPolyTime (fun b : LoIn => (b, ((Cst.dp b.1.1).n : ℚ))) encLoIn'
      (encPair encLoIn' encRat) := ComputableInPolyTime.id'.prod (unaryCastQ_polyTime' hn)
  have htn : ComputableInPolyTime (fun b : LoIn => profTestL C solve b (Cst.dp b.1.1).n) encLoIn'
      encBool := ComputableInPolyTime.comp (g := fun b : LoIn => (b, ((Cst.dp b.1.1).n : ℚ)))
        (f := fun q : LoIn × ℚ => profTestL C solve q.1 q.2) ht hpair
  have hgen : ComputableInPolyTime (fun b : LoIn => profGenL b (loThrL C solve b)) encLoIn' encInS :=
    ComputableInPolyTime.comp (g := fun b : LoIn => (b, loThrL C solve b))
      (f := fun q : LoIn × ℚ => profGenL q.1 q.2) profGenL_polyTime
      (ComputableInPolyTime.id'.prod hthr)
  have hout := solve8_polyTime' hC hs hgen
  have hc : ComputableInPolyTime (fun b : LoIn => centerListL (Cst.dp b.1.1).n (Cst.dp b.1.1).d
      (Cst.dp b.1.1).m b.1.2.1 (solve8 C solve (profGenL b (loThrL C solve b)))) encLoIn'
      (encList encRat) := centerListL_polyTime' hn hd hm hA hout
  have hz : ComputableInPolyTime (fun b : LoIn => List.replicate (Cst.dp b.1.1).m (0 : ℚ)) encLoIn'
      (encList encRat) := by polytime
  unfold LoR
  exact hv.ite' (htn.ite' hc hz) hz

/-- **The low-ball function is computable in polynomial time.** -/
theorem Lo_polyTime : ComputableInPolyTime (Lo Cst.dp solve) encLoIn' (encList encRat) := by
  have e : Lo Cst.dp solve = LoR C solve := funext fun b => (LoR_eq C solve b).symm
  rw [e]
  exact LoR_polyTime hC hs

/-- **`hLo`**: the time bound of `HKMNScore.Hyp.lowBall` for `Lo Cst.dp solve`. -/
theorem comp_Lo : ∃ K E : ℕ, ComputableInTimeAndSpace (Lo Cst.dp solve) (encSIn encSP encRec)
    (Encoding.encList Encoding.encRat)
    (fun a => K * ((encSIn encSP encRec a).length + (deficitScore Cst.dp).size a.1 + 1) ^ E)
    (fun a => K * ((encSIn encSP encRec a).length + (deficitScore Cst.dp).size a.1 + 1) ^ E) := by
  obtain ⟨K, E, h⟩ := exists_bound_of_polyTime (Lo_polyTime hC hs)
  have he : Encoding.encList Encoding.encRat = encList encRat := by ext l; rfl
  rw [← encLoIn_eq, ← he] at h
  exact ⟨K, E, h.mono (fun a => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    (fun a => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩

end Cert

end SparseMean.TM
