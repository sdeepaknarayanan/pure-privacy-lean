import SparseMean.TM.RunAlgSamp

/-!
# Certificates for the remaining components of the concrete algorithm

The components of `parts T solve S coinsS` (`SparseMean/Assembly/Concrete.lean`) not yet certified
elsewhere, each as a restatement equal to the component (on every input, or where the algorithm
uses it) and a polynomial-time certificate:

* **the decoder** `decOf`: `decOfL C solve` calls the solver through `solve4 C solve` (the solver
  cut off at the input's own pad `(|x| + 2)^{4C}`, enough for the degree-2 basis-pursuit program),
  `decOf_eq`, `decOfL_polyTime`;
* **the profile values** `profVal`: `profValL C solve` runs the search `bLH` over the profile test
  `profTestL` of `TM/HKMNLow.lean` (`profVal_eq`), `profValL_polyTime`;
* **the sketch rows** `rowsOf`: `rowsOf m d l` is `sketchRows m d l` divided entrywise by `1`
  (`m = d`) or `⌊√m⌋` (`rowsOf_eq`), `rowsOf_polyTime` (`m, d` in unary);
* **the parameter tests** `ValidIn`: `validInB_polyTime` (`k, d` in binary, `n` in unary).
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Assembly SparseMean.Bit

namespace SparseMean.TM

/-! ### The solver on degree-2 problems -/

/-- The solver input's own pad `(|x| + 2)^{4 C}`. -/
def pad4 (C : ℕ) (x : Input) : ℕ := ((encInS x).length + 2) ^ (C * 4)

/-- The solver, cut off at the pad `pad4 C x`. -/
def solve4 (C : ℕ) (solve : Input → Output) (x : Input) : Output :=
  MaxCut.TM.padSolve C solve (pad4 C x, x)

theorem solve4_eq (C : ℕ) (solve : Input → Output) {x : Input} (h : x.1.2.1 = 2) :
    solve4 C solve x = solve x := by
  unfold solve4 MaxCut.TM.padSolve
  rw [ite_eq_left_iff.2 (fun h' => absurd ?_ h')]
  have := timeBound_le_pow' C x
  rw [h] at this
  exact this

theorem pad4_polyTime (C : ℕ) : ComputableInPolyTime (pad4 C) encInS encUnary := by
  unfold pad4
  have hl := ComputableInPolyTime.encoding_length encInS
  have h2 : ComputableInPolyTime (fun x : Input => (encInS x).length + 2) encInS encUnary :=
    ComputableInPolyTime.unary_add' hl (ComputableInPolyTime.const 2)
  exact (ComputableInPolyTime.unary_pow (C * 4)).comp h2

theorem solve4_polyTime {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length)) :
    ComputableInPolyTime (solve4 C solve) encInS (encOption MaxCut.TM.encRP) := by
  have h := MaxCut.TM.padSolve_polyTime hC hs
  rw [MaxCut.TM.encOutput_eq', encInput_eq_encInS] at h
  exact h.comp ((pad4_polyTime C).prod ComputableInPolyTime.id')

/-! ### The decoder -/

/-- The decoder's arguments `(c, A, θ)`. -/
abbrev DecIn := Cst × List (List ℚ) × List ℚ

abbrev encDecIn : DecIn ↪ List Bool := encPair encCst (encPair (encList (encList encRat)) (encList encRat))

/-- The basis-pursuit input of the decoder. -/
def bpInOf (c : Cst) (A : List (List ℚ)) (θ : List ℚ) : BpIn :=
  ((c.dp.d, c.dp.m), (A, θ), (c.E, c.Lb, c.Bd), (c.nu0, c.nu0))

/-- **The restated decoder.** -/
def decOfL (C : ℕ) (solve : Input → Output) (c : Cst) (A : List (List ℚ)) (θ : List ℚ) :
    List ℚ :=
  (decodeOutL c.dp.d (solve4 C solve (bpGen (bpInOf c A θ)))).getD []

theorem decOf_eq (C : ℕ) (solve : Input → Output) (c : Cst) (A : List (List ℚ)) (θ : List ℚ) :
    decOf solve c A θ = decOfL C solve c A θ := by
  unfold decOf decOfL
  have e := bpGen_eq (d := c.dp.d) (m := c.dp.m) (A := matOf c.dp.m c.dp.d A)
    (θ := qvec c.dp.m θ) c.E c.Lb c.Bd c.nu0 c.nu0 (AL := A) (θL := θ) (fun _ _ => rfl)
    (fun _ => rfl)
  rw [e, decodeOut_eq]
  unfold bpInOf
  rw [solve4_eq C solve (bpGen_degree _)]
  cases h : decodeOutL c.dp.d (solve (bpGen ((c.dp.d, c.dp.m), (A, θ), (c.E, c.Lb, c.Bd),
      (c.nu0, c.nu0)))) with
  | none => rfl
  | some l =>
    have hl : l.length = c.dp.d := by
      unfold decodeOutL at h
      cases ho : solve (bpGen ((c.dp.d, c.dp.m), (A, θ), (c.E, c.Lb, c.Bd), (c.nu0, c.nu0))) with
      | none => rw [ho] at h; simp at h
      | some o =>
        rw [ho] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [← h]; simp
    simp only [Option.map_some, Option.getD_some]
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp [List.getElem?_eq_getElem h2]

/-! ### The profile values -/

/-- **The restated profile value** at the input `b = ((c, A, L), Y)`: the search with `bsearchSteps n
(1/128)` halvings over the profile test `profTestL` (the cut-off solver, the capped slack). -/
def profB (C : ℕ) (solve : Input → Output) (b : LoIn) : ℚ :=
  (bLH (profTestL C solve) (b, ((Cst.dp b.1.1).n, Deficit.bsearchSteps (Cst.dp b.1.1).n (1 / 128)))).2

theorem profVal_eq (C : ℕ) (solve : Input → Output) (c : Cst) (A Y : List (List ℚ)) (L : ℚ) :
    profVal solve c A Y L = profB C solve ((c, A, L), Y) := by
  unfold profVal Deficit.bsearch profB bLH
  rw [bsearchLH_congr (fun T h0 h1 => profTest_eqL C solve ((c, A, L), Y) h0 h1)]

section Cert

variable {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
  (hs : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
    (fun x ↦ timeBound C x + (encInput x).length))
include hC hs

theorem decOfL_polyTime :
    ComputableInPolyTime (fun x : DecIn => decOfL C solve x.1 x.2.1 x.2.2) encDecIn
      (encList encRat) := by
  have hbp : ComputableInPolyTime (fun x : DecIn => bpInOf x.1 x.2.1 x.2.2) encDecIn encBpIn := by
    unfold bpInOf; polytime
  have hgen := bpGen_polyTime.comp hbp
  have hsol := (solve4_polyTime hC hs).comp hgen
  have hd : ComputableInPolyTime (fun x : DecIn => x.1.dp.d) encDecIn encUnary := by polytime
  have hdec : ComputableInPolyTime (fun x : DecIn =>
      decodeOutL x.1.dp.d (solve4 C solve (bpGen (bpInOf x.1 x.2.1 x.2.2)))) encDecIn
      (encOption (encList encRat)) := decodeOutL_polyTime' hd hsol
  unfold decOfL
  polytime

omit hC hs in
/-- The number of halvings of the profile search, `⌈log₂ ⌈256 n⌉⌉`, in unary. -/
theorem profSteps_polyTime {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => Deficit.bsearchSteps (n a) (1 / 128)) input encUnary := by
  unfold Deficit.bsearchSteps
  have hc : ComputableInPolyTime (fun a => ⌈2 * ((n a : ℕ) : ℚ) / (1 / 128)⌉₊) input encNat :=
    MaxCut.TM.natCeil_polyTime' (by have := unaryCastQ_polyTime' hn; polytime)
  exact ComputableInPolyTime.binary_clog_two.comp hc

theorem profB_polyTime : ComputableInPolyTime (profB C solve) encLoIn' encRat := by
  have hn : ComputableInPolyTime (fun b : LoIn => (Cst.dp b.1.1).n) encLoIn' encUnary := by polytime
  have ht := profTestL_polyTime hC hs
  exact (ComputableInPolyTime.snd encRat encRat).comp
    ((bLH_polyTime ht).comp (ComputableInPolyTime.id'.prod (hn.prod (profSteps_polyTime hn))))

end Cert

/-! ### The sketch rows -/

/-- The sketch rows on lists: the identity pattern if `m = d`, else the signs `± 1/⌊√m⌋`. -/
def rowsL (m d : ℕ) (l : List Bool) : List (List ℚ) :=
  (List.range m).map fun i => (List.range d).map fun j =>
    if m = d then (if i = j then 1 else 0) else (if l.getD (j + d * i) false then 1 else -1) / (Nat.sqrt m : ℚ)

theorem rowsOf_eq (m d : ℕ) (l : List Bool) : rowsOf m d l = rowsL m d l := by
  unfold rowsOf rowsL
  by_cases h : m = d
  · subst h
    simp only [ite_true]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    apply List.ext_getElem (by simp)
    intro j h3 h4
    simp
  · simp only [h, ite_false]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    apply List.ext_getElem (by simp)
    intro j h3 h4
    simp [signAt]

theorem rowsL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => rowsL p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList (encList encRat)) := by
  unfold rowsL
  polytime

/-! ### The parameter tests -/

/-- The parameters, in cslib-frontier's encodings. -/
abbrev encParams' : Params ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encRat (encPair encRat (encPair encRat encRat))))

theorem encParams_eq : encParams = encParams' := by ext p; rfl

/-- The parameter tests as a Boolean. -/
def validInB (T : Tune) (p : Params) (n : ℕ) : Bool := decide (ValidIn T p n)

theorem validInB_polyTime (T : Tune) :
    ComputableInPolyTime (fun q : Params × ℕ => validInB T q.1 q.2) (encPair encParams' encUnary)
      encBool := by
  have e : (fun q : Params × ℕ => validInB T q.1 q.2) = fun q =>
      decide (1 ≤ q.1.1) && decide (q.1.1 ≤ q.1.2.1) && decide (2 ≤ q.1.2.1) &&
      decide (0 < q.1.2.2.2.1) && decide (q.1.2.2.2.1 ≤ 1) && decide (0 < q.1.2.2.2.2.2) &&
      decide (q.1.2.2.2.2.2 < 1 / 10) && decide (0 < q.1.2.2.2.2.1) &&
      decide (q.1.2.2.2.2.1 ≤ T.c) && decide (2 ≤ q.1.2.2.1) && decide (64 ≤ q.2) &&
      decide (1 / q.1.2.2.2.1 ≤ (q.2 : ℚ)) && decide (Nat.clog 2 ⌈q.1.2.2.1⌉₊ ≤ q.2) &&
      decide (1 ≤ q.1.2.2.2.2.1 ^ 2 * (q.2 : ℚ)) &&
      decide (Nat.clog 2 ⌈1 / q.1.2.2.2.2.2⌉₊ ≤ q.2) := by
    funext q
    simp only [validInB, ValidIn, Bool.decide_and, Bool.and_assoc]
  rw [e]
  have hn : ComputableInPolyTime (fun q : Params × ℕ => q.2) (encPair encParams' encUnary)
      encUnary := ComputableInPolyTime.snd _ _
  have hnb := ComputableInPolyTime.unary_to_binary.comp hn
  have hnq := unaryCastQ_polyTime' hn
  have hR : ComputableInPolyTime (fun q : Params × ℕ => q.1.2.2.1) (encPair encParams' encUnary)
      encRat := by polytime
  have hβ : ComputableInPolyTime (fun q : Params × ℕ => q.1.2.2.2.2.2)
      (encPair encParams' encUnary) encRat := by polytime
  have hc1 : ComputableInPolyTime (fun q : Params × ℕ => Nat.clog 2 ⌈q.1.2.2.1⌉₊)
      (encPair encParams' encUnary) encUnary :=
    ComputableInPolyTime.binary_clog_two.comp (MaxCut.TM.natCeil_polyTime' hR)
  have hc2 : ComputableInPolyTime (fun q : Params × ℕ => Nat.clog 2 ⌈1 / q.1.2.2.2.2.2⌉₊)
      (encPair encParams' encUnary) encUnary :=
    ComputableInPolyTime.binary_clog_two.comp
      (MaxCut.TM.natCeil_polyTime' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hβ))
  have t1 := MaxCut.TM.unary_le_test hc1 hn
  have t2 := MaxCut.TM.unary_le_test hc2 hn
  have t3 : ComputableInPolyTime (fun q : Params × ℕ => decide (64 ≤ q.2))
      (encPair encParams' encUnary) encBool :=
    MaxCut.TM.unary_le_test (ComputableInPolyTime.const 64) hn
  have hk : ComputableInPolyTime (fun q : Params × ℕ => q.1.1) (encPair encParams' encUnary)
      encNat := by polytime
  have hd : ComputableInPolyTime (fun q : Params × ℕ => q.1.2.1) (encPair encParams' encUnary)
      encNat := by polytime
  have hε : ComputableInPolyTime (fun q : Params × ℕ => q.1.2.2.2.1) (encPair encParams' encUnary)
      encRat := by polytime
  have hα : ComputableInPolyTime (fun q : Params × ℕ => q.1.2.2.2.2.1)
      (encPair encParams' encUnary) encRat := by polytime
  have c1 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hk
  have c2 := ComputableInPolyTime.binary_le' hk hd
  have c3 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 2) hd
  have c4 := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0) hε
  have c5 := ComputableInPolyTime.rat_le' hε (ComputableInPolyTime.const 1)
  have c6 := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0) hβ
  have c7 := ComputableInPolyTime.rat_lt' hβ (ComputableInPolyTime.const (1 / 10))
  have c8 := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0) hα
  have c9 := ComputableInPolyTime.rat_le' hα (ComputableInPolyTime.const T.c)
  have c10 := ComputableInPolyTime.rat_le' (ComputableInPolyTime.const 2) hR
  have c12 := ComputableInPolyTime.rat_le' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hε) hnq
  have c14 := ComputableInPolyTime.rat_le' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' hα hα) hnq)
  have e2 : ∀ x : ℚ, x ^ 2 = x * x := fun x => sq x
  simp only [e2]
  exact (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' c1 c2) c3) c4) c5) c6) c7) c8) c9) c10) t3) c12) t1) c14) t2)

end SparseMean.TM
