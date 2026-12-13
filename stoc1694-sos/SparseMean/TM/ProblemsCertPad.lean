import SparseMean.TM.ProblemsCert

/-!
# The solver's inputs for the sparse algorithm, and the pad (`TM_PLAN.md`, §2)

The three generators of solver inputs, as functions of tuples:

* `profGen x = (profProblemL …, η, γ)` on `x : DefIn`
  `= ((n, d, k, m, kq), (R, L, ψ̄, B), (A, X), (T, s̄), (η, γ))`;
* `defGen (x, θ) = (defProblemL … θ, η, γ)` on `DefIn × List ℚ`;
* `bpGen x = (bpProblemL d m A θ E L_b B, η, γ)` on `x : BpIn = ((d, m), (A, θ), (E, L_b, B), (η, γ))`.

All are computable in polynomial time (`profGen_polyTime`, `defGen_polyTime`, `bpGen_polyTime`),
with fixed degrees `8`, `8`, `2`. Hence (`pad_of_gen`):

* **size bound**: the encoded input of the solver is at most `c (|x| + 1)^e`;
* **time bound**: `timeBound C (gen x) ≤ K (|x| + 1)^E` with `K, E` depending only on `C` and the
  generator (the exponent `E = e·C·(deg + 2)` is absolute once `C` is fixed);
* **the pad**: `padSolve C solve (N, gen x) = solve (gen x)` whenever `K (|x| + 1)^E ≤ N`
  (`profGen_pad`, `defGen_pad`, `bpGen_pad`).

`padGen_polyTime`: the padded call `(N, x) ↦ padSolve C solve (N, gen x)` (pad in unary) is
computable in polynomial time, by MaxCut's `padSolve_polyTime` (`profPad_polyTime`,
`defPad_polyTime`, `bpPad_polyTime`).
-/

open Turing.MultiTapeTM SoS.Solver

namespace SparseMean.TM

/-- Solver inputs, in cslib-frontier's encodings. -/
abbrev encInS : Input ↪ List Bool := encPair MaxCut.TM.encPr (encPair encRat encRat)

theorem encInput_eq_encInS : encInput = encInS := MaxCut.TM.encInput_eq'

/-! ### Time bounds of generated inputs -/

theorem timeBound_le_pow' (C : ℕ) (x : Input) :
    timeBound C x ≤ ((encInS x).length + 2) ^ (C * (x.1.2.1 + 2)) := by
  unfold timeBound
  have hL := Turing.MultiTapeTM.length_encPair (enc₁ := MaxCut.TM.encPr)
    (enc₂ := encPair encRat encRat) x
  have h1 : (encProblem x.1).length ≤ (encInS x).length := by
    rw [MaxCut.TM.encProblem_eq']
    show (MaxCut.TM.encPr x.1).length ≤ (encPair MaxCut.TM.encPr (encPair encRat encRat) x).length
    omega
  have h2 : (SoS.Solver.Encoding.encPair SoS.Solver.Encoding.encRat SoS.Solver.Encoding.encRat
      x.2).length ≤ (encInS x).length := by
    show (encPair encRat encRat x.2).length ≤ (encPair MaxCut.TM.encPr (encPair encRat encRat) x).length
    omega
  calc ((encProblem x.1).length + 2) ^ (C * (x.1.degree + 1)) *
        ((SoS.Solver.Encoding.encPair SoS.Solver.Encoding.encRat SoS.Solver.Encoding.encRat
          x.2).length + 2) ^ C
      ≤ ((encInS x).length + 2) ^ (C * (x.1.2.1 + 1)) * ((encInS x).length + 2) ^ C :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ = ((encInS x).length + 2) ^ (C * (x.1.2.1 + 2)) := by rw [← pow_add]; ring_nf

/-- **The pad for a generator of fixed degree.** A polynomial-time generator `gen` of solver
inputs of degree `deg` has `timeBound C (gen x) ≤ K (|x| + 1)^E`, and the padded solver agrees
with the solver from that pad on. -/
theorem pad_of_gen {β : Type} {enc : β ↪ List Bool} {gen : β → Input}
    (hg : ComputableInPolyTime gen enc encInS) (deg : ℕ) (hdeg : ∀ x, (gen x).1.2.1 = deg)
    (C : ℕ) : ∃ K E : ℕ,
      (∀ x, (encInS (gen x)).length + 2 ≤ K * ((enc x).length + 1) ^ E) ∧
      (∀ x, timeBound C (gen x) ≤ (K * ((enc x).length + 1) ^ E) ^ (C * (deg + 2))) ∧
      ∀ (solve : Input → Output) (N : ℕ) (x : β),
        (K * ((enc x).length + 1) ^ E) ^ (C * (deg + 2)) ≤ N →
        MaxCut.TM.padSolve C solve (N, gen x) = solve (gen x) := by
  obtain ⟨c, e, hce⟩ := hg.polyBounded_length.exists_le
  have hsize : ∀ x, (encInS (gen x)).length + 2 ≤ (c + 2) * ((enc x).length + 1) ^ e := by
    intro x
    have h1 := hce x
    have h3 : 1 ≤ ((enc x).length + 1) ^ e := Nat.one_le_pow _ _ (by omega)
    calc (encInS (gen x)).length + 2 ≤ c * ((enc x).length + 1) ^ e + 2 * ((enc x).length + 1) ^ e :=
          by omega
      _ = (c + 2) * ((enc x).length + 1) ^ e := by ring
  have htime : ∀ x, timeBound C (gen x) ≤
      ((c + 2) * ((enc x).length + 1) ^ e) ^ (C * (deg + 2)) := by
    intro x
    refine (timeBound_le_pow' C (gen x)).trans ?_
    rw [hdeg]
    exact Nat.pow_le_pow_left (hsize x) _
  refine ⟨c + 2, e, hsize, htime, fun solve N x hN => ?_⟩
  unfold MaxCut.TM.padSolve
  split_ifs with h
  · rfl
  · exact absurd ((htime x).trans hN) h

/-- **The padded call of a generator is computable in polynomial time.** -/
theorem padGen_polyTime {β : Type} {enc : β ↪ List Bool} {gen : β → Input}
    (hg : ComputableInPolyTime gen enc encInS) {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length)) :
    ComputableInPolyTime (fun p : ℕ × β ↦ MaxCut.TM.padSolve C solve (p.1, gen p.2))
      (encPair encUnary enc) encOutput := by
  have hg' : ComputableInPolyTime gen enc encInput := by rw [encInput_eq_encInS]; exact hg
  have hpair : ComputableInPolyTime (fun p : ℕ × β ↦ (p.1, gen p.2)) (encPair encUnary enc)
      (encPair encUnary encInput) :=
    (ComputableInPolyTime.fst encUnary enc).prod (hg'.comp (ComputableInPolyTime.snd encUnary enc))
  exact (MaxCut.TM.padSolve_polyTime hC hs).comp hpair

/-! ### The deficit and profile programs -/

/-- `((n, d, k, m, kq), (R, L, ψ̄, B), (A, X), (T, s̄), (η, γ))`. -/
abbrev DefIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℚ × ℚ × ℚ × ℚ) × (List (List ℚ) × List (List ℚ)) × (ℚ × ℚ) × (ℚ × ℚ)

abbrev encDefIn : DefIn ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
    (encPair (encPair encRat (encPair encRat (encPair encRat encRat)))
      (encPair (encPair (encList (encList encRat)) (encList (encList encRat)))
        (encPair (encPair encRat encRat) (encPair encRat encRat))))

/-- The profile test's solver input. -/
def profGen (x : DefIn) : Input :=
  (profProblemL x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1
      x.2.1.2.2.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2,
    x.2.2.2.2.1, x.2.2.2.2.2)

/-- The deficit test's solver input at the point `θ`. -/
def defGen (x : DefIn × List ℚ) : Input :=
  (defProblemL x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2 x.1.2.1.1 x.1.2.1.2.1
      x.1.2.1.2.2.1 x.1.2.1.2.2.2 x.1.2.2.1.1 x.1.2.2.1.2 x.1.2.2.2.1.1 x.1.2.2.2.1.2 x.2,
    x.1.2.2.2.2.1, x.1.2.2.2.2.2)

theorem profGen_polyTime : ComputableInPolyTime profGen encDefIn encInS := by
  unfold profGen
  polytime

theorem defGen_polyTime : ComputableInPolyTime defGen (encPair encDefIn (encList encRat)) encInS := by
  unfold defGen
  polytime

theorem profGen_degree (x : DefIn) : (profGen x).1.2.1 = 8 := rfl

theorem defGen_degree (x : DefIn × List ℚ) : (defGen x).1.2.1 = 8 := rfl

/-- The generated inputs are the solver calls of the algorithm. -/
theorem profGen_eq {n d k m : ℕ} (Q : QPar d m) {Xq : Fin n → Fin d → ℚ} (T sb η γ : ℚ)
    {AL XL : List (List ℚ)} (hA : ∀ i j, Q.A i j = matQ AL i j)
    (hX : ∀ i a, Xq i a = matQ XL i a) :
    (profProblem n d k Q Xq T sb, η, γ) =
      profGen ((n, d, k, m, Q.k), (Q.R, Q.L, Q.psiB, Q.ball), (AL, XL), (T, sb), (η, γ)) := by
  rw [profProblem_eq Q T sb hA hX]
  rfl

theorem defGen_eq {n d k m : ℕ} (Q : QPar d m) {Xq : Fin n → Fin d → ℚ} (T sb η γ : ℚ)
    {θ : Fin m → ℚ} {AL XL : List (List ℚ)} {θL : List ℚ} (hA : ∀ i j, Q.A i j = matQ AL i j)
    (hX : ∀ i a, Xq i a = matQ XL i a) (hθ : ∀ i, θ i = θL.getD i 0) :
    (defProblem n d k Q Xq T sb θ, η, γ) =
      defGen (((n, d, k, m, Q.k), (Q.R, Q.L, Q.psiB, Q.ball), (AL, XL), (T, sb), (η, γ)), θL) := by
  rw [defProblem_eq Q T sb hA hX hθ]
  rfl

/-- **The pad for the profile program.** -/
theorem profGen_pad (C : ℕ) : ∃ K E : ℕ,
    (∀ x, (encInS (profGen x)).length + 2 ≤ K * ((encDefIn x).length + 1) ^ E) ∧
    (∀ x, timeBound C (profGen x) ≤ (K * ((encDefIn x).length + 1) ^ E) ^ (C * 10)) ∧
    ∀ (solve : Input → Output) (N : ℕ) (x : DefIn),
      (K * ((encDefIn x).length + 1) ^ E) ^ (C * 10) ≤ N →
      MaxCut.TM.padSolve C solve (N, profGen x) = solve (profGen x) :=
  pad_of_gen profGen_polyTime 8 profGen_degree C

/-- **The pad for the deficit program.** -/
theorem defGen_pad (C : ℕ) : ∃ K E : ℕ,
    (∀ x, (encInS (defGen x)).length + 2 ≤ K * ((encPair encDefIn (encList encRat) x).length + 1) ^ E) ∧
    (∀ x, timeBound C (defGen x) ≤
      (K * ((encPair encDefIn (encList encRat) x).length + 1) ^ E) ^ (C * 10)) ∧
    ∀ (solve : Input → Output) (N : ℕ) (x : DefIn × List ℚ),
      (K * ((encPair encDefIn (encList encRat) x).length + 1) ^ E) ^ (C * 10) ≤ N →
      MaxCut.TM.padSolve C solve (N, defGen x) = solve (defGen x) :=
  pad_of_gen defGen_polyTime 8 defGen_degree C

/-- **The padded profile call is computable in polynomial time.** -/
theorem profPad_polyTime {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length)) :
    ComputableInPolyTime (fun p : ℕ × DefIn ↦ MaxCut.TM.padSolve C solve (p.1, profGen p.2))
      (encPair encUnary encDefIn) encOutput :=
  padGen_polyTime profGen_polyTime hC hs

/-- **The padded deficit call is computable in polynomial time.** -/
theorem defPad_polyTime {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length)) :
    ComputableInPolyTime (fun p : ℕ × (DefIn × List ℚ) ↦ MaxCut.TM.padSolve C solve (p.1, defGen p.2))
      (encPair encUnary (encPair encDefIn (encList encRat))) encOutput :=
  padGen_polyTime defGen_polyTime hC hs

/-! ### Basis pursuit -/

/-- `((d, m), (A, θ), (E, L_b, B), (η, γ))`. -/
abbrev BpIn := (ℕ × ℕ) × (List (List ℚ) × List ℚ) × (ℚ × ℚ × ℚ) × (ℚ × ℚ)

abbrev encBpIn : BpIn ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair (encPair (encList (encList encRat)) (encList encRat))
    (encPair (encPair encRat (encPair encRat encRat)) (encPair encRat encRat)))

/-- The decoder's solver input. -/
def bpGen (x : BpIn) : Input :=
  (bpProblemL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2, x.2.2.2.1, x.2.2.2.2)

theorem bpGen_polyTime : ComputableInPolyTime bpGen encBpIn encInS := by
  unfold bpGen
  polytime

theorem bpGen_degree (x : BpIn) : (bpGen x).1.2.1 = 2 := rfl

theorem bpGen_eq {d m : ℕ} {A : Fin m → Fin d → ℚ} {θ : Fin m → ℚ} (E Lb B η γ : ℚ)
    {AL : List (List ℚ)} {θL : List ℚ} (hA : ∀ i j, A i j = matQ AL i j)
    (hθ : ∀ i, θ i = θL.getD i 0) :
    (bpProblem d A θ E Lb B, η, γ) = bpGen ((d, m), (AL, θL), (E, Lb, B), (η, γ)) := by
  rw [bpProblem_eq hA hθ]
  rfl

/-- **The pad for basis pursuit.** -/
theorem bpGen_pad (C : ℕ) : ∃ K E : ℕ,
    (∀ x, (encInS (bpGen x)).length + 2 ≤ K * ((encBpIn x).length + 1) ^ E) ∧
    (∀ x, timeBound C (bpGen x) ≤ (K * ((encBpIn x).length + 1) ^ E) ^ (C * 4)) ∧
    ∀ (solve : Input → Output) (N : ℕ) (x : BpIn),
      (K * ((encBpIn x).length + 1) ^ E) ^ (C * 4) ≤ N →
      MaxCut.TM.padSolve C solve (N, bpGen x) = solve (bpGen x) :=
  pad_of_gen bpGen_polyTime 2 bpGen_degree C

/-- **The padded decoder call is computable in polynomial time.** -/
theorem bpPad_polyTime {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length)) :
    ComputableInPolyTime (fun p : ℕ × BpIn ↦ MaxCut.TM.padSolve C solve (p.1, bpGen p.2))
      (encPair encUnary encBpIn) encOutput :=
  padGen_polyTime bpGen_polyTime hC hs

/-- **The decoded point of the padded decoder call is computable in polynomial time.** -/
theorem bpDecode_polyTime {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length)) :
    ComputableInPolyTime (fun p : ℕ × BpIn ↦ decodeOutL p.2.1.1 (MaxCut.TM.padSolve C solve (p.1, bpGen p.2)))
      (encPair encUnary encBpIn) (encOption (encList encRat)) := by
  have h := bpPad_polyTime hC hs
  rw [MaxCut.TM.encOutput_eq'] at h
  polytime

end SparseMean.TM
