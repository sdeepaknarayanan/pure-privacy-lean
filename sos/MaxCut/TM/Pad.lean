module

public import MaxCut.TM.Gen

@[expose] public section

/-!
# The pad

`νF C K E a = C (D + 2) (size K + E size(|a| + 1)) + 2^t`, with `D = 6 + 2·2^t` read from `a`.
For `K, E` from the generators' polynomial bounds (`gen_bound`), the pad `2^{νF C K E a}` is at least
`timeBound C` of every solver input the algorithm can meet, and its logarithm is at least `2^t`
(`solverAgrees_pad`, `cap_pad`).
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver SBM1694FiniteWalk PurePrivacy1694.SBM PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid

namespace MaxCut.TM

open Classical

theorem timeBound_le_pow (C : ℕ) (x : Input) :
    timeBound C x ≤ ((encInC x).length + 2) ^ (C * (x.1.2.1 + 2)) := by
  unfold timeBound
  have hL := Turing.MultiTapeTM.length_encPair (enc₁ := encPr) (enc₂ := encPair encRat encRat) x
  have h1 : (encProblem x.1).length ≤ (encInC x).length := by
    rw [encProblem_eq']; show _ ≤ (encPair encPr (encPair encRat encRat) x).length
    omega
  have h2 : (SoS.Solver.Encoding.encPair SoS.Solver.Encoding.encRat SoS.Solver.Encoding.encRat x.2).length ≤
      (encInC x).length := by
    show (encPair encRat encRat x.2).length ≤ (encPair encPr (encPair encRat encRat) x).length
    omega
  calc ((encProblem x.1).length + 2) ^ (C * (x.1.degree + 1)) *
        ((SoS.Solver.Encoding.encPair SoS.Solver.Encoding.encRat SoS.Solver.Encoding.encRat x.2).length + 2) ^ C
      ≤ ((encInC x).length + 2) ^ (C * (x.1.2.1 + 1)) * ((encInC x).length + 2) ^ C :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ = ((encInC x).length + 2) ^ (C * (x.1.2.1 + 2)) := by rw [← pow_add]; ring_nf

/-- Polynomial bounds for the generated inputs. -/
theorem gen_bound : ∃ K E : ℕ, 1 ≤ K ∧ ∀ q : UIn × WIn,
    (encInC (genS q)).length + 2 ≤ K * ((encGen q).length + 1) ^ E ∧
      (encInC (genD q)).length + 2 ≤ K * ((encGen q).length + 1) ^ E := by
  obtain ⟨cs, ds, hs⟩ := genS_polyTime.polyBounded_length.exists_le
  obtain ⟨cd, dd, hd⟩ := genD_polyTime.polyBounded_length.exists_le
  refine ⟨cs + cd + 2, ds + dd, by omega, fun q ↦ ⟨?_, ?_⟩⟩
  · set P := ((encGen q).length + 1) ^ (ds + dd)
    have h1 := hs q
    have h2 : ((encGen q).length + 1) ^ ds ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have h4 : cs * ((encGen q).length + 1) ^ ds ≤ cs * P := Nat.mul_le_mul_left _ h2
    calc (encInC (genS q)).length + 2 ≤ cs * P + 2 * P := by omega
      _ ≤ (cs + cd + 2) * P := by nlinarith
  · set P := ((encGen q).length + 1) ^ (ds + dd)
    have h1 := hd q
    have h2 : ((encGen q).length + 1) ^ dd ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have h4 : cd * ((encGen q).length + 1) ^ dd ≤ cd * P := Nat.mul_le_mul_left _ h2
    calc (encInC (genD q)).length + 2 ≤ cd * P + 2 * P := by omega
      _ ≤ (cs + cd + 2) * P := by nlinarith

/-- The pad exponent. -/
def νF (C K E : ℕ) (a : UIn) : ℕ :=
  C * (6 + 2 * a.1.2.2.2.2.1 + 2) * (Nat.size K + E * Nat.size ((encU a).length + 1)) + a.1.2.2.2.2.1

theorem sizeLen_polyTime {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a ↦ Nat.size ((enc a).length + 1)) enc encUnary := by
  have hl : ComputableInPolyTime (fun a ↦ (enc a).length + 1) enc encUnary :=
    ComputableInPolyTime.comp (f := fun m : ℕ ↦ m + 1) (g := fun a ↦ (enc a).length)
      (by polytime) (ComputableInPolyTime.encoding_length enc)
  exact ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hl)

theorem νgen_polyTime {α : Type} (enc : α ↪ List Bool) (t2 : α → ℕ)
    (ht2 : ComputableInPolyTime t2 enc encUnary) (C K E : ℕ) :
    ComputableInPolyTime (fun a ↦ C * (6 + 2 * t2 a + 2) * (Nat.size K + E * Nat.size ((enc a).length + 1)) +
      t2 a) enc encUnary := by
  have hs := sizeLen_polyTime enc
  have hD : ComputableInPolyTime (fun a ↦ 6 + 2 * t2 a + 2) enc encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 6)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ht2)) (ComputableInPolyTime.const 2)
  have hX := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C) hD
  have hY := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (Nat.size K))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const E) hs)
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hX hY) ht2

theorem νF_polyTime (C K E : ℕ) : ComputableInPolyTime (νF C K E) encU encUnary :=
  νgen_polyTime encU (fun a ↦ a.1.2.2.2.2.1) (by polytime) C K E

theorem le_two_pow_size (m : ℕ) : m ≤ 2 ^ Nat.size m := (Nat.lt_size_self m).le

theorem pow_le_two_pow_νF (C K E : ℕ) (a : UIn) :
    (K * ((encU a).length + 1) ^ E) ^ (C * (6 + 2 * a.1.2.2.2.2.1 + 2)) ≤ 2 ^ νF C K E a := by
  have h1 : K * ((encU a).length + 1) ^ E ≤ 2 ^ (Nat.size K + E * Nat.size ((encU a).length + 1)) := by
    rw [pow_add, mul_comm E, pow_mul]
    exact Nat.mul_le_mul (le_two_pow_size K) (Nat.pow_le_pow_left (le_two_pow_size _) _)
  calc (K * ((encU a).length + 1) ^ E) ^ (C * (6 + 2 * a.1.2.2.2.2.1 + 2))
      ≤ (2 ^ (Nat.size K + E * Nat.size ((encU a).length + 1))) ^ (C * (6 + 2 * a.1.2.2.2.2.1 + 2)) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ (C * (6 + 2 * a.1.2.2.2.2.1 + 2) * (Nat.size K + E * Nat.size ((encU a).length + 1))) := by
        rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ νF C K E a := Nat.pow_le_pow_right (by norm_num) (by unfold νF; omega)

/-! ### The pad covers the solver calls -/

theorem genS_degree (c : Const) (he : 0 < c.e) {n : ℕ} (G : SimpleGraph (Fin n)) (r : List Bool)
    (hr : r.length = coinsFn c.par (encGraph ⟨n, G⟩).length) (w : WIn) :
    (genS ((ctOf c, ((n, adjTable ⟨n, G⟩), r)), w)).1.2.1 = 6 + 2 * 2 ^ c.t := by
  unfold genS scoreProblemL cubeProblemL
  rw [pU_valid c he G r hr]
  rfl

theorem genD_degree (c : Const) (he : 0 < c.e) {n : ℕ} (G : SimpleGraph (Fin n)) (r : List Bool)
    (hr : r.length = coinsFn c.par (encGraph ⟨n, G⟩).length) (w : WIn) :
    (genD ((ctOf c, ((n, adjTable ⟨n, G⟩), r)), w)).1.2.1 = 6 + 2 * 2 ^ c.t := by
  unfold genD decProblemL cubeProblemL
  rw [pU_valid c he G r hr]
  rfl

theorem timeBound_gen_le (C : ℕ) {K E : ℕ} (x : Input) (q : UIn × WIn) (deg : ℕ) (hdeg : x.1.2.1 = deg)
    (hx : (encInC x).length + 2 ≤ K * ((encGen q).length + 1) ^ E)
    (hq : (encGen q).length + 1 ≤ 17 * ((encU q.1).length + 1) ^ 2) :
    timeBound C x ≤ (K * 17 ^ E * ((encU q.1).length + 1) ^ (2 * E)) ^ (C * (deg + 2)) := by
  refine (timeBound_le_pow C x).trans ?_
  rw [hdeg]
  apply Nat.pow_le_pow_left
  refine hx.trans ?_
  calc K * ((encGen q).length + 1) ^ E ≤ K * (17 * ((encU q.1).length + 1) ^ 2) ^ E :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
    _ = K * 17 ^ E * ((encU q.1).length + 1) ^ (2 * E) := by rw [mul_pow, ← pow_mul]; ring

/-- **The pad**: with `2^{νF}` the padded solver agrees with `solve` on every input the algorithm
can meet, and `2^t ≤ log₂ 2^{νF}`. -/
theorem solverAgrees_pad (C : ℕ) (solve : Input → Output) {K E : ℕ}
    (hKE : ∀ q : UIn × WIn, (encInC (genS q)).length + 2 ≤ K * ((encGen q).length + 1) ^ E ∧
      (encInC (genD q)).length + 2 ≤ K * ((encGen q).length + 1) ^ E)
    (c : Const) (he : 0 < c.e) {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (r : List Bool)
    (hr : r.length = coinsFn c.par (encGraph ⟨n, G⟩).length) :
    SolverAgrees solve (padSolve C solve)
        (2 ^ νF C (K * 17 ^ E) (2 * E) (ctOf c, ((n, adjTable ⟨n, G⟩), r))) (c.par n) G ∧
      2 ^ c.t ≤ Nat.log 2 (2 ^ νF C (K * 17 ^ E) (2 * E) (ctOf c, ((n, adjTable ⟨n, G⟩), r))) := by
  set a : UIn := (ctOf c, ((n, adjTable ⟨n, G⟩), r))
  have hT2 : a.1.2.2.2.2.1 = 2 ^ c.t := rfl
  have hpad : ∀ x : Input, ∀ q : UIn × WIn, q.1 = a → x.1.2.1 = 6 + 2 * 2 ^ c.t →
      (encInC x).length + 2 ≤ K * ((encGen q).length + 1) ^ E →
      (encGen q).length + 1 ≤ 17 * ((encU q.1).length + 1) ^ 2 →
      timeBound C x ≤ 2 ^ νF C (K * 17 ^ E) (2 * E) a := by
    intro x q hqa hdeg hx hq
    refine (timeBound_gen_le C x q _ hdeg hx hq).trans ?_
    have := pow_le_two_pow_νF C (K * 17 ^ E) (2 * E) a
    rw [hqa] at *
    rw [hT2] at this
    exact this
  have hW : ∀ (ξ : Fin (c.par n).k → Fin n → Fin n → Bool) (z : Fin n → Fin n)
      (v : Vertex (c.par n).k (c.par n).M), (encGen (a, ((sgnL ξ, zLOf z), vtxL v))).length + 1 ≤
      17 * ((encU a).length + 1) ^ 2 := by
    intro ξ z v
    have h1 := length_encW_le c he G r hr hn ξ z v
    have h2 : (encGen (a, ((sgnL ξ, zLOf z), vtxL v))).length =
        2 * (encU a).length + 1 + (encW ((sgnL ξ, zLOf z), vtxL v)).length :=
      Turing.MultiTapeTM.length_encPair (enc₁ := encU) (enc₂ := encW) _
    have e3 : ((encU a).length + 1) ^ 2 = (encU a).length * (encU a).length + 2 * (encU a).length + 1 := by
      ring
    rw [h2]
    rw [e3] at h1 ⊢
    omega
  refine ⟨fun ξ z v ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [score_eq_genS c he G r hr ξ z v]
    unfold padSolve
    rw [if_pos (hpad _ _ rfl (genS_degree c he G r hr _) (hKE _).1 (hW ξ z v))]
  · rw [dec_eq_genD c he G r hr ξ z v]
    unfold padSolve
    rw [if_pos (hpad _ _ rfl (genD_degree c he G r hr _) (hKE _).2 (hW ξ z v))]
  · rw [Nat.log_pow (by norm_num)]
    unfold νF
    rw [hT2]
    omega

end MaxCut.TM
