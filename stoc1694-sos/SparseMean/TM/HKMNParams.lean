import SparseMean.TM.HKMNSearch

/-!
# The public parameters of the deficit score in polynomial time

For `deficitScore Cst.dp` under `encSP`:

* **The parameter tests** `ValidP Cst.dp` as a Boolean, `validB` (`validB_iff`), computable in
  polynomial time (`validB_polyTime`). The sketch-norm test `lbOK` has the slack `η(n)` with the
  factor `2^{κ n}`; with `κ, n` in unary it is the capped slack `slackC` (`slackQ_eq_slackC`), and
  the norm `normAW` is a double sum over the sketch (`normAWL`, `normAW_eq`).
* **The five parameter certificates** `dim_polyTime`, `bound_polyTime`, `eps_polyTime`,
  `rIn_polyTime`, `rOut_polyTime` (with `rOutQ_polyTime'`), and their explicit forms
  `comp_dim` … `comp_rOut` with bounds `K (|encSP p| + 1)^E`.
* The test `InTheta` of the evaluator (`inThetaB`, `inThetaB_iff`, `inThetaB_polyTime'`).
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Assembly SparseMean.Bit

namespace SparseMean.TM

/-! ### The parameter tests -/

/-- The bound `4R² + ∑ᵢ (∑ⱼ |Aᵢⱼ|)²` on lists. -/
def normAWL (m d : ℕ) (A : List (List ℚ)) (R : ℚ) : ℚ :=
  4 * R ^ 2 + ((List.range m).map fun i => (((List.range d).map fun j => |matQ A i j|).sum) ^ 2).sum

theorem normAW_eq (p : SP Cst) :
    normAW (qpar Cst.dp p) = normAWL (Cst.dp p.1).m (Cst.dp p.1).d p.2.1 (Cst.dp p.1).R := by
  unfold normAW normAWL
  congr 1
  rw [← MaxCut.TM.sum_fin_eq_list (M := ℚ) (Cst.dp p.1).m
    (fun i => (((List.range (Cst.dp p.1).d).map fun j => |matQ p.2.1 i j|).sum) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MaxCut.TM.sum_fin_eq_list (M := ℚ) (Cst.dp p.1).d (fun j => |matQ p.2.1 i j|)]
  rfl

/-- The sketch-norm test, with the capped slack. -/
def lbB (p : SP Cst) : Bool :=
  decide (4 * (Cst.dp p.1).R ^ 2 + (slackC (Cst.dp p.1).nuc (Cst.dp p.1).kappa (Cst.dp p.1).n
      (Cst.dp p.1).n + (Cst.dp p.1).nuc / (2 * ((Cst.dp p.1).kappa : ℚ))) *
      normAWL (Cst.dp p.1).m (Cst.dp p.1).d p.2.1 (Cst.dp p.1).R ≤
    (3 * (Cst.dp p.1).R - (Cst.dp p.1).r) ^ 2)

theorem lbB_iff (p : SP Cst) : lbB p = true ↔ lbOK (Cst.dp p.1).n (qpar Cst.dp p) := by
  unfold lbB lbOK
  rw [decide_eq_true_iff, normAW_eq,
    slackQ_eq_slackC (qpar Cst.dp p) (Cst.dp p.1).n (Nat.cast_nonneg _) le_rfl]
  rfl

/-- **The parameter tests as a Boolean.** -/
def validB (p : SP Cst) : Bool :=
  decide (64 ≤ (Cst.dp p.1).n) && decide (1 ≤ (Cst.dp p.1).d) && decide (1 ≤ (Cst.dp p.1).m) &&
    decide (4 ≤ (Cst.dp p.1).kappa) && decide (0 < (Cst.dp p.1).nuc) &&
    decide (0 < (Cst.dp p.1).nur) && decide (0 < (Cst.dp p.1).r) && decide ((Cst.dp p.1).r < 1) &&
    decide (1 ≤ (Cst.dp p.1).R) && decide (0 ≤ (Cst.dp p.1).ball) && decide (1 ≤ (Cst.dp p.1).sb) &&
    decide ((Cst.dp p.1).sb ≤ 4 / 3) && decide (0 < (Cst.dp p.1).eps) &&
    decide ((Cst.dp p.1).eps < 1 / 2) && lbB p

theorem validB_iff (p : SP Cst) : validB p = true ↔ ValidP Cst.dp p := by
  unfold validB ValidP
  simp only [Bool.and_eq_true, decide_eq_true_iff, lbB_iff]
  tauto

theorem valid_eq_validB (p : SP Cst) : valid Cst.dp p = validB p := by
  unfold valid
  by_cases h : ValidP Cst.dp p
  · rw [decide_eq_true h, (validB_iff p).2 h]
  · rw [decide_eq_false h]
    cases hb : validB p
    · rfl
    · exact absurd ((validB_iff p).1 hb) h

section Cert

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop]
theorem normAWL_polyTime' {m d : α → ℕ} {A : α → List (List ℚ)} {R : α → ℚ}
    (hm : ComputableInPolyTime m input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input (encList (encList encRat)))
    (hR : ComputableInPolyTime R input encRat) :
    ComputableInPolyTime (fun a => normAWL (m a) (d a) (A a) (R a)) input encRat := by
  unfold normAWL
  have hrow : ComputableInPolyTime (fun q : α × ℕ =>
      (((List.range (d q.1)).map fun j => |matQ (A q.1) q.2 j|).sum) ^ 2) (encPair input encUnary)
      encRat := by
    have hj : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => |matQ (A q.1.1) q.1.2 q.2|)
        (encPair (encPair input encUnary) encUnary) encRat :=
      rabs_polyTime' (matQ_polyTime' (hA.comp (by polytime)) (by polytime) (by polytime))
    have hl := ComputableInPolyTime.mapWith hj ComputableInPolyTime.id'
      (list := fun q : α × ℕ => List.range (d q.1)) (by
        have := hd.comp (ComputableInPolyTime.fst input encUnary); polytime)
    have hs := MaxCut.TM.ratSum_polyTime' hl
    exact ComputableInPolyTime.rat_pow' hs (ComputableInPolyTime.const 2)
  have hl := ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id'
    (list := fun a => List.range (m a)) (by polytime)
  have hs := MaxCut.TM.ratSum_polyTime' hl
  polytime

theorem lbB_polyTime : ComputableInPolyTime lbB encSP encBool := by
  unfold lbB
  have hp : ComputableInPolyTime (fun p : SP Cst => p) encSP encSP := ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun p : SP Cst => (Cst.dp p.1).n) encSP encUnary := by polytime
  have hκ : ComputableInPolyTime (fun p : SP Cst => (Cst.dp p.1).kappa) encSP encUnary := by
    polytime
  have hs := slackC_polyTime' (nuc := fun p : SP Cst => (Cst.dp p.1).nuc) (by polytime) hκ hn
    (unaryCastQ_polyTime' hn)
  have hw := normAWL_polyTime' (m := fun p : SP Cst => (Cst.dp p.1).m)
    (d := fun p : SP Cst => (Cst.dp p.1).d) (by polytime) (by polytime) (by polytime)
    (R := fun p : SP Cst => (Cst.dp p.1).R) (by polytime)
  have hκq := unaryCastQ_polyTime' hκ
  polytime

/-- **The parameter tests are decided in polynomial time.** -/
theorem validB_polyTime : ComputableInPolyTime validB encSP encBool := by
  unfold validB
  have hp : ComputableInPolyTime (fun p : SP Cst => p) encSP encSP := ComputableInPolyTime.id'
  have hl := lbB_polyTime
  have hn : ComputableInPolyTime (fun p : SP Cst => (Cst.dp p.1).n) encSP encUnary := by polytime
  have hd : ComputableInPolyTime (fun p : SP Cst => (Cst.dp p.1).d) encSP encUnary := by polytime
  have hm : ComputableInPolyTime (fun p : SP Cst => (Cst.dp p.1).m) encSP encUnary := by polytime
  have hκ : ComputableInPolyTime (fun p : SP Cst => (Cst.dp p.1).kappa) encSP encUnary := by
    polytime
  polytime

@[fun_prop]
theorem validB_polyTime' {f : α → SP Cst} (hf : ComputableInPolyTime f input encSP) :
    ComputableInPolyTime (fun a => validB (f a)) input encBool := validB_polyTime.comp hf

theorem ite_validB {β : Type} (p : SP Cst) (a b : β) :
    (if ValidP Cst.dp p then a else b) = if validB p = true then a else b := by
  by_cases h : ValidP Cst.dp p
  · have h' := (validB_iff p).2 h
    simp [h, h']
  · have h' : validB p = false := by
      cases hb : validB p
      · rfl
      · exact absurd ((validB_iff p).1 hb) h
    simp [h, h']

theorem rOutQ_eq (p : SP Cst) :
    rOutQ Cst.dp p = if validB p = true then 3 * (Cst.dp p.1).R else 2 := by
  unfold rOutQ
  exact ite_validB p _ _

theorem rOutQ_polyTime : ComputableInPolyTime (rOutQ Cst.dp) encSP encRat := by
  have e : rOutQ Cst.dp = fun p => if validB p = true then 3 * (Cst.dp p.1).R else 2 :=
    funext rOutQ_eq
  rw [e]
  have hp : ComputableInPolyTime (fun p : SP Cst => p) encSP encSP := ComputableInPolyTime.id'
  exact validB_polyTime.ite' (by polytime) (ComputableInPolyTime.const _)

@[fun_prop]
theorem rOutQ_polyTime' {f : α → SP Cst} (hf : ComputableInPolyTime f input encSP) :
    ComputableInPolyTime (fun a => rOutQ Cst.dp (f a)) input encRat := rOutQ_polyTime.comp hf

end Cert

/-! ### The five parameter certificates -/

theorem dim_polyTime :
    ComputableInPolyTime (deficitScore Cst.dp).dim encSP encNat := by
  have hp : ComputableInPolyTime (fun p : SP Cst => p) encSP encSP := ComputableInPolyTime.id'
  have hm : ComputableInPolyTime (fun p : SP Cst => (Cst.dp p.1).m) encSP encUnary := by polytime
  exact ComputableInPolyTime.unary_to_binary.comp hm

theorem bound_polyTime :
    ComputableInPolyTime (deficitScore Cst.dp).bound encSP encNat := by
  have hp : ComputableInPolyTime (fun p : SP Cst => p) encSP encSP := ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun p : SP Cst => (Cst.dp p.1).n) encSP encUnary := by polytime
  exact ComputableInPolyTime.unary_to_binary.comp hn

theorem eps_polyTime :
    ComputableInPolyTime (deficitScore Cst.dp).eps encSP encRat := by
  have e : (deficitScore Cst.dp).eps = fun p => if validB p = true then (Cst.dp p.1).eps else 1 / 4 := by
    funext p
    show (if ValidP Cst.dp p then (Cst.dp p.1).eps else 1 / 4) = _
    exact ite_validB p _ _
  rw [e]
  have hp : ComputableInPolyTime (fun p : SP Cst => p) encSP encSP := ComputableInPolyTime.id'
  exact validB_polyTime.ite' (by polytime) (ComputableInPolyTime.const _)

theorem rIn_polyTime :
    ComputableInPolyTime (deficitScore Cst.dp).rIn encSP encRat := by
  have e : (deficitScore Cst.dp).rIn = fun p => if validB p = true then (Cst.dp p.1).r else 1 / 2 := by
    funext p
    show (if ValidP Cst.dp p then (Cst.dp p.1).r else 1 / 2) = _
    exact ite_validB p _ _
  rw [e]
  have hp : ComputableInPolyTime (fun p : SP Cst => p) encSP encSP := ComputableInPolyTime.id'
  exact validB_polyTime.ite' (by polytime) (ComputableInPolyTime.const _)

theorem rOut_polyTime :
    ComputableInPolyTime (deficitScore Cst.dp).rOut encSP encRat := rOutQ_polyTime

/-- The explicit form of a certificate, for the encodings of `Bit/Cited.lean`. -/
theorem comp_of_polyTime {β : Type} {f : SP Cst → β} {encOut encOut' : β ↪ List Bool}
    (he : encOut' = encOut) (h : ComputableInPolyTime f encSP encOut) :
    ∃ K E : ℕ, ComputableInTimeAndSpace f encSP encOut'
      (fun p => K * ((encSP p).length + 1) ^ E) (fun p => K * ((encSP p).length + 1) ^ E) := by
  subst he; exact exists_bound_of_polyTime h

theorem comp_dim : ∃ K E : ℕ, ComputableInTimeAndSpace (deficitScore Cst.dp).dim encSP
    Encoding.encNat (fun p => K * ((encSP p).length + 1) ^ E)
      (fun p => K * ((encSP p).length + 1) ^ E) :=
  comp_of_polyTime stmt_encNat_eq dim_polyTime

theorem comp_bound : ∃ K E : ℕ, ComputableInTimeAndSpace (deficitScore Cst.dp).bound encSP
    Encoding.encNat (fun p => K * ((encSP p).length + 1) ^ E)
      (fun p => K * ((encSP p).length + 1) ^ E) :=
  comp_of_polyTime stmt_encNat_eq bound_polyTime

theorem comp_eps : ∃ K E : ℕ, ComputableInTimeAndSpace (deficitScore Cst.dp).eps encSP
    Encoding.encRat (fun p => K * ((encSP p).length + 1) ^ E)
      (fun p => K * ((encSP p).length + 1) ^ E) :=
  comp_of_polyTime stmt_encRat_eq eps_polyTime

theorem comp_rIn : ∃ K E : ℕ, ComputableInTimeAndSpace (deficitScore Cst.dp).rIn encSP
    Encoding.encRat (fun p => K * ((encSP p).length + 1) ^ E)
      (fun p => K * ((encSP p).length + 1) ^ E) :=
  comp_of_polyTime stmt_encRat_eq rIn_polyTime

theorem comp_rOut : ∃ K E : ℕ, ComputableInTimeAndSpace (deficitScore Cst.dp).rOut encSP
    Encoding.encRat (fun p => K * ((encSP p).length + 1) ^ E)
      (fun p => K * ((encSP p).length + 1) ^ E) :=
  comp_of_polyTime stmt_encRat_eq rOut_polyTime

/-! ### The evaluator's test `θ ∈ Θ` -/

/-- `θ ∈ Θ ∩ ℚ^m`, as a Boolean. -/
def inThetaB (p : SP Cst) (θ : List ℚ) : Bool :=
  decide (θ.length = (Cst.dp p.1).m) &&
    decide (((List.range (Cst.dp p.1).m).map fun i => (θ.getD i 0) ^ 2).sum ≤ rOutQ Cst.dp p ^ 2)

theorem inThetaB_iff (p : SP Cst) (θ : List ℚ) : inThetaB p θ = true ↔ InTheta Cst.dp p θ := by
  unfold inThetaB InTheta
  rw [MaxCut.TM.sum_fin_eq_list (Cst.dp p.1).m (fun i => (θ.getD i 0) ^ 2)]
  simp only [Bool.and_eq_true, decide_eq_true_iff]

@[fun_prop]
theorem inThetaB_polyTime' {α : Type} {input : α ↪ List Bool} {p : α → SP Cst} {θ : α → List ℚ}
    (hp : ComputableInPolyTime p input encSP) (hθ : ComputableInPolyTime θ input (encList encRat)) :
    ComputableInPolyTime (fun a => inThetaB (p a) (θ a)) input encBool := by
  unfold inThetaB
  have hm : ComputableInPolyTime (fun a => (Cst.dp (p a).1).m) input encUnary := by polytime
  have hlen : ComputableInPolyTime (fun a => (θ a).length) input encUnary := by polytime
  have hr := rOutQ_polyTime' hp
  polytime

end SparseMean.TM
