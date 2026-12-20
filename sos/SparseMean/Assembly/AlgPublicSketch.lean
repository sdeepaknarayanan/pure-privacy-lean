import SparseMean.Assembly.Concrete
import SparseMean.Bit.PublicSketch

/-!
# The finite random tape with a public sketch

The public prefix is determined by the public input and the number of records. On each
shaped input, the remaining tape has enough bits for every branch, even if the input
records were selected after the prefix was revealed. The law at each fixed prefix is
the pipeline with its sketch fixed, and this pipeline is private.
-/

open scoped ENNReal
open MvPolynomial SoS SoS.Solver

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit SparseMean.TM SparseMean.Deficit

namespace Parts

variable {Cst Sk Rec : Type} (C : Parts Cst Sk Rec)

/-- The public sketch prefix length, with an empty prefix on invalid public parameters. -/
def publicSketchCoins (p : Params) (ℓ₀ n : ℕ) : ℕ :=
  if C.valid p n then C.m (C.cst p ℓ₀ n) * p.2.1 else 0

/-- The prefix fits in the original full tape on every shaped input. -/
theorem publicSketchCoins_le (coinsN : ℕ → ℕ) (hN : C.CoinsEnough coinsN) (x : Inst)
    (hs : shapeOK x = true) :
    C.publicSketchCoins x.1 x.2.1 x.2.2.length ≤ coinsN (encInst x).length := by
  cases hv : C.valid x.1 x.2.2.length
  · simp [publicSketchCoins, hv]
  · have h := hN x hv hs (C.sketch (C.cst x.1 x.2.1 x.2.2.length) []) 0 0
    simp only [publicSketchCoins, hv, ite_true]
    exact (Nat.le_add_right _ _).trans h

/-- The actual tape law at a fixed public prefix is the pipeline at the resulting sketch. -/
theorem fixedPrefixLaw_alg (coinsN : ℕ → ℕ) (hN : C.CoinsEnough coinsN) (x : Inst) (c : Cst)
    (hc : C.cst x.1 x.2.1 x.2.2.length = c) (hv : C.valid x.1 x.2.2.length = true)
    (hs : shapeOK x = true) (pre : List Bool) (hp : pre.length = C.m c * x.1.2.1) :
    fixedPrefixLaw (alg C) coinsN x pre =
      pipeline (PMF.pure (C.sketch c pre)) (C.law₁ c) (C.law₂ c) (C.law₃ c) (C.decOut c)
        (x.2.2.map (C.norm c)) := by
  subst c
  let c := C.cst x.1 x.2.1 x.2.2.length
  let Y := x.2.2.map (C.norm c)
  have hstage (j₁ j₂ : ℕ) : (C.q₁ c + C.b₁ c) + ((C.q₂ c + C.b₂ c) +
      C.coinsS ((c, C.sketch c pre, C.Lhat c j₁ j₂), Y)) ≤
      coinsN (encInst x).length - pre.length := by
    have h := hN x hv hs (C.sketch c pre) j₁ j₂
    change C.need c x.1.2.1 Y (C.sketch c pre) j₁ j₂ ≤ _ at h
    rw [Parts.need, ← hp] at h
    omega
  have hrun (tail : List Bool) : alg C (x, pre ++ tail) =
      C.stage1 c Y (C.sketch c pre) tail := by
    simp only [alg, hv, hs, Bool.and_self, ite_true, algCore]
    exact congrArg₂ (C.stage1 c Y) (congrArg (C.sketch c) (List.take_left' hp))
      (List.drop_left' hp)
  unfold fixedPrefixLaw
  simp only [hrun, pipeline, PMF.pure_bind]
  exact C.stage1_law c Y (C.sketch c pre) hstage

/-- Public parameters that fail validation give a constant output for every fixed prefix. -/
theorem fixedPrefixLaw_alg_invalid (coinsN : ℕ → ℕ) (x : Inst)
    (hv : C.valid x.1 x.2.2.length = false) (pre : List Bool) :
    fixedPrefixLaw (alg C) coinsN x pre = PMF.pure [] := by
  unfold fixedPrefixLaw
  have e : (fun tail => alg C (x, pre ++ tail)) = Function.const (List Bool) [] := by
    funext tail
    simp [alg, hv]
  rw [e, PMF.map_const]

end Parts

/-- Privacy of the output conditional on any public prefix of the designated length. -/
theorem alg_fixedPrefix_dp {Cst Sk Rec : Type} (C : Parts Cst Sk Rec) (coinsN : ℕ → ℕ)
    (hN : C.CoinsEnough coinsN) (k d : ℕ) (R ε α β : ℚ) (n ℓ₀ : ℕ)
    {a₁ τ₁ ζ₁ a₂ τ₂ ζ₂ cS ε'' ε' : ℝ}
    (hyp : C.valid (k, d, R, ε, α, β) n = true →
      C.Coarse n d (C.cst (k, d, R, ε, α, β) ℓ₀ n) a₁ τ₁ ζ₁ ∧
        C.Fine n d (C.cst (k, d, R, ε, α, β) ℓ₀ n) a₂ τ₂ ζ₂ ∧
          C.Samp (C.cst (k, d, R, ε, α, β) ℓ₀ n) cS ε'')
    (hle : (9 * a₁ / 4 + 4 * τ₁ + 2 * ζ₁) + (9 * a₂ / 4 + 4 * τ₂ + 2 * ζ₂) +
      (2 * cS + 2 * ε'') ≤ ε') (hε' : 0 ≤ ε') (pre : List Bool)
    (hp : pre.length = C.publicSketchCoins (k, d, R, ε, α, β) ℓ₀ n) :
    Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
      (fun X => fixedPrefixLaw (alg C) coinsN ((k, d, R, ε, α, β), ℓ₀, records X) pre)
      ε' 0 := by
  cases hv : C.valid (k, d, R, ε, α, β) n
  · have e : (fun X : Data n d => fixedPrefixLaw (alg C) coinsN
          ((k, d, R, ε, α, β), ℓ₀, records X) pre) = fun _ => PMF.pure [] :=
        funext fun X => C.fixedPrefixLaw_alg_invalid coinsN _ (by simpa [records] using hv) pre
    rw [e]
    exact dp_const _ hε'
  · let c := C.cst (k, d, R, ε, α, β) ℓ₀ n
    have hlength : pre.length = C.m c * d := by
      simpa [Parts.publicSketchCoins, hv, c] using hp
    have e : (fun X : Data n d => fixedPrefixLaw (alg C) coinsN
          ((k, d, R, ε, α, β), ℓ₀, records X) pre) =
        pipeline (PMF.pure (C.sketch c pre)) (fun X => C.law₁ c (C.nrec c X))
          (fun X => C.law₂ c (C.nrec c X)) (fun X => C.law₃ c (C.nrec c X)) (C.decOut c) := by
      funext X
      have hlen : (records X).length = n := by simp [records]
      exact C.fixedPrefixLaw_alg coinsN hN _ c (by simp [hlen, c]) (by simpa only [hlen] using hv)
        (shapeOK_records (k, d, R, ε, α, β) rfl ℓ₀ X) pre hlength
    rw [e]
    obtain ⟨h₁, h₂, h₃⟩ := hyp hv
    exact (parts_pipeline_dp C n d c _ h₁ h₂ h₃).mono hle le_rfl

/-- At every public sketch prefix, the concrete algorithm is pure `ε`-DP. -/
theorem concrete_fixedPrefix_dp (T : Tune) (hT : T.OK) {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) {Cp : ℝ} (hCp : Cp ≤ T.Cp) (hγ : ∀ p, 0 < γ₅ p)
    (hlaw : ∀ (p : SP Cst) (Y : List (List ℚ)),
      (∀ θ ∈ (HKMNScore.lawOf S coinsS (p, Y)).support,
        OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ ∧
          vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p) ∧
      ∀ θ : List ℚ, OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ →
        vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p →
        ENNReal.ofReal (Real.exp (-(Cp * (deficitScore Cst.dp).eps p)) *
            (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)) ≤
          HKMNScore.lawOf S coinsS (p, Y) θ ∧
        HKMNScore.lawOf S coinsS (p, Y) θ ≤ ENNReal.ofReal (Real.exp (Cp * (deficitScore Cst.dp).eps p) *
            (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)))
    (coinsN : ℕ → ℕ) (hN : (parts T solve S coinsS).CoinsEnough coinsN)
    (k d : ℕ) (R ε α β : ℚ) (hε : 0 ≤ ε) (n ℓ₀ : ℕ)
    (pre : List Bool)
    (hp : pre.length = (parts T solve S coinsS).publicSketchCoins (k, d, R, ε, α, β) ℓ₀ n) :
    Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
      (fun X => fixedPrefixLaw (alg (parts T solve S coinsS)) coinsN
        ((k, d, R, ε, α, β), ℓ₀, records X) pre) ε 0 := by
  let C := parts T solve S coinsS
  have hεR : (0 : ℝ) ≤ ε := by exact_mod_cast hε
  have hCp0 : (0 : ℝ) ≤ (T.Cp : ℝ) := Nat.cast_nonneg _
  refine alg_fixedPrefix_dp C coinsN hN k d R ε α β n ℓ₀
    (a₁ := (ε : ℝ) / 18) (τ₁ := (ε : ℝ) / 32) (ζ₁ := (ε : ℝ) / 64) (a₂ := (ε : ℝ) / 18)
    (τ₂ := (ε : ℝ) / 32) (ζ₂ := (ε : ℝ) / 64)
    (cS := (T.Cp : ℝ) * ((ε : ℝ) / (8 * ((T.Cp : ℝ) + 1))))
    (ε'' := (ε : ℝ) / (8 * ((T.Cp : ℝ) + 1))) ?_ (budget_le hεR hCp0) hεR pre hp
  intro hv
  exact concrete_stage_hyp T hT hsolve S coinsS γ₅ hCp hγ hlaw k d R ε α β n ℓ₀
    (of_decide_eq_true hv)

end SparseMean.Assembly
