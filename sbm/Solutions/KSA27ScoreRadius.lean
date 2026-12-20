import Solutions.KSA27ScoreGeometry
import Solutions.KSA27ScoreFormats

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A27

open KSA37 PolyComputable

def scoreRadius (m : ℕ) : ℚ := A24.outerR m + (residualBound m + 2)

theorem pc_residualBound : PolyComputable unaryCodec ratCodec residualBound := by
  have hn := pc_runNatRat.comp (pc_unaryToNat.comp pc_unarySucc)
  have hb := ratArithContract.add.comp
    ((ratArithContract.mul.comp ((const 2).pair hn)).pair (const 1))
  exact (ratArithContract.mul.comp (hb.pair hb)).congr fun m => by simp [residualBound, pow_two]

theorem pc_scoreRadius : PolyComputable unaryCodec ratCodec scoreRadius :=
  ratArithContract.add.comp
    (A24.pc_outerR.pair (ratArithContract.add.comp (pc_residualBound.pair (const 2))))

def ScoreSepValid {d γ ε : ℝ} (pub : A37Public d γ ε) (sep : List Bool → List Bool) : Prop :=
    ∀ (m : ℕ), 3 ≤ m →
      ∀ (T : SignSketch pub.prm.CT (m + 1))
        (z : Fin (KSParams.sketchDim pub.prm.CT (m + 1)) → ℚ),
        ‖ratPoint z‖ ≤ ((m + 1 : ℕ) : ℝ) + 1 →
      ∀ (y : Fin (A24.dimA m + 1) → ℚ) (δ : ℚ), 0 < δ →
        ∃ a, sep (Cited.pointQuery (A24.dimA m + 1) (scoreRadius m)
            (scoreName m (encSketch T) (List.ofFn z)) y δ) = Cited.encOptVec a ∧
          Cited.WSEPValid (scoreBody (A24.gamA pub) pub.prm.ν T (ratPoint z)) y δ a

/-- Interpret a name-dependent family of bodies at the dimension advertised by its name. -/
noncomputable def namedFamily (N : List Bool → ℕ)
    (K : (w : List Bool) → Set (Fin (N w) → ℝ))
    (n : ℕ) (_R : ℚ) (w : List Bool) : Set (Fin n → ℝ) :=
  if h : N w = n then h ▸ K w else ∅

@[simp] theorem namedFamily_self (N : List Bool → ℕ)
    (K : (w : List Bool) → Set (Fin (N w) → ℝ)) (R : ℚ) (w : List Bool) :
    namedFamily N K (N w) R w = K w := by
  simp [namedFamily]

def decodeSketch (CT n : ℕ) (w : List Bool) : SignSketch CT n :=
  (sketchEquiv (KSParams.sketchDim CT n) n).symm fun i => w[i.val]?.getD false

@[simp] theorem decodeSketch_encSketch (CT n : ℕ) (T : SignSketch CT n) :
    decodeSketch CT n (encSketch T) = T := by
  unfold decodeSketch encSketch
  rw [show (fun i => (List.ofFn (sketchEquiv (KSParams.sketchDim CT n) n T))[i.val]?.getD false) =
    sketchEquiv (KSParams.sketchDim CT n) n T from funext fun i => A24.a24GetD_ofFn _ i false]
  exact Equiv.symm_apply_apply _ _

def ScoreEvalValid {d γ ε : ℝ} (pub : A37Public d γ ε)
    (F : (ℕ × List Bool × List ℚ) × List (List ℚ) × ℚ → ℚ) : Prop :=
      ∀ (m : ℕ), 3 ≤ m →
      ∀ (T : SignSketch pub.prm.CT (m + 1))
        (z : Fin (KSParams.sketchDim pub.prm.CT (m + 1)) → ℚ),
        ‖ratPoint z‖ ≤ ((m + 1 : ℕ) : ℝ) + 1 →
      ∀ (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (τ : ℚ), 0 < τ →
        |(F ((m, encSketch T, List.ofFn z), List.ofFn fun i => List.ofFn (Q i), τ) : ℝ) -
          KS1694Latent.latentScore (KSGlue.signSketchCLM T) (pub.prm.Γ : ℝ) (pub.η : ℝ)
            (pub.prm.a : ℝ) (pub.prm.w : ℝ) (Q.map (fun q : ℚ => (q : ℝ))) (ratPoint z)| ≤ τ

end PurePrivacy1694.KST81.A27
