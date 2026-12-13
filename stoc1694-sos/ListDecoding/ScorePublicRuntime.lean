module

public import ListDecoding.ScoreScheduleRuntime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Exact rational public arguments of the score sampler and counter. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

private theorem rat_min_polyTime {A : Type} {encA : A ↪ List Bool} {x y : A → ℚ}
    (hx : ComputableInPolyTime x encA encRat) (hy : ComputableInPolyTime y encA encRat) :
    ComputableInPolyTime (fun a => min (x a) (y a)) encA encRat := by
  refine (ComputableInPolyTime.ite (ComputableInPolyTime.rat_le' hx hy) hx hy).of_enc_eq fun a => ?_
  by_cases h : x a ≤ y a <;> simp [h, le_of_not_ge]

private theorem unary_max_polyTime {A : Type} {encA : A ↪ List Bool} {x y : A → ℕ}
    (hx : ComputableInPolyTime x encA encUnary) (hy : ComputableInPolyTime y encA encUnary) :
    ComputableInPolyTime (fun a => max (x a) (y a)) encA encUnary := by
  refine (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hx hy) hy hx).of_enc_eq fun a => ?_
  by_cases h : x a < y a
  · simp [h, h.le]
  · simp [h, le_of_not_gt]

theorem scoreGridParams_polyTime {A : Type} {encA : A ↪ List Bool}
    {d : A → ℕ} {ε ρ η : A → ℚ}
    (hd : ComputableInPolyTime d encA encUnary) (he : ComputableInPolyTime ε encA encRat)
    (hr : ComputableInPolyTime ρ encA encRat) (hη : ComputableInPolyTime η encA encRat) :
    ComputableInPolyTime (fun a => scoreGridParams (d a) (ε a) (ρ a) (η a)) encA
      encHKMNGridParams := by
  have hInner := ComputableInPolyTime.rat_div' (rat_min_polyTime hη (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 4)
  have hOuter := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hr) (ComputableInPolyTime.const 2)
  have hLog := MaxCut.TM.clogQ_polyTime' (ComputableInPolyTime.rat_div' hOuter hInner)
  have hLogQ := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hLog)
  have hD := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hd)
  have hζ := ComputableInPolyTime.rat_div' he (ComputableInPolyTime.const 32)
  have hj := MaxCut.TM.clogQ_polyTime' (ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.rat_pow' hD (ComputableInPolyTime.const 100))) hLogQ) hζ)
  have hγ := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hj)
  exact (hkmnGridParams_polyTime hd hInner hOuter hγ).of_enc_eq fun a => by
    simp only [scoreGridParams, one_div]
    rfl

theorem scoreCap_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → ScoreSamplerParameters} {k : A → ℕ}
    (hε : ComputableInPolyTime (fun a => (p a).epsilon) encA encRat)
    (hk : ComputableInPolyTime k encA encUnary) :
    ComputableInPolyTime (fun a => (p a).cap (k a)) encA encRat := by
  have hK := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hk)
  have hlam := ComputableInPolyTime.rat_div' hε (ComputableInPolyTime.const 4)
  exact ComputableInPolyTime.rat_add' hK
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hlam)

theorem scoreMaxCalls_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → ScoreSamplerParameters}
    (hε : ComputableInPolyTime (fun a => (p a).epsilon) encA encRat)
    (hk : ComputableInPolyTime (fun a => (p a).levels) encA encUnary) :
    ComputableInPolyTime (fun a => (p a).maxCalls) encA encRat := by
  have hK := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hk)
  have hCap := scoreCap_polyTime (p := p) hε hk
  unfold ScoreSamplerParameters.maxCalls
  polytime

theorem scoreFailureBudget_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters}
    (hgrid : ComputableInPolyTime (fun a => (p a).grid) encA encHKMNGridParams)
    (hε : ComputableInPolyTime (fun a => (p a).epsilon) encA encRat)
    (hε₁ : ∀ a, (p a).epsilon ≤ 1)
    (hρ : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hk : ComputableInPolyTime (fun a => (p a).levels) encA encUnary) :
    ComputableInPolyTime (fun a => (p a).failureBudget) encA encRat := by
  have hM := scoreGridMesh_polyTime.comp hgrid
  have hK := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hk)
  have hζ := ComputableInPolyTime.rat_div' hε (ComputableInPolyTime.const 32)
  have hl := ComputableInPolyTime.rat_div' hε (ComputableInPolyTime.const 4)
  have hExpQ := ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hl) hK
  let e (a : A) := ⌈2 * (p a).lambda * (p a).levels⌉₊
  have hExpBin : ComputableInPolyTime e encA encNat := MaxCut.TM.natCeil_polyTime' hExpQ
  have hExp : ComputableInPolyTime e encA encUnary := by
    refine (ComputableInPolyTime.binary_min_unary' hk hExpBin).of_enc_eq fun a => ?_
    have he : e a ≤ (p a).levels := by
      apply Nat.ceil_le.2
      have h : 2 * (p a).lambda ≤ 1 := by unfold ScoreSamplerParameters.lambda; linarith [hε₁ a]
      exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (one_mul _)
    exact congrArg encUnary (Nat.min_eq_right he).symm
  have h1 := ComputableInPolyTime.rat_div' hζ (ComputableInPolyTime.const 4)
  have h2 := ComputableInPolyTime.rat_pow'
    (ComputableInPolyTime.rat_div' hM (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 3) hρ)) hd
  have h3 := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hExp)
  exact (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' h1 h2) h3).of_enc_eq
    fun a => by simp only [ScoreSamplerParameters.failureBudget, one_div, e]; rfl

theorem scoreShellVolume_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters}
    (Cs cs Cc cc : ℕ)
    (hg : ComputableInPolyTime (fun a => (p a).grid) encA encHKMNGridParams)
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary) :
    ComputableInPolyTime (fun a => (p a).shellVolume Cs cs Cc cc) encA encRat := by
  have hK := samplerSize_polyTime.comp hg
  have hA := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const Cs)
    ((ComputableInPolyTime.unary_pow cs).comp hK)
  have hB := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const Cc)
    ((ComputableInPolyTime.unary_pow cc).comp hK)
  have hL := unary_max_polyTime hA hB
  have hDy := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hL)
  have hfields : ComputableInPolyTime hkmnGridFields encHKMNGridParams
      (encPair encUnary (encPair encRat (encPair encRat encRat))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hinner := hfields.snd'.fst'.comp hg
  have hD := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hd)
  have hm := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hDy hinner)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 6) hD)
  exact (ComputableInPolyTime.rat_pow' hm hd).of_enc_eq fun a => by
    simp only [ScoreSamplerParameters.shellVolume, jointShellTolerance, one_div]
    rfl

theorem scoreOffsetWidth_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters}
    (Cs cs Cc cc : ℕ)
    (hg : ComputableInPolyTime (fun a => (p a).grid) encA encHKMNGridParams)
    (hε : ComputableInPolyTime (fun a => (p a).epsilon) encA encRat)
    (hε₁ : ∀ a, (p a).epsilon ≤ 1)
    (hρ : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hk : ComputableInPolyTime (fun a => (p a).levels) encA encUnary) :
    ComputableInPolyTime (fun a => (p a).offsetWidth Cs cs Cc cc) encA encUnary := by
  have hM := scoreMaxCalls_polyTime (p := p) hε hk
  have hβ := scoreFailureBudget_polyTime hg hε hε₁ hρ hd hk
  have hV := scoreShellVolume_polyTime Cs cs Cc cc hg hd
  have hW := ComputableInPolyTime.rat_pow'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hρ) hd
  have harg := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 4) hM) hW)
    (ComputableInPolyTime.rat_mul' hβ hV)
  exact unary_max_polyTime (ComputableInPolyTime.const 3) (MaxCut.TM.clogQ_polyTime' harg)

theorem scoreQueryMesh_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters}
    {width : A → ℕ}
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hν : ComputableInPolyTime (fun a => (p a).slack) encA encRat)
    (hw : ComputableInPolyTime width encA encUnary) :
    ComputableInPolyTime (fun a => (p a).queryMesh (width a)) encA encRat := by
  have hD := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hd)
  have hq := MaxCut.TM.clogQ_polyTime'
    (ComputableInPolyTime.rat_div' hD (ComputableInPolyTime.rat_pow'
      (ComputableInPolyTime.rat_mul' hν (offsetMesh_polyTime hw)) (ComputableInPolyTime.const 2)))
  have he := (ComputableInPolyTime.unary_div_const 2).comp
    (ComputableInPolyTime.unary_add' hq (ComputableInPolyTime.const 1))
  exact (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) he)).of_enc_eq
    fun a => by simp only [ScoreSamplerParameters.queryMesh, one_div]; rfl

end ListDecoding
