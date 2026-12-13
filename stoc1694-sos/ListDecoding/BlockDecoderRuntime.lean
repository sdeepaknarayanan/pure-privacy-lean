module

public import ListDecoding.BlockRawRuntime
public import ListDecoding.BlockSolveRuntime

/-! End-to-end bit complexity of the exact finite block decoder. -/

@[expose] public section

open Turing.MultiTapeTM ListDecoding.RawCertificate

namespace ListDecoding

theorem runBlockDecoder_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length))
    {A : Type} {encA : A ↪ List Bool} {p : A → BlockSolverParams}
    {X : A → ℕ → ℕ → ℚ} {B slots width : A → ℕ} {threshold R τ : A → ℚ} {tape : A → List Bool}
    (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime (fun a => (p a).layout.records) encA encUnary)
    (hd : ComputableInPolyTime (fun a => (p a).layout.dimension) encA encUnary)
    (ht : ComputableInPolyTime (fun a => (p a).layout.order) encA encUnary)
    (hD : ComputableInPolyTime (fun a => (p a).degree) encA encUnary)
    (hi : ComputableInPolyTime (fun a => (p a).inliers) encA encNat)
    (hRbar : ComputableInPolyTime (fun a => (p a).Rbar) encA encRat)
    (hU : ComputableInPolyTime (fun a => (p a).momentUpper) encA encRat)
    (hG : ComputableInPolyTime (fun a => (p a).momentGramScale) encA encRat)
    (hM : ComputableInPolyTime (fun a => (p a).momentRadius) encA encRat)
    (hThreshold : ComputableInPolyTime threshold encA encRat)
    (hR : ComputableInPolyTime R encA encRat) (hτ : ComputableInPolyTime τ encA encRat)
    (hslots : ComputableInPolyTime slots encA encUnary) (hwidth : ComputableInPolyTime width encA encUnary)
    (htape : ComputableInPolyTime tape encA encBits)
    (hX : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => X x.1.1 x.1.2 x.2)
      (encPair (encPair encA encUnary) encUnary) encRat)
    (hBD : ∀ a, (p a).degree ≤ B a)
    (hBE : ∀ a, ((p a).layout.size + 1) ^ (p a).degree ≤ B a)
    (hBO : ∀ a, (p a).layout.order ≤ B a)
    (hBM : ∀ a, ((p a).layout.dimension + 1) ^ (p a).layout.order ≤ B a)
    (hBP : ∀ a, (2 * (p a).layout.dimension) ^ (p a).layout.order ≤ B a) :
    ComputableInPolyTime
      (fun a => runBlockDecoder solve (p a) (X a) (threshold a) (R a) (τ a) (slots a) (width a) (tape a))
      encA encOutput := by
  have hHalf (a : A) : (p a).layout.order / 2 ≤ B a := (Nat.div_le_self _ _).trans (hBO a)
  have hHalfPow (a : A) : ((p a).layout.dimension + 1) ^ ((p a).layout.order / 2) ≤ B a :=
    (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (hBM a)
  have hs : ComputableInPolyTime (fun a => (p a).layout.size) encA encUnary := by
    apply (layoutSize_polyTime hB hn hd ht hHalf hHalfPow).of_enc_eq
    intro a
    cases (p a).layout
    rfl
  have hBasis : ComputableInPolyTime (fun a => (p a).layout.directionBasis) encA encCertificateExponents :=
    homogeneousExponents_polyTime hB hd ((ComputableInPolyTime.unary_div_const 2).comp ht) hHalf hHalfPow
  have he := momentExponents_polyTime hB hs hD hBD hBE
  have hCount : ComputableInPolyTime (fun a => (p a).moments) encA encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp he
  let delta (a : A) := (threshold a) ^ 2
  have hδ : ComputableInPolyTime delta encA encRat :=
    ComputableInPolyTime.rat_pow' hThreshold (ComputableInPolyTime.const 2)
  have hδ₂ := ComputableInPolyTime.rat_pow' hδ (ComputableInPolyTime.const 2)
  have hNm := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)
  have hTol := ComputableInPolyTime.rat_div' hδ₂ (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 8)
    (ComputableInPolyTime.rat_add' hNm (ComputableInPolyTime.const 1)))
  have hSlack := ComputableInPolyTime.rat_sub' hδ hδ₂
  have hCap := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hNm
  have hResolution := ComputableInPolyTime.rat_div' hδ₂ (ComputableInPolyTime.const 4)
  let es := encPair encA encRat
  let f := ComputableInPolyTime.fst encA encRat
  let spread := ComputableInPolyTime.snd encA encRat
  have hX' : ComputableInPolyTime (fun x : ((A × ℚ) × ℕ) × ℕ => X x.1.1.1 x.1.2 x.2)
      (encPair (encPair es encUnary) encUnary) encRat := by
    let outer := ComputableInPolyTime.fst (encPair es encUnary) encUnary
    let fst := (ComputableInPolyTime.fst es encUnary).comp outer
    let i := (ComputableInPolyTime.snd es encUnary).comp outer
    exact hX.comp (((f.comp fst).prod i).prod (ComputableInPolyTime.snd (encPair es encUnary) encUnary))
  have hRows := blockSolverRows_polyTime (p := p ∘ Prod.fst) (X := fun a => X a.1)
    (hB.comp f) (hn.comp f) (hd.comp f) (hs.comp f) (ht.comp f) (hBasis.comp f) (hD.comp f)
    (hi.comp f) (hRbar.comp f) (hU.comp f) (hG.comp f) (hM.comp f) spread (hSlack.comp f) hX'
    (fun a => hBD a.1) (fun a => hBE a.1) (fun a => hBO a.1) (fun a => hBM a.1) (fun a => hBP a.1)
  have hAt : ComputableInPolyTime
      (fun a : A × ℚ => (blockSearchAt solve (p a.1) (X a.1) (delta a.1) a.2).map List.ofFn)
      es (encOption (encList encRat)) :=
    blockSearchAtRows_polyTime (delta := delta ∘ Prod.fst) hC hsolver (hCount.comp f) (hM.comp f)
      (hTol.comp f) hRows
  let fRead := ComputableInPolyTime.fst encA (encList encRat)
  let y := ComputableInPolyTime.snd encA (encList encRat)
  have hRead := blockReadbackRows_polyTime (hn.comp fRead) (hd.comp fRead) (hs.comp fRead) (he.comp fRead) y
  have hOut := solveBlockMoments_polyTime_of_search (read := fun x => blockReadbackRows (p x.1) x.2)
    hCap hResolution hi hAt hRead (fun a y => blockReadbackRows_eq (p a) y)
  exact (blockReadoutRows_polyTime hd hslots hwidth hOut hThreshold hR hτ htape).of_enc_eq
    (fun a => congrArg encOutput (blockReadoutRows_eq _ _ _ _ _ _ _).symm)

end ListDecoding
