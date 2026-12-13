import Solutions.SBMPartialGridProgramCost
import Solutions.SBMRationalRoundingCost

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open KST81 KSA37 KSMain PolyComputable

set_option maxHeartbeats 3000000

namespace Numerics

variable {C₀ : ℕ} {ε₀ : ℚ}

private abbrev RawInput := (List Bool × List Bool) × List Bool
private abbrev rawInputCodec := (Codec.bits.prod Codec.bits).prod Codec.bits

private theorem poly_releaseCenters (ε₀ : ℚ) (hε : 0 < ε₀) {emp : RawEmpiricalInput → ℚ × ℚ}
    (hemp : PolyComputable rawEmpiricalCodec Grid.intervalCodec emp) :
    PolyComputable Codec.bits (ratCodec.prod ratCodec) (fun g : List Bool =>
      (edgeCountWord g, clipCenter ((leadingOnes g).choose 2)
        (emp (g, Scalar.requestedWidth (leadingOnes g) ε₀ 2)))) := by
  have hη := (Scalar.poly_centerWidth (Scalar.mesh ε₀) (Scalar.rate ε₀ 2) (Scalar.omega ε₀)
    (by unfold Scalar.rate; positivity)).comp pc_runGraphN
  have he := hemp.comp (id.pair hη)
  have clip := poly_clipCenter.comp ((Scalar.poly_nChooseTwo.comp pc_runGraphN).pair he)
  exact (poly_edgeCountWord.pair clip).congr fun _ => rfl

private theorem poly_releasePair (ε₀ : ℚ) (hε : 0 < ε₀) {emp : RawEmpiricalInput → ℚ × ℚ}
    (hem : PolyComputable rawEmpiricalCodec Grid.intervalCodec emp) :
    PolyComputable (Codec.bits.prod Codec.bits) (ratCodec.prod ratCodec)
      (fun p : List Bool × List Bool =>
        let n := leadingOnes p.1
        (Scalar.release (Scalar.mesh ε₀) (Scalar.rate ε₀ 1) (Scalar.omega ε₀) n (edgeCountWord p.1) p.2,
          Scalar.release (Scalar.mesh ε₀) (Scalar.rate ε₀ 2) (Scalar.omega ε₀) n
            (clipCenter (n.choose 2) (emp (p.1, Scalar.requestedWidth n ε₀ 2)))
            (p.2.drop (Scalar.budget n ε₀ 1)))) := by
  have g : PolyComputable (Codec.bits.prod Codec.bits) Codec.bits Prod.fst := fst
  have tape : PolyComputable (Codec.bits.prod Codec.bits) Codec.bits Prod.snd := snd
  have n := pc_runGraphN.comp g
  have centers := (poly_releaseCenters ε₀ hε hem).comp g
  have r (Δ : ℕ) := Scalar.poly_release (Scalar.mesh ε₀) (Scalar.rate ε₀ Δ) (Scalar.omega ε₀)
    (by unfold Scalar.rate; positivity)
  have second := pc_drop.comp (((poly_scalarBudget hε 1).comp n).pair tape)
  have e := (r 1).comp (n.pair ((fst.comp centers).pair tape))
  have s := (r 2).comp (n.pair ((snd.comp centers).pair second))
  exact (e.pair s).congr fun _ => rfl

private theorem releasePair_eq (N : Numerics C₀ ε₀) {f : RawEmpiricalInput → ℚ × ℚ}
    (hf : ∀ {n} (G : Graph n) η, 2 ≤ n → 0 < η → f (encodeGraph G, η) = N.empirical G η)
    {n : ℕ} (G : Graph n) (hn : 2 ≤ n) (hε : 0 < ε₀) (l : List Bool) :
    let r₁ := Scalar.release (Scalar.mesh ε₀) (Scalar.rate ε₀ 1) (Scalar.omega ε₀) n (edgeCountWord (encodeGraph G)) l
    let r₂ := Scalar.release (Scalar.mesh ε₀) (Scalar.rate ε₀ 2) (Scalar.omega ε₀) n
      (clipCenter (n.choose 2) (f (encodeGraph G, Scalar.requestedWidth n ε₀ 2)))
      (l.drop (Scalar.budget n ε₀ 1))
    (r₁, r₂) = (Scalar.numericValue (Scalar.drawRelease n ε₀ 1 (scalarCenterEdges G)
        (takeBlock (Scalar.budget n ε₀ 1) l)),
      Scalar.numericValue (Scalar.drawRelease n ε₀ 2 (N.scalarCenterScore G)
        (takeBlock (Scalar.budget n ε₀ 2) (l.drop (Scalar.budget n ε₀ 1))))) := by
  dsimp only
  rw [hf G _ hn (Scalar.requestedWidth_pos n ε₀ 2 hε (by decide))]
  rw [Scalar.release_eq, Scalar.release_eq]
  rfl

private theorem materialize_sign {n : ℕ} (C₀ : ℕ) (l : List Bool) :
    takeList (signCodec n C₀).bits l =
      encSketch ((signCodec n C₀).equiv.symm (takeBlock (signCodec n C₀).bits l)) := by
  exact congrArg List.ofFn ((signCodec n C₀).equiv.apply_symm_apply _).symm

private theorem poly_acceptedProgram (N : Numerics C₀ ε₀) (hC : 0 < C₀) (hε : 0 < ε₀)
    (hN : N.Computable) :
    ∃ f : RawInput → List Bool, PolyComputable rawInputCodec Codec.bits f ∧
      ∀ {n : ℕ} (m : ℕ) (G : Graph n) (l : List Bool), 2 ≤ n →
        let ξ := (signCodec n C₀).equiv.symm (takeBlock (signCodec n C₀).bits l)
        let v := (N.sketchProgram G ξ).run (l.drop (signCodec n C₀).bits)
        f ((unary m, encodeGraph G), l) =
          List.ofFn (spectralRound (N.decoder ξ (meshPointQ v)) (1 / (m : ℚ))) := by
  obtain ⟨grid, hg, eg⟩ := poly_gridProgram N hC hε hN
  obtain ⟨decode, hd, ed⟩ := hN.decoder
  obtain ⟨round, hr, er⟩ := poly_spectralRound
  have g : PolyComputable rawInputCodec Codec.bits (fun p => p.1.2) := snd.comp fst
  have a : PolyComputable rawInputCodec Codec.bits (fun p => p.1.1) := fst.comp fst
  have l : PolyComputable rawInputCodec Codec.bits Prod.snd := snd
  have n := pc_runGraphN.comp g
  have p := (poly_signBits C₀).comp n
  have sign := pc_takeList.comp (p.pair l)
  have env := n.pair (g.pair sign)
  have rem := pc_drop.comp (p.pair l)
  have v := hg.comp (env.pair rem)
  have w := (poly_rawPoint C₀).comp (n.pair v)
  have X := hd.comp (env.pair w)
  have nWord := (show PolyComputable unaryCodec Codec.bits unary from ⟨id, PolyBit.id, fun _ => rfl⟩).comp n
  have m := pc_runNatRat.comp (pc_unaryToNat.comp (pc_runBitsToUnary.comp a))
  have aQ := ratArithContract.div.comp ((const 1).pair m)
  have aWord := (pc_runEncode ratCodec).comp aQ
  let pairBits := pc_runEncode (Codec.bits.prod Codec.bits)
  have rArgs := pairBits.comp ((pairBits.comp (nWord.pair aWord)).pair X)
  refine ⟨_, (pc_runBits hr).comp rArgs, ?_⟩
  intro n m G l hn
  dsimp only
  have horder : leadingOnes (encodeGraph G) = n := leadingOnes_replicate _ _
  simp only [horder, unary, List.length_replicate]
  have hsign : (signCodec (leadingOnes (encodeGraph G)) C₀).bits = (signCodec n C₀).bits :=
    congrArg (fun k => (signCodec k C₀).bits) horder
  rw [hsign, materialize_sign (n := n) C₀ l]
  rw [eg G _ _ hn, rawPoint_eq, ed G _ _ hn]
  exact er _ _

/-- Compile the exact execution trace of A.21, including the gate and both
independent scalar blocks, into the common `PolyBit` execution model. -/
theorem implementation_computable (N : Numerics C₀ ε₀) (hC : 0 < C₀) (hε : 0 < ε₀)
    (hN : N.Computable) : N.implementation.Computable := by
  obtain ⟨emp, hem, eem⟩ := hN.empirical
  obtain ⟨accepted, ha, ea⟩ := poly_acceptedProgram N hC hε hN
  obtain ⟨P, hP⟩ := publicBits_bound C₀ hε
  have a : PolyComputable rawInputCodec Codec.bits (fun p => p.1.1) := fst.comp fst
  have g : PolyComputable rawInputCodec Codec.bits (fun p => p.1.2) := snd.comp fst
  have l : PolyComputable rawInputCodec Codec.bits Prod.snd := snd
  have n := pc_runGraphN.comp g
  have m := pc_runNatRat.comp (pc_unaryToNat.comp (pc_runBitsToUnary.comp a))
  have α := ratArithContract.div.comp ((const 1).pair m)
  have rel := (poly_releasePair ε₀ hε hem).comp (g.pair l)
  have gate := (poly_a21Accept C₀ ε₀).comp ((pc_unaryToNat.comp n).pair (α.pair rel))
  have q1 := (poly_scalarBudget hε 1).comp n
  have q2 := (poly_scalarBudget hε 2).comp n
  have q := pc_unaryAdd.comp (q1.pair q2)
  have rem := pc_drop.comp (q.pair l)
  have ifAccepted := ha.comp (fst.pair rem)
  have ifRejected : PolyComputable rawInputCodec Codec.bits (fun p => unary (leadingOnes p.1.2)) :=
    (show PolyComputable unaryCodec Codec.bits unary from ⟨id, PolyBit.id, fun _ => rfl⟩).comp n
  let machine := cond gate ifAccepted ifRejected
  let f (p : List Bool × List Bool) :=
    (bif SBM.Gated.a21Accept (leadingOnes (bitSnd p.1)) C₀ (1 / ((bitFst p.1).length : ℚ)) ε₀
      (Scalar.release (Scalar.mesh ε₀) (Scalar.rate ε₀ 1) (Scalar.omega ε₀) (leadingOnes (bitSnd p.1))
        (edgeCountWord (bitSnd p.1)) p.2,
        Scalar.release (Scalar.mesh ε₀) (Scalar.rate ε₀ 2) (Scalar.omega ε₀) (leadingOnes (bitSnd p.1))
          (clipCenter ((leadingOnes (bitSnd p.1)).choose 2)
            (emp (bitSnd p.1, Scalar.requestedWidth (leadingOnes (bitSnd p.1)) ε₀ 2)))
          (p.2.drop (Scalar.budget (leadingOnes (bitSnd p.1)) ε₀ 1))) then
        accepted ((bitFst p.1, bitSnd p.1), p.2.drop (Scalar.budget (leadingOnes (bitSnd p.1)) ε₀ 1 +
          Scalar.budget (leadingOnes (bitSnd p.1)) ε₀ 2))
      else unary (leadingOnes (bitSnd p.1)))
  have raw : PolyComputable (Codec.bits.prod Codec.bits) Codec.bits f := by
    have readA : PolyComputable (Codec.bits.prod Codec.bits) Codec.bits (fun p => bitFst p.1) :=
      (pc_runBits PolyBit.fst).comp fst
    have readG : PolyComputable (Codec.bits.prod Codec.bits) Codec.bits (fun p => bitSnd p.1) :=
      (pc_runBits PolyBit.snd).comp fst
    exact (machine.comp ((readA.pair readG).pair snd)).congr fun _ => rfl
  refine ⟨f, P, raw, fun n m G hn hm => ⟨hP n m G, ?_⟩⟩
  intro bigTape
  let l := List.ofFn bigTape
  have hgraph : leadingOnes (encodeGraph G) = n := leadingOnes_replicate _ _
  have lawrun := KST81.bitProg_run_takeList (N.program m G) l (N.program_fits m G)
  change f (input m G, l) = List.ofFn ((N.program m G).run (takeList (publicBits n C₀ ε₀) l))
  rw [lawrun]
  have hs := releasePair_eq N (fun G h => eem G h) G hn hε l
  unfold f input
  simp only [bitFst_bitPair, bitSnd_bitPair, hgraph, List.length_replicate]
  rw [hs]
  unfold program partialProgram
  simp only [bitProg_run_read, ← List.drop_drop, Bool.cond_eq_ite]
  split_ifs with ok
  · rw [bitProg_run_readU, bitProg_run_map]
    exact ea m G _ hn
  · simp only [bitProg_run_ret, List.ofFn_const, unary]

end Numerics
end PurePrivacy1694.SBMPartial
