module

public import ListDecoding.RuntimeExtension
public import ListDecoding.DensestBallCodecRuntime

/-!
# Compile one exact aggregation call on its DensestBall promise
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem exists_aggregationCallExtension {A : Type} {encA : A ↪ List Bool}
    {K D Kcoin Dcoin : ℕ}
    {choose : Cited.DensestBallInput × List Bool → List ℚ}
    (hchoose : ComputableInTimeAndSpace
      (fun p : Cited.DensestBallCoinInput (Cited.densestBallBudget Kcoin Dcoin) => choose p.val)
      (encDensestCoinInput (Cited.densestBallBudget Kcoin Dcoin)) (encList encRat)
      (fun p => Cited.densestBallBudget K D p.val.1)
      (fun p => Cited.densestBallBudget K D p.val.1))
    {p : A → AggregationParameters}
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun a => (p a).candidatesPerBlock) encA encUnary)
    (hr : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hR : ComputableInPolyTime (fun a => (p a).bound) encA encRat)
    (hε : ComputableInPolyTime (fun a => (p a).ε) encA encRat)
    (hβ : ComputableInPolyTime (fun a => (p a).β) encA encRat)
    (hInv : ComputableInPolyTime (fun a => ⌈1 / ((p a).densestInput []).beta⌉₊) encA encUnary) :
    ∃ call : (A × Output) × List Bool → List ℚ,
      ComputableInPolyTime call (encPair (encPair encA encOutput) encBits) (encList encRat) ∧
      ∀ a (Y : Output) (r : List Bool), ((p a).densestInput Y).Valid →
        Cited.densestBallBudget Kcoin Dcoin ((p a).densestInput Y) ≤ r.length →
        call ((a,Y),r) = (p a).call choose (Cited.densestBallBudget Kcoin Dcoin) Y r := by
  let coin := Cited.densestBallBudget Kcoin Dcoin
  let Z := (A × Output) × List Bool
  let encZ := encPair (encPair encA encOutput) encBits
  let Adm (z : Z) := ((p z.1.1).densestInput z.1.2).Valid ∧
    coin ((p z.1.1).densestInput z.1.2) ≤ z.2.length
  let enc := (Function.Embedding.subtype Adm).trans encZ
  let J := {z : Z // Adm z}
  let pp (a : J) := p a.val.1.1
  let Y (a : J) := a.val.1.2
  let tape (a : J) := a.val.2
  have hval : ComputableInPolyTime Subtype.val enc encZ := ComputableInPolyTime.of_eq fun _ => rfl
  have hA := (ComputableInPolyTime.fst encA encOutput).comp
    ((ComputableInPolyTime.fst (encPair encA encOutput) encBits).comp hval)
  have hY : ComputableInPolyTime Y enc encOutput := (ComputableInPolyTime.snd encA encOutput).comp
    ((ComputableInPolyTime.fst (encPair encA encOutput) encBits).comp hval)
  have htape : ComputableInPolyTime tape enc encBits :=
    (ComputableInPolyTime.snd (encPair encA encOutput) encBits).comp hval
  have hd' := hd.comp hA
  have hslots := ComputableInPolyTime.unary_to_binary.comp (hs.comp hA)
  have hWord := aggregationDensestInputWord_polyTime (params := pp) (candidates := Y)
    (ComputableInPolyTime.unary_to_binary.comp hd') hslots (hr.comp hA) (hR.comp hA)
    (hε.comp hA) (hβ.comp hA) hY
  have hβ' : ComputableInPolyTime (fun a => ((pp a).densestInput (Y a)).beta) enc encRat :=
    ComputableInPolyTime.rat_div' (hβ.comp hA)
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.rat_natCast.comp hslots))
  have hInv' : PolyBounded (fun a => (enc a).length)
      (fun a => (Rat.ceil (1 / ((pp a).densestInput (Y a)).beta)).toNat) := by
    have hh := (hInv.comp hA).polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hh
    exact hh.mono fun a => by
      change (Rat.ceil (1 / ((pp a).densestInput (Y a)).beta)).toNat ≤
        ⌈1 / ((pp a).densestInput []).beta⌉₊
      let q := 1 / ((pp a).densestInput (Y a)).beta
      have hq : q.ceil = ⌈q⌉ := Rat.ceil_eq_neg_floor_neg q
      change q.ceil.toNat ≤ ⌈q⌉₊
      rw [hq, Int.ceil_toNat]
  have hCenter := densestBallChoosePrefix_polyTime hchoose hWord htape
    (fun a => a.property.1) (fun a => a.property.2) hd' hβ' hInv'
  have hLen := ((ComputableInPolyTime.length_list encRat).comp hCenter).decide_eq' hd'
  have hRescale : ComputableInPolyTime
      (fun a : J => (choose ((pp a).densestInput (Y a),
          (tape a).take (coin ((pp a).densestInput (Y a))))).map ((pp a).bound * ·))
      enc (encList encRat) :=
    ComputableInPolyTime.mapWithInput hCenter
      (ComputableInPolyTime.rat_mul' ((hR.comp hA).comp (ComputableInPolyTime.fst enc encRat))
        (ComputableInPolyTime.snd enc encRat))
  have hZero := ComputableInPolyTime.replicate hd'
    (ComputableInPolyTime.const (encOut := encRat) 0)
  have hCall : ComputableInPolyTime
      (fun a : J => (pp a).call choose coin (Y a) (tape a)) enc (encList encRat) := by
    refine (ComputableInPolyTime.ite hLen hRescale hZero).of_enc_eq fun a => ?_
    have hEnough : coin ((pp a).densestInput (Y a)) ≤ (tape a).length := a.property.2
    simp only [AggregationParameters.call, hEnough, ite_true, decide_eq_true_eq, Function.comp_apply,
      pp, coin]
    rfl
  obtain ⟨decode, hDecode, hDecodeEnc⟩ := exists_rationalListDecoder
  obtain ⟨g, hg, heq⟩ := exists_polyTime_word_extension [] hCall hDecode hDecodeEnc
  refine ⟨fun z => g (encZ z), hg.comp (ComputableInPolyTime.of_eq fun _ => rfl), ?_⟩
  intro a Y r hv hc
  exact heq ⟨((a,Y),r), hv, hc⟩

end ListDecoding
