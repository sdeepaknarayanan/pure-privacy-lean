module

public import ListDecoding.OracleCodecRuntime

/-!
# Bit complexity of the A.9 and A.10 call sites

The grid requests retain the cited binary layout. The wrapper encodes its public
dimension in unary to charge the dimension-sized lattice fallback. Given a supplied
tape and a jointly polynomial-time membership handler, both exact replays have
polynomial-time certificates.
-/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 1000000

namespace ListDecoding

/-- The numerical fields of the public HKMN grid. -/
def hkmnGridFields : Cited.HKMNGridParams ↪ ℕ × (ℚ × (ℚ × ℚ)) where
  toFun p := (p.dimension, p.innerRadius, p.outerRadius, p.meshAccuracy)
  inj' := by
    intro p q h
    cases p
    cases q
    simpa [Prod.mk.injEq] using h

abbrev encHKMNGridParams : Cited.HKMNGridParams ↪ List Bool :=
  hkmnGridFields.trans (encPair encUnary (encPair encRat (encPair encRat encRat)))

private theorem hkmnGridFields_polyTime :
    ComputableInPolyTime hkmnGridFields encHKMNGridParams
      (encPair encUnary (encPair encRat (encPair encRat encRat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem hkmnGridDimension_polyTime :
    ComputableInPolyTime Cited.HKMNGridParams.dimension encHKMNGridParams encUnary :=
  hkmnGridFields_polyTime.fst'

/-- Write the exact A.9 parameter word. -/
theorem hkmnGridBits_polyTime :
    ComputableInPolyTime Cited.hkmnGridBits encHKMNGridParams encBits := by
  have hdim := ComputableInPolyTime.unary_to_binary.comp hkmnGridDimension_polyTime
  have hrad := hkmnGridFields_polyTime.snd'
  have hscalars := ComputableInPolyTime.cons' hrad.fst'
    (ComputableInPolyTime.cons' hrad.snd'.fst'
      (ComputableInPolyTime.cons' hrad.snd'.snd' (ComputableInPolyTime.const [])))
  exact (hdim.prod hscalars).of_enc_eq fun _ => rfl

/-- Write the exact A.10 parameter word with both requested tolerances. -/
theorem hkmnCountBits_polyTime :
    ComputableInPolyTime
      (fun p : Cited.HKMNGridParams × (ℚ × ℚ) => Cited.hkmnCountBits p.1 p.2.1 p.2.2)
      (encPair encHKMNGridParams (encPair encRat encRat)) encBits := by
  have hgrid := hkmnGridBits_polyTime.comp
    (ComputableInPolyTime.fst encHKMNGridParams (encPair encRat encRat))
  have hscalar := ComputableInPolyTime.snd encHKMNGridParams (encPair encRat encRat)
  have hlist := ComputableInPolyTime.cons' hscalar.fst'
    (ComputableInPolyTime.cons' hscalar.snd' (ComputableInPolyTime.const []))
  exact (hgrid.prod hlist).of_enc_eq fun _ => rfl

private theorem hkmnMesh_polyTime :
    ComputableInPolyTime Cited.HKMNGridParams.mesh encHKMNGridParams encRat := by
  unfold Cited.HKMNGridParams.mesh
  have hdim := ComputableInPolyTime.rat_natCast.comp
    (ComputableInPolyTime.unary_to_binary.comp hkmnGridDimension_polyTime)
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' hkmnGridFields_polyTime.snd'.fst'
      hkmnGridFields_polyTime.snd'.snd'.snd')
    (ComputableInPolyTime.rat_pow' hdim (ComputableInPolyTime.const 3))

private theorem hkmnZeroLatticeWord_polyTime :
    ComputableInPolyTime
      (fun p : Cited.HKMNGridParams => hkmnLatticeWord (d := p.dimension) 0)
      encHKMNGridParams encBits := by
  refine (ComputableInPolyTime.replicate hkmnGridDimension_polyTime
    (ComputableInPolyTime.const (encOut := encIntBin) 0)).of_enc_eq fun p => ?_
  change Encoding.encList Encoding.encInt
    (List.ofFn (fun _ : Fin p.dimension => (0 : ℤ))) =
      encList encIntBin (List.replicate p.dimension 0)
  rw [List.ofFn_const]
  rfl

/-- An exact A.10 request, clocked replay, and canonical rational decoding compose in
polynomial time when the request, reply function and supplied tape have the stated bounds. -/
theorem countHKMN_polyTime {k : ℕ} {State A : Type} [Finite State]
    (M : Turing.MultiTapePTM k Bool State Unit)
    {encA : A ↪ List Bool} {p : A → Cited.HKMNGridParams}
    {reply : A → List Bool → Bool} {accuracy failure : A → ℚ} {coins : A → List Bool}
    (hp : ComputableInPolyTime p encA encHKMNGridParams)
    (hreply : ComputableInPolyTime (fun a : A × List Bool => reply a.1 a.2)
      (encPair encA encBits) encBool)
    (haccuracy : ComputableInPolyTime accuracy encA encRat)
    (hfailure : ComputableInPolyTime failure encA encRat)
    (hcoins : ComputableInPolyTime coins encA encBits) :
    ComputableInPolyTime
      (fun a => countHKMN M (p a) (reply a) (accuracy a) (failure a) (coins a))
      encA (encOption encRat) := by
  have hinput : ComputableInPolyTime
      (fun a => Cited.hkmnCountBits (p a) (accuracy a) (failure a)) encA encBits :=
    hkmnCountBits_polyTime.comp (g := fun a => (p a, accuracy a, failure a))
      (hp.prod (haccuracy.prod hfailure))
  let replay (a : A) := runHKMN M (reply a)
    (Cited.hkmnCountBits (p a) (accuracy a) (failure a)) (coins a) (Encoding.encRat 0)
  have hrun : ComputableInPolyTime replay encA encBits :=
    runHKMN_polyTime M hreply hinput hcoins (ComputableInPolyTime.const (Encoding.encRat 0))
  change ComputableInPolyTime (fun a => decodeHKMNRat (replay a)) encA (encOption encRat)
  exact decodeHKMNRat_polyTime.comp (g := replay) hrun

/-- An exact A.9 request, clocked replay, bounded failure word, and rational translation
compose in polynomial time with the same output list as the finite sampler. -/
theorem sampleHKMNTranslated_polyTime {k : ℕ} {State A : Type} [Finite State]
    (M : Turing.MultiTapePTM k Bool State Unit)
    {encA : A ↪ List Bool} {p : A → Cited.HKMNGridParams}
    {reply : A → List Bool → Bool} {center : (a : A) → QPoint (p a).dimension}
    {coins : A → List Bool}
    (hp : ComputableInPolyTime p encA encHKMNGridParams)
    (hreply : ComputableInPolyTime (fun a : A × List Bool => reply a.1 a.2)
      (encPair encA encBits) encBool)
    (hcenter : ComputableInPolyTime (fun a => List.ofFn (center a)) encA (encList encRat))
    (hcoins : ComputableInPolyTime coins encA encBits) :
    ComputableInPolyTime
      (fun a => (sampleHKMNTranslated M (p a) (reply a) (center a) (coins a)).map List.ofFn)
      encA (encOption (encList encRat)) := by
  let replay (a : A) := runHKMN M (reply a) (Cited.hkmnGridBits (p a)) (coins a)
    (hkmnLatticeWord (d := (p a).dimension) 0)
  have hrun : ComputableInPolyTime replay encA encBits :=
    runHKMN_polyTime M hreply (hkmnGridBits_polyTime.comp hp) hcoins
      (hkmnZeroLatticeWord_polyTime.comp hp)
  have hdim : ComputableInPolyTime (fun a => (p a).dimension) encA encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hkmnGridDimension_polyTime.comp hp)
  simp only [sampleHKMNTranslated, ← translateHKMNList_eq]
  change ComputableInPolyTime
    (fun a => translateHKMNList (p a).dimension (p a).mesh (List.ofFn (center a)) (replay a))
    encA (encOption (encList encRat))
  refine translateHKMNList_polyTime.comp
    (g := fun a => ((p a).dimension, (p a).mesh, List.ofFn (center a), replay a)) ?_
  exact hdim.prod ((hkmnMesh_polyTime.comp hp).prod (hcenter.prod hrun))

end ListDecoding
