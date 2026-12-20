import Solutions.PolyEvalPublicPrecisionData

set_option autoImplicit false

/-! Unary encodings of the nine public precision exponents. -/

namespace PurePrivacy1694.PolyEval

open KSA37 KST81 PolyComputable PolyRational

noncomputable section

variable {d γ ε : ℝ}

private abbrev UnaryPC (f : List Bool → ℕ) :=
  PolyComputable Codec.bits Codec.bits (fun w => unary (f w))

private theorem unaryConst (n : ℕ) : UnaryPC (fun _ => n) := const (unary n)

private theorem unaryAffine (a b : ℕ) : UnaryPC (fun w => a * w.length + b) :=
  poly_precisionWord a b

private theorem unaryAdd {m n : List Bool → ℕ} (hm : UnaryPC m) (hn : UnaryPC n) :
    UnaryPC (fun w => m w + n w) :=
  (poly_concatUnary.comp (hm.pair hn)).congr fun _ => by
    simp only [unary, List.length_replicate, List.replicate_add]

private theorem poly_sizeWord : PolyComputable Codec.nat Codec.bits (fun n => unary n.size) :=
  ((poly_precisionWord 1 0).comp nat_toBits).congr fun n => by simp [unary, Nat.size_eq_bits_len]

private theorem unarySize : UnaryPC (fun w => w.length.size) :=
  poly_sizeWord.comp poly_unaryLength

private theorem poly_guardWord :
    PolyComputable citedCodec Codec.bits (fun q => unary (rationalGuard q)) := by
  have raw : PolyComputable citedCodec Codec.bits (fun q => citedCodec.encode q) :=
    ⟨_, PolyBit.id, fun _ => rfl⟩
  exact ((poly_precisionWord 2 0).comp raw).congr fun q => by
    simp [unary, rationalGuard, PolyEvalRoot.sqrtExponent]

variable (pub : A37Public d γ ε)

theorem poly_precWalk :
    PolyComputable Codec.bits Codec.bits (fun w => unary (precWalk pub w.length)) := by
  have w := poly_guardWord.comp (poly_walkConstQ pub)
  have n := poly_sizeWord.comp (poly_walkLength pub)
  exact unaryAdd (unaryAdd (unaryAffine 30 2) w) n

theorem poly_precStart :
    PolyComputable Codec.bits Codec.bits (fun w => unary (precStart pub w.length)) := by
  have p := unaryAdd (unaryAdd (poly_precWalk pub) unarySize)
    (unaryConst (Nat.clog 2 ⌈(1 : ℝ) + (pub.prm.R : ℝ)⌉₊ + 20))
  exact p.congr fun w => by simp [precStart, Nat.add_assoc]

theorem poly_precProposal :
    PolyComputable Codec.bits Codec.bits (fun w => unary (precProposal pub w.length)) := by
  have p := unaryAdd (unaryAdd (poly_precWalk pub) unarySize) (unaryConst 21)
  exact p.congr fun w => by simp [precProposal, Nat.add_assoc]

theorem poly_precRef :
    PolyComputable Codec.bits Codec.bits (fun w => unary (precRef pub w.length)) :=
  unaryAdd (unaryAffine 30 2) (poly_guardWord.comp (poly_refConstQ pub))

theorem poly_precGaussExponent :
    PolyComputable Codec.bits Codec.bits (fun w => unary (precGaussExponent pub w.length)) :=
  unaryAdd (poly_precRef pub) (poly_guardWord.comp (poly_referenceGuardQ pub))

theorem poly_precGauss :
    PolyComputable Codec.bits Codec.bits (fun w => unary (precGauss pub w.length)) :=
  unaryAdd (unaryAdd (poly_precGaussExponent pub) unarySize) (unaryConst 20)

theorem poly_precCoin :
    PolyComputable Codec.bits Codec.bits (fun w => unary (precCoin w.length)) :=
  unaryAffine 30 4

private abbrev wordListCodec := Codec.list Codec.bits

private theorem prependWord {head : List Bool → List Bool} {tail : List Bool → List (List Bool)}
    (h : PolyComputable Codec.bits Codec.bits head) (t : PolyComputable Codec.bits wordListCodec tail) :
    PolyComputable Codec.bits wordListCodec (fun w => head w :: tail w) := by
  have pc : PolyComputable (Codec.bits.prod wordListCodec) wordListCodec
      (fun p : List Bool × List (List Bool) => p.1 :: p.2) :=
    ⟨_, PolyBit.cons true, fun p => by simp⟩
  exact pc.comp (h.pair t)

/-- The exact precision payload of `RatEvaluators.Computable.precisions`. -/
theorem poly_precisions :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n, f (unary n) =
      encList unary [precWalk pub n, precStart pub n, precProposal pub n, precRef pub n,
        precGaussExponent pub n, precGauss pub n, precCoin n, precCoin n, precCoin n] := by
  have empty : PolyComputable Codec.bits wordListCodec (fun _ => []) := const []
  have bR := prependWord poly_precCoin empty
  have bL := prependWord poly_precCoin bR
  have bV := prependWord poly_precCoin bL
  have qG := prependWord (poly_precGauss pub) bV
  have kG := prependWord (poly_precGaussExponent pub) qG
  have kRef := prependWord (poly_precRef pub) kG
  have qL := prependWord (poly_precProposal pub) kRef
  have qR := prependWord (poly_precStart pub) qL
  obtain ⟨f, hf, ef⟩ := prependWord (poly_precWalk pub) qR
  refine ⟨f, hf, fun n => ?_⟩
  have e := ef (unary n)
  simpa [unary, wordListCodec, listEncode_eq_encList, encList] using e

end

end PurePrivacy1694.PolyEval
