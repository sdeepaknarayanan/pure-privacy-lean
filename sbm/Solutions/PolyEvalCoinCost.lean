import Solutions.PolyEvalCoins
import Solutions.PolyEvalExpCost
import Solutions.PolyEvalRootCost

set_option autoImplicit false

/-! Polynomial bit cost on the rational restrictions of the acceptance and rounding coin fields. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational PolyEvalRoot

/-- Polynomial composition of a probability center and its precision word. -/
theorem poly_nearFrom {α : Type*} {c : Codec α} {w : α → List Bool} {p : α → ℚ}
    (hw : PolyComputable c Codec.bits w) (hp : PolyComputable c citedCodec p) :
    PolyComputable c Codec.nat (fun x => nearCoinNum (w x) (p x)) := by
  obtain ⟨W, hW, eW⟩ := hw
  obtain ⟨P, hP, eP⟩ := hp
  obtain ⟨N, hN, eN⟩ := poly_nearCoinNum
  refine ⟨fun v => N (bitPair (W v) (P v)),
    PolyBit.comp hN (PolyBit.pair hW hP), ?_⟩
  intro x
  change N (bitPair (W (c.encode x)) (P (c.encode x))) =
    Codec.nat.encode (nearCoinNum (w x) (p x))
  rw [eW, eP]
  exact eN (w x, p x)

private abbrev acceptCodec := Codec.bits.prod (citedCodec.prod citedCodec)

/-- Complexity in the coin grid exponent and in the lengths of the two rational cached values. -/
theorem poly_acceptanceNum : PolyComputable acceptCodec Codec.nat
    (fun p => acceptanceNum p.1 p.2.1 p.2.2) := by
  obtain ⟨N, hN, eN⟩ := poly_nearCoinNum
  obtain ⟨E, hE, eE⟩ := poly_clippedExp
  obtain ⟨D, hD, eD⟩ := poly_rat_sub
  have hvalues : PolyBit (fun w => bitPair (bitSnd (bitSnd w)) (bitFst (bitSnd w))) :=
    PolyBit.pair (PolyBit.comp PolyBit.snd PolyBit.snd) (PolyBit.comp PolyBit.fst PolyBit.snd)
  have hprec : PolyBit (fun w => false :: bitFst w) :=
    PolyBit.comp (PolyBit.cons false) PolyBit.fst
  refine ⟨fun w =>
      N (bitPair (bitFst w) (E (bitPair (false :: bitFst w)
        (D (bitPair (bitSnd (bitSnd w)) (bitFst (bitSnd w))))))),
    PolyBit.comp hN (PolyBit.pair PolyBit.fst
      (PolyBit.comp hE (PolyBit.pair hprec (PolyBit.comp hD hvalues)))), ?_⟩
  rintro ⟨b, L, L'⟩
  simp only [acceptCodec, Codec.prod_encode, Codec.bits_encode, bitFst_bitPair, bitSnd_bitPair]
  have hd := eD (L', L)
  change D (bitPair (citedCodec.encode L') (citedCodec.encode L)) = citedCodec.encode (L' - L) at hd
  rw [hd]
  have he := eE (false :: b, L' - L)
  change E (bitPair (false :: b) (citedCodec.encode (L' - L))) =
    citedCodec.encode (clippedExp (b.length + 1) (L' - L)) at he
  rw [he]
  exact eN (b, clippedExp (b.length + 1) (L' - L))

private abbrev roundingCodec := Codec.bits.prod (Codec.nat.prod (citedCodec.prod citedCodec))

private theorem poly_roundingArgument : PolyComputable roundingCodec citedCodec
    (fun p => roundingArgument p.1.length p.2.1 p.2.2.1 p.2.2.2) := by
  have w : PolyComputable roundingCodec Codec.bits (fun p => p.1) := fst
  have N : PolyComputable roundingCodec Codec.nat (fun p => p.2.1) := fst.comp snd
  have M : PolyComputable roundingCodec citedCodec (fun p => p.2.2.1) := fst.comp (snd.comp snd)
  have x : PolyComputable roundingCodec citedCodec (fun p => p.2.2.2) := snd.comp (snd.comp snd)
  have z := poly_rat_div.comp (x.pair M)
  have z2 := poly_rat_mul.comp (z.pair z)
  have n := poly_natRat.comp N
  have u := poly_rat_mul.comp (n.pair z2)
  have r := fst.comp (poly_sqrtRat.comp (w.pair u))
  have neg := poly_rat_sub.comp ((const 0).pair r)
  have sign := poly_rat_le.comp ((const 0).pair z)
  exact (cond sign r neg).congr fun p => by
    by_cases h : 0 ≤ p.2.2.2 / p.2.2.1
    · simp [roundingArgument, pow_two, h, not_lt.mpr h]
    · simp [roundingArgument, pow_two, h, lt_of_not_ge h]

private theorem poly_roundingProbability : PolyComputable roundingCodec citedCodec
    (fun p => roundingProbability p.1.length p.2.1 p.2.2.1 p.2.2.2) := by
  have h : PolyComputable roundingCodec (citedCodec.prod (citedCodec.prod citedCodec))
      (fun p => (roundingArgument p.1.length p.2.1 p.2.2.1 p.2.2.2, 1, 1)) :=
    poly_roundingArgument.pair (const (1, 1))
  exact poly_roundingCenter.comp h

/-- Complexity in the coin grid exponent, dimension, rounding scale and coordinate encodings. -/
theorem poly_roundingNum : PolyComputable roundingCodec Codec.nat
    (fun p => roundingNum p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  obtain ⟨N, hN, eN⟩ := poly_nearCoinNum
  obtain ⟨R, hR, eR⟩ := poly_roundingProbability
  have hprec : PolyBit (fun w => false :: bitFst w) :=
    PolyBit.comp (PolyBit.cons false) PolyBit.fst
  refine ⟨fun w => N (bitPair (bitFst w) (R (bitPair (false :: bitFst w) (bitSnd w)))),
    PolyBit.comp hN (PolyBit.pair PolyBit.fst
      (PolyBit.comp hR (PolyBit.pair hprec PolyBit.snd))), ?_⟩
  rintro ⟨b, n, M, x⟩
  simp only [roundingCodec, Codec.prod_encode, Codec.bits_encode, bitFst_bitPair, bitSnd_bitPair]
  have he := eR (false :: b, n, M, x)
  change R (bitPair (false :: b) (bitPair (Codec.nat.encode n)
    (bitPair (citedCodec.encode M) (citedCodec.encode x)))) =
    citedCodec.encode (roundingProbability (b.length + 1) n M x) at he
  rw [he]
  exact eN (b, roundingProbability (b.length + 1) n M x)

/-- A polynomial bit-time probability center gives a polynomial bit-time branch coin numerator. -/
theorem poly_nearCoinNum_comp {α : Type*} {c : Codec α} {p : α → ℚ}
    (hp : PolyComputable c citedCodec p) :
    PolyComputable (Codec.bits.prod c) Codec.nat (fun t => nearCoinNum t.1 (p t.2)) :=
  poly_nearFrom fst (hp.comp snd)

end PurePrivacy1694.PolyEval
