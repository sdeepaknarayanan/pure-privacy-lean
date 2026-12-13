import Solutions.PolyEvalPublicPrecision
import Solutions.PolyEvalRootPower
import Solutions.PolyEvalUnary

set_option autoImplicit false

/-! Bit cost of the rational public coefficients used by the source precisions. -/

namespace PurePrivacy1694.PolyEval

open KSA37 KST81 PolyComputable PolyRational PolyEvalRoot

noncomputable section

variable {d γ ε : ℝ}

private theorem poly_floorQ : PolyComputable citedCodec Codec.nat (fun q => ⌊q⌋₊) := by
  have a : PolyComputable citedCodec Codec.nat (fun q => q.num.natAbs) :=
    (fst.comp snd).comp poly_ofRat
  have b : PolyComputable citedCodec Codec.nat Rat.den := by
    have p : PolyComputable codec Codec.nat (fun x : Fraction => x.2.2) := snd.comp snd
    exact (nat_succ.comp (p.comp poly_ofRat)).congr fun q => Nat.succ_pred_eq_of_pos q.den_pos
  have quotient := nat_div.comp (a.pair b)
  have test := poly_rat_le.comp ((const 0).pair (id : PolyComputable citedCodec citedCodec (fun q => q)))
  refine (cond test quotient (const 0)).congr ?_
  intro q
  by_cases hq : 0 ≤ q
  · have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
    have hdiv : ((q.num.natAbs : ℚ) / (q.den : ℚ)) = q := by
      rw [← Int.cast_natCast, hnum, Rat.num_div_den]
    have hfloor : ⌊q⌋₊ = q.num.natAbs / q.den := by
      calc
        ⌊q⌋₊ = ⌊((q.num.natAbs : ℚ) / (q.den : ℚ))⌋₊ := congrArg Nat.floor hdiv.symm
        _ = _ := Rat.natFloor_natCast_div_natCast _ _
    simp [hq, hfloor]
  · simp [hq, Nat.floor_of_nonpos (le_of_not_ge hq)]

/-- The natural ceiling of a reduced rational takes polynomial bit time. -/
theorem poly_ceilQ : PolyComputable citedCodec Codec.nat (fun q => ⌈q⌉₊) := by
  have floorRat := poly_natRat.comp poly_floorQ
  have test := poly_rat_le.comp ((id : PolyComputable citedCodec citedCodec (fun q => q)).pair floorRat)
  refine (cond test poly_floorQ (nat_succ.comp poly_floorQ)).congr ?_
  intro q
  by_cases h : q ≤ (⌊q⌋₊ : ℚ)
  · have e : ⌈q⌉₊ = ⌊q⌋₊ := (Nat.ceil_le.2 h).antisymm (Nat.floor_le_ceil q)
    simp [h, e]
  · have e : ⌈q⌉₊ = ⌊q⌋₊ + 1 :=
      (Nat.ceil_le_floor_add_one q).antisymm (Nat.lt_ceil.2 (lt_of_not_ge h))
    simp [h, e]

private abbrev PC (f : List Bool → ℚ) := PolyComputable Codec.bits citedCodec f

private theorem qconst (q : ℚ) : PC (fun _ => q) := const q

private theorem qsize : PC (fun w => (w.length : ℚ)) := poly_natRat.comp poly_unaryLength

private theorem qadd {f g : List Bool → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => f w + g w) := poly_rat_add.comp (hf.pair hg)

private theorem qmul {f g : List Bool → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => f w * g w) := poly_rat_mul.comp (hf.pair hg)

private theorem qdiv {f g : List Bool → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => f w / g w) := poly_rat_div.comp (hf.pair hg)

private theorem qmin {f g : List Bool → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => min (f w) (g w)) :=
  (cond (poly_rat_le.comp (hf.pair hg)) hf hg).congr fun w => by
    by_cases h : f w ≤ g w <;> simp [h, min_def]

private theorem qmax {f g : List Bool → ℚ} (hf : PC f) (hg : PC g) :
    PC (fun w => max (f w) (g w)) :=
  (cond (poly_rat_le.comp (hf.pair hg)) hg hf).congr fun w => by
    by_cases h : f w ≤ g w <;> simp [h, max_def]

private theorem qsq {f : List Bool → ℚ} (hf : PC f) :
    PC (fun w => f w ^ 2) := (qmul hf hf).congr fun w => (pow_two (f w)).symm

private theorem qpow {f : List Bool → ℚ} (hf : PC f) :
    PC (fun w => f w ^ w.length) := poly_ratPowUnary.comp (id.pair hf)

private theorem qpowPred {f : List Bool → ℚ} (hf : PC f) :
    PC (fun w => f w ^ (w.length - 1)) :=
  (poly_ratPowUnary.comp (bits_tail.pair hf)).congr fun _ => by simp [List.length_tail]

variable (pub : A37Public d γ ε)

private theorem poly_lipQ : PC (fun w => lipQ pub w.length) :=
  qmul (qconst pub.prm.α)
    (qdiv (qmul qsize (qconst ((pub.prm.R : ℚ) + 2))) (qconst ((pub.prm.σ : ℚ) ^ 2)))

private theorem poly_proposalRadius : PC (fun w => proposalRadius pub w.length) :=
  qmin (qdiv (qconst 1) (qmul (qconst 2) (qadd (qconst 1) (poly_lipQ pub))))
    (qdiv (qconst (pub.prm.R : ℚ)) (qmul (qconst 10) (qmax qsize (qconst 1))))

private theorem poly_mesh : PC (fun w => mesh pub w.length) :=
  qmin (qdiv (qconst 1) qsize)
    (qdiv (qconst pub.prm.ξ) (qmul (qmul (qconst 64)
      (qadd (qconst 1) (poly_lipQ pub))) qsize))

private theorem poly_walkFactor : PC (fun w => walkFactor pub w.length) := by
  have a := qadd (qconst 1) (qdiv (qmul (qconst (pub.prm.R : ℚ)) qsize)
    (poly_proposalRadius pub))
  have b := qadd (qadd (qmul (qconst (2 * (pub.prm.R : ℚ))) (poly_lipQ pub))
    (qmul (qconst 100) qsize)) (qconst 10)
  exact qmul (qsq a) b

theorem poly_walkLength :
    PolyComputable Codec.bits Codec.nat (fun w => walkLength pub w.length) :=
  nat_mul.comp ((const ⌈pub.Cmix⌉₊).pair (poly_ceilQ.comp (poly_walkFactor pub)))

private theorem poly_boundaryQ :
    PC (fun w => KSFinite.boundaryFactor w.length (pub.prm.R : ℚ)
      (proposalRadius pub w.length) (mesh pub w.length)) := by
  have hR : PC (fun _ => (pub.prm.R : ℚ)) := qconst _
  have hℓ := poly_proposalRadius pub
  have hh := poly_mesh pub
  have bar := qadd (qadd hR hℓ) (qconst 1)
  have twoBar := qmul (qconst 2) bar
  have r0 := qmin hR hℓ
  have twoN := qmul (qconst 2) qsize
  have slab := qmul (qmul twoN (qadd (qdiv twoBar hh) (qconst 3))) (qpowPred twoBar)
  have term1 := qmul slab (qpow (qdiv qsize (qmul (qconst 2) r0)))
  have term2 := qdiv (qmul twoN (qpowPred (qadd hR (qconst 1)))) (qpow r0)
  exact qadd term1 term2

theorem poly_walkConstQ : PC (fun w => walkConstQ pub w.length) := by
  have N : PC (fun w => (walkLength pub w.length : ℚ)) := poly_natRat.comp (poly_walkLength pub)
  have N1 := qadd N (qconst 1)
  have hm : PC (fun _ => (2 * (pub.prm.M : ℚ))) := qconst _
  have dom := qmul (qsq N1) (poly_boundaryQ pub)
  have extra := qadd (qadd (qadd (qadd dom (qmul (qconst 3) N)) (qconst 1)) qsize)
    (qdiv (qmul qsize N1) hm)
  exact extra

theorem poly_publicVariance :
    PolyComputable Codec.bits citedCodec (fun w => publicVariance pub w.length) :=
  qdiv (qconst ((pub.prm.σ : ℚ) ^ 2)) (qmul (qconst pub.prm.α) qsize)

theorem poly_referenceGuardQ :
    PolyComputable Codec.bits citedCodec (fun w => 2 * max 1 (publicVariance pub w.length)) :=
  qmul (qconst 2) (qmax (qconst 1) (poly_publicVariance pub))

private theorem poly_gaussQ :
    PC (fun w => KSRefSim.gaussFactor w.length (pub.prm.R : ℚ) (publicVariance pub w.length)) := by
  have inv := qdiv (qconst 1) (poly_publicVariance pub)
  have h := qmul (qmul (qmul (qmul (qconst 2) qsize) (qpow (qconst 2)))
    (qpowPred (qconst ((pub.prm.R : ℚ) + 1)))) (qpow (qmax (qconst 1) inv))
  exact h.congr fun w => by simp [KSRefSim.gaussFactor, one_div]

theorem poly_refConstQ : PC (fun w => refConstQ pub w.length) := by
  have coef := qadd (qconst 1) (poly_gaussQ pub)
  have main := qmul (qmul (qconst 12) qsize) coef
  have h := qadd (qadd main (qdiv qsize (qconst (2 * (pub.prm.M : ℚ))))) qsize
  exact h.congr fun w => by simp [refConstQ, Nat.cast_mul]

end

end PurePrivacy1694.PolyEval
