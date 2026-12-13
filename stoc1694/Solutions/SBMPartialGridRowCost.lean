import Solutions.SBMPartialRowIntervals
import Solutions.SBMPartialGridCoordinates
import Solutions.KSA24Codecs

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Grid

open KST81 PolyComputable PolyRational

set_option maxHeartbeats 2200000

abbrev ScoreInterval := ℚ × ℚ
abbrev intervalCodec := ratCodec.prod ratCodec
abbrev RowEvalInput := ℕ × ℚ × ℚ × ℚ × ScoreInterval × ScoreInterval
abbrev rowEvalCodec := Codec.nat.prod (ratCodec.prod (ratCodec.prod (ratCodec.prod
  (intervalCodec.prod intervalCodec))))

private theorem unary_asBits : PolyComputable unaryCodec Codec.bits unary :=
  ⟨id, PolyBit.id, fun _ => rfl⟩

theorem poly_scoreWidth : PolyComputable (ratCodec.prod ratCodec) ratCodec
    (fun p : ℚ × ℚ => scoreWidth p.1 p.2) := by
  have l : PolyComputable (ratCodec.prod ratCodec) ratCodec (fun p => p.1) := fst
  have r : PolyComputable (ratCodec.prod ratCodec) ratCodec (fun p => p.2) := snd
  have ha := poly_rat_add.comp ((const 1).pair l)
  have hb := poly_rat_mul.comp ((const 8).pair ha)
  exact (poly_rat_div.comp (r.pair hb)).congr fun _ => rfl

theorem poly_lowerFromScores : PolyComputable rowEvalCodec ratCodec
    (fun p : RowEvalInput => lowerFromScores p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have k : PolyComputable rowEvalCodec ratCodec (fun p => (p.1 : ℚ)) := pc_runNatRat.comp fst
  have lam : PolyComputable rowEvalCodec ratCodec (fun p => p.2.1) := fst.comp snd
  have ζ : PolyComputable rowEvalCodec ratCodec (fun p => p.2.2.1) := fst.comp (snd.comp snd)
  have ratio : PolyComputable rowEvalCodec ratCodec (fun p => p.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  have Iv : PolyComputable rowEvalCodec intervalCodec (fun p => p.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have Iw : PolyComputable rowEvalCodec intervalCodec (fun p => p.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have hprec := unary_asBits.comp (poly_ceilLog₂.comp (poly_rat_div.comp ((const 4).pair ζ)))
  have proposal := poly_rat_div.comp ((const 1).pair (poly_rat_mul.comp ((const 4).pair k)))
  have x := poly_rat_mul.comp (lam.pair (poly_rat_sub.comp ((fst.comp Iw).pair (snd.comp Iv))))
  refine (poly_transitionLower.comp (hprec.pair (proposal.pair (ratio.pair x)))).congr ?_
  intro p
  simp only [lowerFromScores, unary, List.length_replicate]

private def atBoundary (M t : ℕ) : Bool := decide (t = 0 ∨ t = M)

/-- When exactly one coordinate moves, its boundary status is all that is
needed to compute the exact ratio of the cell volumes. -/
def coordinateRatio (M old new : ℕ) : ℚ :=
  bif atBoundary M old then (bif atBoundary M new then 1 else 2)
  else (bif atBoundary M new then 1 / 2 else 1)

theorem pc_natEq : PolyComputable (Codec.nat.prod Codec.nat) Codec.bool
    (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have rev := nat_le.comp (snd.pair fst)
  refine (cond nat_le rev (const false)).congr ?_
  rintro ⟨a, b⟩
  by_cases hab : a ≤ b
  · have h : b ≤ a ↔ a = b := ⟨le_antisymm hab, fun h => h.ge⟩
    simp [hab, h]
  · have h : a ≠ b := by omega
    simp [hab, h]

private theorem poly_atBoundary : PolyComputable (Codec.nat.prod Codec.nat) Codec.bool
    (fun p : ℕ × ℕ => atBoundary p.1 p.2) := by
  refine (cond (pc_natEq.comp (snd.pair (const 0))) (const true) (pc_natEq.comp (snd.pair fst))).congr ?_
  rintro ⟨M, t⟩
  by_cases h : t = 0 <;> simp [atBoundary, h]

theorem poly_coordinateRatio : PolyComputable (Codec.nat.prod (Codec.nat.prod Codec.nat)) ratCodec
    (fun p : ℕ × ℕ × ℕ => coordinateRatio p.1 p.2.1 p.2.2) := by
  let C := Codec.nat.prod (Codec.nat.prod Codec.nat)
  have m : PolyComputable C Codec.nat (fun p => p.1) := fst
  have x : PolyComputable C Codec.nat (fun p => p.2.1) := fst.comp snd
  have y : PolyComputable C Codec.nat (fun p => p.2.2) := snd.comp snd
  have ho := poly_atBoundary.comp (m.pair x)
  have hn := poly_atBoundary.comp (m.pair y)
  exact (cond ho (cond hn (const 1) (const 2)) (cond hn (const (1 / 2)) (const 1))).congr
    fun _ => rfl

private theorem boundaryCount_pair {k M : ℕ} (v w : Vertex k M) (i : Fin k)
    (h : ∀ j, j ≠ i → v j = w j) :
    (boundaryCount v : ℤ) - boundaryCount w =
      (if atBoundary M (v i).val then (1 : ℤ) else 0) - (if atBoundary M (w i).val then 1 else 0) := by
  classical
  let P (u : Vertex k M) (j : Fin k) := (u j).val = 0 ∨ (u j).val = M
  have hcard (u : Vertex k M) : boundaryCount u =
      ((Finset.univ.erase i).filter (P u)).card + (if P u i then 1 else 0) := by
    change (Finset.univ.filter (P u)).card = _
    have he : (Finset.univ : Finset (Fin k)) = insert i (Finset.univ.erase i) := by
      simp
    conv_lhs => rw [he]
    by_cases hi : P u i
    · rw [Finset.filter_insert, if_pos hi, Finset.card_insert_of_notMem]
      · rw [if_pos hi]
      · intro hmem
        exact Finset.notMem_erase i _ (Finset.mem_filter.mp hmem).1
    · rw [Finset.filter_insert, if_neg hi]
      simp only [hi, if_false, Nat.add_zero]
  have he : (Finset.univ.erase i).filter (P v) = (Finset.univ.erase i).filter (P w) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, P, h j hj]
  rw [hcard v, hcard w, he]
  unfold atBoundary
  by_cases hv : P v i <;> by_cases hw : P w i <;> simp only [hv, hw, P, decide_true, decide_false,
    Bool.false_eq_true, if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> omega

theorem coordinateRatio_eq {k M : ℕ} (v w : Vertex k M) (i : Fin k)
    (h : ∀ j, j ≠ i → v j = w j) :
    coordinateRatio M (v i).val (w i).val = boundaryRatio v w := by
  unfold boundaryRatio coordinateRatio
  rw [boundaryCount_pair v w i h]
  cases ho : atBoundary M (v i).val <;> cases hn : atBoundary M (w i).val <;>
    norm_num [ho, hn, zpow_neg]

/-- On each direction, evaluate the certified transition lower endpoint
at the sampled and proposed mesh coordinates. -/
noncomputable def directionLower {k M : ℕ} (lam ζ : ℚ) (I : Vertex k M → ScoreInterval)
    (v : Vertex k M) (i : Fin (2 * k)) : ℚ :=
  if directionNext v i = v then 0 else
    lowerFromScores k lam ζ (boundaryRatio v (directionNext v i)) (I v) (I (directionNext v i))

theorem directionLower_certified {k M : ℕ} (hk : 0 < k) (lam ζ : ℚ)
    (hlam : 0 < lam) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (F : Vertex k M → ℝ)
    (I : Vertex k M → ScoreInterval)
    (hchange : ∀ v i, |(lam : ℝ) * (F (directionNext v i) - F v)| ≤ 1 / 20)
    (hI : ∀ v, ((I v).1 : ℝ) ≤ F v ∧ F v ≤ ((I v).2 : ℝ) ∧
      ((I v).2 : ℝ) - (I v).1 ≤ (scoreWidth lam ζ : ℝ)) (v : Vertex k M) (i : Fin (2 * k)) :
    (directionLower lam ζ I v i : ℝ) ≤ directionProbability (lam : ℝ) F v i ∧
      directionProbability (lam : ℝ) F v i - directionLower lam ζ I v i ≤ (ζ : ℝ) := by
  have hz : (0 : ℝ) ≤ ζ := by exact_mod_cast hζ.le
  unfold directionLower directionProbability
  change _ ≤ Metropolis.offDiag _ Adjacent _ v (directionNext v i) ∧
    Metropolis.offDiag _ Adjacent _ v (directionNext v i) - _ ≤ _
  by_cases hstay : directionNext v i = v
  · simp [hstay, Metropolis.offDiag, adjacent_irrefl, hz]
  · have hadj : Adjacent v (directionNext v i) := adjacent_of_next_ne (direction i) hstay
    rw [if_neg hstay]
    simp only [Metropolis.offDiag, if_pos hadj, reference_ratio]
    have hr := boundaryRatio_le_two hadj
    have hr₀ := (boundaryRatio_pos v (directionNext v i)).le
    exact (lowerFromScores_bounds hk lam ζ _ hlam hζ hζ1 hr₀ hr _ _ _ _
      (hchange v i) (hI v) (hI _)).2

end PurePrivacy1694.SBMPartial.Grid
