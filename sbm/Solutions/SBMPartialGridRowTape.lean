import Solutions.SBMPartialGridRowCost

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Grid

open KST81 PolyComputable PolyRational

set_option maxHeartbeats 1800000

variable {σ : Type} {cs : Codec σ}

abbrev RowContext (σ : Type) := ℕ × ℕ × ℚ × ℚ × σ
abbrev rowContextCodec (cs : Codec σ) :=
  unaryCodec.prod (Codec.nat.prod (ratCodec.prod (ratCodec.prod cs)))

abbrev DirectionInput (σ : Type) := RowContext σ × List ℕ × ℕ
abbrev directionInputCodec (cs : Codec σ) := rowContextCodec cs |>.prod (vertexCodec.prod Codec.nat)

/-- Compare the affected coordinates before calling the interval evaluator.
An unavailable direction is a deterministic stay and needs no evaluation. -/
def rawDirectionLower (I : σ × ℚ × List ℕ → ScoreInterval) (p : DirectionInput σ) : ℚ :=
  let k := p.1.1
  let M := p.1.2.1
  let lam := p.1.2.2.1
  let ζ := p.1.2.2.2.1
  let e := p.1.2.2.2.2
  let v := p.2.1
  let j := p.2.2
  let w := moveVertex M v j
  let old := v[j / 2]?.getD 0
  let new := w[j / 2]?.getD 0
  if old = new then 0 else
    lowerFromScores k lam ζ (coordinateRatio M old new)
      (I (e, scoreWidth lam ζ, v)) (I (e, scoreWidth lam ζ, w))

abbrev scoreInputCodec (cs : Codec σ) := cs.prod (ratCodec.prod vertexCodec)

theorem poly_rawDirectionLower {I : σ × ℚ × List ℕ → ScoreInterval}
    (hp : PolyComputable (scoreInputCodec cs) intervalCodec I) :
    PolyComputable (directionInputCodec cs) ratCodec (rawDirectionLower I) := by
  let C := directionInputCodec cs
  have k : PolyComputable C Codec.nat (fun p => p.1.1) := pc_unaryToNat.comp (fst.comp fst)
  have M : PolyComputable C Codec.nat (fun p => p.1.2.1) := fst.comp (snd.comp fst)
  have lam : PolyComputable C ratCodec (fun p => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have ζ : PolyComputable C ratCodec (fun p => p.1.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have e : PolyComputable C cs (fun p => p.1.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have v : PolyComputable C vertexCodec (fun p => p.2.1) := fst.comp snd
  have j : PolyComputable C Codec.nat (fun p => p.2.2) := snd.comp snd
  have w := poly_moveVertex.comp (M.pair (v.pair j))
  have index := nat_div2.comp j
  have old := (list_getD 0).comp (v.pair index)
  have new := (list_getD 0).comp (w.pair index)
  have stay := pc_natEq.comp (old.pair new)
  have ratio := poly_coordinateRatio.comp (M.pair (old.pair new))
  have sw := poly_scoreWidth.comp (lam.pair ζ)
  have Iv := hp.comp (e.pair (sw.pair v))
  have Iw := hp.comp (e.pair (sw.pair w))
  have bound := poly_lowerFromScores.comp (k.pair (lam.pair (ζ.pair (ratio.pair (Iv.pair Iw)))))
  exact (cond stay (const 0) bound).congr fun _ => by
    simp only [rawDirectionLower, Bool.cond_eq_ite, decide_eq_true_eq]

theorem rawDirectionLower_eq (I : σ × ℚ × List ℕ → ScoreInterval) (e : σ)
    {k M : ℕ} (lam ζ : ℚ) (v : Vertex k M) (j : Fin (2 * k)) :
    rawDirectionLower I ((k, M, lam, ζ, e), encodeVertex v, j.val) =
      directionLower lam ζ (fun w => I (e, scoreWidth lam ζ, encodeVertex w)) v j := by
  classical
  let w := directionNext v j
  let d := (direction j).1
  have hd : d.val = j.val / 2 := rfl
  have dlt (u : Vertex k M) : d.val < (encodeVertex u).length := by simp
  have hget (u : Vertex k M) : (encodeVertex u)[j.val / 2]?.getD 0 = (u d).val := by
    rw [← hd, List.getElem?_eq_getElem (dlt u)]
    simp [encodeVertex]
  have hsame (i : Fin k) (hi : i ≠ d) : v i = w i :=
    (next_of_other v (direction j) hi).symm
  have hstay : (v d).val = (w d).val ↔ w = v := by
    constructor
    · intro h
      funext i
      by_cases hi : i = d
      · subst i
        exact (Fin.ext h).symm
      · exact (hsame i hi).symm
    · intro h
      exact congrArg (fun u : Vertex k M => (u d).val) h.symm
  change (if (encodeVertex v)[j.val / 2]?.getD 0 =
      (moveVertex M (encodeVertex v) j.val)[j.val / 2]?.getD 0 then 0 else _) = _
  have hstay' : (v d).val = (directionNext v j d).val ↔ directionNext v j = v := hstay
  simp only [moveVertex_eq, hget, hstay', directionLower]
  rw [coordinateRatio_eq v w d hsame]

/-- One lower endpoint per direction in numerical order. -/
def rawLowerTable (I : σ × ℚ × List ℕ → ScoreInterval) (p : RowContext σ × List ℕ) : List ℚ :=
  (List.range (2 * p.1.1)).map fun j => rawDirectionLower I (p.1, p.2, j)

theorem poly_rawLowerTable {I : σ × ℚ × List ℕ → ScoreInterval}
    (hp : PolyComputable (scoreInputCodec cs) intervalCodec I) :
    PolyComputable ((rowContextCodec cs).prod vertexCodec) (Codec.list ratCodec) (rawLowerTable I) := by
  let C := (rowContextCodec cs).prod vertexCodec
  have k : PolyComputable C unaryCodec (fun p => p.1.1) := fst.comp fst
  have hlen := pc_unaryAdd.comp (k.pair k)
  have labs := A24.pc_a24Indices.comp hlen
  have hentry : PolyComputable (C.prod (Codec.nat.prod Codec.nat)) ratCodec
      (fun p : (RowContext σ × List ℕ) × ℕ × ℕ => rawDirectionLower I (p.1.1, p.1.2, p.2.2)) :=
    (poly_rawDirectionLower hp).comp ((fst.comp fst).pair ((snd.comp fst).pair (snd.comp snd)))
  refine ((list_mapWithIndex hentry).comp (id.pair labs)).congr ?_
  intro p
  change (List.range (p.1.1 + p.1.1)).mapIdx (fun _ j => rawDirectionLower I (p.1, p.2, j)) = _
  rw [← two_mul]
  apply List.ext_getElem (by simp [rawLowerTable])
  intro i hi h'i
  simp [rawLowerTable]

theorem rawLowerTable_eq (I : σ × ℚ × List ℕ → ScoreInterval) (e : σ)
    {k M : ℕ} (lam ζ : ℚ) (v : Vertex k M) :
    rawLowerTable I ((k, M, lam, ζ, e), encodeVertex v) =
      List.ofFn (directionLower lam ζ (fun w => I (e, scoreWidth lam ζ, encodeVertex w)) v) := by
  apply List.ext_getElem (by simp [rawLowerTable])
  intro i hi hj
  have hlt : i < 2 * k := by simpa using hj
  simp only [rawLowerTable, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact rawDirectionLower_eq I e lam ζ v ⟨i, hlt⟩

end PurePrivacy1694.SBMPartial.Grid
