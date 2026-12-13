import Solutions.SBMPartialScalarSchedule
import Solutions.SBMPartialScalarLowerCost
import Solutions.SBMPartialTableCost
import Solutions.KSRunAssembly

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Scalar

open KST81 KSA37 PolyComputable Polynomial PolyRational SBM1694FiniteWalk

set_option maxHeartbeats 2200000

private theorem unary_asBits : PolyComputable unaryCodec Codec.bits unary :=
  ⟨id, PolyBit.id, fun _ => rfl⟩

/-- The number of potential edges is polynomial in unary graph order. -/
theorem poly_nChooseTwo : PolyComputable unaryCodec Codec.nat (fun n => n.choose 2) := by
  have h := nat_mul.comp (pc_unaryToNat.pair (pc_unaryToNat.comp pc_unaryPred))
  exact (nat_div2.comp h).congr fun n => (Nat.choose_two_right n).symm

theorem nChooseTwo_bound (n : ℕ) : n.choose 2 ≤ n * n := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

private theorem poly_binCount (J : ℕ) : PolyComputable unaryCodec unaryCodec
    (fun n => n.choose 2 * J) :=
  pc_runBoundedUnary (nat_mul.comp (poly_nChooseTwo.pair (const J))) (X * X * C J) (by
    intro n
    simpa only [eval_mul, eval_X, eval_C] using Nat.mul_le_mul_right J (nChooseTwo_bound n))

private theorem poly_atomBits (ρ : ℚ) (hρ : 0 ≤ ρ) : PolyComputable unaryCodec unaryCodec
    (fun n => atomBits (n.choose 2) ρ) := by
  have N := pc_runNatRat.comp poly_nChooseTwo
  have N1 := poly_rat_add.comp (N.pair (const 1))
  have x := poly_rat_mul.comp ((const (2 * ρ)).pair N1)
  have hb : PolyComputable unaryCodec Codec.nat (fun n => atomBits (n.choose 2) ρ) :=
    (pc_runNatCeil.comp x).congr fun _ => rfl
  refine pc_runBoundedUnary hb (C ⌈2 * ρ⌉₊ * (X * X + 1)) ?_
  intro n
  simp only [eval_mul, eval_add, eval_one, eval_X, eval_C]
  have H : 2 * ρ * (((n.choose 2 : ℕ) : ℚ) + 1) ≤
      ((⌈2 * ρ⌉₊ * (n * n + 1) : ℕ) : ℚ) := by
    push_cast
    apply mul_le_mul (Nat.le_ceil (2 * ρ)) _ (by positivity) (by positivity)
    have hn : ((n.choose 2 : ℕ) : ℚ) ≤ (n : ℚ) * n := by exact_mod_cast nChooseTwo_bound n
    linarith only [hn]
  exact Nat.ceil_le.mpr H

private theorem poly_atomPow (ρ : ℚ) (hρ : 0 ≤ ρ) : PolyComputable unaryCodec ratCodec
    (fun n => (2 : ℚ) ^ atomBits (n.choose 2) ρ) := by
  have h := pc_runNatRat.comp (PolyEval.poly_pow2Unary.comp (unary_asBits.comp (poly_atomBits ρ hρ)))
  exact h.congr fun n => by simp [unary, PolyEval.pow2Unary]

theorem poly_scalarTicketBits (J : ℕ) (ρ a : ℚ) (hρ : 0 ≤ ρ) :
    PolyComputable unaryCodec unaryCodec (fun n => ticketBits (n.choose 2) J ρ a) := by
  have hf := poly_rat_div.comp ((const (ρ / (2 * (J : ℚ)))).pair (poly_atomPow ρ hρ))
  have hpos := poly_rat_mul.comp ((const a).pair hf)
  have hcount := pc_runNatRat.comp (nat_mul.comp (poly_nChooseTwo.pair (const J)))
  have top := poly_rat_mul.comp ((const 8).pair (poly_rat_add.comp (hcount.pair (const 1))))
  exact (poly_ceilLog₂.comp (poly_rat_div.comp (top.pair hpos))).congr fun _ => rfl

theorem poly_centerWidth (J : ℕ) (ρ a : ℚ) (hρ : 0 ≤ ρ) :
    PolyComputable unaryCodec ratCodec (fun n => centerWidth (n.choose 2) J ρ a) := by
  have hb := unary_asBits.comp (poly_scalarTicketBits J ρ a hρ)
  have pow := pc_runNatRat.comp (PolyEval.poly_pow2Unary.comp hb)
  have scale := poly_rat_mul.comp (pow.pair (const (8 * ρ)))
  exact (poly_rat_div.comp ((const 1).pair scale)).congr fun n => by simp [centerWidth, unary, PolyEval.pow2Unary]

abbrev scalarTapeInputCodec := unaryCodec.prod (ratCodec.prod Codec.bits)

/-- The actual numeric output of the public-precision scalar sampler. -/
def release (J : ℕ) (ρ a : ℚ) (n : ℕ) (t₀ : ℚ) (bits : List Bool) : ℚ :=
  let N := n.choose 2
  let q := ticketBits N J ρ a
  let l := (List.range (N * J)).map (scheduledLower N J ρ a t₀)
  (min (N * J) (sampleTable q l (takeList q bits)) : ℕ) / (J : ℚ)

theorem poly_release (J : ℕ) (ρ a : ℚ) (hρ : 0 ≤ ρ) :
    PolyComputable scalarTapeInputCodec ratCodec (fun p : ℕ × ℚ × List Bool =>
      release J ρ a p.1 p.2.1 p.2.2) := by
  have n : PolyComputable scalarTapeInputCodec unaryCodec (fun p => p.1) := fst
  have t : PolyComputable scalarTapeInputCodec ratCodec (fun p => p.2.1) := fst.comp snd
  have bits : PolyComputable scalarTapeInputCodec Codec.bits (fun p => p.2.2) := snd.comp snd
  have q := (poly_scalarTicketBits J ρ a hρ).comp n
  have B := unary_asBits.comp ((poly_atomBits ρ hρ).comp n)
  have k := unary_asBits.comp (pc_unarySucc.comp (pc_unarySucc.comp q))
  have η := (poly_centerWidth J ρ a hρ).comp n
  have len := (poly_binCount J).comp n
  have params : PolyComputable scalarTapeInputCodec lowerParamsCodec (fun p =>
      (J, unary (atomBits (p.1.choose 2) ρ), unary (ticketBits (p.1.choose 2) J ρ a + 2),
        ρ, p.2.1, centerWidth (p.1.choose 2) J ρ a)) :=
    (const J).pair (B.pair (k.pair ((const ρ).pair (t.pair η))))
  have hcodec (l : List ℚ) : (Codec.list citedCodec).encode l = (Codec.list ratCodec).encode l := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [Codec.list_encode_cons, Codec.list_encode_cons, ih] <;> rfl
  have lower := ((poly_scalarTable.comp (params.pair len)).encode_congr id
    (fun _ => rfl) (fun _ => hcodec _))
  have tape := pc_takeList.comp (q.pair bits)
  have hindex := poly_sampleTable.comp (((unary_asBits.comp q).pair lower).pair tape)
  have maxIndex := pc_unaryToNat.comp len
  have smaller := nat_le.comp (maxIndex.pair hindex)
  have idx := cond smaller maxIndex hindex
  have value := poly_rat_div.comp ((pc_runNatRat.comp idx).pair (const (J : ℚ)))
  refine value.congr ?_
  intro p
  simp only [release, scheduledLower, unary, List.length_replicate, min_def,
    Bool.cond_eq_ite, decide_eq_true_eq, _root_.id] <;> rfl

private theorem min_ticket_meshIndex (m i : ℕ) :
    (meshIndex (SBM.optionIndex m i)).val = min m i := by
  unfold SBM.optionIndex
  split_ifs with hi
  · simp [meshIndex, min_eq_right hi.le]
  · simp [meshIndex, min_eq_left (le_of_not_gt hi)]

theorem release_eq (J : ℕ) (ρ a : ℚ) (n : ℕ) (t₀ : ℚ)
    (bits : List Bool) :
    let N := n.choose 2
    let q := ticketBits N J ρ a
    release J ρ a n t₀ bits =
      ((meshIndex (tapeSample q (fun j : Fin (N * J) => scheduledLower N J ρ a t₀ j.val)
        (takeBlock q bits))).val : ℕ) / (J : ℚ) := by
  dsimp only
  unfold release tapeSample SBM.cumulativeStep
  dsimp only
  let N := n.choose 2
  have hlist : (List.range (N * J)).map (scheduledLower N J ρ a t₀) =
      List.ofFn (fun j : Fin (N * J) => scheduledLower N J ρ a t₀ j.val) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [hlist, show takeList (ticketBits N J ρ a) bits =
    List.ofFn (takeBlock (ticketBits N J ρ a) bits) from rfl, sampleTable_eq, min_ticket_meshIndex]

end PurePrivacy1694.SBMPartial.Scalar
