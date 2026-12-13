import Solutions.SBMPartialEmpirical
import Solutions.KSA27VectorCost
import Solutions.KSRunAssembly
import Solutions.SBMGatedComposition

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open KST81 PolyComputable KSMain
open scoped BigOperators

set_option maxHeartbeats 1300000

private abbrev CountState := List Bool × ℕ
private abbrev countCodec := Codec.bits.prod Codec.nat

private def countStep (p : CountState) : CountState :=
  (p.1.tail, bif p.1.headD false then p.2 + 1 else p.2)

private theorem poly_countStep : PolyComputable countCodec countCodec countStep := by
  have c : PolyComputable countCodec Codec.nat Prod.snd := snd
  exact (bits_tail.comp fst).pair (PolyComputable.cond ((bits_headD false).comp fst) (nat_succ.comp c) c)

private theorem countStep_iterate (w : List Bool) (a j : ℕ) :
    countStep^[j] (w, a) = (w.drop j, a + (w.take j).count true) := by
  induction j generalizing w a with
  | zero => simp
  | succ j ih =>
    cases w with
    | nil => simp [Function.iterate_succ_apply, countStep, ih]
    | cons b w =>
      rw [Function.iterate_succ_apply]
      cases b <;> simp [countStep, ih, List.take_succ_cons, List.drop_succ_cons,
        List.count_cons, Nat.add_comm, Nat.add_left_comm]

private theorem poly_countTrue : PolyComputable Codec.bits Codec.nat (fun w : List Bool => w.count true) := by
  have hp := poly_countStep.iterate_fixed (r := fun s => ([], s.2 + s.1.count true))
      Polynomial.X (2 * Polynomial.X) (by
    rintro ⟨w, a⟩
    refine ⟨w.length, ?_, by simp [countStep_iterate], ?_, ?_⟩
    · simp only [Polynomial.eval_X, countCodec, Codec.prod_encode_length, Codec.bits_encode]
      omega
    · simp [countStep_iterate, countStep]
    · intro j hj
      have hw : (w.take j).count true ≤ j :=
        (List.count_le_length (a := true) (l := w.take j)).trans (List.length_take_le _ _)
      have hs := size_add_le a ((w.take j).count true)
      simp only [countStep_iterate, countCodec, Codec.prod_encode_length, Codec.bits_encode,
        Codec.nat_encode_length, List.length_drop, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)
  exact (snd.comp (hp.comp (id.pair (const 0)))).congr fun w => by simp [countStep_iterate]

/-- Count the upper-triangular adjacency bits of the graph exactly. -/
def edgeCountWord (w : List Bool) : ℚ := (w.drop (leadingOnes w + 1)).count true

theorem poly_edgeCountWord : PolyComputable Codec.bits ratCodec edgeCountWord :=
  (pc_runNatRat.comp (poly_countTrue.comp (pc_drop.comp ((pc_unarySucc.comp pc_runGraphN).pair id)))).congr
    fun _ => rfl

private theorem count_ofFn_real {m : ℕ} (f : Fin m → Bool) :
    ((List.ofFn f).count true : ℝ) = ∑ i, (if f i then 1 else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases hf : f 0 <;> simp [hf, List.count_cons, ih, add_comm]

theorem edgeCountWord_eq {n : ℕ} (G : Graph n) :
    (edgeCountWord (encodeGraph G) : ℝ) = edgeCount G := by
  classical
  let f : Fin n → Fin n → Bool := fun i j => if h : i < j then G ⟨(i, j), h⟩ else false
  let raw := (List.finRange n).flatMap fun i => (List.finRange n).map (f i)
  have enc : encodeGraph G = List.replicate n true ++ false :: raw := rfl
  have dp : (List.replicate n true ++ false :: raw).drop (n + 1) = raw := by
    rw [show n + 1 = (List.replicate n true).length + 1 by simp,
      ← List.drop_drop, List.drop_left]
    rfl
  unfold edgeCountWord
  rw [enc, leadingOnes_replicate, dp, Rat.cast_natCast]
  rw [show raw = (List.ofFn fun i : Fin n => i).flatMap
    (fun i => List.ofFn (f i)) by
      unfold raw
      simp only [List.finRange, List.map_ofFn, Function.comp_def]]
  rw [List.count_flatMap, List.map_ofFn, Function.comp_def, List.sum_ofFn, Nat.cast_sum]
  have hrow : (∑ i : Fin n, (((List.ofFn (f i)).count true : ℕ) : ℝ)) =
      ∑ i : Fin n, ∑ j, (if f i j then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl (fun i _ => count_ofFn_real (f i))
  change (∑ i : Fin n, (((List.ofFn (f i)).count true : ℕ) : ℝ)) = _
  rw [hrow]
  let value (ij : Fin n × Fin n) : ℝ := if f ij.1 ij.2 then 1 else 0
  have hprod : (∑ ij : Fin n × Fin n, value ij) =
      ∑ i : Fin n, ∑ j : Fin n, if f i j then 1 else 0 :=
    Fintype.sum_prod_type' (fun i j : Fin n => if f i j then (1 : ℝ) else 0)
  rw [← hprod]
  let p (ij : Fin n × Fin n) := ij.1 < ij.2
  have hv : (∑ ij : Edge n, value ij.val) = edgeCount G := by
    unfold edgeCount
    apply Finset.sum_congr rfl
    intro ij _
    simp [value, f, ij.property, edgeValue]
  have hsub : (∑ ij ∈ Finset.univ.filter p, value ij) = ∑ ij : Edge n, value ij.val :=
    Finset.sum_subtype _ (fun ij => by simp [p]) value
  rw [← hv, ← hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ij _ => ?_
  by_cases h : ij.1 < ij.2 <;> simp [value, p, f, h]

/-- A certified interval's midpoint clipped to the statistical range. -/
def clipCenter (N : ℕ) (p : ℚ × ℚ) : ℚ := min (N : ℚ) (max 0 ((p.1 + p.2) / 2))

theorem poly_clipCenter : PolyComputable (Codec.nat.prod (ratCodec.prod ratCodec)) ratCodec
    (fun p : ℕ × (ℚ × ℚ) => clipCenter p.1 p.2) := by
  let c := Codec.nat.prod (ratCodec.prod ratCodec)
  have endpoints : PolyComputable c (ratCodec.prod ratCodec) (fun p => p.2) := snd
  have mid := ratArithContract.div.comp ((ratArithContract.add.comp endpoints).pair (const 2))
  have top : PolyComputable c ratCodec (fun p => (p.1 : ℚ)) := pc_runNatRat.comp fst
  have lo := A27.pc_ratMax.comp ((const 0).pair mid)
  exact (A27.pc_ratMin.comp (top.pair lo)).congr fun _ => rfl

theorem clipCenter_correct (N : ℕ) (p : ℚ × ℚ) {t η : ℝ} (hη : 0 ≤ η)
    (ht : t ∈ Set.Icc 0 (N : ℝ)) (hlo : (p.1 : ℝ) ≤ t) (hhi : t ≤ (p.2 : ℝ))
    (hw : (p.2 : ℝ) - p.1 ≤ η) :
    (clipCenter N p : ℝ) ∈ Set.Icc 0 (N : ℝ) ∧ |t - (clipCenter N p : ℝ)| ≤ η := by
  simp only [clipCenter, Rat.cast_min, Rat.cast_max, Rat.cast_natCast, Rat.cast_zero,
    Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
  constructor
  · exact ⟨le_min (by positivity) (le_max_left _ _), min_le_left _ _⟩
  · rw [abs_le]
    have hl : t - η ≤ min (N : ℝ) (max 0 (((p.1 : ℝ) + (p.2 : ℝ)) / 2)) :=
      le_min (by linarith only [ht.2, hη])
        ((by linarith only [hlo, hhi, hw] : t - η ≤ ((p.1 : ℝ) + (p.2 : ℝ)) / 2).trans
          (le_max_right _ _))
    have hu : min (N : ℝ) (max 0 (((p.1 : ℝ) + (p.2 : ℝ)) / 2)) ≤ t + η :=
      (min_le_right _ _).trans (max_le (by linarith only [ht.1, hη]) (by linarith only [hlo, hhi, hw]))
    exact ⟨by linarith only [hu], by linarith only [hl]⟩

abbrev gateInputCodec := Codec.nat.prod (ratCodec.prod (ratCodec.prod ratCodec))

theorem poly_a21Accept (C₀ ε₀ : ℚ) : PolyComputable gateInputCodec Codec.bool
    (fun p : ℕ × ℚ × ℚ × ℚ => SBM.Gated.a21Accept p.1 C₀ p.2.1 ε₀ p.2.2) := by
  have n : PolyComputable gateInputCodec ratCodec (fun p => (p.1 : ℚ)) := pc_runNatRat.comp fst
  have a : PolyComputable gateInputCodec ratCodec (fun p => p.2.1) := fst.comp snd
  have e : PolyComputable gateInputCodec ratCodec (fun p => p.2.2.1) := fst.comp (snd.comp snd)
  have s : PolyComputable gateInputCodec ratCodec (fun p => p.2.2.2) := snd.comp (snd.comp snd)
  have twoe := ratArithContract.mul.comp ((const 2).pair e)
  have n1 := ratArithContract.sub.comp (n.pair (const 1))
  have degree := A27.pc_ratMin.comp (n.pair (A27.pc_ratMax.comp
    ((const 1).pair (ratArithContract.div.comp (twoe.pair n1)))))
  have as := ratArithContract.mul.comp (a.pair s)
  have den := ratArithContract.mul.comp ((const 2048).pair n)
  have gate := ratArithContract.sub.comp ((ratArithContract.div.comp (as.pair den)).pair
    (const ((C₀ + 1) / ε₀)))
  have square := ratArithContract.mul.comp (gate.pair gate)
  have positive := ratArithContract.le.comp ((const 0).pair gate)
  have compare := ratArithContract.le.comp (degree.pair square)
  refine (cond positive compare (const false)).congr ?_
  intro p
  by_cases h : 0 ≤ SBM.Gated.gateScore p.1 C₀ p.2.1 ε₀ p.2.2.2 <;>
    simp [SBM.Gated.a21Accept, SBM.Gated.gateScore, SBM.Gated.estimatedDegree, pow_two] at h ⊢ <;>
    simp [h]

end PurePrivacy1694.SBMPartial
