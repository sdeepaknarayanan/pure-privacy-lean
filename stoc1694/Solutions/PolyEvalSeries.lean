import Solutions.PolyEliminationEncodingBounds

set_option autoImplicit false

namespace PurePrivacy1694.PolyEval

open Polynomial PolyComputable
open PolyRational (citedCodec citedCodec_length)
open PolyElimination (compileBounded)
open Elim (ratHeight ratHeight_mul ratHeight_add ratHeight_le_ratSize ratSize_le_two_ratHeight)
open scoped BigOperators

private def seriesTerm {α : Type} (ratio : α × ℕ → ℚ) (a : α) (z : ℚ) : ℕ → ℚ
  | 0 => z
  | i + 1 => seriesTerm ratio a z i * ratio (a, i)

/-- Sum a stream whose successive terms differ by an index-dependent rational factor. -/
def ratioSeries {α : Type} (ratio coeff : α × ℕ → ℚ) (a : α) (z : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, seriesTerm ratio a z i * coeff (a, i)

theorem ratioSeries_eq {α : Type} (ratio coeff : α × ℕ → ℚ) (a : α) (z : ℚ)
    (n : ℕ) (value : ℕ → ℚ) (hz : value 0 = z)
    (h : ∀ i, value (i + 1) = value i * ratio (a, i)) :
    ratioSeries ratio coeff a z n = ∑ i ∈ Finset.range n, value i * coeff (a, i) := by
  have hterm (i : ℕ) : seriesTerm ratio a z i = value i := by
    induction i with
    | zero => exact hz.symm
    | succ i ih => rw [seriesTerm, h, ih]
  simp [ratioSeries, hterm]

private abbrev SeriesState (α : Type) := α × ℕ × ℚ × ℚ

private abbrev seriesCodec {α : Type} (c : Codec α) :=
  c.prod (Codec.nat.prod (citedCodec.prod citedCodec))

private def seriesStep {α : Type} (rounds : α → ℕ) (ratio coeff : α × ℕ → ℚ)
    (s : SeriesState α) : SeriesState α :=
  let (a, i, t, sum) := s
  if rounds a ≤ i then s
  else (a, i + 1, t * ratio (a, i), sum + t * coeff (a, i))

private theorem poly_seriesStep {α : Type} (c : Codec α)
    {rounds : α → ℕ} {ratio coeff : α × ℕ → ℚ}
    (hn : PolyComputable c Codec.nat rounds)
    (hr : PolyComputable (c.prod Codec.nat) citedCodec ratio)
    (hc : PolyComputable (c.prod Codec.nat) citedCodec coeff) :
    PolyComputable (seriesCodec c) (seriesCodec c) (seriesStep rounds ratio coeff) := by
  let cS := seriesCodec c
  have a : PolyComputable cS c (fun (s : SeriesState α) => s.1) := fst
  have i : PolyComputable cS Codec.nat (fun (s : SeriesState α) => s.2.1) := fst.comp snd
  have t : PolyComputable cS citedCodec (fun (s : SeriesState α) => s.2.2.1) :=
    fst.comp (snd.comp snd)
  have s : PolyComputable cS citedCodec (fun (s : SeriesState α) => s.2.2.2) :=
    snd.comp (snd.comp snd)
  have r := hr.comp (a.pair i)
  have q := hc.comp (a.pair i)
  have u := PolyRational.poly_rat_mul.comp (t.pair r)
  have inc := PolyRational.poly_rat_mul.comp (t.pair q)
  have v := PolyRational.poly_rat_add.comp (s.pair inc)
  have done := nat_le.comp ((hn.comp a).pair i)
  exact (cond done id (a.pair ((nat_succ.comp i).pair (u.pair v)))).congr (fun s => by
    rcases s with ⟨a, i, t, s⟩
    by_cases h : rounds a ≤ i <;> simp [seriesStep, h, Nat.succ_eq_add_one])

private theorem series_iterate {α : Type} (rounds : α → ℕ) (ratio coeff : α × ℕ → ℚ)
    (a : α) (z : ℚ) (i : ℕ) (hi : i ≤ rounds a) :
    (seriesStep rounds ratio coeff)^[i] (a, 0, z, 0) =
      (a, i, seriesTerm ratio a z i, ratioSeries ratio coeff a z i) := by
  induction i with
  | zero => simp [seriesTerm, ratioSeries]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp [seriesStep, Nat.not_le.mpr (by omega : i < rounds a), seriesTerm, ratioSeries,
      Finset.sum_range_succ]

private theorem height_encode_le (q : ℚ) :
    ratHeight q ≤ (citedCodec.encode q).length := by
  have h := ratHeight_le_ratSize q
  rw [citedCodec_length]
  unfold Elim.ratSize at h
  omega

private theorem encode_height_le (q : ℚ) :
    (citedCodec.encode q).length ≤ 3 + 4 * ratHeight q := by
  have h := ratSize_le_two_ratHeight q
  rw [citedCodec_length]
  unfold Elim.ratSize at h
  omega

private theorem rat_poly_height {α : Type} {c : Codec α} {f : α → ℚ}
    (h : PolyComputable c citedCodec f) :
    ∃ p : Polynomial ℕ, ∀ x, ratHeight (f x) ≤ p.eval (c.encode x).length := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨p, hp⟩ := hg.length_le
  refine ⟨p, fun x => (height_encode_le (f x)).trans ?_⟩
  simpa only [he x] using hp (c.encode x)

private theorem term_height {α : Type} (ratio : α × ℕ → ℚ) (a : α) (z : ℚ)
    (n H : ℕ) (h : ∀ i < n, ratHeight (ratio (a, i)) ≤ H) (j : ℕ) (hj : j ≤ n) :
    ratHeight (seriesTerm ratio a z j) ≤ ratHeight z + j * H := by
  induction j with
  | zero => simp [seriesTerm]
  | succ j ih =>
    change ratHeight (seriesTerm ratio a z j * ratio (a, j)) ≤ _
    have hi := ih (by omega)
    have hq := h j (by omega)
    have hm := ratHeight_mul (seriesTerm ratio a z j) (ratio (a, j))
    rw [Nat.succ_mul]
    omega

private theorem sum_height {α : Type} (ratio coeff : α × ℕ → ℚ) (a : α) (z : ℚ)
    (n H T : ℕ) (ht : ∀ i ≤ n, ratHeight (seriesTerm ratio a z i) ≤ T)
    (hc : ∀ i < n, ratHeight (coeff (a, i)) ≤ H) (j : ℕ) (hj : j ≤ n) :
    ratHeight (ratioSeries ratio coeff a z j) ≤ 1 + j * (T + H + 1) := by
  induction j with
  | zero => simp [ratioSeries, ratHeight]
  | succ j ih =>
    have hi := ih (by omega)
    have hq := hc j (by omega)
    have hp := ht j (by omega)
    have hm := ratHeight_mul (seriesTerm ratio a z j) (coeff (a, j))
    have ha := ratHeight_add (ratioSeries ratio coeff a z j)
      (seriesTerm ratio a z j * coeff (a, j))
    rw [Nat.succ_mul]
    change ratHeight (∑ i ∈ Finset.range (j + 1),
      seriesTerm ratio a z i * coeff (a, i)) ≤ _
    rw [Finset.sum_range_succ]
    change ratHeight (ratioSeries ratio coeff a z j +
      seriesTerm ratio a z j * coeff (a, j)) ≤ _
    omega

private theorem nat_encode_length_le (i : ℕ) :
    (Codec.nat.encode i).length ≤ i := by
  change i.bits.length ≤ i
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- A rational term recurrence and prefix sum run in polynomial bit time when
their multipliers are polynomial bit-time and the numerical round count is
polynomial in the input length. -/
theorem poly_ratioSeries {α : Type} (c : Codec α) {rounds : α → ℕ}
    {initial : α → ℚ} {ratio coeff : α × ℕ → ℚ}
    (hn : PolyComputable c Codec.nat rounds)
    (hz : PolyComputable c citedCodec initial)
    (hr : PolyComputable (c.prod Codec.nat) citedCodec ratio)
    (hc : PolyComputable (c.prod Codec.nat) citedCodec coeff)
    (p : Polynomial ℕ) (hp : ∀ a, rounds a ≤ p.eval (c.encode a).length) :
    PolyComputable c citedCodec (fun a => ratioSeries ratio coeff a (initial a) (rounds a)) := by
  obtain ⟨z, hzlen⟩ := rat_poly_height hz
  obtain ⟨r, hrlen⟩ := rat_poly_height hr
  obtain ⟨b, hblen⟩ := rat_poly_height hc
  let inputBound := 2 * X + 1 + p
  let factorBound := (r + b).comp inputBound
  let termBound := z + p * factorBound
  let sumBound := 1 + p * (termBound + factorBound + 1)
  let cap := 2 * X + 2 * p + 8 * termBound + 4 * sumBound + 12
  obtain ⟨run, hrun, erun⟩ := compileBounded (poly_seriesStep c hn hr hc) p cap
  have start : PolyComputable c (seriesCodec c)
      (fun a => (a, 0, initial a, 0)) := id.pair ((const 0).pair (hz.pair (const 0)))
  obtain ⟨prep, hprep, eprep⟩ := start
  refine ⟨fun w => bitSnd (bitSnd (bitSnd (run (prep w)))),
    PolyBit.snd.comp (PolyBit.snd.comp (PolyBit.snd.comp (hrun.comp hprep))), ?_⟩
  intro a
  let s : SeriesState α := (a, 0, initial a, 0)
  let L := ((seriesCodec c).encode s).length
  have ha : (c.encode a).length ≤ L := by
    dsimp only [L, s, seriesCodec]
    rw [Codec.prod_encode_length]
    change (c.encode a).length ≤ 2 * (c.encode a).length + 1 + _
    omega
  have hrounds : rounds a ≤ p.eval L := (hp a).trans (polyEval_mono p ha)
  have hinput (i : ℕ) (hi : i < rounds a) :
      ((c.prod Codec.nat).encode (a, i)).length ≤ inputBound.eval L := by
    have hi' := (nat_encode_length_le i).trans (hi.le.trans hrounds)
    simp only [Codec.prod_encode_length, inputBound, eval_add, eval_mul, eval_X, eval_ofNat,
      eval_one]
    omega
  have hR (i : ℕ) (hi : i < rounds a) : ratHeight (ratio (a, i)) ≤ factorBound.eval L := by
    have h := (hrlen (a, i)).trans (polyEval_mono r (hinput i hi))
    simp only [factorBound, eval_comp, eval_add]
    omega
  have hC (i : ℕ) (hi : i < rounds a) : ratHeight (coeff (a, i)) ≤ factorBound.eval L := by
    have h := (hblen (a, i)).trans (polyEval_mono b (hinput i hi))
    simp only [factorBound, eval_comp, eval_add]
    omega
  have hT (i : ℕ) (hi : i ≤ rounds a) :
      ratHeight (seriesTerm ratio a (initial a) i) ≤ termBound.eval L := by
    have h₁ := term_height ratio a (initial a) _ _ hR i hi
    have h₂ := (hzlen a).trans (polyEval_mono z ha)
    have h₃ := Nat.mul_le_mul_right (factorBound.eval L) (hi.trans hrounds)
    simp only [termBound, eval_add, eval_mul]
    omega
  have hA (i : ℕ) (hi : i ≤ rounds a) :
      ratHeight (ratioSeries ratio coeff a (initial a) i) ≤ sumBound.eval L := by
    have h₁ := sum_height ratio coeff a (initial a) _ _ _ hT hC i hi
    have h₂ := Nat.mul_le_mul_right (termBound.eval L + factorBound.eval L + 1)
      (hi.trans hrounds)
    simp only [sumBound, eval_add, eval_mul, eval_one]
    omega
  have hprefix (i : ℕ) (hi : i ≤ rounds a) :
      ((seriesCodec c).encode ((seriesStep rounds ratio coeff)^[i] s)).length ≤ cap.eval L := by
    have hi' := (nat_encode_length_le i).trans (hi.trans hrounds)
    have hu := (encode_height_le _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (hT i hi)) 3)
    have hv := (encode_height_le _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (hA i hi)) 3)
    rw [show s = (a, 0, initial a, 0) by rfl, series_iterate rounds ratio coeff a (initial a) i hi]
    simp only [seriesCodec, Codec.prod_encode_length, cap, eval_add, eval_mul, eval_X, eval_ofNat]
    omega
  have hfinish := series_iterate rounds ratio coeff a (initial a) (rounds a) le_rfl
  have hfixed : seriesStep rounds ratio coeff
      (a, rounds a, seriesTerm ratio a (initial a) (rounds a),
        ratioSeries ratio coeff a (initial a) (rounds a)) =
      (a, rounds a, seriesTerm ratio a (initial a) (rounds a),
        ratioSeries ratio coeff a (initial a) (rounds a)) := by simp [seriesStep]
  have hb (i : ℕ) (_ : i ≤ p.eval L) :
      ((seriesCodec c).encode ((seriesStep rounds ratio coeff)^[i] s)).length ≤ cap.eval L := by
    by_cases hi : i ≤ rounds a
    · exact hprefix i hi
    · rw [iterate_eq_of_fixed (le_of_not_ge hi) hfinish hfixed, ← hfinish]
      exact hprefix _ le_rfl
  change bitSnd (bitSnd (bitSnd (run (prep (c.encode a))))) = _
  rw [eprep, erun s hb, iterate_eq_of_fixed hrounds hfinish hfixed]
  simp [seriesCodec]

end PurePrivacy1694.PolyEval
