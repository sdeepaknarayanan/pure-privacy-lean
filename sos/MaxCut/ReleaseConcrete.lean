module

public import MaxCut.Envelope
public import MaxCut.DegreeRelease

@[expose] public section

/-!
# The executed degree release

With a rational base `β > 1` the exponential mechanism `degLaw` at `λ = log β` has rational
probabilities `β^{-|z-d|} / ∑_{z'} β^{-|z'-d|}` (`degProb`, `degLaw_eq_degProb`). One vertex draws
from one `q`-bit block with `pick` (`degDraw`); its law is within `e^{±a}` of `degLaw`
(`degConc_envelope`) once `n 2^{-q} ≤ a p₀ / 16`, `p₀ = β^{-n}/n` a floor of the probabilities.

* `relConc`: the release from `n` independent blocks; it is the product of the vertex laws
  (`relConc_eq_pi`) and within `e^{±n a}` of `releaseLaw` (`relConc_envelope`);
* `relConc_private`: pure `(4 log β + 2 n a)`-edge-privacy, pointwise;
* `weightsOf`: rational weights `bᵢ = ⌊√(zᵢ s²)⌋ / s`, `s = 3n²`, with
  `∑ᵢ |zᵢ - bᵢ²| ≤ 1` (`sum_abs_sub_weightsOf_sq_le`).
-/

set_option autoImplicit false

open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

open Classical

variable {n : ℕ}

/-- `Fin n ≃ Option (Fin (n - 1))`, with `0 ↦ none`. -/
def oe (hn : 0 < n) : Fin n ≃ Option (Fin (n - 1)) :=
  (finCongr (by omega)).trans (finSuccEquiv (n - 1))

/-- The weight `β^{-|z - d|}`. -/
def degWt (β : ℚ) (d z : ℕ) : ℚ := β⁻¹ ^ Int.natAbs ((z : ℤ) - d)

def degNorm (n : ℕ) (β : ℚ) (d : ℕ) : ℚ := ∑ z : Fin n, degWt β d z

/-- The rational probabilities of the release of one degree. -/
def degProb (n : ℕ) (β : ℚ) (d : ℕ) (z : Fin n) : ℚ := degWt β d z / degNorm n β d

/-- The table of `pick`: the probabilities of the values `1, …, n - 1`. -/
def degLower (hn : 0 < n) (β : ℚ) (d : ℕ) : Fin (n - 1) → ℚ :=
  fun i ↦ degProb n β d ((oe hn).symm (some i))

/-- One released degree, from one block. -/
def degDraw (hn : 0 < n) (q : ℕ) (β : ℚ) (d : ℕ) (b : BitBlock q) : Fin n :=
  (oe hn).symm (pick q (degLower hn β d) b)

theorem degWt_pos {β : ℚ} (hβ : 0 < β) (d z : ℕ) : 0 < degWt β d z := by
  unfold degWt; positivity

theorem degNorm_pos (hn : 0 < n) {β : ℚ} (hβ : 0 < β) (d : ℕ) : 0 < degNorm n β d :=
  Finset.sum_pos (fun z _ ↦ degWt_pos hβ d z) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem degProb_nonneg {β : ℚ} (hβ : 0 < β) (d : ℕ) (z : Fin n) : 0 ≤ degProb n β d z := by
  have : 0 ≤ degNorm n β d := Finset.sum_nonneg fun z _ ↦ (degWt_pos hβ d z).le
  unfold degProb; exact div_nonneg (degWt_pos hβ d z).le this

theorem sum_degProb (hn : 0 < n) {β : ℚ} (hβ : 0 < β) (d : ℕ) : ∑ z, degProb n β d z = 1 := by
  unfold degProb
  rw [← Finset.sum_div]
  exact div_self (degNorm_pos hn hβ d).ne'

theorem sum_degProb_cast (hn : 0 < n) {β : ℚ} (hβ : 0 < β) (d : ℕ) :
    ∑ z, (degProb n β d z : ℝ) = 1 := by
  exact_mod_cast sum_degProb hn hβ d

/-- The ideal atoms of the table are the release probabilities. -/
theorem idealAtom_degLower (hn : 0 < n) {β : ℚ} (hβ : 0 < β) (d : ℕ) (o : Option (Fin (n - 1))) :
    idealAtom (degLower hn β d) o = degProb n β d ((oe hn).symm o) := by
  cases o with
  | some i => rfl
  | none =>
    simp only [idealAtom, withRemainder, degLower]
    have h := sum_degProb_cast hn hβ d
    rw [← (oe hn).symm.sum_comp, Fintype.sum_option] at h
    linarith

theorem sum_degLower_le (hn : 0 < n) {β : ℚ} (hβ : 0 < β) (d : ℕ) :
    ∑ i, (degLower hn β d i : ℝ) ≤ 1 := by
  have h := sum_degProb_cast hn hβ d
  rw [← (oe hn).symm.sum_comp, Fintype.sum_option] at h
  have : (0 : ℝ) ≤ degProb n β d ((oe hn).symm none) := by exact_mod_cast degProb_nonneg hβ d _
  simp only [degLower]
  linarith

/-- **The release probabilities are those of `degLaw` at `λ = log β`.** -/
theorem degLaw_eq_degProb (hn : 0 < n) {β : ℚ} (hβ : 0 < β) (d : ℕ) (z : Fin n) :
    degLaw hn (Real.log β) d z = ENNReal.ofReal (degProb n β d z) := by
  have hw : ∀ z' : Fin n, Real.exp (-Real.log β * |((z' : ℕ) : ℝ) - d|) = (degWt β d z' : ℝ) := by
    intro z'
    have habs : |((z' : ℕ) : ℝ) - d| = (Int.natAbs ((z' : ℤ) - d) : ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [habs, degWt, show -Real.log β * (Int.natAbs ((z' : ℤ) - d) : ℝ) =
      (Int.natAbs ((z' : ℤ) - d) : ℝ) * Real.log ((β : ℝ)⁻¹) by rw [Real.log_inv]; ring,
      Real.exp_natCast_mul, Real.exp_log (by positivity)]
    push_cast; rfl
  rw [degLaw_apply]
  simp only [hw, degProb, degNorm]
  push_cast
  rfl

/-- The floor `β^{-n}/n` of the release probabilities, for `β ≥ 1` and `d < n`. -/
theorem floor_le_degProb (hn : 0 < n) {β : ℚ} (hβ : 1 ≤ β) {d : ℕ} (hd : d < n) (z : Fin n) :
    (β⁻¹ ^ n / n : ℚ) ≤ degProb n β d z := by
  have hβ0 : 0 < β := by linarith
  have hwt1 : ∀ z' : ℕ, degWt β d z' ≤ 1 := fun z' ↦ by
    unfold degWt; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hβ)
  have hnorm : degNorm n β d ≤ n := by
    unfold degNorm
    calc ∑ z : Fin n, degWt β d z ≤ ∑ _z : Fin n, (1 : ℚ) := Finset.sum_le_sum fun z _ ↦ hwt1 z
      _ = n := by simp
  have hwt : β⁻¹ ^ n ≤ degWt β d z := by
    unfold degWt
    refine pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hβ) ?_
    have := z.isLt
    omega
  unfold degProb
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (degNorm_pos hn hβ0 d)]
  calc β⁻¹ ^ n * degNorm n β d ≤ degWt β d z * n :=
        mul_le_mul hwt hnorm (degNorm_pos hn hβ0 d).le (degWt_pos hβ0 d z).le
    _ = _ := rfl

theorem map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro x hx
    rw [if_neg]
    intro h
    exact hx (by rw [h, Equiv.symm_apply_apply])

theorem map_equiv_symm_map {α β : Type*} (p : PMF α) (e : α ≃ β) : (p.map e).map e.symm = p := by
  rw [PMF.map_comp]
  have : (e.symm ∘ e) = id := funext e.symm_apply_apply
  rw [this, PMF.map_id]

/-- The law of one executed released degree. -/
noncomputable def degConc (hn : 0 < n) (q : ℕ) (β : ℚ) (d : ℕ) : PMF (Fin n) :=
  (blockLaw q).map (degDraw hn q β d)

/-- **One executed degree is within `e^{±a}` of `degLaw`.** -/
theorem degConc_envelope (hn : 0 < n) (q : ℕ) {β : ℚ} (hβ : 1 ≤ β) {d : ℕ} (hd : d < n)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : (n : ℝ) * (2 ^ q : ℝ)⁻¹ ≤ a * ((β⁻¹ ^ n / n : ℚ) : ℝ) / 16) :
    Envelope (degLaw hn (Real.log β) d) (degConc hn q β d) a := by
  have hβ0 : 0 < β := by linarith
  have hlo : ∀ i, 0 ≤ degLower hn β d i := fun i ↦ degProb_nonneg hβ0 d _
  have hsum1 := sum_degLower_le hn hβ0 d
  have hsum := transitionCounts_sum_of q (degLower hn β d) hlo hsum1
  have hlaw : degConc hn q β d = (roundedOptionLaw q (degLower hn β d) hsum).map (oe hn).symm := by
    rw [degConc, ← blockLaw_map_pick q _ hsum, PMF.map_comp]; rfl
  have hmassLaw : ∀ o, mass ((degLaw hn (Real.log β) d).map (oe hn)) o =
      idealAtom (degLower hn β d) o := by
    intro o
    rw [mass, map_equiv_apply, degLaw_eq_degProb hn hβ0, idealAtom_degLower hn hβ0,
      ENNReal.toReal_ofReal (by exact_mod_cast degProb_nonneg hβ0 d _)]
  have hp₀ : (0 : ℝ) ≤ ((β⁻¹ ^ n / n : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ β⁻¹ ^ n / n := by positivity
    exact_mod_cast this
  have hfloor : ∀ o, ((β⁻¹ ^ n / n : ℚ) : ℝ) ≤ idealAtom (degLower hn β d) o := fun o ↦ by
    rw [idealAtom_degLower hn hβ0]
    exact_mod_cast floor_le_degProb hn hβ hd _
  have hq' : (((n - 1 : ℕ) : ℝ) + 1) * (2 ^ q : ℝ)⁻¹ ≤ a * ((β⁻¹ ^ n / n : ℚ) : ℝ) / 16 := by
    rw [show (((n - 1 : ℕ) : ℝ) + 1) = n by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    exact hq
  have henv : Envelope ((degLaw hn (Real.log β) d).map (oe hn))
      (roundedOptionLaw q (degLower hn β d) hsum) a := by
    refine Envelope.of_mass fun o ↦ ?_
    rw [hmassLaw]
    exact pick_envelope q (degLower hn β d) hlo hsum1 hsum hp₀ hfloor ha ha1 hq' o
  have h2 := henv.map (oe hn).symm
  rw [map_equiv_symm_map] at h2
  rw [hlaw]
  exact h2

/-! ### The release of all degrees -/

/-- The executed release, from one block per vertex. -/
noncomputable def relDraw (hn : 0 < n) (q : ℕ) (β : ℚ) (G : SimpleGraph (Fin n))
    (B : Fin n → BitBlock q) : Fin n → Fin n :=
  fun i ↦ degDraw hn q β (G.degree i) (B i)

/-- Its law, under independent uniform blocks. -/
noncomputable def relConc (hn : 0 < n) (q : ℕ) (β : ℚ) (G : SimpleGraph (Fin n)) :
    PMF (Fin n → Fin n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → BitBlock q)).map (relDraw hn q β G)

theorem relConc_eq_pi (hn : 0 < n) (q : ℕ) (β : ℚ) (G : SimpleGraph (Fin n)) :
    relConc hn q β G = Cslib.Probability.PMF.pi fun i ↦ degConc hn q β (G.degree i) := by
  classical
  rw [relConc, ← Cslib.Probability.PMF.pi_uniformOfFintype]
  unfold degConc
  rw [Cslib.Probability.PMF.pi_map]
  rfl

theorem degree_lt (G : SimpleGraph (Fin n)) (i : Fin n) : G.degree i < n := by
  classical
  have := G.degree_lt_card_verts i
  simpa using this

/-- **The executed release is within `e^{±n a}` of `releaseLaw`.** -/
theorem relConc_envelope (hn : 0 < n) (q : ℕ) {β : ℚ} (hβ : 1 ≤ β) (G : SimpleGraph (Fin n))
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : (n : ℝ) * (2 ^ q : ℝ)⁻¹ ≤ a * ((β⁻¹ ^ n / n : ℚ) : ℝ) / 16) :
    Envelope (releaseLaw hn (Real.log β) G) (relConc hn q β G) (n * a) := by
  rw [relConc_eq_pi, releaseLaw]
  have h := Envelope.pi (p := fun i ↦ degLaw hn (Real.log β) (G.degree i))
    (q := fun i ↦ degConc hn q β (G.degree i)) (a := fun _ ↦ a)
    fun i ↦ degConc_envelope hn q hβ (degree_lt G i) ha ha1 hq
  simpa using h

/-- **Pure privacy of the executed release.** -/
theorem relConc_private (hn : 0 < n) (q : ℕ) {β : ℚ} (hβ : 1 ≤ β) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hq : (n : ℝ) * (2 ^ q : ℝ)⁻¹ ≤ a * ((β⁻¹ ^ n / n : ℚ) : ℝ) / 16)
    {G G' : SimpleGraph (Fin n)} (h : EdgeAdjacent G G') (z : Fin n → Fin n) :
    relConc hn q β G z ≤
      ENNReal.ofReal (Real.exp (4 * Real.log β + 2 * (n * a))) * relConc hn q β G' z :=
  Envelope.private_of (Adj := EdgeAdjacent (n := n))
    (fun _ _ hxy r ↦ releaseLaw_apply_le hn (Real.log_nonneg (by exact_mod_cast hβ)) hxy r)
    (fun G ↦ relConc_envelope hn q hβ G ha ha1 hq) h z

/-! ### Rational weights -/

/-- `bᵢ = ⌊√(zᵢ s²)⌋ / s`. -/
def weightsOf (s : ℕ) (z : Fin n → Fin n) : Fin n → ℚ :=
  fun i ↦ (Nat.sqrt ((z i : ℕ) * s ^ 2) : ℚ) / s

theorem weightsOf_nonneg (s : ℕ) (z : Fin n → Fin n) (i : Fin n) : 0 ≤ weightsOf s z i := by
  unfold weightsOf; positivity

/-- `0 ≤ z - b² ≤ (2√z s + 1)/s²`, through `t² ≤ z s² < (t+1)²`. -/
theorem abs_sub_weight_sq_le {s : ℕ} (hs : 0 < s) (z : ℕ) :
    |(z : ℝ) - (((Nat.sqrt (z * s ^ 2) : ℚ) / s : ℚ) : ℝ) ^ 2| ≤
      (2 * Real.sqrt z * s + 1) / s ^ 2 := by
  have h1 := Nat.sqrt_le' (z * s ^ 2)
  have h2 : z * s ^ 2 < (Nat.sqrt (z * s ^ 2) + 1) ^ 2 := Nat.lt_succ_sqrt' (z * s ^ 2)
  set t := Nat.sqrt (z * s ^ 2)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have h1R : (t : ℝ) ^ 2 ≤ z * s ^ 2 := by exact_mod_cast h1
  have h2R : (z : ℝ) * s ^ 2 < (t + 1) ^ 2 := by exact_mod_cast h2
  have htz : (t : ℝ) ≤ Real.sqrt z * s := by
    rw [← Real.sqrt_sq hsR.le, ← Real.sqrt_mul (Nat.cast_nonneg z)]
    exact Real.le_sqrt_of_sq_le h1R
  have e : (((t : ℚ) / s : ℚ) : ℝ) = (t : ℝ) / s := by push_cast; rfl
  rw [e, div_pow, abs_le]
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  constructor
  · have h3 : (t : ℝ) ^ 2 / s ^ 2 ≤ z := by rw [div_le_iff₀ hs2]; linarith
    have h4 : 0 ≤ (2 * Real.sqrt z * s + 1) / s ^ 2 := by positivity
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hs2]
    nlinarith

theorem weightsOf_sq_err {s : ℕ} (hs : 0 < s) (z : Fin n → Fin n) (i : Fin n) :
    |((z i : ℕ) : ℝ) - ((weightsOf s z i : ℚ) : ℝ) ^ 2| ≤ (2 * Real.sqrt n * s + 1) / s ^ 2 := by
  refine (abs_sub_weight_sq_le hs (z i)).trans ?_
  have : Real.sqrt ((z i : ℕ) : ℝ) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by exact_mod_cast (z i).isLt.le)
  have hs2 : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
  gcongr

/-- **The rational weights cost at most `1` in total**, at `s = 3 n²`. -/
theorem sum_abs_sub_weightsOf_sq_le (hn : 0 < n) (z : Fin n → Fin n) :
    ∑ i, |((z i : ℕ) : ℝ) - ((weightsOf (3 * n ^ 2) z i : ℚ) : ℝ) ^ 2| ≤ 1 := by
  have hs : 0 < 3 * n ^ 2 := by positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hterm : ∀ i, |((z i : ℕ) : ℝ) - ((weightsOf (3 * n ^ 2) z i : ℚ) : ℝ) ^ 2| ≤ 1 / n := by
    intro i
    refine (weightsOf_sq_err hs z i).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have h3 : (n : ℝ) ^ 3 * Real.sqrt n ≤ (n : ℝ) ^ 3 * n :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
    have h5 : (n : ℝ) ≤ (n : ℝ) ^ 3 * n := by nlinarith
    nlinarith
  calc ∑ i, |((z i : ℕ) : ℝ) - ((weightsOf (3 * n ^ 2) z i : ℚ) : ℝ) ^ 2|
      ≤ ∑ _i : Fin n, (1 / n : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 1 := by simp; field_simp

/-- **The rational weights cost at most `1/w` in total**, at `s = 3 n² w`. -/
theorem sum_abs_sub_weightsOf_sq_le' (hn : 0 < n) {w : ℕ} (hw : 0 < w) (z : Fin n → Fin n) :
    ∑ i, |((z i : ℕ) : ℝ) - ((weightsOf (3 * n ^ 2 * w) z i : ℚ) : ℝ) ^ 2| ≤ 1 / w := by
  have hs : 0 < 3 * n ^ 2 * w := by positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hsq : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hterm : ∀ i, |((z i : ℕ) : ℝ) - ((weightsOf (3 * n ^ 2 * w) z i : ℚ) : ℝ) ^ 2| ≤
      1 / (n * w) := by
    intro i
    refine (weightsOf_sq_err hs z i).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have h3 : (n : ℝ) ^ 3 * w * Real.sqrt n ≤ (n : ℝ) ^ 3 * w * n :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * w := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) hwR
    have h5 : 1 * ((n : ℝ) * w) ≤ (n : ℝ) ^ 3 * w * ((n : ℝ) * w) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h3' : (n : ℝ) ^ 3 * w * Real.sqrt n * w ≤ (n : ℝ) ^ 3 * w * n * w :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith [h3', h5]
  calc ∑ i, |((z i : ℕ) : ℝ) - ((weightsOf (3 * n ^ 2 * w) z i : ℚ) : ℝ) ^ 2|
      ≤ ∑ _i : Fin n, (1 / (n * w) : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 1 / w := by simp; field_simp

theorem weightsOf_sq_le {s : ℕ} (hs : 0 < s) (z : Fin n → Fin n) (i : Fin n) :
    ((weightsOf s z i : ℚ) : ℝ) ^ 2 ≤ (z i : ℕ) := by
  have h := Nat.sqrt_le' ((z i : ℕ) * s ^ 2)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [weightsOf]
  push_cast
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast h

end MaxCut
