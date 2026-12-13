module

public import ListDecoding.Cited
public import MaxCut.Coins
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Executing the cited oracle machines

The client supplies both a deterministic word handler and the finite tape. A sampler
timeout uses local lattice zero before the caller translates back to the sketch space.
This preserves the pointwise law promised by A.9 on a translated body.
-/

@[expose] public section

open Cslib

namespace ListDecoding

/-- Run a cited machine with executable membership replies and a fixed tape.
The cutoff is the length of the supplied tape. -/
def runHKMN {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (reply : List Bool → Bool)
    (input coins fallback : List Bool) : List Bool :=
  let cfg := OracleComp.interpret (m := Id) (fun q => [reply q.2])
    (Cited.hkmnReplay M input coins)
  if cfg.tapes.state.isNone then cfg.tapes.output else fallback

/-- The executable replay against a Boolean handler realizes the cited law for that oracle. -/
theorem runHKMN_law {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (reply : List Bool → Bool)
    (input fallback : List Bool) (clock : ℕ) :
    (MaxCut.coins clock).map (fun coins => runHKMN M reply input coins fallback) =
      Cited.hkmnLaw M input {w | reply w = true} clock fallback := by
  classical
  have hreply : Cited.hkmnReply {w | reply w = true} = fun q => [reply q.2] := by
    funext q
    cases h : reply q.2 <;> simp [Cited.hkmnReply, h]
  rw [MaxCut.coins, PMF.map_comp]
  simp [Cited.hkmnLaw, Function.comp_def, runHKMN, hreply]


open Turing.MultiTapeTM

/-- The integer lattice word specified in A.9. -/
def hkmnLatticeWord {d : ℕ} (z : Fin d → ℤ) : List Bool :=
  Encoding.encList Encoding.encInt (List.ofFn z)

/-- Decode and translate the bounded sampler result, rejecting malformed words.
The argument is the completed bounded result, so its local-zero fallback translates to the
supplied center just as an ordinary return of local zero does. -/
def translateHKMNWord {d : ℕ} (mesh : ℚ) (c : QPoint d) (word : List Bool) :
    Option (QPoint d) :=
  let coordinates := (frames word).map decodeIntBin
  if coordinates.length = d then
    let localPoint : Fin d → ℤ := fun i => coordinates.getD i.val 0
    if hkmnLatticeWord localPoint = word then
      some fun i => c i + mesh * (localPoint i : ℚ)
    else none
  else none

theorem translateHKMNWord_lattice {d : ℕ} (mesh : ℚ) (c : QPoint d) (z : Fin d → ℤ) :
    translateHKMNWord mesh c (hkmnLatticeWord z) = some (fun i => c i + mesh * (z i : ℚ)) := by
  have hdecode : (frames (hkmnLatticeWord z)).map decodeIntBin = List.ofFn z := by
    change (frames (Turing.MultiTapeTM.encList encIntBin (List.ofFn z))).map decodeIntBin = _
    simp only [frames_encList, List.map_ofFn]
    congr 1
    funext i
    exact decodeIntBin_encIntBin (z i)
  simp [translateHKMNWord, hdecode]

/-- Run one translated A.9 call from its finite tape. -/
def sampleHKMNTranslated {k : ℕ} {State : Type} (M : Turing.MultiTapePTM k Bool State Unit)
    (p : Cited.HKMNGridParams) (reply : List Bool → Bool) (c : QPoint p.dimension)
    (coins : List Bool) : Option (QPoint p.dimension) :=
  translateHKMNWord p.mesh c (runHKMN M reply (Cited.hkmnGridBits p) coins (hkmnLatticeWord (d := p.dimension) 0))

theorem sampleHKMNTranslated_law {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams)
    (reply : List Bool → Bool) (c : QPoint p.dimension) (clock : ℕ) :
    (MaxCut.coins clock).map (sampleHKMNTranslated M p reply c) =
      (Cited.hkmnLaw M (Cited.hkmnGridBits p) {w | reply w = true} clock
        (hkmnLatticeWord (d := p.dimension) 0)).map (translateHKMNWord p.mesh c) := by
  rw [← runHKMN_law M reply, PMF.map_comp]
  rfl

/-- The translation is injective on lattice words, so the A.9 mass of each accepted point
is exactly the mass of the translated output point. -/
theorem translateHKMNWord_apply {d : ℕ} {mesh : ℚ} (hm : mesh ≠ 0) (c : QPoint d)
    (law : PMF (List Bool))
    (hs : ∀ w ∈ law.support, ∃ z : Fin d → ℤ, w = hkmnLatticeWord z)
    (z : Fin d → ℤ) :
    (law.map (translateHKMNWord mesh c)) (some (fun i => c i + mesh * (z i : ℚ))) =
      law (hkmnLatticeWord z) := by
  classical
  rw [PMF.map_apply]
  rw [tsum_eq_single (hkmnLatticeWord z)]
  · simp [translateHKMNWord_lattice]
  · intro w hw
    by_cases hws : w ∈ law.support
    · obtain ⟨v, rfl⟩ := hs w hws
      rw [translateHKMNWord_lattice, ite_eq_right]
      intro h
      apply hw
      congr 1
      funext i
      have hi := congrFun (Option.some.inj h) i
      exact_mod_cast ((mul_right_inj' hm).mp (add_left_cancel hi)).symm
    · simp [(law.apply_eq_zero_iff w).2 hws]


/-- The pointwise A.9 bounds pass to the translated lattice, including the local origin. -/
theorem sampleHKMNTranslated_pointwise {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams)
    (hp : p.Valid) (reply : List Bool → Bool) (c : QPoint p.dimension) (clock : ℕ)
    (z : Fin p.dimension → ℤ) (lo hi : ENNReal)
    (hs : ∀ w ∈ (Cited.hkmnLaw M (Cited.hkmnGridBits p) {w | reply w = true} clock
      (hkmnLatticeWord (d := p.dimension) 0)).support,
      ∃ x : Fin p.dimension → ℤ, w = hkmnLatticeWord x)
    (h : let a := (Cited.hkmnLaw M (Cited.hkmnGridBits p) {w | reply w = true} clock
        (hkmnLatticeWord (d := p.dimension) 0)) (hkmnLatticeWord z)
      lo ≤ a ∧ a ≤ hi) :
    let b := (MaxCut.coins clock).map (sampleHKMNTranslated M p reply c)
      (some (fun i => c i + p.mesh * (z i : ℚ)))
    lo ≤ b ∧ b ≤ hi := by
  have hm : p.mesh ≠ 0 := by
    obtain ⟨hd, hr, _, _, hγ, _⟩ := hp
    unfold Cited.HKMNGridParams.mesh
    exact div_ne_zero (mul_ne_zero hr.ne' hγ.ne') (pow_ne_zero _ (by exact_mod_cast hd.ne'))
  dsimp only
  rw [sampleHKMNTranslated_law, translateHKMNWord_apply hm c _ hs]
  exact h


/-- Decode a rational in the canonical framed encoding used by the counting routine. -/
def decodeHKMNRat (word : List Bool) : Option ℚ :=
  let q : ℚ := (decodeIntBin (unframe word) : ℚ) / (ofBits (dropFrame word) : ℚ)
  if Encoding.encRat q = word then some q else none

@[simp] theorem decodeHKMNRat_encRat (q : ℚ) : decodeHKMNRat (Encoding.encRat q) = some q := by
  unfold decodeHKMNRat
  have he : Encoding.encRat q = frame (encIntBin q.num) ++ encNat q.den := rfl
  have hnum : decodeIntBin (unframe (Encoding.encRat q)) = q.num := by
    rw [he, unframe_frame_append, decodeIntBin_encIntBin]
  have hden : ofBits (dropFrame (Encoding.encRat q)) = q.den := by
    rw [he, dropFrame_frame_append]; exact ofBits_encNat q.den
  simp [hnum, hden, Rat.num_div_den]

/-- A bounded A.10 call. On timeout its canonical count is zero. -/
def countHKMN {k : ℕ} {State : Type} (M : Turing.MultiTapePTM k Bool State Unit)
    (p : Cited.HKMNGridParams) (reply : List Bool → Bool) (ζ β₀ : ℚ)
    (coins : List Bool) : Option ℚ :=
  decodeHKMNRat (runHKMN M reply (Cited.hkmnCountBits p ζ β₀) coins (Encoding.encRat 0))

/-- The accuracy bound on an encoded count transfers to the decoded count. -/
theorem countHKMN_failure_le {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams) (reply : List Bool → Bool)
    (ζ β₀ : ℚ) (clock : ℕ) (Good : ℚ → Prop) (err : ENNReal)
    (h : (Cited.hkmnLaw M (Cited.hkmnCountBits p ζ β₀) {w | reply w = true} clock
      (Encoding.encRat 0)).toOuterMeasure {w | ¬ ∃ q, w = Encoding.encRat q ∧ Good q} ≤ err) :
    ((MaxCut.coins clock).map (countHKMN M p reply ζ β₀)).toOuterMeasure
      {v | ¬ ∃ q, v = some q ∧ Good q} ≤ err := by
  have he : (MaxCut.coins clock).map (countHKMN M p reply ζ β₀) =
      ((MaxCut.coins clock).map (runHKMN M reply (Cited.hkmnCountBits p ζ β₀) ·
        (Encoding.encRat 0))).map decodeHKMNRat := by
    rw [PMF.map_comp]
    rfl
  rw [he, runHKMN_law, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.OuterMeasure.mono _ ?_).trans h
  intro w hw
  rintro ⟨q, rfl, hq⟩
  exact hw ⟨q, decodeHKMNRat_encRat q, hq⟩


/-- The A.69 caller rejects a counting timeout, leaving its global fallback branch intact. -/
def checkedCountHKMN {k : ℕ} {State : Type} (M : Turing.MultiTapePTM k Bool State Unit)
    (p : Cited.HKMNGridParams) (reply : List Bool → Bool) (ζ β₀ : ℚ)
    (coins : List Bool) : Option ℚ :=
  decodeHKMNRat (runHKMN M reply (Cited.hkmnCountBits p ζ β₀) coins [])

theorem checkedCountHKMN_failure_le {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (p : Cited.HKMNGridParams) (reply : List Bool → Bool)
    (ζ β₀ : ℚ) (clock : ℕ) (Good : ℚ → Prop) (h0 : ¬ Good 0) (err : ENNReal)
    (h : (Cited.hkmnLaw M (Cited.hkmnCountBits p ζ β₀) {w | reply w = true} clock
      (Encoding.encRat 0)).toOuterMeasure {w | ¬ ∃ q, w = Encoding.encRat q ∧ Good q} ≤ err) :
    ((MaxCut.coins clock).map (checkedCountHKMN M p reply ζ β₀)).toOuterMeasure
      {v | ¬ ∃ q, v = some q ∧ Good q} ≤ err := by
  have hcount := countHKMN_failure_le M p reply ζ β₀ clock Good err h
  rw [PMF.toOuterMeasure_map_apply] at hcount ⊢
  refine (MeasureTheory.OuterMeasure.mono _ ?_).trans hcount
  intro coins hbad hgood
  have hf : checkedCountHKMN M p reply ζ β₀ coins = countHKMN M p reply ζ β₀ coins ∨
      countHKMN M p reply ζ β₀ coins = some 0 := by
    unfold checkedCountHKMN countHKMN runHKMN
    dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr (decodeHKMNRat_encRat 0)
  rcases hgood with ⟨q, hq, hqgood⟩
  rcases hf with hsame | hzero
  · exact hbad ⟨q, hsame.trans hq, hqgood⟩
  · exact h0 ((Option.some.inj (hzero.symm.trans hq)) ▸ hqgood)

end ListDecoding
