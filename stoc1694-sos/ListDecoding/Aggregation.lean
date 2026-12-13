module

public import ListDecoding.Cited
public import MaxCut.Coins
public import CslibFrontier.Probability.PMF.Map

/-!
# Rational DensestBall-and-prune

Algorithm 11.44 (`alg:aggregation`) as used in Algorithm 11.46. The radius supplied by
the caller is the rational upper approximation from the numerical implementation.
Each call takes the prescribed firstBits of its fresh tape. The pruning comparisons are
over rationals and use squared distance.
-/

@[expose] public section

open scoped ENNReal

namespace ListDecoding

/-- Data-independent parameters for the aggregation stage. -/
structure AggregationParameters where
  dimension : ℕ
  candidatesPerBlock : ℕ
  radius : ℚ
  bound : ℚ
  ε : ℚ
  β : ℚ

/-- The rational zero of the dimension expected by the caller. -/
def zeroPoint (dimension : ℕ) : List ℚ :=
  List.replicate dimension 0

/-- The number of DensestBall rounds when the radius does not trigger the constant branch. -/
def AggregationParameters.rounds (p : AggregationParameters) : ℕ :=
  2 * p.candidatesPerBlock

/-- The private call sees the candidates in the unit ball as a multiset. -/
def AggregationParameters.densestInput (p : AggregationParameters)
    (candidates : Output) : Cited.DensestBallInput where
  dimension := p.dimension
  radius := p.radius / p.bound
  epsilon := p.ε / (4 * (p.candidatesPerBlock : ℚ) ^ 2)
  beta := p.β / (2 * (p.candidatesPerBlock : ℚ))
  points := (candidates.map (List.map (· / p.bound)) : Multiset (List ℚ))

/-- The two coordinate lists are interpreted in order. Valid candidates have equal length. -/
def rationalSqDistance (x y : List ℚ) : ℚ :=
  (x.zipWith (fun a b => (a - b) ^ 2) y).sum

/-- Prune with the rational radius used for the `γ/2` DensestBall call. -/
def AggregationParameters.prune (p : AggregationParameters) (center : List ℚ)
    (candidates : Output) : Output :=
  candidates.filter fun y =>
    decide (((1 + 1 / 2000 : ℚ) * p.radius) ^ 2 < rationalSqDistance y center)

/-- Call the cited procedure with the required prefix and return the rescaled center.
The zero branch handles malformed input or output encodings. -/
def AggregationParameters.call
    (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ)
    (candidates : Output) (tape : List Bool) : List ℚ :=
  let a := p.densestInput candidates
  let budget := coins a
  if budget ≤ tape.length then
    let center := choose (a, tape.take budget)
    if center.length = p.dimension then center.map (p.bound * ·) else zeroPoint p.dimension
  else
    zeroPoint p.dimension

theorem AggregationParameters.call_length
    (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ)
    (candidates : Output) (tape : List Bool) :
    (p.call choose coins candidates tape).length = p.dimension := by
  simp only [AggregationParameters.call]
  split
  · split <;> simp_all [zeroPoint]
  · simp [zeroPoint]

/-- One round per supplied tape. The candidate multiset can shrink at each round. -/
def AggregationParameters.pruneAndRepeat
    (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ) : Output → List (List Bool) → Output
  | _, [] => []
  | candidates, tape :: rest =>
    let center := p.call choose coins candidates tape
    center :: p.pruneAndRepeat choose coins (p.prune center candidates) rest

theorem AggregationParameters.pruneAndRepeat_length
    (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ)
    (candidates : Output) (tapes : List (List Bool)) :
    (p.pruneAndRepeat choose coins candidates tapes).length = tapes.length := by
  induction tapes generalizing candidates with
  | nil => rfl
  | cons tape rest ih => simp [AggregationParameters.pruneAndRepeat, ih]

theorem AggregationParameters.pruneAndRepeat_dimension
    (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ)
    (candidates : Output) (tapes : List (List Bool)) :
    ∀ center ∈ p.pruneAndRepeat choose coins candidates tapes, center.length = p.dimension := by
  induction tapes generalizing candidates with
  | nil => simp [AggregationParameters.pruneAndRepeat]
  | cons tape rest ih =>
    intro center hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact p.call_length choose coins candidates tape
    · exact ih _ _ hm

/-- The finite aggregation stage. The caller supplies independently sampled tape blocks. -/
def AggregationParameters.aggregate
    (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ)
    (candidates : Output) (tapes : List (List Bool)) : Output :=
  if p.bound ≤ p.radius then [zeroPoint p.dimension]
  else p.pruneAndRepeat choose coins candidates (tapes.take p.rounds)

theorem AggregationParameters.aggregate_outputSize
    (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ)
    (candidates : Output) (tapes : List (List Bool)) (hS : 0 < p.candidatesPerBlock) :
    OutputSize p.dimension p.rounds (p.aggregate choose coins candidates tapes) := by
  unfold AggregationParameters.aggregate OutputSize
  split
  · constructor
    · simp only [List.length_singleton, Nat.cast_one]
      exact_mod_cast (show 1 ≤ p.rounds by unfold AggregationParameters.rounds; omega)
    · simp [zeroPoint]
  · constructor
    · rw [p.pruneAndRepeat_length]
      exact_mod_cast List.length_take_le p.rounds tapes
    · exact p.pruneAndRepeat_dimension choose coins candidates _

/-- For a fixed center, the recordwise filter distributes over concatenation. -/
theorem AggregationParameters.prune_append (p : AggregationParameters)
    (center : List ℚ) (candidates other : Output) :
    p.prune center (candidates ++ other) = p.prune center candidates ++ p.prune center other := by
  simp [AggregationParameters.prune]

/-- Algorithm 11.46 pads each block to `⌈80/α⌉` candidates. -/
def aggregationSlots (α : ℚ) : ℕ :=
  ⌈80 / α⌉₊

theorem aggregationSlots_pos {α : ℚ} (hα : 0 < α) : 0 < aggregationSlots α := by
  unfold aggregationSlots
  exact Nat.ceil_pos.2 (div_pos (by norm_num) hα)

theorem twice_aggregationSlots_le {α : ℚ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    (↑(2 * aggregationSlots α) : ℚ) ≤ 162 / α := by
  have h₁ : (1 : ℚ) ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa using hα₁)
  have hslots : (aggregationSlots α : ℚ) < 80 / α + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by norm_num) hα.le)
  have hsum : (80 : ℚ) / α + 1 / α = 81 / α := by rw [← add_div]; norm_num
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hcap : (aggregationSlots α : ℚ) ≤ 81 / α :=
    hslots.le.trans (by rw [← hsum]; linarith)
  calc
    2 * (aggregationSlots α : ℚ) ≤ 2 * (81 / α) := by gcongr
    _ = 162 / α := by rw [← mul_div_assoc]; norm_num

/-- Unused tail bits of a padded fair tape can be discarded. -/
theorem fairCoins_take (m more : ℕ) :
    (MaxCut.coins (m + more)).map (List.take m) = MaxCut.coins m := by
  classical
  rw [MaxCut.coins_add, PMF.map_bind]
  have h (firstBits : List Bool) (hp : firstBits ∈ (MaxCut.coins m).support) :
      ((MaxCut.coins more).map (fun rest => firstBits ++ rest)).map (List.take m) =
        PMF.pure firstBits := by
    rw [PMF.map_comp]
    have hlen := MaxCut.mem_support_coins.mp hp
    have heq : (fun rest : List Bool => (firstBits ++ rest).take m) = fun _ => firstBits := by
      funext rest
      simp [← hlen]
    rw [show List.take m ∘ (fun rest : List Bool => firstBits ++ rest) = Function.const _ firstBits
      from heq]
    exact PMF.map_const _ _
  calc
    _ = (MaxCut.coins m).bind PMF.pure := by
      ext tape
      simp only [PMF.bind_apply]
      apply tsum_congr
      intro firstBits
      by_cases hp : firstBits ∈ (MaxCut.coins m).support
      · rw [h firstBits hp]
      · have hzero : MaxCut.coins m firstBits = 0 := by
          simpa [PMF.mem_support_iff] using hp
        simp [hzero]
    _ = _ := PMF.bind_pure _

/-- Changing only the multiset leaves the public inputs fixed. -/
def withDensestPoints (a : Cited.DensestBallInput) (points : Multiset (List ℚ)) :
    Cited.DensestBallInput :=
  { a with points := points }

theorem withDensestPoints_valid_of_subset {a : Cited.DensestBallInput}
    {points : Multiset (List ℚ)} (ha : a.Valid) (h : ∀ p ∈ points, p ∈ a.points) :
    (withDensestPoints a points).Valid := by
  rcases ha with ⟨hd, hr₀, hr₁, hε₀, hε₁, hβ₀, hβ₁, hpoint⟩
  exact ⟨hd, hr₀, hr₁, hε₀, hε₁, hβ₀, hβ₁, fun p hp => hpoint p (h p hp)⟩

/-- Follow a chain of insertions or deletions with fixed public parameters. -/
theorem densestBallLaw_add_points
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ)
    (hprivate : ∀ ε : ℚ, Cslib.Privacy.DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε)
      (Cited.densestBallLaw choose coins) (ε : ℝ) 0)
    (a : Cited.DensestBallInput) (extra : Multiset (List ℚ))
    (hb : (withDensestPoints a (a.points + extra)).Valid)
    (center : List ℚ) :
    let b := withDensestPoints a (a.points + extra)
    let P := Cited.densestBallLaw choose coins
    let factor := ENNReal.ofReal (Real.exp a.epsilon) ^ extra.card
    P a center ≤ factor * P b center ∧ P b center ≤ factor * P a center := by
  induction extra using Multiset.induction_on with
  | empty => simp [withDensestPoints]
  | cons point extra ih =>
    let P := Cited.densestBallLaw choose coins
    let s := ENNReal.ofReal (Real.exp a.epsilon)
    let mid := withDensestPoints a (a.points + extra)
    let dst := withDensestPoints a (a.points + point ::ₘ extra)
    have hm : mid.Valid := by
      apply withDensestPoints_valid_of_subset (a := dst) hb
      intro p hp
      change p ∈ a.points + point ::ₘ extra
      rw [Multiset.add_cons]
      exact Multiset.mem_cons_of_mem hp
    obtain ⟨hf, hr⟩ := ih hm
    have hp : dst.points = point ::ₘ mid.points := Multiset.add_cons _ _ _
    have hstep : Cited.DensestBallNeighbor mid dst :=
      ⟨hm, hb, rfl, rfl, rfl, rfl, point, Or.inr hp⟩
    have hback : Cited.DensestBallNeighbor dst mid :=
      ⟨hb, hm, rfl, rfl, rfl, rfl, point, Or.inl hp⟩
    have hpriv := Cslib.Privacy.DifferentiallyPrivate.iff_apply_le.mp (hprivate a.epsilon)
    have hmd : P mid center ≤ s * P dst center := hpriv ⟨hstep, rfl⟩ center
    have hdm : P dst center ≤ s * P mid center := hpriv ⟨hback, rfl⟩ center
    change P a center ≤ s ^ (point ::ₘ extra).card * P dst center ∧
      P dst center ≤ s ^ (point ::ₘ extra).card * P a center
    rw [Multiset.card_cons, pow_succ]
    constructor
    · calc
        P a center ≤ s ^ extra.card * P mid center := hf
        _ ≤ s ^ extra.card * (s * P dst center) := by gcongr
        _ = (s ^ extra.card * s) * P dst center := (mul_assoc _ _ _).symm
    · calc
        P dst center ≤ s * P mid center := hdm
        _ ≤ s * (s ^ extra.card * P a center) := by gcongr
        _ = (s ^ extra.card * s) * P a center := by rw [← mul_assoc, mul_comm s _]


/-- Law of one rational aggregation call, with no dependence on unused padding coins. -/
noncomputable def AggregationParameters.roundLaw
    (p : AggregationParameters) (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ) (candidates : Output) : PMF (List ℚ) :=
  (Cited.densestBallLaw choose budget (p.densestInput candidates)).map
    (List.map (p.bound * ·))

/-- Run the aggregation rounds with independent tapes, feeding each released center into exact
pruning before the next call. -/
noncomputable def AggregationParameters.roundsLaw
    (p : AggregationParameters) (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ) : ℕ → Output → PMF Output
  | 0, _ => PMF.pure []
  | n + 1, candidates =>
    (p.roundLaw choose budget candidates).bind fun center =>
      (p.roundsLaw choose budget n (p.prune center candidates)).map (List.cons center)

private theorem densestInput_append (p : AggregationParameters) (xs ys : Output) :
    p.densestInput (xs ++ ys) = withDensestPoints (p.densestInput xs)
      ((p.densestInput xs).points + (p.densestInput ys).points) := by
  simp [AggregationParameters.densestInput, withDensestPoints, List.map_append]

/-- Changing at most S candidates costs at most 2S elementary multiset edits per round. -/
theorem AggregationParameters.roundLaw_common
    (p : AggregationParameters) (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ)
    (hprivate : ∀ ε : ℚ, Cslib.Privacy.DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε)
      (Cited.densestBallLaw choose budget) (ε : ℝ) 0)
    (common xs ys : Output) (hx : (p.densestInput (common ++ xs)).Valid)
    (hy : (p.densestInput (common ++ ys)).Valid) (hnx : xs.length ≤ p.candidatesPerBlock)
    (hny : ys.length ≤ p.candidatesPerBlock) (c : List ℚ) :
    p.roundLaw choose budget (common ++ xs) c ≤
      ENNReal.ofReal (Real.exp ((p.ε : ℝ) / (2 * p.candidatesPerBlock))) *
        p.roundLaw choose budget (common ++ ys) c := by
  let a := p.densestInput common
  let P := Cited.densestBallLaw choose budget
  let s := ENNReal.ofReal (Real.exp a.epsilon)
  have hleft := densestInput_append p common xs
  have hright := densestInput_append p common ys
  have hcard (Z : Output) : (p.densestInput Z).points.card = Z.length := by
    simp [AggregationParameters.densestInput]
  have hpair (u : List ℚ) :
      P (p.densestInput (common ++ xs)) u ≤
        s ^ (xs.length + ys.length) * P (p.densestInput (common ++ ys)) u := by
    obtain ⟨_, hx'⟩ := densestBallLaw_add_points choose budget hprivate a
      (p.densestInput xs).points (hleft ▸ hx) u
    obtain ⟨hy', _⟩ := densestBallLaw_add_points choose budget hprivate a
      (p.densestInput ys).points (hright ▸ hy) u
    rw [← hleft, hcard] at hx'
    rw [← hright, hcard] at hy'
    calc
      _ ≤ s ^ xs.length * P a u := hx'
      _ ≤ s ^ xs.length * (s ^ ys.length * P (p.densestInput (common ++ ys)) u) := by gcongr
      _ = _ := by rw [pow_add, mul_assoc]
  have hε : 0 < a.epsilon := by
    have heps := hx.2.2.2.1
    change 0 < p.ε / (4 * (p.candidatesPerBlock : ℚ) ^ 2) at heps ⊢
    exact heps
  have hS : 0 < p.candidatesPerBlock := by
    by_contra! hn
    have he : p.candidatesPerBlock = 0 := by omega
    simp [a, AggregationParameters.densestInput, he] at hε
  have hfactor :
      s ^ (xs.length + ys.length) ≤
        ENNReal.ofReal (Real.exp ((p.ε : ℝ) / (2 * p.candidatesPerBlock))) := by
    have hS' : 0 < (p.candidatesPerBlock : ℝ) := by exact_mod_cast hS
    have he : 0 < (a.epsilon : ℝ) := by exact_mod_cast hε
    have hn : ((xs.length + ys.length : ℕ) : ℝ) ≤ 2 * p.candidatesPerBlock := by
      exact_mod_cast (show xs.length + ys.length ≤ 2 * p.candidatesPerBlock by omega)
    have hratio : (2 * (p.candidatesPerBlock : ℝ)) * a.epsilon =
        (p.ε : ℝ) / (2 * p.candidatesPerBlock) := by
      change 2 * (p.candidatesPerBlock : ℝ) *
        ((p.ε / (4 * (p.candidatesPerBlock : ℚ) ^ 2) : ℚ) : ℝ) = _
      push_cast
      field_simp
      ring
    rw [show s = ENNReal.ofReal (Real.exp (a.epsilon : ℝ)) from rfl,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hn he.le).trans_eq hratio))
  dsimp only [AggregationParameters.roundLaw]
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro u
  dsimp only
  split
  · exact (hpair u).trans (by gcongr)
  · simp


private theorem map_apply_le_mul {A B : Type} {P Q : PMF A} {s : ENNReal}
    (h : ∀ a, P a ≤ s * Q a) (f : A → B) (b : B) :
    (P.map f) b ≤ s * (Q.map f) b := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  dsimp only
  split
  · exact h a
  · simp

private theorem bind_apply_le_mul {A B : Type} {P Q : PMF A} {F G : A → PMF B} {s t : ENNReal}
    (hP : ∀ a, P a ≤ s * Q a) (hF : ∀ a b, F a b ≤ t * G a b) (b : B) :
    (P.bind F) b ≤ (s * t) * (Q.bind G) b := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro a
  calc
    P a * F a b ≤ (s * Q a) * (t * G a b) := by gcongr <;> first | exact hP a | exact hF a b
    _ = _ := by ac_rfl

private theorem prune_densestInput_valid (p : AggregationParameters)
    {Y : Output} (hY : (p.densestInput Y).Valid) (center : List ℚ) :
    (p.densestInput (p.prune center Y)).Valid := by
  apply withDensestPoints_valid_of_subset (a := p.densestInput Y) hY
  intro z hz
  change z ∈ (List.map (List.map (· / p.bound)) (p.prune center Y) : Multiset (List ℚ)) at hz
  rw [Multiset.mem_coe] at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  exact Multiset.mem_coe.mpr (List.mem_map_of_mem (List.mem_filter.mp hw).1)

/-- Conditional pruning preserves the same common-list representation. Composition at
each released center charges the round budget once. -/
theorem AggregationParameters.roundsLaw_common
    (p : AggregationParameters) (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ)
    (hprivate : ∀ ε : ℚ, Cslib.Privacy.DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε)
      (Cited.densestBallLaw choose budget) (ε : ℝ) 0)
    (rounds : ℕ) (common xs ys : Output)
    (hx : (p.densestInput (common ++ xs)).Valid)
    (hy : (p.densestInput (common ++ ys)).Valid)
    (hnx : xs.length ≤ p.candidatesPerBlock) (hny : ys.length ≤ p.candidatesPerBlock)
    (out : Output) :
    let s := ENNReal.ofReal (Real.exp ((p.ε : ℝ) / (2 * p.candidatesPerBlock)))
    p.roundsLaw choose budget rounds (common ++ xs) out ≤
      s ^ rounds * p.roundsLaw choose budget rounds (common ++ ys) out := by
  let s := ENNReal.ofReal (Real.exp ((p.ε : ℝ) / (2 * p.candidatesPerBlock)))
  change _ ≤ s ^ rounds * _
  induction rounds generalizing common xs ys out with
  | zero => simp only [AggregationParameters.roundsLaw, pow_zero, one_mul, le_refl]
  | succ rounds ih =>
    have hround := p.roundLaw_common choose budget hprivate common xs ys hx hy hnx hny
    change ∀ a, p.roundLaw choose budget (common ++ xs) a ≤
      s * p.roundLaw choose budget (common ++ ys) a at hround
    simp only [roundsLaw, pow_succ']
    apply bind_apply_le_mul hround
    intro c b
    apply map_apply_le_mul _ (List.cons c)
    intro w
    have hx' := prune_densestInput_valid p hx c
    have hy' := prune_densestInput_valid p hy c
    simp only [p.prune_append] at hx' hy' ⊢
    have hxs := (List.length_filter_le _ _ : (p.prune c xs).length ≤ xs.length)
    have hys := (List.length_filter_le _ _ : (p.prune c ys).length ≤ ys.length)
    exact ih _ _ _ hx' hy' (hxs.trans hnx) (hys.trans hny) w


/-- The actual padded invocation has the same law as the specified exact prefix. -/
theorem AggregationParameters.call_law
    (p : AggregationParameters) (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ) (Y : Output) (width : ℕ)
    (hwidth : budget (p.densestInput Y) ≤ width)
    (hdim : ∀ bits : List Bool, bits.length = budget (p.densestInput Y) →
      (choose (p.densestInput Y, bits)).length = p.dimension) :
    (MaxCut.coins width).map (p.call choose budget Y) = p.roundLaw choose budget Y := by
  let input := p.densestInput Y
  let F := fun bits : List Bool => (choose (input, bits)).map (p.bound * ·)
  change (MaxCut.coins width).map (p.call choose budget Y) =
    (Cited.densestBallLaw choose budget input).map (List.map (p.bound * ·))
  calc
    _ = (MaxCut.coins width).map (F ∘ List.take (budget input)) := by
      apply Cslib.Probability.PMF.map_congr_on_support
      intro bits hb
      have hlen := MaxCut.mem_support_coins.mp hb
      have hdim' := hdim (bits.take (budget input)) (by simp [input, hlen, hwidth])
      simp [AggregationParameters.call, F, input, hlen, hwidth, hdim']
    _ = (MaxCut.coins (budget input)).map F := by
      rw [← PMF.map_comp]
      congr 1
      obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le hwidth
      exact fairCoins_take _ _
    _ = _ := by
      simp [MaxCut.coins, Cited.densestBallLaw, PMF.map_comp, Function.comp_def, F]

/-- Independent equal-width fair tapes for the successive DensestBall calls. -/
noncomputable def aggregationTapes (width : ℕ) : ℕ → PMF (List (List Bool))
  | 0 => PMF.pure []
  | n + 1 => (MaxCut.coins width).bind fun bits => (aggregationTapes width n).map (List.cons bits)

/-- The law of independent padded tapes implements adaptive candidate pruning. -/
theorem AggregationParameters.pruneAndRepeat_law
    (p : AggregationParameters) (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ) (Y : Output) (rounds width : ℕ)
    (hwidth : ∀ Z : Output, Z.Sublist Y → budget (p.densestInput Z) ≤ width)
    (hdim : ∀ Z : Output, Z.Sublist Y → ∀ bits : List Bool,
      bits.length = budget (p.densestInput Z) → (choose (p.densestInput Z, bits)).length = p.dimension) :
    (aggregationTapes width rounds).map (p.pruneAndRepeat choose budget Y) =
      p.roundsLaw choose budget rounds Y := by
  induction rounds generalizing Y with
  | zero => simp [aggregationTapes, pruneAndRepeat, roundsLaw]
  | succ rounds ih =>
    rw [aggregationTapes, PMF.map_bind, roundsLaw, ← p.call_law _ _ _ _
      (hwidth Y (List.Sublist.refl _)) (hdim Y (List.Sublist.refl _)), PMF.bind_map]
    congr 1
    funext bits
    rw [PMF.map_comp]
    let c := p.call choose budget Y bits
    have hsubset : (p.prune c Y).Sublist Y := List.filter_sublist
    have htail := ih (p.prune c Y)
      (fun Z hz => hwidth Z (hz.trans hsubset))
      (fun Z hz => hdim Z (hz.trans hsubset))
    change _ = ((p.roundsLaw choose budget rounds (p.prune c Y)).map (List.cons c))
    rw [← htail, PMF.map_comp]
    rfl

end ListDecoding
