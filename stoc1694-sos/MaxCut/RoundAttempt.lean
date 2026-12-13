module

public import MaxCut.RoundCut

@[expose] public section

/-!
# One executed rounding attempt

`roundAttempt` reads `t` coins for a depth `h < 2^t`, then a tape of `2·2^t` blocks of `q` coins
(of which the first `2h` drive `h` conditioning steps), then `n` blocks for the vertices.

`ex_roundAttempt_deficit`: from a table valid in degree `2 + 2·2^t`, the expected deficit
`OPT - c_G(x)` of the attempt is at most
`OPT + 2m 2^{-q} - (1/2^t) ∑_{h < 2^t} expAfter h (ecut ∘ mean) (ofTab T₀) + 2^t e m`,
`e = (4 + n²) 2^{-q}` (`ex_runRound_le`, `sum_cutLaw_mul_cutSize`, `ecut_muT_ge`).
-/

set_option autoImplicit false

open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

open Classical

variable {n : ℕ}

/-! ### Tapes -/

theorem toBlocks_append (q : ℕ) : ∀ (L : ℕ) (r r' : List Bool), r.length = L * q →
    toBlocks q L (r ++ r') = toBlocks q L r
  | 0, _, _, _ => rfl
  | L + 1, r, r', hr => by
    simp only [toBlocks]
    have hq : q ≤ r.length := by rw [hr]; nlinarith
    rw [List.take_append_of_le_length hq, List.drop_append_of_le_length hq,
      toBlocks_append q L (r.drop q) r' (by rw [List.length_drop, hr]; ring_nf; omega)]

theorem tapeLaw_map_take (q : ℕ) : ∀ (k L : ℕ), k ≤ L → (tapeLaw q L).map (List.take k) = tapeLaw q k
  | 0, L, _ => by
    rw [show (List.take 0 : List (BitBlock q) → List (BitBlock q)) = Function.const _ [] from
      funext fun l ↦ List.take_zero, PMF.map_const]; rfl
  | k + 1, 0, h => absurd h (by omega)
  | k + 1, L + 1, h => by
    rw [tapeLaw, tapeLaw, PMF.map_bind]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [PMF.map_comp, ← tapeLaw_map_take q k L (by omega), PMF.map_comp]
    rfl

/-- Validity along a run. -/
theorem valid_runRound (hn : 0 < n) (q : ℕ) (pw : Fin n → ℚ) {d : ℕ} :
    ∀ (h : ℕ) (T : Tab n) (tape : List (BitBlock q)), tape.length = 2 * h →
      Valid (ofTab T) (d + 2 * h) → Valid (ofTab (runRound hn q pw T tape)) d
  | 0, T, tape, hl, hT => by
    have : tape = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simpa [runRound] using hT
  | h + 1, T, bs :: bc :: rest, hl, hT => by
    simp only [runRound]
    refine valid_runRound hn q pw h _ rest (by simp at hl; omega) ?_
    have := valid_condTab hT (by omega) (catDraw hn q pw bs)
      (signDraw q (probTab T (catDraw hn q pw bs) true) bc)
    rwa [show d + 2 * (h + 1) - 2 = d + 2 * h by omega] at this
  | h + 1, T, [], hl, _ => absurd hl (by simp)
  | h + 1, T, [_], hl, _ => absurd hl (by simp; omega)

/-! ### The deficit of the vertex rounding -/

theorem cutSize_le_opt (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : cutSize G x ≤ opt G :=
  Finset.le_sup (f := cutSize G) (Finset.mem_univ x)

theorem opt_le_numEdges (G : SimpleGraph (Fin n)) : opt G ≤ numEdges G := by
  refine Finset.sup_le fun x _ ↦ ?_
  unfold cutSize numEdges
  exact Finset.card_filter_le _ _

/-- The clamped deficit of a final table. -/
noncomputable def defT (G : SimpleGraph (Fin n)) (q : ℕ) (T : Tab n) : ℝ :=
  min (numEdges G) (max 0 ((opt G : ℝ) - ecut G (muT q T)))

theorem defT_nonneg (G : SimpleGraph (Fin n)) (q : ℕ) (T : Tab n) : 0 ≤ defT G q T :=
  le_min (Nat.cast_nonneg _) (le_max_left _ _)

theorem defT_le (G : SimpleGraph (Fin n)) (q : ℕ) (T : Tab n) : defT G q T ≤ numEdges G :=
  min_le_left _ _

theorem ex_cutLaw_deficit (G : SimpleGraph (Fin n)) (q : ℕ) {T : Tab n} {d : ℕ}
    (hT : Valid (ofTab T) d) (hd : 2 ≤ d) :
    ex (cutLaw q T) (fun x ↦ ((opt G - cutSize G x : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (defT G q T) := by
  have hv := fun i ↦ vtxProb_mem hT hd i
  have hE := sum_cutLaw_mul_cutSize G q T hv
  set P := cutLaw q T
  have hsum1 : ∑ x, (P x).toReal = 1 := mass_sum P
  have hlo : ∑ x, (P x).toReal * (cutSize G x : ℝ) ≤ opt G := by
    calc ∑ x, (P x).toReal * (cutSize G x : ℝ) ≤ ∑ x, (P x).toReal * (opt G : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast cutSize_le_opt G x) ENNReal.toReal_nonneg
      _ = opt G := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hge : 0 ≤ ∑ x, (P x).toReal * (cutSize G x : ℝ) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hdef : defT G q T = (opt G : ℝ) - ecut G (muT q T) := by
    have hm : (opt G : ℝ) ≤ numEdges G := by exact_mod_cast opt_le_numEdges G
    unfold defT
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  rw [hdef, ← hE, ex_fintype]
  have hterm : ∀ x, P x * ((opt G - cutSize G x : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((P x).toReal * ((opt G : ℝ) - cutSize G x)) := by
    intro x
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ← Nat.cast_sub (cutSize_le_opt G x), ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
  · intro x _
    exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (by exact_mod_cast cutSize_le_opt G x))

/-! ### Reading the attempt's coins -/

/-- `n` blocks of `q` coins. -/
def vblocks (n q : ℕ) (l : List Bool) : Fin n → BitBlock q :=
  fun i j ↦ readBits finProdFinEquiv l (i, j)

/-- Currying of pairs. -/
def curry2 (n q : ℕ) : (Fin n × Fin q → Bool) ≃ (Fin n → BitBlock q) where
  toFun f i j := f (i, j)
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem coins_map_vblocks (n q : ℕ) :
    (coins (n * q)).map (vblocks n q) =
      Cslib.Probability.PMF.uniformOfFintype (Fin n → BitBlock q) := by
  have h : vblocks n q = curry2 n q ∘ readBits finProdFinEquiv := rfl
  rw [h, ← PMF.map_comp, coins_map_readBits, map_uniform_equiv']

/-- The depth read from `t` coins. -/
def depthOf (t : ℕ) (l : List Bool) : ℕ := (blockEquivFin t (blockOf t l)).val

theorem ex_coins_depth (t : ℕ) (g : ℕ → ℝ≥0∞) :
    ex (coins t) (g ∘ depthOf t) = ∑ h : Fin (2 ^ t), ((2 : ℝ≥0∞) ^ t)⁻¹ * g h := by
  rw [← ex_map]
  have h1 : (coins t).map (depthOf t) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map (fun x ↦ x.val) := by
    rw [← blockEquivFin_uniform, ← coins_map_blockOf, PMF.map_comp, PMF.map_comp]; rfl
  rw [h1, ex_map, ex_fintype]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

/-- One executed rounding attempt. -/
noncomputable def roundAttempt (hn : 0 < n) (q t : ℕ) (pw : Fin n → ℚ) (T₀ : Tab n)
    (l : List Bool) : Fin n → Bool :=
  cutDraw q
    (runRound hn q pw T₀ ((toBlocks q (2 * 2 ^ t) (l.drop t)).take (2 * depthOf t l)))
    (vblocks n q ((l.drop t).drop (2 * 2 ^ t * q)))

/-- The number of coins of one attempt. -/
def attemptCoins (n q t : ℕ) : ℕ := t + (2 * 2 ^ t * q + n * q)

theorem roundAttempt_append (hn : 0 < n) (q t : ℕ) (pw : Fin n → ℚ) (T₀ : Tab n)
    {r₁ r₂ r₃ : List Bool} (h₁ : r₁.length = t) (h₂ : r₂.length = 2 * 2 ^ t * q) :
    roundAttempt hn q t pw T₀ (r₁ ++ (r₂ ++ r₃)) =
      cutDraw q (runRound hn q pw T₀ ((toBlocks q (2 * 2 ^ t) r₂).take (2 * depthOf t r₁)))
        (vblocks n q r₃) := by
  have hd : depthOf t (r₁ ++ (r₂ ++ r₃)) = depthOf t r₁ := by
    unfold depthOf blockOf
    congr 2
    funext i
    rw [List.getD_append _ _ _ _ (by rw [h₁]; exact i.isLt)]
  unfold roundAttempt
  rw [hd, List.drop_left' h₁, toBlocks_append q _ _ _ h₂, List.drop_left' h₂]

theorem length_toBlocks (q : ℕ) : ∀ (L : ℕ) (r : List Bool), (toBlocks q L r).length = L
  | 0, _ => rfl
  | L + 1, r => by simp [toBlocks, length_toBlocks q L]

/-- **One attempt, in expectation.** -/
theorem ex_roundAttempt_deficit (hn : 0 < n) (q t : ℕ) (pw : Fin n → ℚ) (hpw : ∀ j, 0 ≤ pw j)
    (hpw1 : ∑ j, pw j = 1) (G : SimpleGraph (Fin n)) (T₀ : Tab n)
    (hT₀ : Valid (ofTab T₀) (2 + 2 * 2 ^ t)) :
    ex (coins (attemptCoins n q t))
        (fun l ↦ ((opt G - cutSize G (roundAttempt hn q t pw T₀ l) : ℕ) : ℝ≥0∞)) ≤
      ∑ h : Fin (2 ^ t), ((2 : ℝ≥0∞) ^ t)⁻¹ *
        (ENNReal.ofReal (expAfterT (fun j ↦ (pw j : ℝ)) h (defT G q) T₀) +
          h * (ENNReal.ofReal ((4 + n * n) * (2 ^ q : ℝ)⁻¹) * ENNReal.ofReal (numEdges G))) := by
  set L := 2 * 2 ^ t
  set D : List Bool → ℝ≥0∞ := fun l ↦ ((opt G - cutSize G (roundAttempt hn q t pw T₀ l) : ℕ) : ℝ≥0∞)
  set g : ℕ → ℝ≥0∞ := fun h ↦ ENNReal.ofReal (expAfterT (fun j ↦ (pw j : ℝ)) h (defT G q) T₀) +
    h * (ENNReal.ofReal ((4 + n * n) * (2 ^ q : ℝ)⁻¹) * ENNReal.ofReal (numEdges G))
  -- the attempt, for a fixed depth
  set R : ℕ → List Bool → Tab n := fun h r₂ ↦ runRound hn q pw T₀ ((toBlocks q L r₂).take (2 * h))
  have hvalid : ∀ h < 2 ^ t, ∀ r₂ : List Bool, Valid (ofTab (R h r₂)) 2 := by
    intro h hh r₂
    refine valid_runRound hn q pw (d := 2) h T₀ _ ?_ (hT₀.mono (by omega))
    rw [List.length_take, length_toBlocks]; omega
  have hinner : ∀ h < 2 ^ t, ∀ r₂ : List Bool,
      ex (coins (n * q)) (fun r₃ ↦ ((opt G - cutSize G (cutDraw q (R h r₂) (vblocks n q r₃)) : ℕ) :
        ℝ≥0∞)) = ENNReal.ofReal (defT G q (R h r₂)) := by
    intro h hh r₂
    have e : (fun r₃ ↦ ((opt G - cutSize G (cutDraw q (R h r₂) (vblocks n q r₃)) : ℕ) : ℝ≥0∞)) =
        (fun x ↦ ((opt G - cutSize G x : ℕ) : ℝ≥0∞)) ∘ cutDraw q (R h r₂) ∘ vblocks n q := rfl
    rw [e, ← ex_map, ← PMF.map_comp, coins_map_vblocks]
    exact ex_cutLaw_deficit G q (hvalid h hh r₂) le_rfl
  have hmiddle : ∀ h < 2 ^ t, ex (coins (L * q)) (fun r₂ ↦ ENNReal.ofReal (defT G q (R h r₂))) ≤ g h := by
    intro h hh
    have e : (fun r₂ ↦ ENNReal.ofReal (defT G q (R h r₂))) =
        ((fun T' ↦ ENNReal.ofReal (defT G q T')) ∘ runRound hn q pw T₀) ∘ List.take (2 * h) ∘
          toBlocks q L := rfl
    rw [e, ← ex_map, ← PMF.map_comp, coins_map_toBlocks, tapeLaw_map_take q _ _ (by omega)]
    exact ex_runRound_le pw hn q hpw hpw1 (defT_nonneg G q) (defT_le G q) h T₀
      (hT₀.mono (by omega))
  -- split the coins
  have hsplit : coins (attemptCoins n q t) =
      (coins t).bind fun r₁ ↦ (coins (L * q)).bind fun r₂ ↦
        (coins (n * q)).map fun r₃ ↦ r₁ ++ (r₂ ++ r₃) := by
    rw [attemptCoins, coins_add, show 2 * 2 ^ t * q = L * q from rfl]
    refine congrArg _ (funext fun r₁ ↦ ?_)
    rw [coins_add, PMF.map_bind]
    refine congrArg _ (funext fun r₂ ↦ ?_)
    rw [PMF.map_comp]
    rfl
  rw [hsplit, ex_bind]
  calc ex (coins t) (fun r₁ ↦ ex ((coins (L * q)).bind fun r₂ ↦
          (coins (n * q)).map fun r₃ ↦ r₁ ++ (r₂ ++ r₃)) D)
      ≤ ex (coins t) (g ∘ depthOf t) := by
        refine ex_mono_on _ fun r₁ hr₁ ↦ ?_
        rw [mem_support_coins] at hr₁
        have hh : depthOf t r₁ < 2 ^ t := (blockEquivFin t (blockOf t r₁)).isLt
        rw [ex_bind]
        calc ex (coins (L * q)) (fun r₂ ↦ ex ((coins (n * q)).map fun r₃ ↦ r₁ ++ (r₂ ++ r₃)) D)
            = ex (coins (L * q)) (fun r₂ ↦ ENNReal.ofReal (defT G q (R (depthOf t r₁) r₂))) := by
              refine le_antisymm (ex_mono_on _ fun r₂ hr₂ ↦ ?_) (ex_mono_on _ fun r₂ hr₂ ↦ ?_) <;>
              · rw [mem_support_coins] at hr₂
                rw [ex_map, ← hinner _ hh r₂]
                refine le_of_eq (congrArg _ (funext fun r₃ ↦ ?_))
                simp only [Function.comp, D, R]
                rw [roundAttempt_append hn q t pw T₀ hr₁ hr₂]
                <;> rfl
          _ ≤ g (depthOf t r₁) := hmiddle _ hh
    _ = _ := by rw [ex_coins_depth]

end MaxCut
