module

public import MaxCut.Enclosure
public import MaxCut.DyadicCat
public import Solutions.SBMPartialCited

@[expose] public section

/-!
# The random sign map

With `k = s²` coordinates, the sign map is `Zₗᵢⱼ = ±1/s` (rational), from a uniform sign array
`ξ : Fin k → Fin n → Fin n → Bool` read off `k n²` coins (`signsOf`, `coins_map_signsOf`). Its
sketch is the normalized sign sketch of the cited RIP statement (`sketch_signZ`), so the cited
rank-`r` property `RankRIP r δ ξ` gives the property `RIP` used by the recovery lemma at every rank
`R` with `min R n ≤ r` (`rip_of_rankRIP`).
-/

set_option autoImplicit false

open PurePrivacy1694 PurePrivacy1694.SBMPartial.Cited

namespace MaxCut

variable {n : ℕ}

/-- `Zₗᵢⱼ = ±1/s`. -/
def signZ (s : ℕ) (ξ : Fin (s ^ 2) → Fin n → Fin n → Bool) : Fin (s ^ 2) → Fin n → Fin n → ℚ :=
  fun l i j ↦ (if ξ l i j then 1 else -1) / s

theorem sketch_signZ {s : ℕ} (ξ : Fin (s ^ 2) → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) (l : Fin (s ^ 2)) :
    sketch (Zr (signZ s ξ)) X l = KSMain.signSketch ξ X l := by
  simp only [sketch, PiLp.toLp_apply, frob, Zr, signZ, KSMain.signSketch, KSMain.sign]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : Real.sqrt ((s ^ 2 : ℕ) : ℝ) = s := by
    push_cast; exact Real.sqrt_sq (Nat.cast_nonneg s)
  rw [hs]
  split_ifs <;> push_cast <;> ring

theorem norm_sketch_sq_eq {s : ℕ} (ξ : Fin (s ^ 2) → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖sketch (Zr (signZ s ξ)) X‖ ^ 2 = ∑ l, KSMain.signSketch ξ X l ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sketch_signZ]

/-- **The cited RIP gives the RIP of the sketch.** -/
theorem rip_of_rankRIP {s : ℕ} {ξ : Fin (s ^ 2) → Fin n → Fin n → Bool} {r R : ℕ} {δ : ℝ}
    (hR : min R n ≤ r) (h : RankRIP r δ ξ) : RIP (Zr (signZ s ξ)) R δ := by
  intro X hX hrank
  have hn : X.rank ≤ n := by
    have := Matrix.rank_le_width X
    simpa using this
  obtain ⟨h1, h2⟩ := h X hX ((le_min hrank hn).trans hR)
  rw [norm_sketch_sq_eq]
  simp only [frob]
  have e : ∑ i, ∑ j, X i j * X i j = ∑ i, ∑ j, X i j ^ 2 := by simp [sq]
  rw [e]
  exact ⟨h1, h2⟩

/-! ### Signs from coins -/

/-- The index of the coin of the sign `(l, i, j)`. -/
def signIdx (m n : ℕ) : Fin m × Fin n × Fin n ≃ Fin (m * (n * n)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The sign array read from `m n²` coins. -/
def signsOf (m n : ℕ) (l : List Bool) : Fin m → Fin n → Fin n → Bool :=
  fun a i j ↦ readBits (signIdx m n) l (a, i, j)

/-- Currying, as an equivalence. -/
def curry3 (m n : ℕ) : (Fin m × Fin n × Fin n → Bool) ≃ (Fin m → Fin n → Fin n → Bool) where
  toFun f a i j := f (a, i, j)
  invFun g p := g p.1 p.2.1 p.2.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem coins_map_signsOf (m n : ℕ) :
    (coins (m * (n * n))).map (signsOf m n) =
      Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → Fin n → Bool) := by
  have h : signsOf m n = curry3 m n ∘ readBits (signIdx m n) := rfl
  rw [h, ← PMF.map_comp, coins_map_readBits, map_uniform_equiv']

end MaxCut
