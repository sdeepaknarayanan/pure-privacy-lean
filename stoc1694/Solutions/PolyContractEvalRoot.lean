import Solutions.KSTheorem81
import Solutions.PolyEvalRootCost
import Solutions.PolyEvalPublicPrecisionData

set_option autoImplicit false

/-! Dyadic radial, norm and Gaussian scale evaluators with the exact KST81 encodings. -/

namespace PurePrivacy1694.KST81

open KSA37 PolyEvalRoot PolyComputable PolyRational
open PolyElimination (vecCodec)

noncomputable section

private theorem rootEndpoints_dyadic (d k e : ℕ) (x : ℚ) :
    let z := rootInterval d (k + e) x ((2 : ℚ) ^ e)
    IsDyadic (z.1 : ℝ) ∧ IsDyadic (z.2 : ℝ) := by
  dsimp only
  unfold rootInterval
  generalize he : run d (k + e) x ((2 : ℚ) ^ e) = z
  rcases z with ⟨a, b⟩
  have hb : b = 2 ^ (k + e) := by
    simpa only [he] using run_snd d (k + e) x ((2 : ℚ) ^ e)
  change IsDyadic ((endpoints ((2 : ℚ) ^ e) a b).1 : ℝ) ∧
    IsDyadic ((endpoints ((2 : ℚ) ^ e) a b).2 : ℝ)
  refine ⟨⟨(a : ℤ), k, ?_⟩, ⟨(a : ℤ) + 1, k, ?_⟩⟩ <;>
    simp only [endpoints, hb, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one,
      Int.cast_natCast, Int.cast_add, Int.cast_one, pow_add] <;>
    field_simp <;>
    push_cast <;>
    ring

/-- The rational radial endpoint already lies on the required dyadic grid. -/
theorem ahatRat_dyadic (n q c : ℕ) : IsDyadic (ahatRat n q c : ℝ) := by
  simpa only [ahatRat, Nat.add_zero, pow_zero] using
    (rootEndpoints_dyadic n (3 * q) 0 (radialInput q c)).1

private theorem DnRat_dyadic (q : ℕ) (y : List ℚ) : IsDyadic (DnRat q y : ℝ) := by
  unfold DnRat sqrtRat sqrtInterval
  exact (rootEndpoints_dyadic 2 (3 * q) _ _).2

theorem shatRefRat_dyadic (n qG kRef : ℕ) (v : ℚ) :
    IsDyadic (shatRefRat n qG kRef v : ℝ) := by
  unfold shatRefRat shatRat sqrtRat sqrtInterval
  exact (rootEndpoints_dyadic 2 _ _ v).1

private theorem ratPoint_injective {n : ℕ} : Function.Injective (@ratPoint n) := by
  intro a b h
  funext i
  exact Rat.cast_injective (congrArg (fun v : Cited.E n => v i) h)

/-- The dyadic upper norm evaluator agrees with rational bisection on all encoded points. -/
def contractNorm {n : ℕ} (q : ℕ) (x : Cited.E n) : ℝ := by
  classical
  exact if h : ∃ y : Fin n → ℚ, ratPoint y = x then
    (DnRat q (List.ofFn h.choose) : ℝ) else normEval n q x

theorem contractNorm_rat {n : ℕ} (q : ℕ) (y : Fin n → ℚ) :
    contractNorm q (ratPoint y) = (DnRat q (List.ofFn y) : ℝ) := by
  classical
  have h : ∃ a : Fin n → ℚ, ratPoint a = ratPoint y := ⟨y, rfl⟩
  have he : h.choose = y := ratPoint_injective h.choose_spec
  simp only [contractNorm, dif_pos h, he]

/-- The exact two-sided norm field in `FiniteSpec`. -/
theorem contractNorm_spec {n : ℕ} (q : ℕ) :
    ∀ x : Cited.E n, ‖x‖ ≤ contractNorm q x ∧
      contractNorm q x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * q) := by
  classical
  intro x
  by_cases h : ∃ y : Fin n → ℚ, ratPoint y = x
  · obtain ⟨a, rfl⟩ := h
    rw [contractNorm_rat]
    exact DnRat_spec q a
  · rw [contractNorm, dif_neg h]
    exact normEval_spec n q x

theorem contractNorm_dyadic {n : ℕ} (q : ℕ) (x : Cited.E n) :
    IsDyadic (contractNorm q x) := by
  classical
  by_cases h : ∃ y : Fin n → ℚ, ratPoint y = x
  · obtain ⟨y, rfl⟩ := h
    rw [contractNorm_rat]
    exact DnRat_dyadic q (List.ofFn y)
  · rw [contractNorm, dif_neg h]
    exact ⟨⌈‖x‖ * (2 : ℝ) ^ (3 * q)⌉, 3 * q, rfl⟩

private theorem vecCodec_eq_encQVec {n : ℕ} (y : Fin n → ℚ) :
    vecCodec.encode (List.ofFn y) = encQVec y :=
  listEncode_eq_encList citedCodec (List.ofFn y)

/-- The radial map at a public precision supplied as a function of the unary dimension. -/
theorem poly_contractAhat (q : ℕ → ℕ) {Q : List Bool → List Bool} (hQ : PolyBit Q)
    (eQ : ∀ n, Q (unary n) = unary (q n)) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (c : Fin (KSFinite.gridSize (q n))),
      f (bitPair (unary n) (Codec.nat.encode c)) = Cited.encRat (ahatRat n (q n) c) := by
  obtain ⟨F, hF, eF⟩ := poly_ahatRat
  refine ⟨fun w => F (bitPair (bitFst w) (bitPair (Q (bitFst w)) (bitSnd w))),
    PolyBit.comp hF (PolyBit.pair PolyBit.fst
      (PolyBit.pair (PolyBit.comp hQ PolyBit.fst) PolyBit.snd)), ?_⟩
  intro n c
  simp only [bitFst_bitPair, bitSnd_bitPair, eQ]
  change F (bitPair (unary n) (bitPair (unary (q n)) (Codec.nat.encode (c : ℕ)))) =
    citedCodec.encode (ahatRat n (q n) c)
  simpa only [Codec.prod_encode, Codec.bits_encode, unary, List.length_replicate] using
    eF (unary n, unary (q n), (c : ℕ))

/-- The norm map at a public precision supplied as a function of the unary dimension. -/
theorem poly_contractNorm (q : ℕ → ℕ) {Q : List Bool → List Bool} (hQ : PolyBit Q)
    (eQ : ∀ n, Q (unary n) = unary (q n)) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (y : Fin n → ℚ),
      f (bitPair (unary n) (encQVec y)) = Cited.encRat (DnRat (q n) (List.ofFn y)) := by
  obtain ⟨F, hF, eF⟩ := poly_DnRat
  refine ⟨fun w => F (bitPair (Q (bitFst w)) (bitSnd w)),
    PolyBit.comp hF (PolyBit.pair (PolyBit.comp hQ PolyBit.fst) PolyBit.snd), ?_⟩
  intro n y
  simp only [bitFst_bitPair, bitSnd_bitPair, eQ, ← vecCodec_eq_encQVec]
  change F (bitPair (unary (q n)) ((Codec.list citedCodec).encode (List.ofFn y))) =
    citedCodec.encode (DnRat (q n) (List.ofFn y))
  have he := eF (unary (q n), List.ofFn y)
  change F (bitPair (unary (q n)) ((Codec.list citedCodec).encode (List.ofFn y))) =
    citedCodec.encode (DnRat (unary (q n)).length (List.ofFn y)) at he
  simpa only [unary, List.length_replicate] using he

variable {d γ ε : ℝ}

theorem contractVariance_pos (pub : A37Public d γ ε) {n : ℕ} (hn : 0 < n) :
    0 < PolyEval.publicVariance pub n := by
  have hs0 : 0 < pub.prm.σ := lt_of_lt_of_le Nat.zero_lt_one pub.prm.one_le_σ
  have hs : (0 : ℚ) < pub.prm.σ := by exact_mod_cast hs0
  have ha := pub.prm.α_pos
  unfold PolyEval.publicVariance
  positivity

/-- The Gaussian scale computed from size in unary and the two public precisions. -/
theorem poly_contractShat (pub : A37Public d γ ε) (q k : ℕ → ℕ) {Q K : List Bool → List Bool}
    (hQ : PolyBit Q) (hK : PolyBit K) (eQ : ∀ n, Q (unary n) = unary (q n))
    (eK : ∀ n, K (unary n) = unary (k n)) :
    ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n,
      f (unary n) = Cited.encRat (shatRefRat n (q n) (k n) (PolyEval.publicVariance pub n)) := by
  obtain ⟨F, hF, eF⟩ := poly_shatRefRat
  obtain ⟨V, hV, eV⟩ := PolyEval.poly_publicVariance pub
  refine ⟨fun w => F (bitPair w (bitPair (Q w) (bitPair (K w) (V w)))),
    PolyBit.comp hF (PolyBit.pair PolyBit.id (PolyBit.pair hQ (PolyBit.pair hK hV))), ?_⟩
  intro n
  have h := eV (unary n)
  change V (unary n) = citedCodec.encode (PolyEval.publicVariance pub (unary n).length) at h
  rw [show (unary n).length = n by simp [unary]] at h
  change F (bitPair (unary n) (bitPair (Q (unary n)) (bitPair (K (unary n)) (V (unary n))))) =
    citedCodec.encode (shatRefRat n (q n) (k n) (PolyEval.publicVariance pub n))
  rw [eQ n, eK n, h]
  simpa only [Codec.prod_encode, Codec.bits_encode, unary, List.length_replicate] using
    eF (unary n, unary (q n), unary (k n), PolyEval.publicVariance pub n)

end

end PurePrivacy1694.KST81
