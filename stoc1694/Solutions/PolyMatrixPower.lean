import Solutions.PolyMatrixPowerStep
import Solutions.PolyMatrixGrowth
import Solutions.PolyEliminationEncodingBounds

set_option autoImplicit false

/-!
# Uniform bit-time matrix powers

The exponent is encoded in unary. Each step consumes one bit of fuel and
multiplies the current matrix by the original matrix. The polynomial budget
bounds reduced entry sizes along the exact sequence of powers.
-/

namespace PurePrivacy1694.PolyMatrix

open Polynomial PolyComputable
open PolyElimination (Grid gridCodec vecCodec compileBounded inputEntrySize_le inputRows_le)
open PolyRational (citedCodec)

/-- Uniform exact rational multiplication with an explicit unary output width. -/
theorem poly_matrix_mul :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin k) ℚ),
        f ((gridCodec.prod (gridCodec.prod (Codec.list Codec.bool))).encode
          (encodeRect A, encodeRect B, List.replicate k true)) =
          gridCodec.encode (encodeRect (A * B)) := by
  obtain ⟨f, hf, he⟩ := poly_runtimeMul
  refine ⟨f, hf, fun A B => ?_⟩
  rw [he]
  exact congrArg gridCodec.encode (runtimeMul_encode A B)

private def cellBudget {R : Type} [Semiring R] (L : R) : R :=
  3 + 4 * ((L + L * L * L + L) * L + 1)

private def rowBudget {R : Type} [Semiring R] (L : R) : R :=
  1 + L * (2 * cellBudget L + 2)

private def gridBudget {R : Type} [Semiring R] (L : R) : R :=
  1 + L * (2 * rowBudget L + 2)

private def powerBudget {R : Type} [Semiring R] (L : R) : R :=
  10 * L + 4 + gridBudget L

private theorem eval_powerBudget (L : ℕ) :
    (powerBudget (X : Polynomial ℕ)).eval L = powerBudget L := by
  simp [powerBudget, gridBudget, rowBudget, cellBudget]

private theorem matrixLength_le {n L : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hN : n ≤ L)
    (hm : ∀ i j, (citedCodec.encode (M i j)).length ≤ cellBudget L) :
    (gridCodec.encode (encodeRect M)).length ≤ gridBudget L := by
  have hrow : ∀ row ∈ encodeRect M, (vecCodec.encode row).length ≤ rowBudget L := by
    intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    have hi : ∀ v ∈ List.ofFn (M i), (citedCodec.encode v).length ≤ cellBudget L := by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact hm i j
    have h := list_codec_enc_upper citedCodec (List.ofFn (M i)) (cellBudget L) hi
    simp only [List.length_ofFn] at h
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) 1)
  have h := list_codec_enc_upper vecCodec (encodeRect M) (rowBudget L) hrow
  simp only [encodeRect, List.length_ofFn] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) 1)

private theorem powerLength_le {n L : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ)
    (hN : n ≤ L) (hk : k ≤ L) (hM : ∀ i j, Elim.ratHeight (M i j) ≤ L) :
    (gridCodec.encode (encodeRect (M ^ k))).length ≤ gridBudget L := by
  apply matrixLength_le _ hN
  intro i j
  have h₁ := ratHeight_matrix_pow_le M L k hM i j
  have h₂ : (L + L * n * n + n) * k + 1 ≤ (L + L * L * L + L) * L + 1 := by
    gcongr
  have h₃ := (Elim.ratSize_le_two_ratHeight ((M ^ k) i j)).trans
    (Nat.mul_le_mul_left 2 (h₁.trans h₂))
  rw [PolyRational.citedCodec_length]
  unfold cellBudget Elim.ratSize at *
  omega

/-- Uniform polynomial bit-time powering on matrices of every dimension.
The input is the row-major rational matrix and a unary list of length k.
The result is the exact encoding of its kth power. -/
theorem poly_matrix_pow :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ),
        f (powerInputCodec.encode (encodeRect M, List.replicate k true)) =
          gridCodec.encode (encodeRect (M ^ k)) := by
  obtain ⟨prep, hprep, eprep⟩ := poly_powerStart
  obtain ⟨loop, hloop, eloop⟩ :=
    compileBounded poly_powerStep X (powerBudget (X : Polynomial ℕ))
  refine ⟨fun w => bitSnd (bitSnd (loop (prep w))),
    PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd (hloop.comp hprep)), ?_⟩
  intro n M k
  let input := powerStart (encodeRect M, List.replicate k true)
  let L := (powerStateCodec.encode input).length
  have hin : input = (encodeRect M, List.replicate k true, encodeRect (M ^ 0)) := by
    simpa only [Function.iterate_zero_apply, Nat.sub_zero, Nat.zero_min] using
      powerStep_encode M k 0
  have hmatrix : (gridCodec.encode (encodeRect M)).length ≤ L := by
    dsimp only [L]
    rw [hin]
    simp only [powerStateCodec, Codec.prod_encode_length]
    omega
  have hN : n ≤ L := by
    have hh : 2 * n + 1 ≤ (gridCodec.encode (encodeRect M)).length := inputRows_le M
    omega
  have hk : k ≤ L := by
    have hh := Codec.list_encode_length Codec.bool (List.replicate k true)
    simp only [List.length_replicate] at hh
    dsimp only [L]
    rw [hin]
    simp only [powerStateCodec, Codec.prod_encode_length]
    omega
  have hM (i j : Fin n) : Elim.ratHeight (M i j) ≤ L :=
    (Elim.ratHeight_le_ratSize _).trans ((inputEntrySize_le M i j).trans hmatrix)
  have hlen (j : ℕ) (_ : j ≤ (X : Polynomial ℕ).eval (powerStateCodec.encode input).length) :
      (powerStateCodec.encode (powerStep^[j] input)).length ≤
        (powerBudget (X : Polynomial ℕ)).eval (powerStateCodec.encode input).length := by
    have hl := powerLength_le M (min j k) hN ((min_le_right _ _).trans hk) hM
    have hf := list_codec_enc_upper Codec.bool (List.replicate (k-j) true) 1 (by
      intro x hx
      rfl)
    simp only [List.length_replicate] at hf
    change (powerStateCodec.encode
      (powerStep^[j] (powerStart (encodeRect M, List.replicate k true)))).length ≤ _
    rw [powerStep_encode, eval_powerBudget]
    change (powerStateCodec.encode (encodeRect M, List.replicate (k-j) true,
      encodeRect (M ^ min j k))).length ≤ powerBudget L
    rw [powerBudget]
    simp only [powerStateCodec, Codec.prod_encode_length]
    omega
  change bitSnd (bitSnd (loop (prep
    (powerInputCodec.encode (encodeRect M, List.replicate k true))))) = _
  rw [eprep, eloop input hlen, eval_X, powerStep_encode]
  have hmin : min (powerStateCodec.encode input).length k = k := min_eq_right hk
  rw [hmin]
  simp [powerStateCodec]

end PurePrivacy1694.PolyMatrix
