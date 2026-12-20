module

public import ListDecoding.FiniteStages
public import ListDecoding.ProjectionRuntime
public import MaxCut.TM.Problems
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Composition of the precise finite stages

The projection is packed as rational columns. This interface preserves the handling of
an ill-shaped sketch or failed projection, the exact tape split, and the successful
post-projection call. Polynomiality composes the two remaining stage certificates.
-/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 1000000

namespace ListDecoding

/-- Pack the numerical frame as its columns in their original order. -/
def projectionColumns {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℚ) : Output :=
  List.ofFn fun j => List.ofFn fun i => U i j

/-- Read a column encoding at the two fixed dimensions of the stage. -/
def projectionOfColumns (d q : ℕ) (columns : Output) : Matrix (Fin d) (Fin q) ℚ :=
  fun i j => (columns.getD j.val []).getD i.val 0

@[simp] theorem projectionOfColumns_projectionColumns {d q : ℕ}
    (U : Matrix (Fin d) (Fin q) ℚ) :
    projectionOfColumns d q (projectionColumns U) = U := by
  ext i j
  unfold projectionOfColumns projectionColumns
  rw [MaxCut.TM.getD_ofFn_val, MaxCut.TM.getD_ofFn_val]

/-- Guard projection's dependent sketch shape and expose its output as raw rational columns. -/
def finiteProjectionColumns {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (c : FiniteStageParameters) (d : ℕ)
    (X : Output) (tape : List Bool) : Option Output :=
  if hscore : c.score.dimension = c.signsSide ^ 2 then
    (finiteProjection sample count solve c d X tape hscore).map projectionColumns
  else none

/-- Read the projected frame at the original dimension and chosen rank. -/
def finiteAfterProjectionColumns (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ) (c : FiniteStageParameters) (d T : ℕ)
    (beta : ℚ) (X columns : Output) (tape : List Bool) : Output :=
  finiteAfterProjection solve choose densestCoins c
    (projectionOfColumns d (min c.rank d) columns) T beta X tape

/-- The packed projection and post-projection stages compose to the original function. -/
theorem finiteStages_eq_columns {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ) (c : FiniteStageParameters) (d T : ℕ)
    (beta : ℚ) (X : Output) (tape : List Bool) :
    finiteStages sample count solve choose densestCoins c d T beta X tape =
      (finiteProjectionColumns sample count solve c d X (tape.take (projectionDrawBudget c d))).elim
        [zeroPoint d] (fun columns =>
          finiteAfterProjectionColumns solve choose densestCoins c d T beta X columns
            (tape.drop (projectionDrawBudget c d))) := by
  unfold finiteStages finiteProjectionColumns
  split
  · rename_i hscore
    dsimp only
    cases finiteProjection sample count solve c d X (tape.take (projectionDrawBudget c d)) hscore
    · rfl
    · simp [finiteAfterProjectionColumns]
  · rfl

private theorem take_min_length {A : Type} (xs : List A) (width : ℕ) :
    xs.take (min xs.length width) = xs.take width := by
  by_cases h : width ≤ xs.length
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), List.take_of_length_le le_rfl,
      List.take_of_length_le (by omega)]

private theorem drop_min_length {A : Type} (xs : List A) (width : ℕ) :
    xs.drop (min xs.length width) = xs.drop width := by
  by_cases h : width ≤ xs.length
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), List.drop_of_length_le le_rfl,
      List.drop_of_length_le (by omega)]

/-- Split and run the precise stages using a binary projection budget and a joint certificate
for each stage. Saturating the internal tape offset only affects portions beyond the end. -/
theorem finiteStages_polyTime {ks kc : ℕ} {S C A : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ)
    {encA : A ↪ List Bool} {c : A → FiniteStageParameters}
    {d T : A → ℕ} {beta : A → ℚ} {X : A → Output} {tape : A → List Bool}
    (hd : ComputableInPolyTime d encA encUnary)
    (htape : ComputableInPolyTime tape encA encBits)
    (hbudget : ComputableInPolyTime (fun a => projectionDrawBudget (c a) (d a)) encA encNat)
    (hproject : ComputableInPolyTime (fun p : A × List Bool =>
      finiteProjectionColumns sample count solve (c p.1) (d p.1) (X p.1) p.2)
      (encPair encA encBits) (encOption encOutput))
    (hfinish : ComputableInPolyTime (fun p : (A × Output) × List Bool =>
      finiteAfterProjectionColumns solve choose densestCoins
        (c p.1.1) (d p.1.1) (T p.1.1) (beta p.1.1) (X p.1.1) p.1.2 p.2)
      (encPair (encPair encA encOutput) encBits) encOutput) :
    ComputableInPolyTime (fun a =>
      finiteStages sample count solve choose densestCoins (c a) (d a) (T a) (beta a) (X a) (tape a))
      encA encOutput := by
  have hwidth := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.length_bits.comp htape) hbudget
  have htake : ComputableInPolyTime (fun a => (tape a).take (projectionDrawBudget (c a) (d a)))
      encA encBits :=
    (ComputableInPolyTime.bitsTakeWithInput htape hwidth).of_enc_eq
      (fun a => congrArg encBits (take_min_length (tape a) (projectionDrawBudget (c a) (d a))).symm)
  have hdrop : ComputableInPolyTime (fun a => (tape a).drop (projectionDrawBudget (c a) (d a)))
      encA encBits :=
    (ComputableInPolyTime.bitsDropWithInput htape hwidth).of_enc_eq
      (fun a => congrArg encBits (drop_min_length (tape a) (projectionDrawBudget (c a) (d a))).symm)
  have hzero : ComputableInPolyTime (fun a => [zeroPoint (d a)]) encA encOutput :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.replicate hd
      (ComputableInPolyTime.const (encOut := encRat) 0)) (ComputableInPolyTime.const [])
  simp only [finiteStages_eq_columns]
  exact (hproject.comp (ComputableInPolyTime.id'.prod htake)).optionElimWithInput hzero
    (hfinish.comp (ComputableInPolyTime.id'.prod
      (hdrop.comp (ComputableInPolyTime.fst encA encOutput))))

end ListDecoding
