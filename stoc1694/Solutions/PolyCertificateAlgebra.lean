import Solutions.PolyCertificateFormula
import Solutions.PolyCertificateGridOps
import Solutions.PolyCertificateMatrixOps

set_option autoImplicit false

/-!
# Polynomial bit-time certificate arithmetic

The truncated Bethe–Hessian and walk matrices have already been prepared.
This module computes the pivot power, the two matrix products, and the
floored rank-one quotient using exact rational arithmetic.
-/

namespace PurePrivacy1694.PolyCertificate

open PolyComputable
open PolyRational (citedCodec poly_rat_add poly_rat_sub poly_rat_mul poly_rat_div poly_rat_le)
open PolyElimination (Grid gridCodec vecCodec)
open PolyMatrix (encodeRect)
open scoped BigOperators

private abbrev matrixPairCodec := gridCodec.prod gridCodec

private def diagQ (i j : ℕ) : ℚ := if i = j then 1 else 0

private theorem diagQ_pc :
    PolyComputable (Codec.nat.prod Codec.nat) citedCodec (fun x => diagQ x.1 x.2) := by
  refine (cond nat_eq_pc (const (1 : ℚ)) (const 0)).congr ?_
  intro x
  by_cases h : x.1 = x.2 <;> simp [diagQ, h]

private def uEntry (K : ℚ) (x : Bool × ℕ × ℕ × ℚ) : ℚ :=
  diagQ x.2.1 x.2.2.1 + (1 / K) * x.2.2.2

private def runtimeU (K : ℚ) (H : Grid) : Grid := gridMap (uEntry K) false H

private theorem runtimeU_pc (K : ℚ) : PolyComputable gridCodec gridCodec (runtimeU K) := by
  let elem := Codec.bool.prod (Codec.nat.prod (Codec.nat.prod citedCodec))
  have row : PolyComputable elem Codec.nat (fun x => x.2.1) := fst.comp snd
  have col : PolyComputable elem Codec.nat (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have value : PolyComputable elem citedCodec (fun x => x.2.2.2) := snd.comp (snd.comp snd)
  have shift := diagQ_pc.comp (row.pair col)
  have scaled := poly_rat_mul.comp ((const (1 / K)).pair value)
  exact (poly_gridMap (poly_rat_add.comp (shift.pair scaled))).comp ((const false).pair id)

private theorem runtimeU_encode {n : ℕ} (t K : ℚ) (A D : Matrix (Fin n) (Fin n) ℚ) :
    runtimeU K (encodeRect (certH t A D)) = encodeRect (certUFormula t K A D) := by
  have hm := gridMap_ofFn (uEntry K) false (fun (i j : Fin n) => certH t A D i j)
  change gridMap (uEntry K) false (encodeRect (certH t A D)) = _ at hm
  rw [runtimeU, hm]
  unfold encodeRect
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [uEntry, diagQ, Fin.val_inj, certUFormula, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]

private theorem natCast_pc : PolyComputable Codec.nat citedCodec (fun n : ℕ => (n : ℚ)) := by
  have h : PolyComputable Codec.nat PolyRational.codec (fun n : ℕ => (false, n, 0)) :=
    (const false).pair (id.pair (const 0))
  refine (PolyRational.poly_value.comp h).congr ?_
  intro n
  change (n : ℚ) / 1 = n
  exact div_one _

private theorem maxRat_pc :
    PolyComputable (citedCodec.prod citedCodec) citedCodec (fun x => max x.1 x.2) := by
  refine (cond poly_rat_le snd fst).congr ?_
  intro x
  by_cases h : x.1 ≤ x.2
  · simp [h]
  · have h' : x.2 ≤ x.1 := le_of_not_ge h
    simp [h, max_eq_left h']

private def runtimeDenWithScale (c : ℚ) (H N : Grid) : ℚ :=
  max ((H.length : ℚ) * c) (runtimeGridTotal N)

private def runtimeDen (k : ℕ) (K : ℚ) (H N : Grid) : ℚ :=
  runtimeDenWithScale (K / (2 * (k : ℚ))) H N

private theorem runtimeDenWithScale_pc (c : ℚ) :
    PolyComputable matrixPairCodec citedCodec (fun x => runtimeDenWithScale c x.1 x.2) := by
  obtain ⟨gLength, hLength, eLength⟩ := (list_length (cα := vecCodec))
  obtain ⟨gCast, hCast, eCast⟩ := natCast_pc
  obtain ⟨gMul, hMul, eMul⟩ := poly_rat_mul
  obtain ⟨gTotal, hTotal, eTotal⟩ := poly_runtimeGridTotal
  obtain ⟨gMax, hMax, eMax⟩ := maxRat_pc
  refine ⟨fun w => gMax (bitPair
    (gMul (bitPair (gCast (gLength (bitFst w))) (citedCodec.encode c)))
    (gTotal (bitSnd w))), ?_, ?_⟩
  · exact PolyBit.comp hMax (PolyBit.pair
      (PolyBit.comp hMul (PolyBit.pair
        (PolyBit.comp hCast (PolyBit.comp hLength PolyBit.fst))
        (PolyBit.const (citedCodec.encode c))))
      (PolyBit.comp hTotal PolyBit.snd))
  · intro x
    unfold runtimeDenWithScale
    simp only [matrixPairCodec, Codec.prod_encode, bitFst_bitPair, bitSnd_bitPair]
    rw [eLength, eCast, eTotal]
    have em := eMul ((x.1.length : ℚ), c)
    have ex := eMax (((x.1.length : ℚ) * c), runtimeGridTotal x.2)
    simp only [Codec.prod_encode] at em ex
    rw [em, ex]

private theorem runtimeDen_pc (k : ℕ) (K : ℚ) :
    PolyComputable matrixPairCodec citedCodec (fun x => runtimeDen k K x.1 x.2) :=
  runtimeDenWithScale_pc (K / (2 * (k : ℚ)))

private theorem runtimeDen_encode {n : ℕ} (k : ℕ) (K : ℚ) (H N : Matrix (Fin n) (Fin n) ℚ) :
    runtimeDen k K (encodeRect H) (encodeRect N) =
      max ((n : ℚ) * K / (2 * (k : ℚ))) (∑ i, ∑ j, N i j) := by
  rw [runtimeDen, runtimeDenWithScale, runtimeGridTotal_encode]
  simp only [encodeRect, List.length_ofFn, mul_div_assoc]

private abbrev FinishArgument := List ℚ × ℚ

private abbrev finishArgCodec := vecCodec.prod citedCodec

private abbrev finishEntryCodec :=
  finishArgCodec.prod (Codec.nat.prod (Codec.nat.prod citedCodec))

private def finishEntry (s : ℚ) (x : FinishArgument × ℕ × ℕ × ℚ) : ℚ :=
  x.2.2.2 - ((x.1.1[x.2.1]?).getD 0 * (x.1.1[x.2.2.1]?).getD 0 / x.1.2)
    - s * diagQ x.2.1 x.2.2.1

private def runtimeFinish (s : ℚ) (ctx : FinishArgument) (base : Grid) : Grid :=
  gridMap (finishEntry s) ctx base

private theorem finishEntry_pc (s : ℚ) :
    PolyComputable finishEntryCodec citedCodec (finishEntry s) := by
  have v : PolyComputable finishEntryCodec vecCodec (fun x => x.1.1) := fst.comp fst
  have μ : PolyComputable finishEntryCodec citedCodec (fun x => x.1.2) := snd.comp fst
  have row : PolyComputable finishEntryCodec Codec.nat (fun x => x.2.1) := fst.comp snd
  have col : PolyComputable finishEntryCodec Codec.nat (fun x => x.2.2.1) :=
    fst.comp (snd.comp snd)
  have b : PolyComputable finishEntryCodec citedCodec (fun x => x.2.2.2) :=
    snd.comp (snd.comp snd)
  have vi := (list_getD (0 : ℚ)).comp (v.pair row)
  have vj := (list_getD (0 : ℚ)).comp (v.pair col)
  have mult := poly_rat_mul.comp (vi.pair vj)
  have rank := poly_rat_div.comp (mult.pair μ)
  have diag := poly_rat_mul.comp ((const s).pair (diagQ_pc.comp (row.pair col)))
  exact poly_rat_sub.comp ((poly_rat_sub.comp (b.pair rank)).pair diag)

private theorem runtimeFinish_pc (s : ℚ) :
    PolyComputable (finishArgCodec.prod gridCodec) gridCodec
      (fun x => runtimeFinish s x.1 x.2) :=
  poly_gridMap (finishEntry_pc s)

private theorem getD_ofFn {n : ℕ} (v : Fin n → ℚ) (i : Fin n) :
    ((List.ofFn v)[i.val]?).getD 0 = v i := by
  have h : i.val < (List.ofFn v).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getElem?_eq_getElem h, Option.getD_some, List.getElem_ofFn]

private theorem runtimeFinish_encode {n : ℕ} (s μ : ℚ) (v : Fin n → ℚ)
    (base : Matrix (Fin n) (Fin n) ℚ) :
    runtimeFinish s (List.ofFn v, μ) (encodeRect base) =
      encodeRect (base - (show Matrix (Fin n) (Fin n) ℚ from fun i j => v i * v j / μ) - s • 1) := by
  have hm := gridMap_ofFn (finishEntry s) (List.ofFn v, μ) (fun (i j : Fin n) => base i j)
  change gridMap (finishEntry s) (List.ofFn v, μ) (encodeRect base) = _ at hm
  rw [runtimeFinish, hm]
  unfold encodeRect
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [finishEntry, getD_ofFn, diagQ, Fin.val_inj, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rfl

/-- Exact calculation from the prepared Bethe–Hessian and walk grids. -/
def runtimeCertMatrix (k : ℕ) (K s : ℚ) (H W : Grid) : Grid :=
  let P := runtimePowerConst k (runtimeU K H)
  let WH := runtimeMatMulSq W H
  let F := runtimeMatMulSq WH P
  let N := runtimeMatMulSq (runtimeMatMulSq (runtimeTranspose P) H) P
  runtimeFinish s (runtimeRowSums F, runtimeDen k K H N) (runtimeMatMulSq WH W)

set_option maxHeartbeats 1800000 in
/-- The complete certificate calculation on prepared matrices takes
polynomial bit time for the fixed public parameters. -/
theorem poly_runtimeCertMatrix (k : ℕ) (K s : ℚ) :
    PolyComputable (gridCodec.prod gridCodec) gridCodec
      (fun x => runtimeCertMatrix k K s x.1 x.2) := by
  have H : PolyComputable matrixPairCodec gridCodec (fun x => x.1) := fst
  have W : PolyComputable matrixPairCodec gridCodec (fun x => x.2) := snd
  have P := (poly_runtimePowerConst k).comp ((runtimeU_pc K).comp H)
  have WH := poly_runtimeMatMulSq.comp (W.pair H)
  have F := poly_runtimeMatMulSq.comp (WH.pair P)
  have N := poly_runtimeMatMulSq.comp
    ((poly_runtimeMatMulSq.comp ((poly_runtimeTranspose.comp P).pair H)).pair P)
  have v := poly_runtimeRowSums.comp F
  have μ := (runtimeDen_pc k K).comp (H.pair N)
  have base := poly_runtimeMatMulSq.comp (WH.pair W)
  exact (runtimeFinish_pc s).comp ((v.pair μ).pair base)

/-- At exact square matrix inputs, the runtime computation returns the
encoding of the rational certificate formula. -/
theorem runtimeCertMatrix_encode {n : ℕ} (k : ℕ) (t K s : ℚ)
    (A D W : Matrix (Fin n) (Fin n) ℚ) :
    runtimeCertMatrix k K s (encodeRect (certH t A D)) (encodeRect W) =
      encodeRect (certFormula k t K s A D W) := by
  simp only [runtimeCertMatrix, runtimeU_encode, runtimePowerConst_encode,
    runtimeMatMulSq_encode, runtimeTranspose_encode, runtimeRowSums_encode,
    runtimeDen_encode, runtimeFinish_encode]
  rfl

end PurePrivacy1694.PolyCertificate
