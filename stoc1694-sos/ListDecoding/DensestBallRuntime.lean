module

public import ListDecoding.Cited
public import MaxCut.TM.ParamsCert
public import MaxCut.TM.PadSolve

/-!
# Bit composition of the cited DensestBall procedure

The precise implementation supplies the original canonical multiset word and an exact
coin prefix. The cited machine applies on that domain. Polynomial bounds on the dimension
and inverse failure probability are charged to the caller's encoding.
-/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 1000000

namespace ListDecoding

/-- Write the complete DensestBall coin or time budget in binary. -/
theorem densestBallBudget_polyTime {A : Type} {encA : A ↪ List Bool}
    (K D : ℕ) {request : A → Cited.DensestBallInput}
    (hword : ComputableInPolyTime (fun a => Cited.encDensestBallInput (request a)) encA encBits)
    (hd : ComputableInPolyTime (fun a => (request a).dimension) encA encNat)
    (hbeta : ComputableInPolyTime (fun a => (request a).beta) encA encRat) :
    ComputableInPolyTime (fun a => Cited.densestBallBudget K D (request a)) encA encNat := by
  have hsize := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.length_bits.comp hword)
  have hq := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hbeta
  have hceil (q : ℚ) : Rat.ceil q = if q.den = 1 then q.num else q.floor + 1 := by
    unfold Rat.ceil Rat.floor
    split <;> rfl
  have hceilRun : ComputableInPolyTime
      (fun a => Rat.ceil (1 / (request a).beta)) encA encIntBin := by
    simp only [hceil]
    exact ComputableInPolyTime.ite_decide
      ((ComputableInPolyTime.rat_den.comp hq).decide_eq' (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.rat_num.comp hq)
      (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.rat_floor.comp hq)
        (ComputableInPolyTime.const 1))
  have hinv := ComputableInPolyTime.intBin_toNat.comp hceilRun
  unfold Cited.densestBallBudget
  apply ComputableInPolyTime.binary_mul'
  · exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const K)
      (ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hsize hd)
          (ComputableInPolyTime.const 1)) (ComputableInPolyTime.const D))
  · exact ComputableInPolyTime.binary_pow'
      (ComputableInPolyTime.binary_add' hinv (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const D)

/-- The cited machine input includes exactly the tapes used by the law. -/
abbrev encDensestCoinInput (coins : Cited.DensestBallInput → ℕ) :
    Cited.DensestBallCoinInput coins ↪ List Bool :=
  (Function.Embedding.subtype _).trans (Encoding.encPair Cited.encDensestBallInput Encoding.encBits)

/-- Use the cited finite-bit machine on the prescribed coin length. The two numeric bounds
can be supplied by an input pad or by the particular stage's data-shape estimate. -/
theorem densestBallChoose_polyTime {A : Type} {encA : A ↪ List Bool}
    {K D : ℕ} {coins : Cited.DensestBallInput → ℕ}
    {choose : Cited.DensestBallInput × List Bool → List ℚ}
    (hchoose : ComputableInTimeAndSpace
      (fun p : Cited.DensestBallCoinInput coins => choose p.val)
      (encDensestCoinInput coins) (encList encRat)
      (fun p => Cited.densestBallBudget K D p.val.1)
      (fun p => Cited.densestBallBudget K D p.val.1))
    {request : A → Cited.DensestBallInput} {tape : A → List Bool}
    (hword : ComputableInPolyTime (fun a => Cited.encDensestBallInput (request a)) encA encBits)
    (htape : ComputableInPolyTime tape encA encBits)
    (hvalid : ∀ a, (request a).Valid)
    (hlength : ∀ a, (tape a).length = coins (request a))
    (hd : PolyBounded (fun a => (encA a).length) (fun a => (request a).dimension))
    (hbeta : PolyBounded (fun a => (encA a).length) (fun a => (Rat.ceil (1 / (request a).beta)).toNat)) :
    ComputableInPolyTime (fun a => choose (request a, tape a)) encA (encList encRat) := by
  let args (a : A) : Cited.DensestBallCoinInput coins :=
    ⟨(request a, tape a), hvalid a, hlength a⟩
  have hargs : ComputableInPolyTime args encA (encDensestCoinInput coins) :=
    (hword.prod htape).of_enc_eq fun _ => rfl
  obtain ⟨T, S, hT, hS, hargsO⟩ := hargs.exists_computableInO
  have hchooseO : ComputableInO
      (fun p : Cited.DensestBallCoinInput coins => choose p.val)
      (encDensestCoinInput coins) (encList encRat)
      (fun p => Cited.densestBallBudget K D p.val.1)
      (fun p => Cited.densestBallBudget K D p.val.1) :=
    .of_bounds hchoose 1 (fun _ => by simp) (fun _ => by simp) fun p => by
      obtain h := hchoose.length_le p
      omega
  have hbudget : PolyBounded (fun a => (encA a).length)
      (fun a => Cited.densestBallBudget K D (request a)) := by
    unfold Cited.densestBallBudget
    exact ((PolyBounded.const K).mul
      (((hword.polyBounded_length.add hd).add (PolyBounded.const 1)).pow D)).mul
      ((hbeta.add (PolyBounded.const 1)).pow D)
  exact (hchooseO.comp hargsO).computableInPolyTime (hT.add hbudget) (hS.add hbudget)

/-- Take the exact prescribed prefix out of a longer caller tape and replay the cited machine. -/
theorem densestBallChoosePrefix_polyTime {A : Type} {encA : A ↪ List Bool}
    {K D Kcoins Dcoins : ℕ}
    {choose : Cited.DensestBallInput × List Bool → List ℚ}
    (hchoose : ComputableInTimeAndSpace
      (fun p : Cited.DensestBallCoinInput (Cited.densestBallBudget Kcoins Dcoins) => choose p.val)
      (encDensestCoinInput (Cited.densestBallBudget Kcoins Dcoins)) (encList encRat)
      (fun p => Cited.densestBallBudget K D p.val.1)
      (fun p => Cited.densestBallBudget K D p.val.1))
    {request : A → Cited.DensestBallInput} {tape : A → List Bool}
    (hword : ComputableInPolyTime (fun a => Cited.encDensestBallInput (request a)) encA encBits)
    (htape : ComputableInPolyTime tape encA encBits)
    (hvalid : ∀ a, (request a).Valid)
    (hlength : ∀ a, Cited.densestBallBudget Kcoins Dcoins (request a) ≤ (tape a).length)
    (hd : ComputableInPolyTime (fun a => (request a).dimension) encA encUnary)
    (hbeta : ComputableInPolyTime (fun a => (request a).beta) encA encRat)
    (hβ : PolyBounded (fun a => (encA a).length) (fun a => (Rat.ceil (1 / (request a).beta)).toNat)) :
    ComputableInPolyTime
      (fun a => choose (request a, (tape a).take (Cited.densestBallBudget Kcoins Dcoins (request a))))
      encA (encList encRat) := by
  have hbudget := densestBallBudget_polyTime Kcoins Dcoins hword
    (ComputableInPolyTime.unary_to_binary.comp hd) hbeta
  have hbudgetU := ComputableInPolyTime.binary_to_unary_bounded hbudget
    (ComputableInPolyTime.length_bits.comp htape) hlength
  apply densestBallChoose_polyTime hchoose hword
    (ComputableInPolyTime.bitsTakeWithInput htape hbudgetU) hvalid
  · exact fun a => List.length_take_of_le (hlength a)
  · simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  · exact hβ

end ListDecoding
