module

public import ListDecoding.RawCertificateRuntime

/-! Exact expansion of the solver's selection-system constraints. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM SoS.Solver

set_option maxHeartbeats 2000000

namespace ListDecoding.RawCertificate

@[fun_prop] theorem mul_polyTime' {A : Type} {encA : A ↪ List Bool}
    {n : A → ℕ} {p q : A → RawPoly}
    (hn : ComputableInPolyTime n encA encUnary) (hp : ComputableInPolyTime p encA encRP)
    (hq : ComputableInPolyTime q encA encRP) :
    ComputableInPolyTime (fun x => mul (n x) (p x) (q x)) encA encRP :=
  mul_polyTime hn hp hq

@[fun_prop] theorem powTwo_polyTime {A : Type} {encA : A ↪ List Bool}
    {n : A → ℕ} {p : A → RawPoly}
    (hn : ComputableInPolyTime n encA encUnary) (hp : ComputableInPolyTime p encA encRP) :
    ComputableInPolyTime (fun x => pow (n x) (p x) 2) encA encRP := by
  simp only [pow]
  polytime

theorem directionAt_polyTime {A : Type} {encA : A ↪ List Bool} {a : A → Layout} {i : A → ℕ}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hi : ComputableInPolyTime i encA encUnary) :
    ComputableInPolyTime (fun x => directionAt (a x) (i x)) encA encRP := by
  have hExt : ComputableInPolyTime (fun x => (a x).extendedSize) encA encUnary := by
    unfold Layout.extendedSize
    polytime
  unfold directionAt deviation Layout.y Layout.mean
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hd) ?_
  let read := ComputableInPolyTime.fst encA encUnary
  have hn' := hn.comp read
  have hd' := hd.comp read
  have hs' := hs.comp read
  have hi' := hi.comp read
  have he' := hExt.comp read
  polytime

theorem length_mul (n : ℕ) (p q : RawPoly) : (mul n p q).length = p.length * q.length := by
  simp [mul, Coords.mulRaw, List.length_flatMap, List.map_const', smul_eq_mul]

theorem length_pow (n k : ℕ) (p : RawPoly) : (pow n p k).length = p.length ^ k := by
  induction k with
  | zero => simp [pow, constant]
  | succ k ih => rw [pow, length_mul, ih, pow_succ, Nat.mul_comm]

theorem length_directionAt (a : Layout) (i : ℕ) : (directionAt a i).length = 2 * a.dimension := by
  simp [directionAt, deviation, length_mul, sub, scale, indeterminate, List.length_flatMap,
    List.map_const', smul_eq_mul, Nat.mul_comm]

theorem directionNormPower_polyTime {A : Type} {encA : A ↪ List Bool}
    {a : A → Layout} {B : A → ℕ}
    (hB : ComputableInPolyTime B encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (ht : ComputableInPolyTime (fun x => (a x).order) encA encUnary)
    (hBound : ∀ x, (a x).dimension ^ ((a x).order / 2) ≤ B x) :
    ComputableInPolyTime (fun x => directionNormPower (a x)) encA encRP := by
  unfold directionNormPower
  have hExt : ComputableInPolyTime (fun x => (a x).extendedSize) encA encUnary := by
    unfold Layout.extendedSize
    polytime
  refine pow_polyTime hB hExt ((ComputableInPolyTime.unary_div_const 2).comp ht) ?_ ?_
  · refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hd) ?_
    let read := ComputableInPolyTime.fst encA encUnary
    have hs' := hs.comp read
    have he' := hExt.comp read
    polytime
  · intro x
    simpa [List.length_flatMap, length_pow, indeterminate, List.map_const', smul_eq_mul] using hBound x

theorem gramPolynomial_polyTime {A : Type} {encA : A ↪ List Bool} {a : A → Layout}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hm : ComputableInPolyTime (fun x => (a x).directionBasis) encA encCertificateExponents) :
    ComputableInPolyTime (fun x => gramPolynomial (a x)) encA encRP := by
  have hExt : ComputableInPolyTime (fun x => (a x).extendedSize) encA encUnary := by
    unfold Layout.extendedSize
    polytime
  unfold gramPolynomial Layout.gram Layout.gramStart Layout.mean
  dsimp only
  have hLen := (ComputableInPolyTime.length_list (encList encNat)).comp hm
  have hI := ComputableInPolyTime.range.comp hLen
  let e := encPair encA encUnary
  let e' := encPair e encUnary
  let read := ComputableInPolyTime.fst encA encUnary
  let read' := ComputableInPolyTime.fst e encUnary
  let read'' := ComputableInPolyTime.fst e' encUnary
  refine ComputableInPolyTime.flatMapWithInput hI
    (ComputableInPolyTime.flatMapWithInput (hI.comp read)
      (ComputableInPolyTime.flatMapWithInput (hI.comp (read.comp read')) ?_))
  let a' := read.comp (read'.comp read'')
  let i' := (ComputableInPolyTime.snd encA encUnary).comp (read'.comp read'')
  let j' := (ComputableInPolyTime.snd e encUnary).comp read''
  have hBasis := hm.comp a'
  have hDim := hd.comp a'
  have hSize := hs.comp a'
  have hExt' := hExt.comp a'
  have hRecords := hn.comp a'
  have hLength := hLen.comp a'
  have hGet {k : ((A × ℕ) × ℕ) × ℕ → ℕ}
      (hk : ComputableInPolyTime k (encPair e' encUnary) encUnary) :
      ComputableInPolyTime (fun x => (a x.1.1.1).directionBasis.getD (k x) [])
        (encPair e' encUnary) (encList encNat) :=
    (ComputableInPolyTime.listGetD (encA := encList encNat) (encL := encCertificateExponents) []).comp
      (hBasis.prod hk)
  refine Poly.shift' hExt' ?_ ?_
  · have hBase := ComputableInPolyTime.replicate hSize (ComputableInPolyTime.const (encOut := encNat) 0)
    have hTail := Poly.addE' hDim (hGet i') (hGet j')
    polytime
  · polytime

private theorem dropNatList_polyTime {A : Type} {encA : A ↪ List Bool}
    {n : A → ℕ} {v : A → List ℕ} (hn : ComputableInPolyTime n encA encUnary)
    (hv : ComputableInPolyTime v encA (encList encNat)) :
    ComputableInPolyTime (fun x => (v x).drop (n x)) encA (encList encNat) := by
  have hLen := (ComputableInPolyTime.length_list encNat).comp hv
  have hI := ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_sub' hLen hn)
  let a := ComputableInPolyTime.fst encA encUnary
  let i := ComputableInPolyTime.snd encA encUnary
  have hGet : ComputableInPolyTime (fun x : A × ℕ => (v x.1).getD (n x.1 + x.2) 0)
      (encPair encA encUnary) encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    ((hv.comp a).prod (ComputableInPolyTime.unary_add' (hn.comp a) i))
  refine (ComputableInPolyTime.mapWithInput (f := fun x i => (v x).getD (n x + i) 0) hI hGet).of_enc_eq fun x => congrArg (encList encNat) ?_
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hjlt : j < (v x).length - n x := by simpa using hj
    simp [List.getD_eq_getElem?_getD, show n x + j < (v x).length by omega]

theorem directionCoefficient_polyTime {A : Type} {encA : A ↪ List Bool}
    {a : A → Layout} {e : A → List ℕ} {p : A → RawPoly}
    (hEx : ComputableInPolyTime (fun x => (a x).extendedSize) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (he : ComputableInPolyTime e encA (encList encNat)) (hp : ComputableInPolyTime p encA encRP) :
    ComputableInPolyTime (fun x => directionCoefficient (a x) (e x) (p x)) encA encRP := by
  unfold directionCoefficient
  let a₁ := ComputableInPolyTime.fst encA Poly.encTerm
  let value := ComputableInPolyTime.snd encA Poly.encTerm
  have hTest := ComputableInPolyTime.decide_eq'
    (dropNatList_polyTime (hs.comp a₁) (Poly.expo' (hEx.comp a₁) value.fst')) (he.comp a₁)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput hp
    (hTest.of_enc_eq (fun x => ?_))) ?_
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, Function.comp_apply]
  · exact (((ComputableInPolyTime.takeUnary encNat).comp
      (value.fst'.prod (hs.comp a₁))).prod value.snd')

theorem momentEquations_polyTime {A : Type} {encA : A ↪ List Bool}
    {a : A → Layout} {B : A → ℕ} {inliers bound gramScale : A → ℚ}
    (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (ht : ComputableInPolyTime (fun x => (a x).order) encA encUnary)
    (hm : ComputableInPolyTime (fun x => (a x).directionBasis) encA encCertificateExponents)
    (hi : ComputableInPolyTime inliers encA encRat) (hr : ComputableInPolyTime bound encA encRat)
    (hg : ComputableInPolyTime gramScale encA encRat)
    (hBD : ∀ x, (a x).order ≤ B x) (hBE : ∀ x, ((a x).dimension + 1) ^ (a x).order ≤ B x)
    (hBP : ∀ x, (2 * (a x).dimension) ^ (a x).order ≤ B x) :
    ComputableInPolyTime (fun x => momentEquations (a x) (inliers x) (bound x) (gramScale x))
      encA (encList encRP) := by
  have hExt : ComputableInPolyTime (fun x => (a x).extendedSize) encA encUnary := by
    unfold Layout.extendedSize
    polytime
  have hMom : ComputableInPolyTime (fun x => (List.range (a x).records).flatMap fun i =>
      pow (a x).extendedSize (directionAt (a x) i) (a x).order) encA encRP := by
    let read := ComputableInPolyTime.fst encA encUnary
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
      (pow_polyTime (hB.comp read) (hExt.comp read) (ht.comp read)
        (directionAt_polyTime (hn.comp read) (hd.comp read) (hs.comp read)
          (ComputableInPolyTime.snd encA encUnary)) ?_)
    intro x
    simpa only [length_directionAt, Function.comp_apply] using hBP x.1
  have hNorm := directionNormPower_polyTime hB hd hs ht fun x =>
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      ((Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (hBE x))
  have hRes := sub_polyTime (sub_polyTime (scale_polyTime hr hNorm)
    (scale_polyTime (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hi) hMom))
    (scale_polyTime hg (gramPolynomial_polyTime hn hd hs hm))
  unfold momentEquations
  let read := ComputableInPolyTime.fst encA (encList encNat)
  let e := ComputableInPolyTime.snd encA (encList encNat)
  exact ComputableInPolyTime.mapWithInput (homogeneousExponents_polyTime hB hd ht hBD hBE)
    (directionCoefficient_polyTime (hEx := hExt.comp read) (hs.comp read) e (hRes.comp read))

theorem covarianceEquations_polyTime {A : Type} {encA : A ↪ List Bool}
    {a : A → Layout} {inliers bound : A → ℚ}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hm : ComputableInPolyTime (fun x => (a x).directionBasis) encA encCertificateExponents)
    (hi : ComputableInPolyTime inliers encA encRat) (hr : ComputableInPolyTime bound encA encRat) :
    ComputableInPolyTime (fun x => covarianceEquations (a x) (inliers x) (bound x))
      encA (encList encRP) := by
  unfold covarianceEquations deviation Layout.y Layout.covariance
    Layout.covarianceStart Layout.gramStart Layout.mean
  dsimp only
  let f := ComputableInPolyTime.fst encA encUnary
  let e := encPair encA encUnary
  let f' := ComputableInPolyTime.fst e encUnary
  let g := f.comp f'
  let e' := encPair e encUnary
  let i := (ComputableInPolyTime.snd encA encUnary).comp f'
  let j := ComputableInPolyTime.snd e encUnary
  have hn' := hn.comp g
  have hd' := hd.comp g
  have hs' := hs.comp g
  have hi' := hi.comp g
  have hr' := hr.comp g
  have hLen := (ComputableInPolyTime.length_list (encList encNat)).comp (hm.comp g)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hd)
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hd.comp f)) ?_)
  have hEq : ComputableInPolyTime (fun x : (A × ℕ) × ℕ =>
      if x.1.2 = x.2 then bound x.1.1 else 0) e' encRat :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' i j) hr'
      (ComputableInPolyTime.const 0)).of_enc_eq fun x => by
        simp only [decide_eq_true_eq, Function.comp_apply]
  refine sub_polyTime (sub_polyTime (constant_polyTime hs' hEq)
    (scale_polyTime (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hi') ?_)) ?_
  · refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn') ?_
    let read := ComputableInPolyTime.fst e' encUnary
    have hd'' := hd'.comp read
    have hs'' := hs'.comp read
    have hn'' := hn'.comp read
    polytime
  · refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hd') ?_
    let read := ComputableInPolyTime.fst e' encUnary
    have hd'' := hd'.comp read
    have hs'' := hs'.comp read
    have hn'' := hn'.comp read
    have hLen' := hLen.comp read
    polytime

theorem weightSum_polyTime {A : Type} {encA : A ↪ List Bool} {a : A → Layout}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary) :
    ComputableInPolyTime (fun x => weightSum (a x)) encA encRP := by
  unfold weightSum
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
    (indeterminate_polyTime (hs.comp (ComputableInPolyTime.fst encA encUnary))
      (ComputableInPolyTime.snd encA encUnary))

theorem weightInequalities_polyTime {A : Type} {encA : A ↪ List Bool} {a : A → Layout}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary) :
    ComputableInPolyTime (fun x => weightInequalities (a x)) encA (encList encRP) := by
  unfold weightInequalities
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
  have hs' := hs.comp (ComputableInPolyTime.fst encA encUnary)
  polytime

theorem booleanEquations_polyTime {A : Type} {encA : A ↪ List Bool} {a : A → Layout}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary) :
    ComputableInPolyTime (fun x => booleanEquations (a x)) encA (encList encRP) := by
  unfold booleanEquations
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
  have hs' := hs.comp (ComputableInPolyTime.fst encA encUnary)
  polytime

theorem agreementEquations_polyTime {A : Type} {encA : A ↪ List Bool} {a : A → Layout}
    {X : A → ℕ → ℕ → ℚ}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hX : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => X x.1.1 x.1.2 x.2)
      (encPair (encPair encA encUnary) encUnary) encRat) :
    ComputableInPolyTime (fun x => agreementEquations (a x) (X x)) encA (encList encRP) := by
  unfold agreementEquations Layout.y
  let read := ComputableInPolyTime.fst encA encUnary
  let read' := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hd.comp read)) ?_)
  let f := read.comp read'
  have hn' := hn.comp f
  have hs' := hs.comp f
  have hd' := hd.comp f
  let i := (ComputableInPolyTime.snd encA encUnary).comp read'
  let j := ComputableInPolyTime.snd (encPair encA encUnary) encUnary
  exact mul_polyTime hs' (indeterminate_polyTime hs' i)
    (sub_polyTime (constant_polyTime hs' hX)
      (indeterminate_polyTime hs'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hn'
          (ComputableInPolyTime.unary_mul' i hd')) j)))

theorem meanRadius_polyTime {A : Type} {encA : A ↪ List Bool} {a : A → Layout} {R : A → ℚ}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hR : ComputableInPolyTime R encA encRat) :
    ComputableInPolyTime (fun x => meanRadius (a x) (R x)) encA encRP := by
  unfold meanRadius Layout.mean
  refine sub_polyTime (constant_polyTime hs (ComputableInPolyTime.rat_pow' hR (ComputableInPolyTime.const 2))) ?_
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hd) ?_
  let read := ComputableInPolyTime.fst encA encUnary
  have hs' := hs.comp read
  have hd' := hd.comp read
  have hn' := hn.comp read
  polytime

theorem gramRadius_polyTime {A : Type} {encA : A ↪ List Bool} {a : A → Layout}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hm : ComputableInPolyTime (fun x => (a x).directionBasis) encA encCertificateExponents) :
    ComputableInPolyTime (fun x => gramRadius (a x)) encA encRP := by
  unfold gramRadius Layout.gramStart Layout.mean
  refine sub_polyTime (constant_polyTime hs (ComputableInPolyTime.const 1)) ?_
  have hLen := (ComputableInPolyTime.length_list (encList encNat)).comp hm
  have hSq : ComputableInPolyTime (fun x => (a x).directionBasis.length ^ 2) encA encUnary :=
    (ComputableInPolyTime.unary_mul' hLen hLen).of_enc_eq fun x => by simp [pow_two]
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hSq) ?_
  let read := ComputableInPolyTime.fst encA encUnary
  have hs' := hs.comp read
  have hd' := hd.comp read
  have hn' := hn.comp read
  polytime

end ListDecoding.RawCertificate
