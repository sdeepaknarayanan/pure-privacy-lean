module

public import ListDecoding.FiniteScoreFieldsRuntime

/-! Exact public arithmetic of the certificate and block parameters. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 1500000

namespace ListDecoding

private theorem unaryRat {A : Type} {encA : A ↪ List Bool} {n : A → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun x => (n x : ℚ)) encA encRat :=
  ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)

theorem finiteModelMomentPower_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → Parameters}
    (hAdd : ComputableInPolyTime (fun x => decide ((p x).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun x => (p x).t) encA encUnary)
    (hα : ComputableInPolyTime (fun x => (p x).α) encA encRat) :
    ComputableInPolyTime (fun x => finiteModelMomentPower (p x)) encA encRat := by
  exact (ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_pow' (unaryRat ht) ((ComputableInPolyTime.unary_div_const 2).comp ht))
    (ComputableInPolyTime.ite hAdd (ComputableInPolyTime.const 1) hα)).of_enc_eq fun _ => by
      simp only [finiteModelMomentPower, decide_eq_true_eq, Function.comp_apply]

theorem finiteCovarianceBound_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → Parameters}
    (hAdd : ComputableInPolyTime (fun x => decide ((p x).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun x => (p x).t) encA encUnary)
    (hα : ComputableInPolyTime (fun x => (p x).α) encA encRat) :
    ComputableInPolyTime (fun x => finiteCovarianceBound (p x)) encA encRat := by
  have hX := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_pow'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 100) (unaryRat ht)) ht)
    (ComputableInPolyTime.rat_pow' hα (ComputableInPolyTime.const 2))
  have hY := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast.comp
    (ceilPowerRoot_binary_polyTime ht hX)) (ComputableInPolyTime.const 100)
  exact (ComputableInPolyTime.ite hAdd (ComputableInPolyTime.const 2) hY).of_enc_eq fun _ => by
    simp only [finiteCovarianceBound, decide_eq_true_eq, Function.comp_apply]

theorem finiteAggregationRadius_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → Parameters}
    (hAdd : ComputableInPolyTime (fun x => decide ((p x).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun x => (p x).t) encA encUnary)
    (hα : ComputableInPolyTime (fun x => (p x).α) encA encRat) :
    ComputableInPolyTime (fun x => finiteAggregationRadius (p x)) encA encRat := by
  unfold finiteAggregationRadius
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast.comp
    (ceilPowerRoot_binary_polyTime ht (ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_pow'
        (ComputableInPolyTime.const (4000 * 41 : ℚ)) ht)
        (finiteModelMomentPower_polyTime hAdd ht hα)) hα)))
    (ComputableInPolyTime.const 4000)

theorem finiteThreshold_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → Parameters} {n d T ell : A → ℕ} (c : FiniteConstants)
    (hAdd : ComputableInPolyTime (fun x => decide ((p x).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun x => (p x).t) encA encUnary)
    (hα : ComputableInPolyTime (fun x => (p x).α) encA encRat)
    (hR : ComputableInPolyTime (fun x => (p x).R) encA encRat)
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun x => (chooseFiniteParameters c (p x) (n x) (d x) (T x) (ell x)).threshold)
      encA encRat := by
  have hRank := ComputableInPolyTime.rat_natCast.comp (finiteSketchRank_binary_polyTime hAdd ht hα)
  have hFar := finiteFarBound_polyTime ht hR hn
  have hB := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' (unaryRat hn) hRank) hFar
  have hExp := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c.precisionMultiplier)
    ((ComputableInPolyTime.unary_div_const 2).comp ht)
  have hAccuracy := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2 : ComputableInPolyTime
      (fun _ : A => (2 : ℚ)) encA encRat)
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 20)))
  exact (ComputableInPolyTime.rat_div' hAccuracy (ComputableInPolyTime.rat_pow' hB hExp)).of_enc_eq fun _ => by
    simp only [chooseFiniteParameters, zpow_neg, zpow_natCast, one_div, Function.comp_apply]

theorem finiteCertificateMomentRadius_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → Parameters} {n d T ell : A → ℕ} (c : FiniteConstants)
    (hAdd : ComputableInPolyTime (fun x => decide ((p x).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun x => (p x).t) encA encUnary)
    (hα : ComputableInPolyTime (fun x => (p x).α) encA encRat)
    (hR : ComputableInPolyTime (fun x => (p x).R) encA encRat)
    (hn : ComputableInPolyTime n encA encUnary) (hd : ComputableInPolyTime d encA encUnary)
    (hSize : ComputableInPolyTime (fun x => (RawCertificate.Layout.mk (n x) (d x) (p x).t).size)
      encA encUnary) :
    ComputableInPolyTime (fun x =>
      (chooseFiniteParameters c (p x) (n x) (d x) (T x) (ell x)).certificate.momentRadius) encA encRat := by
  have hCov := finiteCovarianceBound_polyTime hAdd ht hα
  have hR2 := ComputableInPolyTime.rat_pow' hR (ComputableInPolyTime.const 2)
  have h16 := ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.const 16) (unaryRat hd)) (unaryRat hn)) hR2
  have h8 := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.const 8) hCov) (unaryRat hd)) (unaryRat hn)) hR2
  have hScale := ComputableInPolyTime.ite hAdd h16 h8
  have hExp := (ComputableInPolyTime.unary_div_const 2).comp (ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const c.degreeMultiplier) ht)
  have hSize' := unaryRat (ComputableInPolyTime.unary_add' hSize (ComputableInPolyTime.const 1))
  exact (dyadicPowerUpper_polyTime (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_pow' hSize' hExp)
      (ComputableInPolyTime.rat_pow' hScale hExp))).of_enc_eq fun _ => by
        simp only [chooseFiniteParameters, decide_eq_true_eq, Function.comp_apply]

end ListDecoding
