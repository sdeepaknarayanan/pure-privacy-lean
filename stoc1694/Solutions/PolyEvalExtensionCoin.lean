import Solutions.PolyEvalMixture
import Solutions.PolyEvalCoinCost

set_option autoImplicit false

/-! The extension coin is polynomial even for rational depths of large magnitude. -/

namespace PurePrivacy1694.PolyEval

open KSA37 PolyRational PolyComputable

private theorem max_one_le_encoding_power (x : ℚ) :
    max 1 (x : ℝ) ≤ (2 : ℝ) ^ (citedCodec.encode x).length := by
  apply max_le (one_le_pow₀ (by norm_num))
  have hs : x.num.natAbs.size ≤ (citedCodec.encode x).length := by
    rw [citedCodec_length]
    omega
  have hnum : (x.num : ℝ) ≤ (2 : ℝ) ^ (citedCodec.encode x).length := by
    have hn := (Nat.lt_size_self x.num.natAbs).le.trans (Nat.pow_le_pow_right (by decide) hs)
    have hz : (x.num.natAbs : ℤ) ≤ (2 : ℤ) ^ (citedCodec.encode x).length := by exact_mod_cast hn
    exact_mod_cast (Int.le_natAbs.trans hz)
  have hden : (1 : ℝ) ≤ x.den := by exact_mod_cast x.den_pos
  rw [Rat.cast_def, div_le_iff₀ (by positivity)]
  exact hnum.trans (le_mul_of_one_le_right (by positivity) hden)

/-- Numerator of a dyadic extension coin. The domination constant is supplied
as a rational approximation. The rate and the numerical depth are rational. -/
def extensionNum (b : List Bool) (R s t : ℚ) : ℕ :=
  let j := b.length + (citedCodec.encode R).length + 2
  nearCoinNum b (extensionCenter (R, clippedExp j (-(s * t))))

/-- The exact extension-coin hypothesis. The domination constant needs two
guard bits. There is no magnitude condition on the input depth. -/
theorem extensionNum_spec {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (b : List Bool) (R s : ℚ) (hs : (s : ℝ) = I.s)
    (hR : |(R : ℝ) - I.R2| ≤ 1 / (2 : ℝ) ^ (b.length + 2)) :
    ∀ t : ℚ, 0 ≤ t →
      |dyadicProb b.length (extensionNum b R s t) - weight I.R2 I.s t| ≤ 1 / (2 : ℝ) ^ b.length := by
  intro t ht
  let a := (citedCodec.encode R).length
  let j := b.length + a + 2
  let e := clippedExp j (-(s * t))
  have ht' : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  have harg : (-(s * t) : ℚ) ≤ 0 := by
    have hs' : 0 ≤ s := by
      exact_mod_cast (show (0 : ℝ) ≤ (s : ℝ) from hs.symm ▸ I.s_nonneg)
    exact neg_nonpos.mpr (mul_nonneg hs' ht)
  have he : |(e : ℝ) - Real.exp (-(I.s * (t : ℝ)))| ≤ 1 / (2 : ℝ) ^ j := by
    have hh := clippedExp_error j (-(s * t))
    rw [min_eq_right (Real.exp_le_one_iff.mpr (by exact_mod_cast harg)), abs_sub_comm] at hh
    simpa only [e, Rat.cast_neg, Rat.cast_mul, hs] using hh
  have h := extensionCenter_error I.one_le_R2 I.s_nonneg ht' R e
  have hp : weight I.R2 I.s t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨weight_nonneg _ _ _ I.one_le_R2 I.s_nonneg ht', weight_le_one _ _ _ I.one_le_R2⟩
  have hm : max 1 (R : ℝ) * |(e : ℝ) - Real.exp (-(I.s * (t : ℝ)))| ≤
      1 / (2 : ℝ) ^ (b.length + 2) := by
    calc
      _ ≤ (2 : ℝ) ^ a * (1 / (2 : ℝ) ^ j) :=
        mul_le_mul (max_one_le_encoding_power R) he (abs_nonneg _)
          (by positivity)
      _ = _ := by rw [show j = b.length + 2 + a by dsimp [j]; omega, pow_add]; field_simp
  have hend : 1 / (2 : ℝ) ^ (b.length + 2) + 1 / (2 : ℝ) ^ (b.length + 2) =
      1 / (2 : ℝ) ^ (b.length + 1) := by rw [pow_succ (2 : ℝ) (b.length + 1)]; ring
  apply dyadicProb_nearCoinNum_spec b _ hp
  exact h.trans ((add_le_add hm hR).trans_eq hend)

private abbrev inputCodec :=
  Codec.bits.prod (citedCodec.prod (citedCodec.prod citedCodec))

theorem poly_extensionNum : PolyComputable inputCodec Codec.nat
    (fun p => extensionNum p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have b : PolyComputable inputCodec Codec.bits Prod.fst := fst
  have R : PolyComputable inputCodec citedCodec (fun p => p.2.1) := fst.comp snd
  have s : PolyComputable inputCodec citedCodec (fun p => p.2.2.1) := fst.comp (snd.comp snd)
  have t : PolyComputable inputCodec citedCodec (fun p => p.2.2.2) := snd.comp (snd.comp snd)
  have enc : PolyComputable citedCodec Codec.bits (fun x => citedCodec.encode x) :=
    ⟨_, PolyBit.id, fun _ => rfl⟩
  have j := (poly_precisionWord 1 2).comp (poly_concatUnary.comp (b.pair (enc.comp R)))
  have arg := poly_rat_sub.comp ((const 0).pair (poly_rat_mul.comp (s.pair t)))
  have ex := poly_clippedExp.comp (j.pair arg)
  have p := poly_extensionCenter.comp (R.pair ex)
  exact (poly_nearFrom b p).congr fun u => by simp [extensionNum]

end PurePrivacy1694.PolyEval
