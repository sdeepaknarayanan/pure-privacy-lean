import Solutions.KSA24MatCost

set_option autoImplicit false

/-! The lifted A.24 coefficient vector in row-major list coordinates. -/

namespace PurePrivacy1694.KST81.A24

open PolyComputable
open scoped BigOperators

private theorem matLin_as_symm {m : ℕ} (z : Fin (dimA m) → ℚ) (i j : Fin (m + 1)) :
    matLin z i j = (ent z i j + ent z j i) / 2 -
      (if i = Fin.last m ∧ j = Fin.last m then ∑ k, ent z k k else 0) := by
  classical
  simp only [matLin, Matrix.of_apply]
  by_cases h : i = Fin.last m ∧ j = Fin.last m
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, if_true]
    rw [Fin.sum_univ_castSucc]
    ring
  · simp only [h, if_false, sub_zero]

private theorem pairIndicator {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (i j : Fin (m + 1)) :
    (∑ a, ∑ b, W a b * (if a = i ∧ b = j then (1 : ℚ) else 0)) = W i j := by
  simp only [mul_ite, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq']

/-- In a row-major slot the coefficient is the symmetrized matrix entry, with the
trace adjustment on diagonal slots. The formula also gives zero in the epigraph slot. -/
theorem coef_slot {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (i j : Fin (m + 1)) :
    coef W (slot m i j) = (W i j + W j i) / 2 -
      (if i = j then W (Fin.last m) (Fin.last m) else 0) := by
  classical
  let z : Fin (dimA m) → ℚ := fun k => if slot m i j = k then 1 else 0
  have hent (a b : Fin (m + 1)) :
      ent z a b = if a = i ∧ b = j then 1 else 0 := by
    have h : slot m i j = slot m a b ↔ a = i ∧ b = j := by
      unfold slot
      rw [finProdFinEquiv.injective.eq_iff]
      simp only [Prod.mk.injEq, eq_comm]
    simp only [ent, z, h]
  have hdiag : (∑ k, ent z k k) = if i = j then 1 else 0 := by
    simp only [hent]
    by_cases hij : i = j
    · subst j
      simp [Finset.sum_ite_eq']
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      exact if_neg fun h => hij (h.1.symm.trans h.2)
  change (∑ a, ∑ b, W a b * matLin z a b) = _
  calc
    _ = ∑ a, ∑ b,
        ((W a b * (if a = i ∧ b = j then (1 : ℚ) else 0)) / 2 +
        (W a b * (if a = j ∧ b = i then (1 : ℚ) else 0)) / 2 -
        W a b * (if a = Fin.last m ∧ b = Fin.last m then (1 : ℚ) else 0) *
          (if i = j then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [matLin_as_symm, hent a b, hent b a, hdiag]
      rw [show (if b = i ∧ a = j then (1 : ℚ) else 0) =
          (if a = j ∧ b = i then 1 else 0) by simp only [and_comm]]
      split_ifs <;> ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_mul, pairIndicator]
      split_ifs <;> ring

/-- Total lookup into a rational grid, using zero outside the stored rows or columns. -/
def runtimeQuadEntry (W : List (List ℚ)) (i j : ℕ) : ℚ :=
  (W[i]?.getD [])[j]?.getD 0

theorem pc_runtimeQuadEntry :
    PolyComputable (runGridCodec.prod (Codec.nat.prod Codec.nat)) ratCodec
      (fun x => runtimeQuadEntry x.1 x.2.1 x.2.2) :=
  (list_getD (0 : ℚ)).comp
    (((list_getD ([] : List ℚ)).comp (fst.pair (fst.comp snd))).pair (snd.comp snd))

private theorem getD_ofFn {α : Type} {n : ℕ} (x : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn x)[i.val]?.getD d = x i := by
  have h : i.val < (List.ofFn x).length := by simp
  simp only [List.getElem?_eq_getElem h, Option.getD_some, List.getElem_ofFn]

theorem runtimeQuadEntry_ofFn {n : ℕ} (W : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    runtimeQuadEntry (List.ofFn fun a => List.ofFn (W a)) i.val j.val = W i j := by
  unfold runtimeQuadEntry
  rw [getD_ofFn, getD_ofFn]

private def coefEntry (m : ℕ) (W : List (List ℚ)) (k : ℕ) : ℚ :=
  let i := k / (m + 1)
  let j := k % (m + 1)
  (runtimeQuadEntry W i j + runtimeQuadEntry W j i) / 2 -
    (bif decide (i = j) then runtimeQuadEntry W m m else 0)

private abbrev coefEnv := unaryCodec.prod runGridCodec
private abbrev coefSource := coefEnv.prod Codec.nat

private theorem pc_coefEntry :
    PolyComputable coefSource ratCodec
      (fun x => coefEntry x.1.1 x.1.2 x.2) := by
  have hm : PolyComputable coefSource unaryCodec (fun x => x.1.1) := fst.comp fst
  have hn := pc_unaryToNat.comp (pc_unarySucc.comp hm)
  have hW : PolyComputable coefSource runGridCodec (fun x => x.1.2) := snd.comp fst
  have hdiv : PolyComputable coefSource (Codec.nat.prod Codec.nat)
      (fun x => (x.2 / (x.1.1 + 1), x.2 % (x.1.1 + 1))) :=
    nat_divMod.comp (snd.pair hn)
  have hi := fst.comp hdiv
  have hj := snd.comp hdiv
  have h₁ := pc_runtimeQuadEntry.comp (hW.pair (hi.pair hj))
  have h₂ := pc_runtimeQuadEntry.comp (hW.pair (hj.pair hi))
  have hm' := pc_unaryToNat.comp hm
  have hd := pc_runtimeQuadEntry.comp (hW.pair (hm'.pair hm'))
  have hx := ratArithContract.div.comp ((ratArithContract.add.comp (h₁.pair h₂)).pair (const 2))
  have hy := cond ((pc_eq Codec.nat).comp (hi.pair hj)) hd (const 0)
  exact ratArithContract.sub.comp (hx.pair hy)

/-- The row-major coefficient vector of the frozen lifted objective. -/
def runtimeCoef (m : ℕ) (W : List (List ℚ)) : List ℚ :=
  (List.range (dimA m)).map (coefEntry m W)

theorem pc_runtimeCoef :
    PolyComputable (unaryCodec.prod runGridCodec) runVecCodec (fun x => runtimeCoef x.1 x.2) := by
  have hm : PolyComputable coefEnv unaryCodec Prod.fst := fst
  have hn := pc_unarySucc.comp hm
  have hi := pc_a24Indices.comp (pc_unaryMul.comp (hn.pair hn))
  exact (pc_map (g := fun e k => coefEntry e.1 e.2 k) pc_coefEntry).comp (id.pair hi)

theorem runtimeCoef_ofFn (m : ℕ) (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) :
    runtimeCoef m (List.ofFn fun i => List.ofFn (W i)) = List.ofFn (coef W) := by
  unfold runtimeCoef
  rw [a24Range_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  let ij := (finProdFinEquiv (m := m + 1) (n := m + 1)).symm k
  have h : slot m ij.1 ij.2 = k := finProdFinEquiv.apply_symm_apply k
  change coefEntry m (List.ofFn fun i => List.ofFn (W i)) k.val = coef W k
  conv_rhs => rw [← h, coef_slot]
  have hi : ij.1.val = k.val / (m + 1) := rfl
  have hj : ij.2.val = k.val % (m + 1) := rfl
  rw [coefEntry, ← hi, ← hj, runtimeQuadEntry_ofFn, runtimeQuadEntry_ofFn]
  have hlast : runtimeQuadEntry (List.ofFn fun i => List.ofFn (W i)) m m =
      W (Fin.last m) (Fin.last m) := runtimeQuadEntry_ofFn W (Fin.last m) (Fin.last m)
  rw [hlast]
  have heq : ij.1.val = ij.2.val ↔ ij.1 = ij.2 := Fin.ext_iff.symm
  by_cases e : ij.1 = ij.2 <;> simp [heq, e]

end PurePrivacy1694.KST81.A24
