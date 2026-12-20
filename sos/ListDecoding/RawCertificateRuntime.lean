module

public import ListDecoding.CertificateRowsRuntime

/-! Exact list arithmetic for the polynomial constraints. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM SoS.Solver

set_option maxHeartbeats 1500000

namespace ListDecoding.RawCertificate

private def sections {A : Type} : List (List A) → List (List A)
  | [] => [[]]
  | l :: ls => l.flatMap fun a => (sections ls).map (a :: ·)

private theorem foldl_sectStep_eq {A : Type} (B : ℕ) :
    ∀ (ls : List (List A)) (acc : List (List A)), (∀ l ∈ ls, l ≠ []) →
    acc.length * (ls.map List.length).prod ≤ B →
    ls.foldl (Poly.sectStep B) acc = acc.flatMap fun a =>
      (sections ls).map (a ++ ·)
  | [], acc, _, _ => by simp [sections]
  | l :: ls, acc, hne, hbound => by
    let ext := acc.flatMap fun a => l.map fun b => a ++ [b]
    have hl : ext.length = acc.length * l.length := by
      simp [ext, List.length_flatMap, List.map_const', smul_eq_mul]
    have hp : 0 < (ls.map List.length).prod :=
      List.prod_pos fun k hk => by
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hk
        exact List.length_pos_iff.2 (hne l' (List.mem_cons_of_mem _ hl'))
    have hb : ext.length * (ls.map List.length).prod ≤ B := by
      simpa only [hl, List.map_cons, List.prod_cons, Nat.mul_assoc] using hbound
    have hStep : Poly.sectStep B acc l = ext := by
      unfold Poly.sectStep
      exact List.take_of_length_le
        ((Nat.le_mul_of_pos_right ext.length hp).trans hb)
    rw [List.foldl_cons, hStep, foldl_sectStep_eq B ls ext
      (fun v hv => hne v (List.mem_cons_of_mem _ hv)) hb]
    simp only [ext, sections, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
      List.map_map, Function.comp_def, List.append_assoc, List.singleton_append]

private theorem prodTerm_nil (n : ℕ) : Poly.prodTerm n [] = (List.replicate n 0, 1) := by
  unfold Poly.prodTerm Poly.sumE
  simp

private theorem prodTerm_cons (n : ℕ) (t : List ℕ × ℚ) (ts : List (List ℕ × ℚ)) :
    Poly.prodTerm n (t :: ts) =
      (Poly.addE n t.1 (Poly.prodTerm n ts).1, t.2 * (Poly.prodTerm n ts).2) := by
  unfold Poly.prodTerm Poly.sumE Poly.addE
  simp only [List.map_cons, List.sum_cons, List.prod_cons]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  simp [List.getD_eq_getElem?_getD, hi']

private theorem sections_pow_eq (n k : ℕ) (p : RawPoly) :
    (sections (List.replicate k p)).map (Poly.prodTerm n) = pow n p k := by
  induction k with
  | zero => simp [sections, pow, prodTerm_nil, constant]
  | succ k ih =>
    rw [List.replicate_succ, sections, pow, mul, Coords.mulRaw, List.map_flatMap]
    apply congrArg (fun f => p.flatMap f)
    funext t
    rw [← ih, List.map_map, List.map_map]
    apply List.map_congr_left
    intro s hs
    exact prodTerm_cons n t s

theorem prodRaw_replicate_eq_pow (B n k : ℕ) (p : RawPoly) (h : p.length ^ k ≤ B) :
    Poly.prodRaw n B (List.replicate k p) = pow n p k := by
  cases k with
  | zero => simp [Poly.prodRaw, Poly.sectB, prodTerm_nil, pow, constant]
  | succ k =>
    by_cases hp : p = []
    · simp [hp, List.replicate_succ, Poly.prodRaw, Poly.sectB, Poly.sectStep, pow, mul,
        Coords.mulRaw]
      clear h
      induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ, Poly.sectStep] using ih
    have hne : ∀ l ∈ List.replicate (k + 1) p, l ≠ [] := by simp [hp]
    have hb : ([[]] : List (List (List ℕ × ℚ))).length *
        ((List.replicate (k + 1) p).map List.length).prod ≤ B := by
      simpa using h
    rw [Poly.prodRaw, Poly.sectB, foldl_sectStep_eq B _ _ hne hb]
    simpa using sections_pow_eq n (k + 1) p

theorem pow_polyTime {A : Type} {encA : A ↪ List Bool}
    {B n k : A → ℕ} {p : A → RawPoly} (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary) (hk : ComputableInPolyTime k encA encUnary)
    (hp : ComputableInPolyTime p encA encRP) (hbound : ∀ x, (p x).length ^ k x ≤ B x) :
    ComputableInPolyTime (fun x => pow (n x) (p x) (k x)) encA encRP :=
  (Poly.prodRaw' hn hB (ComputableInPolyTime.replicate hk hp)).of_enc_eq fun x =>
    congrArg encRP (prodRaw_replicate_eq_pow (B x) (n x) (k x) (p x) (hbound x)).symm

theorem mul_polyTime {A : Type} {encA : A ↪ List Bool}
    {n : A → ℕ} {p q : A → RawPoly}
    (hn : ComputableInPolyTime n encA encUnary) (hp : ComputableInPolyTime p encA encRP)
    (hq : ComputableInPolyTime q encA encRP) :
    ComputableInPolyTime (fun x => mul (n x) (p x) (q x)) encA encRP := by
  unfold mul Coords.mulRaw
  let e := encPair encA Poly.encTerm
  let a := ComputableInPolyTime.fst encA Poly.encTerm
  refine ComputableInPolyTime.flatMapWithInput hp (ComputableInPolyTime.mapWithInput (hq.comp a) ?_)
  let pair := ComputableInPolyTime.fst e Poly.encTerm
  let s := (ComputableInPolyTime.snd encA Poly.encTerm).comp pair
  let t := ComputableInPolyTime.snd e Poly.encTerm
  exact (Poly.addE' (hn.comp (a.comp pair)) s.fst' t.fst').prod
    (ComputableInPolyTime.rat_mul' s.snd' t.snd')

@[fun_prop] theorem constant_polyTime {A : Type} {encA : A ↪ List Bool} {n : A → ℕ}
    {c : A → ℚ} (hn : ComputableInPolyTime n encA encUnary) (hc : ComputableInPolyTime c encA encRat) :
    ComputableInPolyTime (fun x => constant (n x) (c x)) encA encRP := by
  unfold constant
  polytime

@[fun_prop] theorem indeterminate_polyTime {A : Type} {encA : A ↪ List Bool} {n i : A → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) (hi : ComputableInPolyTime i encA encUnary) :
    ComputableInPolyTime (fun x => indeterminate (n x) (i x)) encA encRP := by
  unfold indeterminate
  polytime

@[fun_prop] theorem scale_polyTime {A : Type} {encA : A ↪ List Bool}
    {c : A → ℚ} {p : A → RawPoly}
    (hc : ComputableInPolyTime c encA encRat) (hp : ComputableInPolyTime p encA encRP) :
    ComputableInPolyTime (fun x => scale (c x) (p x)) encA encRP :=
  ComputableInPolyTime.mapWithInput hp
    ((ComputableInPolyTime.snd encA Poly.encTerm).fst'.prod
      (ComputableInPolyTime.rat_mul' (hc.comp (ComputableInPolyTime.fst encA Poly.encTerm))
        (ComputableInPolyTime.snd encA Poly.encTerm).snd'))

@[fun_prop] theorem sub_polyTime {A : Type} {encA : A ↪ List Bool}
    {p q : A → RawPoly}
    (hp : ComputableInPolyTime p encA encRP) (hq : ComputableInPolyTime q encA encRP) :
    ComputableInPolyTime (fun x => sub (p x) (q x)) encA encRP := by
  unfold sub
  polytime

theorem homogeneousExponents_polyTime {A : Type} {encA : A ↪ List Bool}
    {B n D : A → ℕ} (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary) (hD : ComputableInPolyTime D encA encUnary)
    (hBD : ∀ x, D x ≤ B x) (hBE : ∀ x, (n x + 1) ^ D x ≤ B x) :
    ComputableInPolyTime (fun x => homogeneousExponents (n x) (D x)) encA encCertificateExponents := by
  have hAllU := Mono.allB_polytime.comp (hB.prod (hn.prod hD))
  have hAll : ComputableInPolyTime (fun x => Mono.all (n x) (D x)) encA encCertificateExponents := by
    have cv : ComputableInPolyTime (fun v : List (List ℕ) => v)
        (encList (encList encUnary)) encCertificateExponents :=
      (ComputableInPolyTime.map (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary)).of_enc_eq
        fun x => by simp
    exact (cv.comp hAllU).of_enc_eq fun x =>
      congrArg encCertificateExponents (Mono.allB_eq (hBD x) (hBE x)).symm
  unfold homogeneousExponents
  refine ComputableInPolyTime.filterWithInput hAll ?_
  have h := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.snd encA (encList encNat)))
    (ComputableInPolyTime.unary_to_binary.comp (hD.comp (ComputableInPolyTime.fst encA (encList encNat))))
  exact h.of_enc_eq fun _ => rfl

/-- Public layout size uses the same bounded exponent enumeration as the raw certificate. -/
theorem layoutSize_polyTime {A : Type} {encA : A ↪ List Bool} {B m d t : A → ℕ}
    (hB : ComputableInPolyTime B encA encUnary) (hm : ComputableInPolyTime m encA encUnary)
    (hd : ComputableInPolyTime d encA encUnary) (ht : ComputableInPolyTime t encA encUnary)
    (hBD : ∀ x, t x / 2 ≤ B x) (hBE : ∀ x, (d x + 1) ^ (t x / 2) ≤ B x) :
    ComputableInPolyTime (fun x => (Layout.mk (m x) (d x) (t x)).size) encA encUnary := by
  have hBasis := homogeneousExponents_polyTime hB hd
    ((ComputableInPolyTime.unary_div_const 2).comp ht) hBD hBE
  have hLength := (ComputableInPolyTime.length_list (encList encNat)).comp hBasis
  unfold Layout.size Layout.covarianceStart Layout.gramStart Layout.mean Layout.directionBasis
  dsimp only
  polytime

end ListDecoding.RawCertificate
