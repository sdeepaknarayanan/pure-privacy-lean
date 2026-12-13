module

public import MaxCut.TM.Walk
public import MaxCut.RoundAttempt
public import MaxCut.RoundFinal

@[expose] public section

/-!
# Stages 4 and 5 on lists: the decoded table and the rounding attempts

A set `S ⊆ [n]` is its indicator list `indL S`. The rounding conditions the decoded table `T₀` on
`h` coordinates `j₁, …, j_h`; the tables met are evaluated on the closed family `keysL n js` of
indicators, which contains `∅` and the singletons and is closed under flipping each `j_g`
(`flipAt_mem_keysL`). A table is the list of pairs `(β, T β)` over the family, and `lookupL` reads
it.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SBM1694FiniteWalk PurePrivacy1694.SBM SoS.Solver PurePrivacy1694.SBMPartial.Grid

namespace MaxCut.TM

open Classical

/-! ### Indicators -/

/-- The indicator list of a set. -/
def indL {n : ℕ} (S : Finset (Fin n)) : List Bool := List.ofFn fun i ↦ decide (i ∈ S)

/-- Flip the entry `j` of an indicator of length `n`. -/
def flipAt (n j : ℕ) (β : List Bool) : List Bool :=
  (List.range n).map fun i ↦ if i = j then !β.getD i false else β.getD i false

/-- The indicator of `{i}`. -/
def unitL (n i : ℕ) : List Bool := (List.range n).map fun i' ↦ decide (i' = i)

/-- The indicator of `∅`. -/
def emptyL (n : ℕ) : List Bool := (List.range n).map fun _ ↦ false

theorem length_flipAt (n j : ℕ) (β : List Bool) : (flipAt n j β).length = n := by simp [flipAt]

theorem length_indL {n : ℕ} (S : Finset (Fin n)) : (indL S).length = n := by simp [indL]

theorem getD_indL {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : (indL S).getD i false = decide (i ∈ S) := by
  simp [indL]

theorem indL_symmDiff {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    indL (symmDiff S {j}) = flipAt n j (indL S) := by
  rw [indL, flipAt, ← ofFn_val]
  congr 1
  funext i
  rw [getD_indL]
  by_cases h : i = j
  · subst h; simp [Finset.mem_symmDiff]
  · have h' : (i : ℕ) ≠ j := fun e ↦ h (Fin.ext e)
    simp [Finset.mem_symmDiff, h, h']

theorem indL_singleton {n : ℕ} (i : Fin n) : indL ({i} : Finset (Fin n)) = unitL n i := by
  rw [indL, unitL, ← ofFn_val]
  congr 1
  funext i'
  simp [Fin.ext_iff]

theorem indL_empty (n : ℕ) : indL (∅ : Finset (Fin n)) = emptyL n := by
  rw [indL, emptyL, ← ofFn_val]
  simp

/-- The set of an indicator. -/
def setOf (n : ℕ) (β : List Bool) : Finset (Fin n) := Finset.univ.filter fun i ↦ β.getD i false = true

theorem indL_setOf {n : ℕ} {β : List Bool} (hβ : β.length = n) : indL (setOf n β) = β := by
  apply List.ext_getElem
  · rw [length_indL, hβ]
  · intro i h1 h2
    have hi : i < n := by rwa [length_indL] at h1
    have e := getD_indL (setOf n β) ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ h1] at e
    rw [e]
    simp [setOf, List.getElem?_eq_getElem h2]

theorem setOf_indL {n : ℕ} (S : Finset (Fin n)) : setOf n (indL S) = S := by
  ext i
  simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [getD_indL]
  simp

/-! ### The closed family -/

/-- `∅` and the singletons. -/
def baseKeys (n : ℕ) : List (List Bool) := emptyL n :: (List.range n).map (unitL n)

/-- Close a family under flipping `j`. -/
def keyStep (n : ℕ) (K : List (List Bool)) (j : ℕ) : List (List Bool) := K ++ K.map (flipAt n j)

/-- The family closed under flipping each entry of `js`. -/
def keysL (n : ℕ) (js : List ℕ) : List (List Bool) := js.foldl (keyStep n) (baseKeys n)

theorem flipAt_flipAt (n j : ℕ) {β : List Bool} (hβ : β.length = n) : flipAt n j (flipAt n j β) = β := by
  apply List.ext_getElem
  · rw [length_flipAt, hβ]
  · intro i h1 h2
    have hi : i < n := by rwa [length_flipAt] at h1
    simp only [flipAt, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs <;> simp [List.getElem?_eq_getElem h2]

theorem flipAt_comm (n j j' : ℕ) (β : List Bool) :
    flipAt n j (flipAt n j' β) = flipAt n j' (flipAt n j β) := by
  apply List.ext_getElem
  · simp [length_flipAt]
  · intro i h1 h2
    have hi : i < n := by rwa [length_flipAt] at h1
    simp only [flipAt, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs <;> simp

/-- Every key has length `n`, and the family is closed under flipping each `j ∈ A`. -/
def Closed (n : ℕ) (A : List ℕ) (K : List (List Bool)) : Prop :=
  (∀ β ∈ K, β.length = n) ∧ ∀ j ∈ A, ∀ β ∈ K, flipAt n j β ∈ K

theorem closed_keyStep {n : ℕ} {A : List ℕ} {K : List (List Bool)} (h : Closed n A K) (j : ℕ) :
    Closed n (A ++ [j]) (keyStep n K j) := by
  refine ⟨fun β hβ ↦ ?_, fun j' hj' β hβ ↦ ?_⟩
  · rcases List.mem_append.1 hβ with hβ | hβ
    · exact h.1 β hβ
    · obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hβ; exact length_flipAt _ _ _
  · unfold keyStep at hβ ⊢
    rcases List.mem_append.1 hj' with hj' | hj'
    · rcases List.mem_append.1 hβ with hβ | hβ
      · exact List.mem_append_left _ (h.2 j' hj' β hβ)
      · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hβ
        rw [flipAt_comm]
        exact List.mem_append_right _ (List.mem_map_of_mem (h.2 j' hj' γ hγ))
    · rw [List.mem_singleton.1 hj']
      rcases List.mem_append.1 hβ with hβ | hβ
      · exact List.mem_append_right _ (List.mem_map_of_mem hβ)
      · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hβ
        rw [flipAt_flipAt n j (h.1 γ hγ)]
        exact List.mem_append_left _ hγ

theorem closed_foldl {n : ℕ} (js : List ℕ) {A : List ℕ} {K : List (List Bool)} (h : Closed n A K) :
    Closed n (A ++ js) (js.foldl (keyStep n) K) := by
  induction js generalizing A K with
  | nil => simpa using h
  | cons j js ih =>
    rw [List.foldl_cons]
    have := ih (closed_keyStep h j)
    simpa using this

theorem keyStep_sub {n : ℕ} (K : List (List Bool)) (j : ℕ) : ∀ β ∈ K, β ∈ keyStep n K j :=
  fun β hβ ↦ List.mem_append_left _ hβ

theorem base_sub_keysL (n : ℕ) (js : List ℕ) : ∀ β ∈ baseKeys n, β ∈ keysL n js := by
  unfold keysL
  suffices h : ∀ (K : List (List Bool)), ∀ β ∈ K, β ∈ js.foldl (keyStep n) K from h _
  induction js with
  | nil => exact fun K β hβ ↦ hβ
  | cons j js ih => exact fun K β hβ ↦ ih _ β (keyStep_sub K j β hβ)

theorem closed_keysL (n : ℕ) (js : List ℕ) : Closed n js (keysL n js) := by
  have h0 : Closed n [] (baseKeys n) := by
    refine ⟨fun β hβ ↦ ?_, fun j hj ↦ absurd hj (List.not_mem_nil)⟩
    rcases List.mem_cons.1 hβ with rfl | hβ
    · simp [emptyL]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hβ; simp [unitL]
  simpa [keysL] using closed_foldl js h0

theorem emptyL_mem_keysL (n : ℕ) (js : List ℕ) : emptyL n ∈ keysL n js :=
  base_sub_keysL n js _ (List.mem_cons_self)

theorem unitL_mem_keysL {n : ℕ} (js : List ℕ) {i : ℕ} (hi : i < n) : unitL n i ∈ keysL n js :=
  base_sub_keysL n js _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 hi)))

/-! ### Tables on the family -/

/-- Read the value of `β` in a table. -/
def lookupL (tab : List (List Bool × ℚ)) (β : List Bool) : ℚ :=
  ((tab.find? fun e ↦ decide (e.1 = β)).map Prod.snd).getD 0

theorem lookupL_map (K : List (List Bool)) (f : List Bool → ℚ) {β : List Bool} (hβ : β ∈ K) :
    lookupL (K.map fun γ ↦ (γ, f γ)) β = f β := by
  induction K with
  | nil => exact absurd hβ List.not_mem_nil
  | cons γ K ih =>
    unfold lookupL
    rw [List.map_cons, List.find?_cons]
    by_cases h : γ = β
    · subst h; simp
    · have hβ' : β ∈ K := by
        rcases List.mem_cons.1 hβ with h' | h'
        · exact absurd h'.symm h
        · exact h'
      simp only [h, decide_false]
      exact ih hβ'

/-- The table of a functional on the family `K`. -/
def tabOn (K : List (List Bool)) (n : ℕ) (T : Tab n) : List (List Bool × ℚ) :=
  K.map fun β ↦ (β, T (setOf n β))

theorem setOf_flipAt {n : ℕ} {β : List Bool} (hβ : β.length = n) (j : Fin n) :
    setOf n (flipAt n j β) = symmDiff (setOf n β) {j} := by
  rw [← indL_setOf hβ, ← indL_symmDiff, setOf_indL, indL_setOf hβ]

theorem setOf_emptyL (n : ℕ) : setOf n (emptyL n) = ∅ := by
  rw [← indL_empty, setOf_indL]

theorem setOf_unitL {n : ℕ} (i : Fin n) : setOf n (unitL n i) = {i} := by
  rw [← indL_singleton, setOf_indL]

/-! ### One conditioning step -/

/-- Condition the table on the coordinate `j`, with a sign drawn from the block `l`. -/
def levelL (n q : ℕ) (tab : List (List Bool × ℚ)) (j : ℕ) (l : List Bool) : List (List Bool × ℚ) :=
  if (lookupL tab (emptyL n) +
      sgnQ (signDrawL q ((lookupL tab (emptyL n) + lookupL tab (unitL n j)) / 2) l) *
        lookupL tab (unitL n j)) / 2 = 0 then tab
  else tab.map fun e ↦ (e.1, (e.2 + sgnQ (signDrawL q ((lookupL tab (emptyL n) +
      lookupL tab (unitL n j)) / 2) l) * lookupL tab (flipAt n j e.1)) / 2 /
    ((lookupL tab (emptyL n) + sgnQ (signDrawL q ((lookupL tab (emptyL n) +
      lookupL tab (unitL n j)) / 2) l) * lookupL tab (unitL n j)) / 2))

theorem levelL_eq {n : ℕ} {K : List (List Bool)} {A : List ℕ} (hK : Closed n A K)
    (h0 : emptyL n ∈ K) (h1 : ∀ i : Fin n, unitL n i ∈ K) (T : Tab n) (j : Fin n) (hj : (j : ℕ) ∈ A)
    (q : ℕ) (l : List Bool) :
    levelL n q (tabOn K n T) j l = tabOn K n (condTab T j (signDraw q (probTab T j true) (blockOf q l))) := by
  have e0 : lookupL (tabOn K n T) (emptyL n) = T ∅ := by
    rw [tabOn, lookupL_map _ _ h0, setOf_emptyL]
  have e1 : lookupL (tabOn K n T) (unitL n j) = T {j} := by
    rw [tabOn, lookupL_map _ _ (h1 j), setOf_unitL]
  have ef : ∀ β ∈ K, lookupL (tabOn K n T) (flipAt n j β) = T (symmDiff (setOf n β) {j}) := by
    intro β hβ
    rw [tabOn, lookupL_map _ _ (hK.2 j hj β hβ), setOf_flipAt (hK.1 β hβ)]
  have hp : probTab T j true = (T ∅ + T {j}) / 2 := by simp [probTab, sgnQ]
  rw [signDraw_eq, hp]
  unfold levelL
  rw [e0, e1]
  set c := signDrawL q ((T ∅ + T {j}) / 2) l
  have hpc : probTab T j c = (T ∅ + sgnQ c * T {j}) / 2 := rfl
  by_cases hz : (T ∅ + sgnQ c * T {j}) / 2 = 0
  · rw [if_pos hz]
    unfold condTab
    rw [hpc, if_pos hz]
  · rw [if_neg hz]
    unfold condTab
    rw [hpc, if_neg hz, tabOn, tabOn, List.map_map]
    refine List.map_congr_left fun β hβ ↦ ?_
    simp only [Function.comp]
    have := ef β hβ
    rw [tabOn] at this
    rw [this]

/-! ### The decoded table -/

/-- The table of a decoder output (the uniform table for `none`). -/
def T0of (n D : ℕ) (θ : ℚ) (dout : Output) : Tab n :=
  match dout with
  | some out => repTab θ (outTab n D out)
  | none => fun S ↦ if S = ∅ then 1 else 0

theorem decTab_eq {n : ℕ} (solve : Input → Output) (P : Par) (Z : Fin P.k → Fin n → Fin n → ℚ)
    (b : Fin n → ℚ) (v : Vertex P.k P.M) :
    decTab solve P Z b v = T0of n P.D P.θ₂ (solve (decProblem Z b (pointQ P.R v) P.D, P.η₂, P.γ₂)) := by
  unfold decTab T0of
  rcases solve (decProblem Z b (pointQ P.R v) P.D, P.η₂, P.γ₂) <;> rfl

/-- The value of the decoded table at an indicator. -/
def t0L (n D : ℕ) (θ : ℚ) (dout : Output) (β : List Bool) : ℚ :=
  match dout with
  | some out => (1 - θ) * (if (β.filter id).length ≤ D then coeffQL n out (β.map fun x ↦ if x then 1 else 0)
      else 0) + θ * (if β.all (fun x ↦ !x) then 1 else 0)
  | none => if β.all (fun x ↦ !x) then 1 else 0

theorem card_eq_filter_indL {n : ℕ} (S : Finset (Fin n)) : S.card = ((indL S).filter id).length := by
  rw [length_filter_eq_sum, indL, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp, id, decide_eq_true_eq]
  rw [Finset.sum_boole]
  simp

theorem all_indL_iff {n : ℕ} (S : Finset (Fin n)) : (indL S).all (fun x ↦ !x) = true ↔ S = ∅ := by
  rw [List.all_eq_true]
  constructor
  · intro h
    ext i
    have := h (decide (i ∈ S)) (by rw [indL]; exact List.mem_ofFn.2 ⟨i, rfl⟩)
    simpa using this
  · rintro rfl x hx
    rw [indL, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp

theorem t0L_eq {n : ℕ} (D : ℕ) (θ : ℚ) (dout : Output) (S : Finset (Fin n)) :
    T0of n D θ dout S = t0L n D θ dout (indL S) := by
  unfold T0of t0L
  rcases dout with _ | out
  · simp only
    by_cases h : S = ∅
    · rw [if_pos h, if_pos ((all_indL_iff S).2 h)]
    · rw [if_neg h, if_neg (fun h' ↦ h ((all_indL_iff S).1 h'))]
  · simp only [repTab, outTab]
    rw [← card_eq_filter_indL]
    congr 1
    · congr 1
      split_ifs
      · refine coeffQ_eq out _ _ fun i ↦ ?_
        rw [List.getD_eq_getElem _ _ (by simp [length_indL])]
        simp [indL]
      · rfl
    · congr 1
      by_cases h : S = ∅
      · rw [if_pos h, if_pos ((all_indL_iff S).2 h)]
      · rw [if_neg h, if_neg (fun h' ↦ h ((all_indL_iff S).1 h'))]

theorem tabOn_T0of {n : ℕ} (K : List (List Bool)) (hK : ∀ β ∈ K, β.length = n) (D : ℕ) (θ : ℚ)
    (dout : Output) : tabOn K n (T0of n D θ dout) = K.map fun β ↦ (β, t0L n D θ dout β) := by
  unfold tabOn
  refine List.map_congr_left fun β hβ ↦ ?_
  rw [t0L_eq, indL_setOf (hK β hβ)]

/-! ### The attempt -/

theorem runRound_nil {n : ℕ} (hn : 0 < n) (q : ℕ) (pw : Fin n → ℚ) (T : Tab n) :
    runRound hn q pw T [] = T := by
  unfold runRound; rfl

theorem runRound_take {n : ℕ} (hn : 0 < n) (q : ℕ) (pw : Fin n → ℚ) :
    ∀ (h L : ℕ) (T : Tab n) (l : List Bool), 2 * h ≤ L →
      runRound hn q pw T ((toBlocks q L l).take (2 * h)) =
        (List.range h).foldl (fun T g ↦ stepConc hn q pw T (blockOf q (l.drop (q * (2 * g))))
          (blockOf q (l.drop (q * (2 * g + 1))))) T
  | 0, L, T, l, _ => by simp [runRound_nil]
  | h + 1, L, T, l, hL => by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
    have e : (toBlocks q (L' + 2) l).take (2 * (h + 1)) = blockOf q (l.take q) ::
        blockOf q ((l.drop q).take q) :: (toBlocks q L' ((l.drop q).drop q)).take (2 * h) := by
      simp only [toBlocks, show 2 * (h + 1) = 2 * h + 1 + 1 by ring, List.take_succ_cons]
    rw [e]
    show runRound hn q pw (stepConc hn q pw T _ _) _ = _
    rw [runRound_take hn q pw h L' _ _ (by omega), List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
      blockOf_take, blockOf_take]
    simp only [Nat.mul_zero, Nat.zero_add, List.drop_zero, Nat.mul_one, List.drop_drop]
    congr 1
    funext T' g
    congr 3 <;> simp only [Nat.succ_eq_add_one] <;> ring

/-- The cut from a table and one block per vertex. -/
def cutL (n q : ℕ) (tab : List (List Bool × ℚ)) (l : List Bool) : List Bool :=
  (List.range n).map fun i ↦ signDrawL q ((1 + lookupL tab (unitL n i)) / 2) (l.drop (q * i))

theorem cutDraw_eq {n : ℕ} (K : List (List Bool)) (h1 : ∀ i : Fin n, unitL n i ∈ K) (T : Tab n)
    (q : ℕ) (l : List Bool) :
    List.ofFn (cutDraw q T (vblocks n q l)) = cutL n q (tabOn K n T) l := by
  rw [cutL, ← ofFn_val]
  congr 1
  funext i
  rw [cutDraw, vblocks_eq, signDraw_eq, vtxProb, tabOn, lookupL_map _ _ (h1 i), setOf_unitL]

/-- The coordinates conditioned on. -/
def jsL (n q : ℕ) (pwL : List ℚ) (l : List Bool) (h : ℕ) : List ℕ :=
  (List.range h).map fun g ↦ catDrawL n q pwL (l.drop (q * (2 * g)))

/-- The table after the conditioning steps, on the closed family. -/
def roundTabL (n q h : ℕ) (pwL : List ℚ) (D : ℕ) (θ : ℚ) (dout : Output) (l : List Bool) :
    List (List Bool × ℚ) :=
  (List.range h).foldl (fun tab g ↦ levelL n q tab ((jsL n q pwL l h).getD g 0) (l.drop (q * (2 * g + 1))))
    ((keysL n (jsL n q pwL l h)).map fun β ↦ (β, t0L n D θ dout β))

/-- One rounding attempt, with depth capped at `cap` and `T2 = 2^t`. -/
def attemptL (n q t T2 cap : ℕ) (pwL : List ℚ) (D : ℕ) (θ : ℚ) (dout : Output) (la : List Bool) :
    List Bool :=
  cutL n q (roundTabL n q (min cap (bitsVal t la)) pwL D θ dout (la.drop t)) ((la.drop t).drop (2 * T2 * q))

theorem foldl_tabOn {n : ℕ} (K : List (List Bool)) {σ : Type*} (F : Tab n → σ → Tab n)
    (Fl : List (List Bool × ℚ) → σ → List (List Bool × ℚ)) (L : List σ)
    (hF : ∀ T, ∀ g ∈ L, tabOn K n (F T g) = Fl (tabOn K n T) g) (T : Tab n) :
    tabOn K n (L.foldl F T) = L.foldl Fl (tabOn K n T) := by
  induction L generalizing T with
  | nil => rfl
  | cons g L ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (fun T g' hg' ↦ hF T g' (List.mem_cons_of_mem _ hg')),
      hF T g List.mem_cons_self]

theorem attempt_eq {n : ℕ} (hn : 0 < n) (q t : ℕ) (pw : Fin n → ℚ) (D : ℕ) (θ : ℚ) (dout : Output)
    (la : List Bool) (cap : ℕ) (hcap : bitsVal t la ≤ cap) :
    List.ofFn (roundAttempt hn q t pw (T0of n D θ dout) la) =
      attemptL n q t (2 ^ t) cap (List.ofFn pw) D θ dout la := by
  set h := bitsVal t la with hh
  have hmin : min cap h = h := min_eq_right hcap
  have hlt : h < 2 ^ t := by rw [hh, bitsVal_eq]; exact (blockEquivFin t (blockOf t la)).isLt
  have hdepth : depthOf t la = h := by rw [hh, bitsVal_eq]; rfl
  set l' := la.drop t
  set js := jsL n q (List.ofFn pw) l' h
  set K := keysL n js
  have hK := closed_keysL n js
  have h0 := emptyL_mem_keysL n js
  have h1 : ∀ i : Fin n, unitL n i ∈ K := fun i ↦ unitL_mem_keysL js i.isLt
  unfold roundAttempt attemptL
  rw [hdepth, hmin, runRound_take hn q pw h _ _ _ (by omega), cutDraw_eq K h1]
  congr 1
  unfold roundTabL
  rw [← tabOn_T0of K hK.1, foldl_tabOn K]
  intro T g hg
  have hg' : g < h := List.mem_range.1 hg
  set j : Fin n := catDraw hn q pw (blockOf q (l'.drop (q * (2 * g))))
  have hjs : js.getD g 0 = j := by
    rw [List.getD_eq_getElem _ _ (by simp [js, jsL, hg']), catDraw_eq]
    simp [js, jsL]
  have hjA : (j : ℕ) ∈ js := by
    have hlen : g < js.length := by simp [js, jsL, hg']
    rw [← hjs, List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem _
  rw [hjs, levelL_eq hK h0 h1 T j hjA]
  rfl

end MaxCut.TM
