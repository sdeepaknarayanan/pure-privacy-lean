import Mathlib

set_option autoImplicit false

/-!
# Lazy generation of cached tapes (proof of Lemma A.33)

Source: STOC 2027 submission 1694, Appendix A, proof of Lemma A.33 (printed p.244), and the
paragraph before the lemma on the same page.

The paper attaches an independent random tape to every grid point of the cached field. There
are exponentially many grid points, so the algorithm (A.37) cannot draw all tapes in advance.
It generates the tape of a key at the first query of that key, stores it, and answers every
later query of the same key from the store. The proof of Lemma A.33 asserts that this "has the
same law as independent preassignment of all tapes, and it uses only polynomially many of
them". The analysis is carried out under preassignment. This file proves the two claims for
programs whose randomness has a probability mass function.

* `Prog K T α`: adaptive randomized programs with keys `K`, tapes `T` and results `α`. A
  program returns a value, draws a fresh sample from a `PMF`, or queries the tape of a key.
* `runWith f p`: the program run with the preassigned tape function `f : K → T`.
* `tapeLaw μ`: for a finite key type, all tapes drawn independently from `μ`
  (`tapeLaw_apply`: its mass function is `f ↦ ∏ k, μ (f k)`). `eagerLaw μ p` runs `p` on a
  tape function drawn from `tapeLaw μ`.
* `lazyRun μ p L`: the run with the memo table `L`, an association list of keys and stored
  tapes. A query of a stored key reads the stored tape. A query of a new key draws a fresh tape
  from `μ` and stores it. `lazyLaw μ p` is the law of the result from the empty table. No
  finiteness of `K` is needed here.
* `eagerLaw_eq_lazyLaw`: the eager law and the lazy law agree, for every program.
* `eagerLawOn_eq_lazyLaw`: the same for an arbitrary key type, with independent tapes on a
  finite key set `S` that contains every key the program can query (`KeysIn`), and arbitrary
  fixed values off `S`.
* `lazyRun_map_fst`: the general form, from a partially filled memo table.
* `length_le_of_mem_support_lazyLaw`: the final memo table has at most `queryDepth p` entries,
  the largest number of queries along an execution path. Each entry is one generated tape.
* `nodup_keys_of_mem_support_lazyRun`: no key receives two tapes.

The tape law `μ` is an arbitrary `PMF` on an arbitrary type `T`.
-/

open scoped ENNReal

universe u

namespace PurePrivacy1694.LazyCache

/-- Adaptive randomized programs with a keyed tape oracle: `ret a` returns `a`, `draw q c`
continues with `c b` for a fresh sample `b ∼ q`, and `query k c` continues with `c t` for the
tape `t` at key `k`. -/
inductive Prog (K T α : Type u) : Type (u + 1)
  | ret : α → Prog K T α
  | draw {β : Type u} : PMF β → (β → Prog K T α) → Prog K T α
  | query : K → (T → Prog K T α) → Prog K T α

variable {K T α : Type u}

namespace Prog

/-- The largest number of tape queries along an execution path of the program. -/
noncomputable def queryDepth : Prog K T α → ℕ∞
  | .ret _ => 0
  | .draw _ c => ⨆ b, queryDepth (c b)
  | .query _ c => 1 + ⨆ t, queryDepth (c t)

/-- Every key that the program queries with positive probability, when the tapes are drawn
from `μ`, lies in `S`. -/
def KeysIn (μ : PMF T) (S : Set K) : Prog K T α → Prop
  | .ret _ => True
  | .draw q c => ∀ b ∈ q.support, KeysIn μ S (c b)
  | .query k c => k ∈ S ∧ ∀ t ∈ μ.support, KeysIn μ S (c t)

/-- `KeysIn` is monotone in the key set. -/
theorem KeysIn.mono {μ : PMF T} {S S' : Set K} (h : S ⊆ S') :
    ∀ p : Prog K T α, p.KeysIn μ S → p.KeysIn μ S'
  | .ret _, _ => trivial
  | .draw _ c, hp => fun b hb => KeysIn.mono h (c b) (hp b hb)
  | .query _ c, hp => ⟨h hp.1, fun t ht => KeysIn.mono h (c t) (hp.2 t ht)⟩

private theorem keysIn_univ (μ : PMF T) : ∀ p : Prog K T α, p.KeysIn μ Set.univ
  | .ret _ => trivial
  | .draw _ c => fun b _ => keysIn_univ μ (c b)
  | .query _ c => ⟨Set.mem_univ _, fun t _ => keysIn_univ μ (c t)⟩

end Prog

open Prog

/-- The eager run with a preassigned tape function `f`: `query k` is answered by `f k`. -/
noncomputable def runWith (f : K → T) : Prog K T α → PMF α
  | .ret a => PMF.pure a
  | .draw q c => q.bind fun b => runWith f (c b)
  | .query k c => runWith f (c (f k))

section Eager

variable [DecidableEq K]

/-- Independent tapes `f k ∼ μ` at the keys of the list, drawn in list order; every other
coordinate keeps its value under `g`. -/
noncomputable def drawList (μ : PMF T) : List K → (K → T) → PMF (K → T)
  | [], g => PMF.pure g
  | k :: ks, g => μ.bind fun t => drawList μ ks (Function.update g k t)

/-- Independent preassignment on a finite key set `S`: `f k ∼ μ` independently for `k ∈ S`,
and `f k = g k` for `k ∉ S`. -/
noncomputable def tapeLawOn (μ : PMF T) (S : Finset K) (g : K → T) : PMF (K → T) :=
  drawList μ S.toList g

/-- Independent preassignment of all tapes for a finite key type: `f k ∼ μ` independently. -/
noncomputable def tapeLaw [Fintype K] (μ : PMF T) : PMF (K → T) :=
  tapeLawOn μ Finset.univ fun _ => μ.support_nonempty.some

/-- The eager law on a finite key set: preassign independent tapes on `S` (and the values of
`g` off `S`), then run the program. -/
noncomputable def eagerLawOn (μ : PMF T) (S : Finset K) (g : K → T) (p : Prog K T α) : PMF α :=
  (tapeLawOn μ S g).bind fun f => runWith f p

/-- The eager law for a finite key type: preassign all tapes independently from `μ`, then run
the program. -/
noncomputable def eagerLaw [Fintype K] (μ : PMF T) (p : Prog K T α) : PMF α :=
  (tapeLaw μ).bind fun f => runWith f p

private theorem bind_congr_on {β γ : Type*} (p : PMF β) {f g : β → PMF γ}
    (h : ∀ b ∈ p.support, f b = g b) : p.bind f = p.bind g := by
  ext c
  simp only [PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases hb : p b = 0
  · simp [hb]
  · rw [h b ((PMF.mem_support_iff _ _).2 hb)]

/-- Coordinates outside the list keep their base values, almost surely. -/
private theorem drawList_support (μ : PMF T) :
    ∀ (ks : List K) (g f : K → T), f ∈ (drawList μ ks g).support → ∀ k ∉ ks, f k = g k
  | [], g, f, hf, k, _ => by
      rw [drawList, PMF.mem_support_pure_iff] at hf
      rw [hf]
  | j :: ks, g, f, hf, k, hk => by
      rw [drawList, PMF.mem_support_bind_iff] at hf
      obtain ⟨t, -, ht⟩ := hf
      rw [List.mem_cons, not_or] at hk
      rw [drawList_support μ ks _ f ht k hk.2, Function.update_of_ne hk.1]

/-- The coordinate at a listed key can be drawn first. -/
private theorem drawList_eq_bind (μ : PMF T) :
    ∀ (ks : List K) (g : K → T) (x : K), ks.Nodup → x ∈ ks →
      drawList μ ks g = μ.bind fun t => drawList μ (ks.erase x) (Function.update g x t)
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | j :: ks, g, x, hnd, hx => by
      by_cases hxj : x = j
      · subst hxj
        rw [List.erase_cons_head, drawList]
      · have hx' : x ∈ ks := (List.mem_cons.1 hx).resolve_left hxj
        have hnd' : ks.Nodup := (List.nodup_cons.1 hnd).2
        have IH : ∀ g' : K → T, drawList μ ks g' =
            μ.bind fun s => drawList μ (ks.erase x) (Function.update g' x s) :=
          fun g' => drawList_eq_bind μ ks g' x hnd' hx'
        rw [List.erase_cons_tail (by simpa using Ne.symm hxj), drawList]
        simp only [drawList, IH]
        refine (PMF.bind_comm _ _ _).trans ?_
        congr 1
        funext s
        congr 1
        funext t
        rw [Function.update_comm (Ne.symm hxj)]

open Classical in
/-- The mass function of `drawList` is the product of the tape masses at the listed keys, on
tape functions that agree with the base off the list. -/
theorem drawList_apply (μ : PMF T) :
    ∀ (ks : List K) (g f : K → T), ks.Nodup →
      drawList μ ks g f = if ∀ k ∉ ks, f k = g k then (ks.map fun k => μ (f k)).prod else 0
  | [], g, f, _ => by
      simp [drawList, PMF.pure_apply, funext_iff]
  | j :: ks, g, f, hnd => by
      rw [List.nodup_cons] at hnd
      rw [drawList, PMF.bind_apply]
      simp_rw [drawList_apply μ ks _ f hnd.2]
      have hzero : ∀ t ≠ f j, μ t * (if ∀ k ∉ ks, f k = Function.update g j t k
          then (ks.map fun k => μ (f k)).prod else 0) = 0 := by
        intro t ht
        rw [if_neg (fun h => ht (by simpa using (h j hnd.1).symm)), mul_zero]
      rw [tsum_eq_single (f j) hzero]
      have key : (∀ k ∉ ks, f k = Function.update g j (f j) k) ↔ ∀ k ∉ j :: ks, f k = g k := by
        constructor
        · intro h k hk
          rw [List.mem_cons, not_or] at hk
          rw [h k hk.2, Function.update_of_ne hk.1]
        · intro h k hk
          by_cases hkj : k = j
          · subst hkj
            simp
          · rw [Function.update_of_ne hkj]
            exact h k (by simp [hkj, hk])
      rw [List.map_cons, List.prod_cons]
      by_cases hc : ∀ k ∉ j :: ks, f k = g k
      · rw [if_pos hc, if_pos (key.2 hc)]
      · rw [if_neg hc, if_neg (mt key.1 hc), mul_zero]

open Classical in
/-- The mass function of `tapeLawOn` is that of independent tapes on `S` and the values of `g`
off `S`. -/
theorem tapeLawOn_apply (μ : PMF T) (S : Finset K) (g f : K → T) :
    tapeLawOn μ S g f = if ∀ k ∉ S, f k = g k then ∏ k ∈ S, μ (f k) else 0 := by
  rw [tapeLawOn, drawList_apply μ _ g f S.nodup_toList, Finset.prod_map_toList]
  simp only [Finset.mem_toList]

/-- The mass function of `tapeLaw` is the product `f ↦ ∏ k, μ (f k)`: all tapes are
independent with law `μ`. -/
theorem tapeLaw_apply [Fintype K] (μ : PMF T) (f : K → T) :
    tapeLaw μ f = ∏ k, μ (f k) := by
  rw [tapeLaw, tapeLawOn_apply, if_pos (fun k hk => absurd (Finset.mem_univ k) hk)]

end Eager

section Lazy

variable [DecidableEq K]

/-- The stored tape of a key in a memo table (an association list, most recent entry first). -/
def memoLookup : List (K × T) → K → Option T
  | [], _ => none
  | (k', t) :: L, k => if k = k' then some t else memoLookup L k

/-- A key has no stored tape exactly when it is not a key of the memo table. -/
theorem memoLookup_eq_none_iff :
    ∀ (L : List (K × T)) (k : K), memoLookup L k = none ↔ k ∉ L.map Prod.fst
  | [], k => by simp [memoLookup]
  | (k', t) :: L, k => by
      by_cases h : k = k'
      · simp [memoLookup, h]
      · simp [memoLookup, h, memoLookup_eq_none_iff L k]

/-- The lazy run from the memo table `L`, which answers a query of a stored key with its stored
tape and a query of a new key with a fresh tape from `μ` that it then stores, and returns the
result together with the final memo table. -/
noncomputable def lazyRun (μ : PMF T) : Prog K T α → List (K × T) → PMF (α × List (K × T))
  | .ret a, L => PMF.pure (a, L)
  | .draw q c, L => q.bind fun b => lazyRun μ (c b) L
  | .query k c, L =>
      match memoLookup L k with
      | some t => lazyRun μ (c t) L
      | none => μ.bind fun t => lazyRun μ (c t) ((k, t) :: L)

/-- The lazy law: the law of the result of the lazy run from the empty memo table. -/
noncomputable def lazyLaw (μ : PMF T) (p : Prog K T α) : PMF α :=
  (lazyRun μ p []).map Prod.fst

/-- **Lazy run from a partial memo table**: if the memo table `L` agrees with `g`, stores only
tapes in the support of `μ` and has no key in the duplicate-free list `ks`, and every key the
program can query is stored or listed, then the lazy run from `L` has the law of the eager run
with the stored tapes on the memo keys and independent draws from `μ` on `ks`. -/
theorem lazyRun_map_fst (μ : PMF T) :
    ∀ (p : Prog K T α) (L : List (K × T)) (ks : List K) (g : K → T),
      p.KeysIn μ {k | k ∈ ks ∨ memoLookup L k ≠ none} → ks.Nodup →
      (∀ k ∈ ks, memoLookup L k = none) →
      (∀ k t, memoLookup L k = some t → g k = t ∧ t ∈ μ.support) →
      (lazyRun μ p L).map Prod.fst = (drawList μ ks g).bind fun f => runWith f p
  | .ret a, L, ks, g, _, _, _, _ => by
      rw [lazyRun, PMF.pure_map]
      simp only [runWith, PMF.bind_const]
  | .draw q c, L, ks, g, hK, hnd, hdisj, hg => by
      rw [lazyRun, PMF.map_bind]
      simp only [runWith]
      rw [bind_congr_on q fun b hb => lazyRun_map_fst μ (c b) L ks g (hK b hb) hnd hdisj hg]
      exact PMF.bind_comm _ _ _
  | .query x c, L, ks, g, hK, hnd, hdisj, hg => by
      obtain ⟨hxS, hKc⟩ := hK
      simp only [runWith]
      cases hx : memoLookup L x with
      | some t =>
        obtain ⟨hgx, ht⟩ := hg x t hx
        have hxks : x ∉ ks := fun h => by simp [hdisj x h] at hx
        simp only [lazyRun, hx]
        rw [lazyRun_map_fst μ (c t) L ks g (hKc t ht) hnd hdisj hg]
        refine bind_congr_on _ fun f hf => ?_
        rw [drawList_support μ ks g f hf x hxks, hgx]
      | none =>
        have hxks : x ∈ ks := by
          rcases hxS with h | h
          · exact h
          · exact absurd hx h
        simp only [lazyRun, hx]
        rw [PMF.map_bind, drawList_eq_bind μ ks g x hnd hxks, PMF.bind_bind]
        refine bind_congr_on μ fun t ht => ?_
        have hlook : ∀ k, memoLookup ((x, t) :: L) k = if k = x then some t else memoLookup L k :=
          fun k => rfl
        rw [lazyRun_map_fst μ (c t) ((x, t) :: L) (ks.erase x) (Function.update g x t) ?_
          (hnd.erase x) ?_ ?_]
        · refine bind_congr_on _ fun f hf => ?_
          rw [drawList_support μ _ _ f hf x (fun h => ((hnd.mem_erase_iff).1 h).1 rfl),
            Function.update_self]
        · refine KeysIn.mono ?_ (c t) (hKc t ht)
          intro k hk
          by_cases hkx : k = x
          · right
            simp [hlook, hkx]
          · rcases hk with hk | hk
            · exact Or.inl ((List.mem_erase_of_ne hkx).2 hk)
            · right
              rw [hlook, if_neg hkx]
              exact hk
        · intro k hk
          have hk' := (hnd.mem_erase_iff).1 hk
          rw [hlook, if_neg hk'.1]
          exact hdisj k hk'.2
        · intro k s hks
          by_cases hkx : k = x
          · subst hkx
            rw [hlook, if_pos rfl, Option.some.injEq] at hks
            subst hks
            exact ⟨Function.update_self _ _ _, ht⟩
          · rw [hlook, if_neg hkx] at hks
            rw [Function.update_of_ne hkx]
            exact hg k s hks

/-- **Lazy generation has the law of preassignment, for an arbitrary key type**: if the finite
key set `S` contains every key the program can query, then the lazy law equals the eager law
with independent tapes on `S`, whatever the fixed values `g` off `S`. -/
theorem eagerLawOn_eq_lazyLaw (μ : PMF T) (S : Finset K) (g : K → T) (p : Prog K T α)
    (hp : p.KeysIn μ ↑S) : eagerLawOn μ S g p = lazyLaw μ p := by
  rw [eagerLawOn, lazyLaw, tapeLawOn]
  refine (lazyRun_map_fst μ p [] S.toList g ?_ S.nodup_toList ?_ ?_).symm
  · exact KeysIn.mono (fun k hk => Or.inl (Finset.mem_toList.2 hk)) p hp
  · intro k _
    rfl
  · intro k t h
    simp [memoLookup] at h

/-- **Lazy generation has the law of independent preassignment of all tapes** (proof of
Lemma A.33, p.244): for a finite key type, the eager law equals the lazy law. -/
theorem eagerLaw_eq_lazyLaw [Fintype K] (μ : PMF T) (p : Prog K T α) :
    eagerLaw μ p = lazyLaw μ p :=
  eagerLawOn_eq_lazyLaw μ Finset.univ (fun _ => μ.support_nonempty.some) p
    (by rw [Finset.coe_univ]; exact keysIn_univ μ p)

/-- The lazy run adds at most `queryDepth p` entries to the memo table, one per generated
tape. -/
theorem length_le_of_mem_support_lazyRun (μ : PMF T) :
    ∀ (p : Prog K T α) (L : List (K × T)) (z : α × List (K × T)),
      z ∈ (lazyRun μ p L).support → (z.2.length : ℕ∞) ≤ L.length + p.queryDepth
  | .ret a, L, z, hz => by
      rw [lazyRun, PMF.mem_support_pure_iff] at hz
      subst hz
      simp
  | .draw q c, L, z, hz => by
      rw [lazyRun, PMF.mem_support_bind_iff] at hz
      obtain ⟨b, -, hb⟩ := hz
      refine (length_le_of_mem_support_lazyRun μ (c b) L z hb).trans ?_
      rw [queryDepth]
      exact add_le_add le_rfl (le_iSup (fun b => queryDepth (c b)) b)
  | .query x c, L, z, hz => by
      rw [queryDepth]
      cases hx : memoLookup L x with
      | some t =>
        simp only [lazyRun, hx] at hz
        refine (length_le_of_mem_support_lazyRun μ (c t) L z hz).trans ?_
        exact add_le_add le_rfl (le_add_left (le_iSup (fun t => queryDepth (c t)) t))
      | none =>
        simp only [lazyRun, hx] at hz
        rw [PMF.mem_support_bind_iff] at hz
        obtain ⟨t, -, ht⟩ := hz
        refine (length_le_of_mem_support_lazyRun μ (c t) ((x, t) :: L) z ht).trans ?_
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc]
        exact add_le_add le_rfl (add_le_add le_rfl (le_iSup (fun t => queryDepth (c t)) t))

/-- **Only polynomially many tapes** (proof of Lemma A.33, p.244): from the empty memo table,
the final memo table has at most `queryDepth p` entries. -/
theorem length_le_of_mem_support_lazyLaw (μ : PMF T) (p : Prog K T α)
    (z : α × List (K × T)) (hz : z ∈ (lazyRun μ p []).support) :
    (z.2.length : ℕ∞) ≤ p.queryDepth := by
  simpa using length_le_of_mem_support_lazyRun μ p [] z hz

/-- A new tape is stored only at the first query of its key: the memo keys stay distinct. -/
theorem nodup_keys_of_mem_support_lazyRun (μ : PMF T) :
    ∀ (p : Prog K T α) (L : List (K × T)) (z : α × List (K × T)),
      (L.map Prod.fst).Nodup → z ∈ (lazyRun μ p L).support → (z.2.map Prod.fst).Nodup
  | .ret a, L, z, hL, hz => by
      rw [lazyRun, PMF.mem_support_pure_iff] at hz
      subst hz
      exact hL
  | .draw q c, L, z, hL, hz => by
      rw [lazyRun, PMF.mem_support_bind_iff] at hz
      obtain ⟨b, -, hb⟩ := hz
      exact nodup_keys_of_mem_support_lazyRun μ (c b) L z hL hb
  | .query x c, L, z, hL, hz => by
      cases hx : memoLookup L x with
      | some t =>
        simp only [lazyRun, hx] at hz
        exact nodup_keys_of_mem_support_lazyRun μ (c t) L z hL hz
      | none =>
        simp only [lazyRun, hx] at hz
        rw [PMF.mem_support_bind_iff] at hz
        obtain ⟨t, -, ht⟩ := hz
        refine nodup_keys_of_mem_support_lazyRun μ (c t) ((x, t) :: L) z ?_ ht
        rw [List.map_cons, List.nodup_cons]
        exact ⟨(memoLookup_eq_none_iff L x).1 hx, hL⟩

end Lazy

end PurePrivacy1694.LazyCache
