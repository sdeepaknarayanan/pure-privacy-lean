import Solutions.KSA35

set_option autoImplicit false

/-!
# Algorithm A.37 as a function of one finite tape (layer [F])

Source: STOC 2027 submission 1694, Appendix A.4.9, Algorithm A.37 (Finite-bit private weak
recovery above KS), printed p.250; the lazy cache in the proof of Lemma A.33 (printed p.244); the
exact repair coin (A.60)–(A.61) before Lemma A.36 (printed p.249).

The algorithm is an ordinary Lean function `A37Finite.a37Run` of ONE tape of
`A37Finite.bitsA37 mS mT` fair bits, and `A37Finite.a37Run_law` proves that its law under the
uniform tape is exactly `A37Finite.a37Law`, the law about which the privacy and utility theorems
of `KSAlgorithmLaw`, `KSA35`, `KSA37Utility` are stated.

## Contents

1. **Tape reader.** `BitProg α`: programs that read fixed-size blocks of fair bits in order.
   `BitProg.law` draws every block independently; `BitProg.run` reads the blocks from the front of
   one list of bits. `BitProg.run_law`: if every path reads at most `T` bits (`BitProg.Fits`), the
   uniform tape of `T` bits gives `law` (the unused suffix is independent of what was read).
2. **Lazy cache on one tape.** `CacheProg K τ α` adds queries of a keyed cache. `CacheProg.run`
   reads the blocks in order and, at the FIRST query of a key only, a fresh block of `m` bits,
   stored and reused at later queries. `CacheProg.run_law`: its law is `LazyCache.lazyLaw` of the
   translated `LazyCache.Prog` (`CacheProg.toProg`: reads become uniform `draw`s);
   `CacheProg.run_law_eager`: with every queried key in a finite set `S`, it is the eager law with
   independent uniform tapes on `S` (`LazyCache.eagerLawOn_eq_lazyLaw`).
3. **Codecs and discrete measures.** `BitCodec X` reads a uniform element of `X` from a block of
   bits; uniform laws on products and powers (`prod_uniform_toMeasure`, `pi_uniform_toMeasure`),
   `fairBit_eq`, `tapeLaw_eq`, `ballTapeLaw_eq`; kernels of discrete laws
   (`toMeasure_bind_kernel`, `iterLaw_toMeasure`).
4. **The walk leaf.** `A37Finite.walkProg`: A.31 start tape, `N` steps (`stepProg`: lazy bit,
   A.31 proposal tape, `8 kW`-bit acceptance integer, exact support test, two cache values through
   `A37Inputs.cacheVal`), rounding coins. `finWalkLaw_eq` (the measure-level `finWalkLaw` as a
   discrete law, from `KSWalkSim.finiteBallStep_tape` and `KSWalkSim.coinLaw_dyadic`),
   `lawWith_walkProg` (preassigned tapes), `walk_run_law` (lazy cache on one tape `= cacheLaw`).
5. **The reference leaf.** `A37Finite.refProg`, `finRefLabelLaw_eq` (from
   `KSRefSim.finiteRefLabel_eq_tape`).
6. **Algorithm A.37.** `finalProg` (step 1: small sizes and the `29n`-bit `KS.repairCoin`),
   `pfinProg` (steps 2–3: exact zero test `certifiedTest` of the rational depth, dyadic coin
   `v̂`), `refBranchProg` (step 3: dyadic coin `ρ̂`, reference sampler or uniform signs),
   `certProg` (step 4: dyadic coin `λ̂`), `posProg` (step 5: sketch, cached walk), `a37Prog`
   (canonicalization and `KSGlue.canonicalToLabel`), `bitsA37`, `a37Run`, and the law identity
   `a37Run_law` (and `a37Run_law_dyadicFinite` for the instance of `KSA35`).

## Conventions and deviations

* The sketch type and the cache-tape type are read through equivalences
  `eS : Sk ≃ (Fin mS → Bool)` (the sign map (A.17) is such a type) and
  `eT : Tp ≃ (Fin mT → Bool)`.
* The walk is read from a segment of `walkBits mT` bits of the one tape, at a fixed offset; inside
  it the blocks are read in order and a cache tape is read only at the first query of its key. The
  budget counts two cache tapes per step (as if both queried keys were new); unused bits of the
  segment are skipped. Every step reads its lazy bit, proposal tape and acceptance integer, as the
  law-level step (`KSWalkSim.stepSrc`) does; the reference reads all `K_ref` proposal tapes.
* A key outside the key cube `keyBox` is not queried; it gets the public default tape
  `Classical.arbitrary Tp`, the value `cacheLaw` assigns off the cube (the "public cutoffs and
  defaults" of step 5). So the identity needs no key-cube hypothesis.
* The dyadic numerators of the acceptance and rounding coins are read off the evaluated values,
  `⌊p · 2^{8k}⌋` (`accNum`, `roundNumW`, `roundNumRef`); `DyadicData` makes them exact. The
  branch coins use the numerators `numV`, `numL`, `numR` of `A37Finite`.
* The function is noncomputable: it evaluates the A.31 evaluators and the support tests
  `y ∈ B(0,R)` on reals (`KSRefSim.mem_closedBall_iff_sq` is the `‖y‖² ≤ R²` form), with
  classical decidability. Computing them in rational arithmetic is layer [C].
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PurePrivacy1694.KSA37

noncomputable section

/-! ## Uniform laws on finite types -/

section Uniform

/-- The uniform law on blocks of `k` fair bits. -/
abbrev bitsLaw (k : ℕ) : PMF (Fin k → Bool) := PMF.uniformOfFintype (Fin k → Bool)

/-- The pushforward of a uniform law under an equivalence is uniform. -/
theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) (fun a ha => by
    rw [if_neg]; intro h; apply ha; rw [h, Equiv.symm_apply_apply])]
  rw [if_pos (by simp), PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
    Fintype.card_congr e]

/-- The uniform law on a product is the product of the uniform laws. -/
theorem uniform_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a (fun a' ha' => by
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr (fun b' => by
      rw [if_neg]; intro h; exact ha' (Prod.mk.inj h).1.symm), mul_zero])]
  rw [PMF.map_apply, tsum_eq_single b (fun b' hb' => by
    rw [if_neg]; intro h; exact hb' (Prod.mk.inj h).2.symm)]
  rw [if_pos rfl]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]

/-- Binding over a uniform product is iterated binding. -/
theorem uniform_prod_bind {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α × β → PMF γ) :
    (PMF.uniformOfFintype (α × β)).bind g =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => g (a, b) := by
  rw [uniform_prod, PMF.bind_bind]
  congr 1
  funext a
  rw [PMF.bind_map]
  rfl

/-- `k + m` uniform bits are `k` uniform bits followed by `m` independent uniform bits. -/
theorem bitsLaw_add_map {γ : Type*} (k m : ℕ) (g : (Fin (k + m) → Bool) → γ) :
    (bitsLaw (k + m)).map g =
      (bitsLaw k).bind fun b => (bitsLaw m).map fun r => g (Fin.append b r) := by
  rw [show bitsLaw (k + m) = (PMF.uniformOfFintype _).map (Fin.appendEquiv k m) from
    (uniform_map_equiv _).symm, PMF.map_comp, uniform_prod, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp]
  rfl

end Uniform

/-! ## Reading blocks from a list of bits -/

/-- The first `k` bits of a list (padded with `false`), as a block. -/
def takeBlock (k : ℕ) (l : List Bool) : Fin k → Bool := fun i => l.getD i false

/-- Reading a block from the front of a list returns that block. -/
theorem takeBlock_ofFn_append {k : ℕ} (b : Fin k → Bool) (l : List Bool) :
    takeBlock k (List.ofFn b ++ l) = b := by
  funext i
  unfold takeBlock
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- Dropping a block from the front of a list. -/
theorem drop_ofFn_append {k : ℕ} (b : Fin k → Bool) (l : List Bool) :
    (List.ofFn b ++ l).drop k = l :=
  List.drop_left' (by simp)

/-! ## Programs that read fixed-size blocks of bits -/

/-- A program that reads fixed-size blocks of fair bits in order and returns a value:
`ret a` returns `a`, and `read k c` reads the next `k` bits `b` and continues with `c b`. -/
inductive BitProg (α : Type) : Type
  | ret : α → BitProg α
  | read (k : ℕ) : ((Fin k → Bool) → BitProg α) → BitProg α

namespace BitProg

variable {α β : Type}

/-- The law of a program when every block read is an independent uniform draw. -/
def law : BitProg α → PMF α
  | ret a => PMF.pure a
  | read k c => (bitsLaw k).bind fun b => law (c b)

/-- Running a program on one list of bits: the blocks are read in order from the front. -/
def run : BitProg α → List Bool → α
  | ret a, _ => a
  | read k c, l => run (c (takeBlock k l)) (l.drop k)

/-- `p.Fits T`: on every path, the program reads at most `T` bits in total. -/
def Fits : BitProg α → ℕ → Prop
  | ret _, _ => True
  | read k c, T => k ≤ T ∧ ∀ b, Fits (c b) (T - k)

/-- Sequential composition. -/
def bind : BitProg α → (α → BitProg β) → BitProg β
  | ret a, f => f a
  | read k c, f => read k fun b => bind (c b) f

/-- Post-composition with a function. -/
def map (f : α → β) (p : BitProg α) : BitProg β := p.bind fun a => ret (f a)

/-- A larger budget fits. -/
theorem Fits.mono : ∀ {p : BitProg α} {T T' : ℕ}, p.Fits T → T ≤ T' → p.Fits T'
  | ret _, _, _, _, _ => trivial
  | read _ c, _, _, h, hT => ⟨h.1.trans hT, fun b => Fits.mono (p := c b) (h.2 b) (by omega)⟩

/-- A read followed by programs that fit in `T` fits in `k + T`. -/
theorem fits_read {k T : ℕ} {c : (Fin k → Bool) → BitProg α} (h : ∀ b, (c b).Fits T) :
    (read k c).Fits (k + T) :=
  ⟨Nat.le_add_right k T, fun b => by rw [Nat.add_sub_cancel_left]; exact h b⟩

/-- Budgets add under composition. -/
theorem Fits.bind : ∀ {p : BitProg α} {f : α → BitProg β} {T₁ T₂ : ℕ}, p.Fits T₁ →
    (∀ a, (f a).Fits T₂) → (p.bind f).Fits (T₁ + T₂)
  | ret a, _, _, _, _, hf => (hf a).mono (Nat.le_add_left _ _)
  | read k c, f, T₁, T₂, h, hf =>
      ⟨h.1.trans (Nat.le_add_right _ _), fun b => by
        have hk := h.1
        have := Fits.bind (p := c b) (f := f) (h.2 b) hf
        rw [show T₁ + T₂ - k = T₁ - k + T₂ by omega]
        exact this⟩

/-- The law of a composition. -/
theorem law_bind : ∀ (p : BitProg α) (f : α → BitProg β),
    (p.bind f).law = p.law.bind fun a => (f a).law
  | ret a, f => by simp [BitProg.bind, law]
  | read k c, f => by
      simp only [BitProg.bind, law, PMF.bind_bind]
      congr 1
      funext b
      exact law_bind (c b) f

/-- The law of a post-composition. -/
theorem law_map (f : α → β) (p : BitProg α) : (p.map f).law = p.law.map f := by
  rw [map, law_bind, ← PMF.bind_pure_comp]
  rfl

/-- **The tape reader.** If every path reads at most `T` bits, running the program on one
uniform tape of `T` bits has the law obtained by drawing every block independently: the
unused suffix of the tape is independent of everything that was read. -/
theorem run_law : ∀ (p : BitProg α) {T : ℕ}, p.Fits T →
    (bitsLaw T).map (fun t => p.run (List.ofFn t)) = p.law
  | ret a, T, _ => PMF.map_const _ _
  | read k c, T, h => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.1
      rw [bitsLaw_add_map]
      simp only [run, law, List.ofFn_fin_append, takeBlock_ofFn_append, drop_ofFn_append]
      congr 1
      funext b
      have hb := h.2 b
      rw [Nat.add_sub_cancel_left] at hb
      exact run_law (c b) hb

end BitProg

/-! ## Programs with a lazily generated keyed cache -/

/-- A program that reads fixed-size blocks of fair bits and queries a keyed cache of tapes:
`read k c` reads the next `k` bits, `query x c` continues with the tape stored at key `x`. -/
inductive CacheProg (K τ α : Type) : Type
  | ret : α → CacheProg K τ α
  | read (k : ℕ) : ((Fin k → Bool) → CacheProg K τ α) → CacheProg K τ α
  | query : K → (τ → CacheProg K τ α) → CacheProg K τ α

namespace CacheProg

variable {K τ α : Type}

/-- The program of `LazyCache` with the same structure: a block read is a `draw` from the
uniform law on blocks, a cache query is a `query`. -/
def toProg : CacheProg K τ α → LazyCache.Prog K τ α
  | ret a => .ret a
  | read k c => .draw (bitsLaw k) fun b => toProg (c b)
  | query x c => .query x fun t => toProg (c t)

/-- The law of the program with the preassigned tape function `f` (eager semantics): every
block read is an independent uniform draw and the query of `x` is answered by `f x`. -/
def lawWith (f : K → τ) : CacheProg K τ α → PMF α
  | ret a => PMF.pure a
  | read k c => (bitsLaw k).bind fun b => lawWith f (c b)
  | query x c => lawWith f (c (f x))

/-- The eager run of the translated program is `lawWith`. -/
theorem runWith_toProg (f : K → τ) :
    ∀ p : CacheProg K τ α, LazyCache.runWith f (toProg p) = p.lawWith f
  | ret _ => rfl
  | read k c => by
      simp only [toProg, LazyCache.runWith, lawWith]
      congr 1
      funext b
      exact runWith_toProg f (c b)
  | query x c => by
      simp only [toProg, LazyCache.runWith, lawWith]
      exact runWith_toProg f (c (f x))

/-- `p.QueriesIn S`: every key that the program can query lies in `S`. -/
def QueriesIn (S : Set K) : CacheProg K τ α → Prop
  | ret _ => True
  | read _ c => ∀ b, QueriesIn S (c b)
  | query x c => x ∈ S ∧ ∀ t, QueriesIn S (c t)

/-- A program that queries only keys of `S` has the `KeysIn` property for every tape law. -/
theorem keysIn_toProg (μ : PMF τ) (S : Set K) :
    ∀ p : CacheProg K τ α, p.QueriesIn S → (toProg p).KeysIn μ S
  | ret _, _ => trivial
  | read _ c, h => fun b _ => keysIn_toProg μ S (c b) (h b)
  | query _ c, h => ⟨h.1, fun t _ => keysIn_toProg μ S (c t) (h.2 t)⟩

/-- `p.Fits m T`: on every path, the block reads and one block of `m` bits per query (as if
every query were the first query of its key) take at most `T` bits in total. -/
def Fits (m : ℕ) : CacheProg K τ α → ℕ → Prop
  | ret _, _ => True
  | read k c, T => k ≤ T ∧ ∀ b, Fits m (c b) (T - k)
  | query _ c, T => m ≤ T ∧ ∀ t, Fits m (c t) (T - m)

/-- A larger budget fits. -/
theorem Fits.mono {m : ℕ} : ∀ {p : CacheProg K τ α} {T T' : ℕ}, p.Fits m T → T ≤ T' →
    p.Fits m T'
  | ret _, _, _, _, _ => trivial
  | read _ c, _, _, h, hT => ⟨h.1.trans hT, fun b => Fits.mono (p := c b) (h.2 b) (by omega)⟩
  | query _ c, _, _, h, hT => ⟨h.1.trans hT, fun t => Fits.mono (p := c t) (h.2 t) (by omega)⟩

variable [DecidableEq K]

/-- **The lazy cache on one tape.** Run the program on one list of bits with the memo table
`L`: a block read takes the next `k` bits; the query of a stored key returns the stored tape
and reads nothing; the query of a new key reads the next `m` bits, decodes them by `dec`,
stores the tape and continues with it. -/
def runMemo (m : ℕ) (dec : (Fin m → Bool) → τ) :
    CacheProg K τ α → List (K × τ) → List Bool → α
  | ret a, _, _ => a
  | read k c, L, l => runMemo m dec (c (takeBlock k l)) L (l.drop k)
  | query x c, L, l =>
      match LazyCache.memoLookup L x with
      | some t => runMemo m dec (c t) L l
      | none => runMemo m dec (c (dec (takeBlock m l))) ((x, dec (takeBlock m l)) :: L) (l.drop m)

/-- The run on one list of bits from the empty memo table. -/
def run (m : ℕ) (dec : (Fin m → Bool) → τ) (p : CacheProg K τ α) (l : List Bool) : α :=
  runMemo m dec p [] l

/-- **One tape gives the lazy law, from any memo table.** If every path fits in `T` bits,
running the program on one uniform tape of `T` bits from the memo table `L` has the law of the
lazy run of `LazyCache` from `L` with tapes `dec(b)`, `b` uniform on `m` bits. -/
theorem runMemo_law (m : ℕ) (dec : (Fin m → Bool) → τ) :
    ∀ (p : CacheProg K τ α) (L : List (K × τ)) {T : ℕ}, p.Fits m T →
      (bitsLaw T).map (fun t => runMemo m dec p L (List.ofFn t)) =
        (LazyCache.lazyRun ((bitsLaw m).map dec) (toProg p) L).map Prod.fst
  | ret a, L, T, _ => by
      simp only [runMemo, toProg, LazyCache.lazyRun, PMF.pure_map]
      exact PMF.map_const _ _
  | read k c, L, T, h => by
      obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le h.1
      rw [bitsLaw_add_map]
      simp only [runMemo, List.ofFn_fin_append, takeBlock_ofFn_append, drop_ofFn_append,
        toProg, LazyCache.lazyRun, PMF.map_bind]
      congr 1
      funext b
      have hb := h.2 b
      rw [Nat.add_sub_cancel_left] at hb
      exact runMemo_law m dec (c b) L hb
  | query x c, L, T, h => by
      cases hx : LazyCache.memoLookup L x with
      | some t =>
        simp only [runMemo, hx, toProg, LazyCache.lazyRun]
        exact runMemo_law m dec (c t) L ((h.2 t).mono (Nat.sub_le T m))
      | none =>
        obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le h.1
        rw [bitsLaw_add_map]
        simp only [runMemo, hx, List.ofFn_fin_append, takeBlock_ofFn_append, drop_ofFn_append,
          toProg, LazyCache.lazyRun, PMF.map_bind, PMF.bind_map]
        congr 1
        funext b
        have hb := h.2 (dec b)
        rw [Nat.add_sub_cancel_left] at hb
        exact runMemo_law m dec (c (dec b)) ((x, dec b) :: L) hb

/-- **The bridge to `KSLazyCache`.** Running a program on ONE uniform tape of `T` bits, with
block reads taken in order and a fresh block of `m` bits read only at the first query of each
key (decoded by `dec`, reused afterwards), has the lazy law `LazyCache.lazyLaw`. -/
theorem run_law (m : ℕ) (dec : (Fin m → Bool) → τ) (p : CacheProg K τ α) {T : ℕ}
    (hp : p.Fits m T) :
    (bitsLaw T).map (fun t => p.run m dec (List.ofFn t)) =
      LazyCache.lazyLaw ((bitsLaw m).map dec) (toProg p) :=
  runMemo_law m dec p [] hp

/-- **One tape gives the preassigned cache.** With tapes encoded by `e : τ ≃ (Fin m → Bool)`
and every queried key in the finite set `S`, the one-tape run has the eager law: independent
uniform tapes on `S`, the values of `g` off `S` (`LazyCache.eagerLawOn_eq_lazyLaw`). -/
theorem run_law_eager [Fintype τ] [Nonempty τ] {m : ℕ} (e : τ ≃ (Fin m → Bool)) (S : Finset K)
    (g : K → τ) (p : CacheProg K τ α) {T : ℕ} (hp : p.Fits m T) (hq : p.QueriesIn ↑S) :
    (bitsLaw T).map (fun t => p.run m e.symm (List.ofFn t)) =
      (LazyCache.tapeLawOn (PMF.uniformOfFintype τ) S g).bind fun f => p.lawWith f := by
  rw [run_law m e.symm p hp, uniform_map_equiv,
    ← LazyCache.eagerLawOn_eq_lazyLaw _ S g _ (keysIn_toProg _ _ p hq), LazyCache.eagerLawOn]
  congr 1
  funext f
  exact runWith_toProg f p

end CacheProg

/-! ## Codecs: finite types read from blocks of bits -/

/-- An encoding of a type by blocks of `bits` bits; the uniform law on the type is read from
`bits` fair bits. -/
structure BitCodec (X : Type) where
  /-- The number of bits. -/
  bits : ℕ
  /-- The encoding. -/
  equiv : X ≃ (Fin bits → Bool)

namespace BitCodec

/-- One bit. -/
def bool : BitCodec Bool := ⟨1, (Equiv.funUnique (Fin 1) Bool).symm⟩

/-- A uniform integer below `2^k` from `k` bits (the little-endian `blockEquivFin`). -/
def pow2 (k : ℕ) : BitCodec (Fin (2 ^ k)) := ⟨k, (SBM1694FiniteWalk.blockEquivFin k).symm⟩

/-- A pair: the bits of the first component, then those of the second. -/
def prod {X Y : Type} (a : BitCodec X) (b : BitCodec Y) : BitCodec (X × Y) :=
  ⟨a.bits + b.bits, (a.equiv.prodCongr b.equiv).trans (Fin.appendEquiv _ _)⟩

/-- A tuple of `p` components, read one after the other. -/
def pi {X : Type} (p : ℕ) (a : BitCodec X) : BitCodec (Fin p → X) :=
  ⟨p * a.bits, (Equiv.arrowCongr (Equiv.refl _) a.equiv).trans
    ((Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))⟩

/-- The uniform law of a type with a codec is the decoded uniform law on its bits. -/
theorem uniform_eq {X : Type} [Fintype X] [Nonempty X] (c : BitCodec X) :
    (bitsLaw c.bits).map c.equiv.symm = PMF.uniformOfFintype X :=
  uniform_map_equiv _

end BitCodec

namespace BitProg

variable {α β X : Type}

/-- Read one value of a type with a codec. -/
def readU (c : BitCodec X) (k : X → BitProg α) : BitProg α := read c.bits fun b => k (c.equiv.symm b)

/-- Reading a coded value draws it uniformly. -/
theorem law_readU [Fintype X] [Nonempty X] (c : BitCodec X) (k : X → BitProg α) :
    (readU c k).law = (PMF.uniformOfFintype X).bind fun x => (k x).law := by
  rw [← c.uniform_eq, PMF.bind_map]
  rfl

/-- Budget of a coded read. -/
theorem fits_readU (c : BitCodec X) {k : X → BitProg α} {T : ℕ} (h : ∀ x, (k x).Fits T) :
    (readU c k).Fits (c.bits + T) :=
  fits_read fun _ => h _

/-- A single read followed by a return fits in the size of the read. -/
theorem fits_read_ret {k : ℕ} (g : (Fin k → Bool) → α) : (read k fun b => ret (g b)).Fits k :=
  ⟨le_rfl, fun _ => trivial⟩

/-- Budget of a post-composition. -/
theorem Fits.map {p : BitProg α} {T : ℕ} (f : α → β) (h : p.Fits T) : (p.map f).Fits T :=
  Fits.bind (T₂ := 0) h fun _ => trivial

end BitProg

namespace CacheProg

variable {K τ α X : Type}

/-- Read one value of a type with a codec. -/
def readU (c : BitCodec X) (k : X → CacheProg K τ α) : CacheProg K τ α :=
  read c.bits fun b => k (c.equiv.symm b)

/-- Reading a coded value draws it uniformly (eager semantics). -/
theorem lawWith_readU [Fintype X] [Nonempty X] (f : K → τ) (c : BitCodec X)
    (k : X → CacheProg K τ α) :
    (readU c k).lawWith f = (PMF.uniformOfFintype X).bind fun x => (k x).lawWith f := by
  rw [← c.uniform_eq, PMF.bind_map]
  rfl

/-- Budget of a coded read. -/
theorem fits_readU {m : ℕ} (c : BitCodec X) {k : X → CacheProg K τ α} {T : ℕ}
    (h : ∀ x, (k x).Fits m T) : (readU c k).Fits m (c.bits + T) :=
  ⟨Nat.le_add_right _ _, fun b => by rw [Nat.add_sub_cancel_left]; exact h _⟩

/-- A coded read queries only what its continuations query. -/
theorem queriesIn_readU {S : Set K} (c : BitCodec X) {k : X → CacheProg K τ α}
    (h : ∀ x, (k x).QueriesIn S) : (readU c k).QueriesIn S :=
  fun _ => h _

end CacheProg

/-! ## Discrete laws as measures -/

section MeasureBridge

private lemma uniform_toMeasure_singleton {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) :
    (PMF.uniformOfFintype X).toMeasure {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformOfFintype_apply]

/-- The product of uniform laws is the uniform law on the product. -/
theorem prod_uniform_toMeasure {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] :
    (PMF.uniformOfFintype X).toMeasure.prod (PMF.uniformOfFintype Y).toMeasure =
      (PMF.uniformOfFintype (X × Y)).toMeasure := by
  apply Measure.ext_iff_singleton.mpr
  rintro ⟨x, y⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniform_toMeasure_singleton,
    uniform_toMeasure_singleton, Set.singleton_prod_singleton, uniform_toMeasure_singleton,
    Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]

/-- The power of a uniform law is the uniform law on functions. -/
theorem pi_uniform_toMeasure {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    Measure.pi (fun _ : ι => (PMF.uniformOfFintype X).toMeasure) =
      (PMF.uniformOfFintype (ι → X)).toMeasure := by
  apply Measure.ext_iff_singleton.mpr
  intro f
  rw [← Set.univ_pi_singleton f, Measure.pi_pi]
  simp only [uniform_toMeasure_singleton]
  rw [Set.univ_pi_singleton, uniform_toMeasure_singleton, Finset.prod_const, Finset.card_univ,
    ← ENNReal.inv_pow, Fintype.card_fun, Nat.cast_pow]

/-- The fair lazy bit is the uniform law on `Bool`. -/
theorem fairBit_eq : KSWalkSim.fairBit = (PMF.uniformOfFintype Bool).toMeasure := by
  apply Measure.ext_iff_singleton.mpr
  intro b
  rw [uniform_toMeasure_singleton, KSWalkSim.fairBit, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

/-- Binding a discrete law with a kernel of discrete laws is the discrete bind. -/
theorem toMeasure_bind_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (p : PMF X) (κ : X → PMF Y) (K : Kernel X Y)
    (hK : ∀ x, K x = (κ x).toMeasure) : p.toMeasure.bind K = (p.bind κ).toMeasure := by
  ext s hs
  rw [Measure.bind_apply hs K.measurable.aemeasurable, PMF.toMeasure_bind_apply _ _ _ hs,
    ← p.restrict_toMeasure_support, lintegral_countable _ p.support_countable]
  rw [← tsum_subtype_eq_of_support_subset (s := p.support)
    (f := fun a => p a * (κ a).toMeasure s) (fun a ha => by
      simp only [Function.mem_support] at ha
      exact (PMF.mem_support_iff _ _).mpr (left_ne_zero_of_mul ha))]
  refine tsum_congr fun a => ?_
  rw [hK, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

/-- Iterates of a discrete kernel from a discrete law. -/
def iterPMF {Z : Type*} (κ : Z → PMF Z) (p : PMF Z) : ℕ → PMF Z
  | 0 => p
  | m + 1 => (iterPMF κ p m).bind κ

/-- The measure iterates of a kernel of discrete laws are the discrete iterates. -/
theorem iterLaw_toMeasure {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (K : Kernel Z Z) (κ : Z → PMF Z) (hK : ∀ z, K z = (κ z).toMeasure) (p : PMF Z) :
    ∀ m, KSWalkSim.iterLaw K p.toMeasure m = (iterPMF κ p m).toMeasure
  | 0 => rfl
  | m + 1 => by
      rw [KSWalkSim.iterLaw_succ, iterLaw_toMeasure K κ hK p m, toMeasure_bind_kernel _ _ K hK]
      rfl

/-- Iterates commute with a mixture of starting laws. -/
theorem iterPMF_bind {X Z : Type*} (κ : Z → PMF Z) (p : PMF X) (g : X → PMF Z) :
    ∀ m, iterPMF κ (p.bind g) m = p.bind fun x => iterPMF κ (g x) m
  | 0 => rfl
  | m + 1 => by simp only [iterPMF, iterPMF_bind κ p g m, PMF.bind_bind]

end MeasureBridge

/-! ## The tapes of Algorithm A.37 -/

section TapeTypes

/-- The A.31 Gaussian tape at precision `q`: one pair of `8q`-bit integers per Box–Muller pair. -/
abbrev GaussTape (n q : ℕ) : Type :=
  Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize q) × Fin (KSFinite.gridSize q)

/-- The A.31 uniform-ball tape at precision `q`: the Gaussian tape and one more `8q`-bit
integer. -/
abbrev BallTape (n q : ℕ) : Type := GaussTape n q × Fin (KSFinite.gridSize q)

/-- The tape of one walk step: lazy bit, A.31 proposal tape, `8c`-bit acceptance integer. -/
abbrev StepTape (n q c : ℕ) : Type := Bool × BallTape n q × Fin (KSFinite.gridSize c)

/-- The tape of `n` rounding coins: one `8c`-bit integer per coordinate. -/
abbrev CoinTape (n c : ℕ) : Type := Fin n → Fin (KSFinite.gridSize c)

/-- The tape of the reference sampler: one A.31 Gaussian tape per proposal. -/
abbrev RefTape (n q K : ℕ) : Type := Fin K → GaussTape n q

/-- Bits of a Gaussian tape. -/
def gaussBits (n q : ℕ) : ℕ := KSFinite.numPairs n * (16 * q)

/-- Bits of a uniform-ball tape. -/
def ballBits (n q : ℕ) : ℕ := gaussBits n q + 8 * q

/-- Bits of one walk step. -/
def stepBits (n q c : ℕ) : ℕ := 1 + ballBits n q + 8 * c

/-- Bits of `n` rounding coins. -/
def coinBits (n c : ℕ) : ℕ := n * (8 * c)

/-- Bits of the reference proposals. -/
def refBits (n q K : ℕ) : ℕ := K * gaussBits n q

/-- The codec of a Gaussian tape. -/
def gaussCodec (n q : ℕ) : BitCodec (GaussTape n q) :=
  BitCodec.pi _ (BitCodec.prod (BitCodec.pow2 (8 * q)) (BitCodec.pow2 (8 * q)))

/-- The codec of a uniform-ball tape. -/
def ballCodec (n q : ℕ) : BitCodec (BallTape n q) := BitCodec.prod (gaussCodec n q) (BitCodec.pow2 (8 * q))

/-- The codec of a step tape. -/
def stepCodec (n q c : ℕ) : BitCodec (StepTape n q c) :=
  BitCodec.prod BitCodec.bool (BitCodec.prod (ballCodec n q) (BitCodec.pow2 (8 * c)))

/-- The codec of the rounding coins. -/
def coinCodec (n c : ℕ) : BitCodec (CoinTape n c) := BitCodec.pi n (BitCodec.pow2 (8 * c))

/-- The codec of the reference tapes. -/
def refCodec (n q K : ℕ) : BitCodec (RefTape n q K) := BitCodec.pi K (gaussCodec n q)

/-- Bit count of the Gaussian codec. -/
theorem gaussCodec_bits (n q : ℕ) : (gaussCodec n q).bits = gaussBits n q := by
  simp only [gaussCodec, BitCodec.pi, BitCodec.prod, BitCodec.pow2, gaussBits]
  ring

/-- Bit count of the ball codec. -/
theorem ballCodec_bits (n q : ℕ) : (ballCodec n q).bits = ballBits n q := by
  simp only [ballCodec, BitCodec.prod, BitCodec.pow2, ballBits, gaussCodec_bits]

/-- Bit count of the step codec. -/
theorem stepCodec_bits (n q c : ℕ) : (stepCodec n q c).bits = stepBits n q c := by
  simp only [stepCodec, BitCodec.prod, BitCodec.pow2, BitCodec.bool, stepBits, ballCodec_bits]
  ring

/-- Bit count of the coin codec. -/
theorem coinCodec_bits (n c : ℕ) : (coinCodec n c).bits = coinBits n c := rfl

/-- Bit count of the reference codec. -/
theorem refCodec_bits (n q K : ℕ) : (refCodec n q K).bits = refBits n q K := by
  simp only [refCodec, BitCodec.pi, refBits, gaussCodec_bits]

/-- The A.31 tape law is uniform on Gaussian tapes. -/
theorem tapeLaw_eq (n q : ℕ) :
    KSFinite.tapeLaw q n = (PMF.uniformOfFintype (GaussTape n q)).toMeasure := by
  unfold KSFinite.tapeLaw KSFinite.unifFin
  rw [prod_uniform_toMeasure, pi_uniform_toMeasure]

/-- The A.31 ball-tape law is uniform on ball tapes. -/
theorem ballTapeLaw_eq (n q : ℕ) :
    KSFinite.ballTapeLaw q n = (PMF.uniformOfFintype (BallTape n q)).toMeasure := by
  unfold KSFinite.ballTapeLaw
  rw [tapeLaw_eq, KSFinite.unifFin, prod_uniform_toMeasure]

private lemma run_measurable_roundU (q : ℕ) : Measurable (KSFinite.roundU q) := by
  have : KSFinite.roundU q = (fun m : ℕ => (⟨min (m - 1) (KSFinite.gridSize q - 1),
      by have : 0 < KSFinite.gridSize q := by positivity
         omega⟩ : Fin (KSFinite.gridSize q))) ∘
      (fun u : ℝ => ⌈(KSFinite.gridSize q : ℝ) * u⌉₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_ceil (measurable_const_mul _))

private lemma run_measurable_roundV (q : ℕ) : Measurable (KSFinite.roundV q) := by
  have : KSFinite.roundV q = (fun m : ℕ => (⟨min m (KSFinite.gridSize q - 1),
      by have : 0 < KSFinite.gridSize q := by positivity
         omega⟩ : Fin (KSFinite.gridSize q))) ∘
      (fun v : ℝ => ⌊(KSFinite.gridSize q : ℝ) * v⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_floor (measurable_const_mul _))

private lemma run_measurable_ballTapeOf (q d : ℕ) : Measurable (KSFinite.ballTapeOf q d) := by
  have ht : Measurable (KSFinite.tapeOf q d) :=
    measurable_pi_lambda _ (fun j =>
      ((run_measurable_roundU q).comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
        ((run_measurable_roundV q).comp (measurable_snd.comp (measurable_pi_apply j))))
  exact ht.prodMap (run_measurable_roundU q)

end TapeTypes

/-! ## The finite cached walk as a lazy-cache program -/

/-- The walk's programs: keys are grid keys, tapes are cache tapes. -/
abbrev WalkProg (n : ℕ) (Tp α : Type) : Type := CacheProg (Fin n → ℤ) Tp α

private lemma floor_grid {G : ℕ} [NeZero G] {x : ℝ} {a : ℕ} (hx : x = (a : ℝ) / G) :
    ⌊x * G⌋₊ = a := by
  rw [hx, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne G)), Nat.floor_natCast]

private lemma bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext c
  simp only [PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases hb : p b = 0
  · simp [hb]
  · rw [h b ((PMF.mem_support_iff _ _).2 hb)]

namespace A37Inputs

variable {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)

/-- **One cache value** `α L_ω(g)` (A.40): the query of the tape of key `g` when `g` lies in the
key cube, the public default tape otherwise; the continuation receives the scaled estimate. -/
def cacheVal [Nonempty Tp] {α : Type} (G : KSMain.Graph n) (T : Sk) (g : Fin n → ℤ)
    (c : ℝ → WalkProg n Tp α) : WalkProg n Tp α :=
  if g ∈ I.keyBox then .query g fun t => c (I.α * I.field G T g t)
  else c (I.α * I.field G T g (Classical.arbitrary Tp))

/-- With preassigned tapes that are the default off the key cube, a cache value is the cached
field. -/
theorem lawWith_cacheVal [Nonempty Tp] {α : Type} (f : (Fin n → ℤ) → Tp)
    (hf : ∀ g ∉ I.keyBox, f g = Classical.arbitrary Tp) (G : KSMain.Graph n) (T : Sk)
    (g : Fin n → ℤ) (c : ℝ → WalkProg n Tp α) :
    (I.cacheVal G T g c).lawWith f = (c (I.cachedField G T f g)).lawWith f := by
  unfold cacheVal cachedField
  split_ifs with hg
  · rfl
  · rw [hf g hg]

/-- Budget of a cache value: at most one block of `m` bits. -/
theorem fits_cacheVal [Nonempty Tp] {α : Type} {m R : ℕ} (G : KSMain.Graph n) (T : Sk)
    (g : Fin n → ℤ) {c : ℝ → WalkProg n Tp α} (h : ∀ v, (c v).Fits m R) :
    (I.cacheVal G T g c).Fits m (m + R) := by
  unfold cacheVal
  split_ifs
  · exact ⟨Nat.le_add_right _ _, fun _ => by rw [Nat.add_sub_cancel_left]; exact h _⟩
  · exact (h _).mono (Nat.le_add_left _ _)

/-- A cache value queries only keys of the key cube. -/
theorem queriesIn_cacheVal [Nonempty Tp] {α : Type} (G : KSMain.Graph n) (T : Sk)
    (g : Fin n → ℤ) {c : ℝ → WalkProg n Tp α} (h : ∀ v, (c v).QueriesIn ↑I.keyBox) :
    (I.cacheVal G T g c).QueriesIn ↑I.keyBox := by
  unfold cacheVal
  split_ifs with hg
  · exact ⟨hg, fun _ => h _⟩
  · exact h _

end A37Inputs

namespace A37Finite

variable {n : ℕ} {Sk Tp : Type} {I : A37Inputs n Sk Tp} (F : A37Finite I)

section Walk

/-- The numerator `a` of the acceptance coin `a/2^{8 kW}` (exact when the coin is dyadic). -/
def accNum (L L' : ℝ) : ℕ := ⌊F.accEval L L' * (KSFinite.gridSize F.kW : ℝ)⌋₊

/-- The numerators of the walk's rounding coins (A.46). -/
def roundNumW (y : Cited.E n) (i : Fin n) : ℕ := ⌊F.rProbW y i * (KSFinite.gridSize F.kW : ℝ)⌋₊

/-- The numerators of the reference's rounding coins (A.46). -/
def roundNumRef (y : Cited.E n) (i : Fin n) : ℕ :=
  ⌊F.rProbRef y i * (KSFinite.gridSize F.kRef : ℝ)⌋₊

/-- With dyadic data, the acceptance coin is `accNum/2^{8 kW}`. -/
theorem accEval_eq (hD : F.DyadicData) (L L' : ℝ) :
    F.accEval L L' = (F.accNum L L' : ℝ) / KSFinite.gridSize F.kW := by
  obtain ⟨-, -, -, -, -, -, -, -, hacc, -⟩ := hD
  obtain ⟨a, -, ha⟩ := hacc L L'
  unfold accNum
  rw [ha, floor_grid rfl]

/-- With dyadic data, the evaluated acceptance probabilities are dyadic. -/
theorem coinProb_eq (hD : F.DyadicData) (a : (Fin n → ℤ) → ℝ) :
    F.coinProb a = fun g g' => (F.accNum (a g) (a g') : ℝ) / KSFinite.gridSize F.kW := by
  funext g g'
  exact F.accEval_eq hD (a g) (a g')

/-- The start point of the walk computed from its A.31 tape (radius `R`). -/
def startOf (t : BallTape n F.qR) : Cited.E n :=
  KSFinite.finiteBall n I.R (F.approx₀ t.1) (F.ahat₀ t.2) (F.Dn₀ (F.approx₀ t.1))

/-- The proposal increment computed from its A.31 tape (radius `ℓ`). -/
def propOf (t : BallTape n F.qℓ) : Cited.E n :=
  KSFinite.finiteBall n I.ℓ (F.approx t.1) (F.ahat t.2) (F.Dn (F.approx t.1))

/-- The law of one finite walk step from `y` for the field `a`: the step tape is uniform. -/
def stepPMF (a : (Fin n → ℤ) → ℝ) (y : Cited.E n) : PMF (Cited.E n) :=
  (PMF.uniformOfFintype (StepTape n F.qℓ F.kW)).map
    (KSWalkSim.finiteStepTape I.hy I.R F.propOf F.kW (fun g g' => F.accNum (a g) (a g')) y)

/-- The law of the walk's rounding coins at `y`. -/
def roundPMFW (y : Cited.E n) : PMF (Fin n → Bool) :=
  (PMF.uniformOfFintype (CoinTape n F.kW)).map fun ks i => decide ((ks i : ℕ) < F.roundNumW y i)

/-- With dyadic data, the finite step kernel of Lemma A.33 is the discrete step law. -/
theorem finKernel_eq (hD : F.DyadicData) (a : (Fin n → ℤ) → ℝ) (y : Cited.E n) :
    F.finKernel a y = (F.stepPMF a y).toMeasure := by
  rw [F.finKernel_apply, F.coinProb_eq hD a]
  refine (KSWalkSim.finiteBallStep_tape I.ℓ F.qℓ F.approx F.ahat F.Dn F.kW
    (fun g g' => F.accNum (a g) (a g')) I.hy I.R y).trans ?_
  rw [fairBit_eq, ballTapeLaw_eq, KSFinite.unifFin, prod_uniform_toMeasure,
    prod_uniform_toMeasure, PMF.toMeasure_map _ _ (measurable_of_countable _)]
  rfl

/-- With dyadic data, the walk's rounding kernel is the discrete coin law. -/
theorem roundKernelW_eq (hD : F.DyadicData) (y : Cited.E n) :
    F.roundKernelW y = (F.roundPMFW y).toMeasure := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hW, -⟩ := hD
  have hp : F.rProbW y = fun i => (F.roundNumW y i : ℝ) / KSFinite.gridSize F.kW := by
    funext i
    obtain ⟨a, -, ha⟩ := hW y i
    unfold roundNumW
    rw [ha, floor_grid rfl]
  rw [F.roundKernelW_apply, hp, KSWalkSim.coinLaw_dyadic, KSFinite.unifFin, pi_uniform_toMeasure,
    PMF.toMeasure_map _ _ (measurable_of_countable _)]
  rfl

/-- The start law of the finite walk is the start point of a uniform ball tape. -/
theorem startLaw_eq :
    (KSFinite.ballInputLaw n).map F.startSource =
      ((PMF.uniformOfFintype (BallTape n F.qR)).map F.startOf).toMeasure := by
  have h : F.startSource = F.startOf ∘ KSFinite.ballTapeOf F.qR n := rfl
  rw [h, ← Measure.map_map (measurable_of_countable _) (run_measurable_ballTapeOf _ _),
    KSFinite.ballTapeOf_law, ballTapeLaw_eq, PMF.toMeasure_map _ _ (measurable_of_countable _)]

/-- **The finite walk leaf as a discrete law** (with dyadic data): uniform start tape, `N`
discrete steps, discrete rounding coins. -/
theorem finWalkLaw_eq (hD : F.DyadicData) (a : (Fin n → ℤ) → ℝ) :
    F.finWalkLaw a = (PMF.uniformOfFintype (BallTape n F.qR)).bind fun t₀ =>
      (iterPMF (F.stepPMF a) (PMF.pure (F.startOf t₀)) I.N).bind F.roundPMFW := by
  have h1 : F.finWalkLaw a =
      (iterPMF (F.stepPMF a) ((PMF.uniformOfFintype (BallTape n F.qR)).map F.startOf) I.N).bind
        F.roundPMFW := by
    apply PMF.toMeasure_injective
    rw [finWalkLaw, Measure.toPMF_toMeasure, finWalkMeasure, F.startLaw_eq,
      iterLaw_toMeasure _ _ (F.finKernel_eq hD a), toMeasure_bind_kernel _ _ _ (F.roundKernelW_eq hD)]
  rw [h1, ← PMF.bind_pure_comp, iterPMF_bind, PMF.bind_bind]
  rfl

/-- The bit budget of the walk: start tape, `N` steps of `stepBits` bits and two possible cache
tapes each, rounding coins. -/
def walkBits (mT : ℕ) : ℕ :=
  ballBits n F.qR + I.N * (stepBits n F.qℓ F.kW + 2 * mT) + coinBits n F.kW

variable [Nonempty Tp]

open Classical in
/-- **One finite walk step** (Lemma A.33 with the lazy cache) from `y`: read the lazy bit, the
A.31 proposal tape and the `8 kW`-bit acceptance integer; stay on the lazy bit; otherwise test
`ŷ' = y + Û ∈ B(0,R)` exactly, read the two cache values `α L(κ y)`, `α L(κ ŷ')` and accept
when the integer is below the dyadic numerator of the A.30 acceptance coin. -/
def stepProg (G : KSMain.Graph n) (T : Sk) (y : Cited.E n) {α : Type}
    (k : Cited.E n → WalkProg n Tp α) : WalkProg n Tp α :=
  CacheProg.readU (stepCodec n F.qℓ F.kW) fun s =>
    if s.1 = true then k y
    else if y + F.propOf s.2.1 ∈ Metric.closedBall (0 : Cited.E n) I.R then
      I.cacheVal G T (KSWalkSim.cacheKey I.hy y) fun a₁ =>
        I.cacheVal G T (KSWalkSim.cacheKey I.hy (y + F.propOf s.2.1)) fun a₂ =>
          if (s.2.2 : ℕ) < F.accNum a₁ a₂ then k (y + F.propOf s.2.1) else k y
    else k y

/-- `m` finite walk steps from `y`, then the continuation `k`. -/
def stepsProg (G : KSMain.Graph n) (T : Sk) {α : Type} :
    ℕ → Cited.E n → (Cited.E n → WalkProg n Tp α) → WalkProg n Tp α
  | 0, y, k => k y
  | m + 1, y, k => stepsProg G T m y fun y' => F.stepProg G T y' k

/-- The walk's rounding coins (A.46) at `y`: one `8 kW`-bit integer per coordinate. -/
def roundProgW (y : Cited.E n) : WalkProg n Tp (Fin n → Bool) :=
  CacheProg.readU (coinCodec n F.kW) fun ks => .ret fun i => decide ((ks i : ℕ) < F.roundNumW y i)

/-- **The finite cached walk of Algorithm A.37** for graph `G` and sketch `T`: A.31 start point
of radius `R`, `N` finite steps with the lazy cache, rounding coins. -/
def walkProg (G : KSMain.Graph n) (T : Sk) : WalkProg n Tp (Fin n → Bool) :=
  CacheProg.readU (ballCodec n F.qR) fun t₀ => F.stepsProg G T I.N (F.startOf t₀) F.roundProgW

section Eager

variable (f : (Fin n → ℤ) → Tp) (hf : ∀ g ∉ I.keyBox, f g = Classical.arbitrary Tp)
include hf

/-- With preassigned tapes, one program step has the discrete step law. -/
theorem lawWith_stepProg (G : KSMain.Graph n) (T : Sk) (y : Cited.E n) {α : Type}
    (k : Cited.E n → WalkProg n Tp α) :
    (F.stepProg G T y k).lawWith f =
      (F.stepPMF (I.cachedField G T f) y).bind fun y' => (k y').lawWith f := by
  rw [stepProg, CacheProg.lawWith_readU, stepPMF, PMF.bind_map]
  congr 1
  funext s
  simp only [Function.comp_apply]
  unfold KSWalkSim.finiteStepTape
  by_cases h1 : s.1 = true
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : y + F.propOf s.2.1 ∈ Metric.closedBall (0 : Cited.E n) I.R
    · rw [if_pos h2, I.lawWith_cacheVal f hf, I.lawWith_cacheVal f hf]
      by_cases h3 : (s.2.2 : ℕ) < F.accNum (I.cachedField G T f (KSWalkSim.cacheKey I.hy y))
          (I.cachedField G T f (KSWalkSim.cacheKey I.hy (y + F.propOf s.2.1)))
      · rw [if_pos h3, if_pos ⟨h2, h3⟩]
      · rw [if_neg h3, if_neg (fun h => h3 h.2)]
    · rw [if_neg h2, if_neg (fun h => h2 h.1)]

/-- With preassigned tapes, `m` program steps have the law of `m` discrete steps. -/
theorem lawWith_stepsProg (G : KSMain.Graph n) (T : Sk) {α : Type} :
    ∀ (m : ℕ) (y : Cited.E n) (k : Cited.E n → WalkProg n Tp α),
      (F.stepsProg G T m y k).lawWith f =
        (iterPMF (F.stepPMF (I.cachedField G T f)) (PMF.pure y) m).bind fun y' => (k y').lawWith f
  | 0, y, k => by rw [stepsProg, iterPMF, PMF.pure_bind]
  | m + 1, y, k => by
      rw [stepsProg, lawWith_stepsProg G T m y, iterPMF, PMF.bind_bind]
      congr 1
      funext y'
      exact F.lawWith_stepProg f hf G T y' k

/-- **The walk program with preassigned tapes has the finite walk law** of `KSAlgorithmLaw`. -/
theorem lawWith_walkProg (hD : F.DyadicData) (G : KSMain.Graph n) (T : Sk) :
    (F.walkProg G T).lawWith f = F.finWalkLaw (I.cachedField G T f) := by
  rw [walkProg, CacheProg.lawWith_readU, F.finWalkLaw_eq hD]
  congr 1
  funext t₀
  rw [F.lawWith_stepsProg f hf]
  congr 1
  funext y
  rw [roundProgW, CacheProg.lawWith_readU, roundPMFW, ← PMF.bind_pure_comp]
  rfl

end Eager

/-- Budget of one step. -/
theorem fits_stepProg {mT R : ℕ} (G : KSMain.Graph n) (T : Sk) (y : Cited.E n) {α : Type}
    {k : Cited.E n → WalkProg n Tp α} (h : ∀ y, (k y).Fits mT R) :
    (F.stepProg G T y k).Fits mT (stepBits n F.qℓ F.kW + 2 * mT + R) := by
  rw [add_assoc, ← stepCodec_bits]
  apply CacheProg.fits_readU
  intro s
  split_ifs
  · exact (h y).mono (by omega)
  · rw [show 2 * mT + R = mT + (mT + R) by ring]
    refine I.fits_cacheVal G T _ fun a₁ => I.fits_cacheVal G T _ fun a₂ => ?_
    split_ifs
    · exact h _
    · exact h _
  · exact (h y).mono (by omega)

/-- Budget of `m` steps. -/
theorem fits_stepsProg {mT : ℕ} (G : KSMain.Graph n) (T : Sk) {α : Type} :
    ∀ (m : ℕ) (y : Cited.E n) {k : Cited.E n → WalkProg n Tp α} {R : ℕ},
      (∀ y, (k y).Fits mT R) →
        (F.stepsProg G T m y k).Fits mT (m * (stepBits n F.qℓ F.kW + 2 * mT) + R)
  | 0, y, k, R, h => by rw [stepsProg, zero_mul, zero_add]; exact h y
  | m + 1, y, k, R, h => by
      rw [stepsProg, show (m + 1) * (stepBits n F.qℓ F.kW + 2 * mT) + R =
        m * (stepBits n F.qℓ F.kW + 2 * mT) + (stepBits n F.qℓ F.kW + 2 * mT + R) by ring]
      exact fits_stepsProg G T m y fun y' => F.fits_stepProg G T y' h

/-- The walk program fits in `walkBits mT` bits. -/
theorem fits_walkProg (mT : ℕ) (G : KSMain.Graph n) (T : Sk) :
    (F.walkProg G T).Fits mT (F.walkBits mT) := by
  rw [walkBits, add_assoc, ← ballCodec_bits]
  refine CacheProg.fits_readU _ fun t₀ => F.fits_stepsProg G T I.N _ fun y => ?_
  rw [← coinCodec_bits, ← add_zero (coinCodec n F.kW).bits]
  exact CacheProg.fits_readU _ fun _ => trivial

/-- One step queries only keys of the key cube. -/
theorem queriesIn_stepProg (G : KSMain.Graph n) (T : Sk) (y : Cited.E n) {α : Type}
    {k : Cited.E n → WalkProg n Tp α} (h : ∀ y, (k y).QueriesIn ↑I.keyBox) :
    (F.stepProg G T y k).QueriesIn ↑I.keyBox := by
  apply CacheProg.queriesIn_readU
  intro s
  split_ifs
  · exact h y
  · refine I.queriesIn_cacheVal G T _ fun a₁ => I.queriesIn_cacheVal G T _ fun a₂ => ?_
    split_ifs
    · exact h _
    · exact h _
  · exact h y

/-- `m` steps query only keys of the key cube. -/
theorem queriesIn_stepsProg (G : KSMain.Graph n) (T : Sk) {α : Type} :
    ∀ (m : ℕ) (y : Cited.E n) {k : Cited.E n → WalkProg n Tp α},
      (∀ y, (k y).QueriesIn ↑I.keyBox) → (F.stepsProg G T m y k).QueriesIn ↑I.keyBox
  | 0, y, _, h => h y
  | m + 1, y, _, h => queriesIn_stepsProg G T m y fun y' => F.queriesIn_stepProg G T y' h

/-- The walk program queries only keys of the key cube (the public cutoff of A.4.5). -/
theorem queriesIn_walkProg (G : KSMain.Graph n) (T : Sk) :
    (F.walkProg G T).QueriesIn ↑I.keyBox :=
  CacheProg.queriesIn_readU _ fun _ => F.queriesIn_stepsProg G T I.N _ fun _ =>
    CacheProg.queriesIn_readU _ fun _ => trivial

/-- **The cached walk read from one tape** (lazy cache, one block of `mT` bits per new key):
its law is the walk law averaged over preassigned cache tapes, `cacheLaw`. -/
theorem walk_run_law [Fintype Tp] (hD : F.DyadicData) {mT : ℕ} (eT : Tp ≃ (Fin mT → Bool))
    (G : KSMain.Graph n) (T : Sk) :
    (bitsLaw (F.walkBits mT)).map (fun t => (F.walkProg G T).run mT eT.symm (List.ofFn t)) =
      I.cacheLaw.bind fun f => F.finWalkLaw (I.cachedField G T f) := by
  rw [CacheProg.run_law_eager eT I.keyBox (fun _ => Classical.arbitrary Tp) _
    (F.fits_walkProg mT G T) (F.queriesIn_walkProg G T), A37Inputs.cacheLaw]
  refine bind_congr_support _ fun f hf => ?_
  have hf' : ∀ g ∉ I.keyBox, f g = Classical.arbitrary Tp := by
    classical
    intro g hg
    have h := (PMF.mem_support_iff _ _).mp hf
    rw [LazyCache.tapeLawOn_apply] at h
    by_contra hc
    exact h (if_neg fun hall => hc (hall g hg))
  exact F.lawWith_walkProg f hf' hD G T

end Walk

end A37Finite

/-! ## The branch programs and Algorithm A.37 -/

section Branches

variable {α : Type}

/-- A dyadic coin `num/2^b` read from `b` bits: `true` when the `b`-bit integer is below
`num`. -/
def coinProg (b num : ℕ) (k : Bool → BitProg α) : BitProg α :=
  BitProg.read b fun bits =>
    k (decide (((SBM1694FiniteWalk.blockEquivFin b bits : Fin (2 ^ b)) : ℕ) < num))

/-- The coin program draws `dyadicCoin b num`. -/
theorem law_coinProg (b num : ℕ) (k : Bool → BitProg α) :
    (coinProg b num k).law = (dyadicCoin b num).bind fun c => (k c).law := by
  rw [dyadicCoin, ← SBM1694FiniteWalk.blockEquivFin_uniform, PMF.map_comp, PMF.bind_map]
  rfl

/-- Budget of a coin. -/
theorem fits_coinProg {b num T : ℕ} {k : Bool → BitProg α} (h : ∀ c, (k c).Fits T) :
    (coinProg b num k).Fits (b + T) :=
  BitProg.fits_read fun _ => h _

/-- Uniform canonical labels from `n − 1` fair bits. -/
def readUC (n : ℕ) : BitProg (KS.CanonicalLabel n) := BitProg.read (n - 1) BitProg.ret

/-- `readUC n` draws `KS.uniformCanonical n`. -/
theorem law_readUC (n : ℕ) : (readUC n).law = KS.uniformCanonical n :=
  PMF.bind_pure _

/-- Budget of uniform canonical labels. -/
theorem fits_readUC (n : ℕ) : (readUC n).Fits (n - 1) :=
  BitProg.fits_read_ret (k := n - 1) id

/-- **Step 1 of Algorithm A.37**: the small-size branch and the exact repair coin (A.60) on
`29n` bits (`KS.repairCoin`), with uniform canonical labels on its uniform branch. -/
def finalProg (n cutoff q0 : ℕ) (P : BitProg (KS.CanonicalLabel n)) :
    BitProg (KS.CanonicalLabel n) :=
  if n = 0 ∨ n < cutoff then readUC n
  else BitProg.read (29 * n) fun bits => if KS.repairCoin n q0 bits then readUC n else P

/-- The law of step 1 is `KS.finalLaw` around the law of the rest. -/
theorem law_finalProg (n cutoff q0 : ℕ) (P : BitProg (KS.CanonicalLabel n)) :
    (finalProg n cutoff q0 P).law = KS.finalLaw n cutoff q0 P.law := by
  unfold finalProg KS.finalLaw
  split_ifs
  · exact law_readUC n
  · rw [KS.repairLaw, KS.repairCoinLaw, PMF.bind_map]
    show (bitsLaw (29 * n)).bind _ = (bitsLaw (29 * n)).bind _
    congr 1
    funext bits
    simp only [Function.comp_apply]
    split_ifs
    · exact law_readUC n
    · rfl

end Branches

namespace A37Finite

open PurePrivacy1694KSCertifiedDepth

variable {n : ℕ} {Sk Tp : Type} {I : A37Inputs n Sk Tp} (F : A37Finite I)

section Reference

/-- The finite reference output (Lemma A.34) on its tapes: the first of the `K_ref` proposals
`ŝ Ĝ_j` in `B(0,R)` (exact test, else `0`), rounded by the dyadic coins. -/
def refOut (p : RefTape n F.qG I.Kref × CoinTape n F.kRef) : Fin n → Bool :=
  fun i => decide ((p.2 i : ℕ) <
    F.roundNumRef (KSRefSim.firstIn I.R I.Kref fun j => F.shat • F.approxG (p.1 j)) i)

/-- **The finite Gaussian-reference sampler** of Algorithm A.37 (Lemma A.34): `K_ref` A.31
tapes, then `n` rounding integers. -/
def refProg : BitProg (Fin n → Bool) :=
  BitProg.readU (refCodec n F.qG I.Kref) fun ts =>
    BitProg.readU (coinCodec n F.kRef) fun ks => .ret (F.refOut (ts, ks))

/-- The reference program reads a uniform pair of tapes. -/
theorem law_refProg :
    F.refProg.law =
      (PMF.uniformOfFintype (RefTape n F.qG I.Kref × CoinTape n F.kRef)).map F.refOut := by
  rw [← PMF.bind_pure_comp, uniform_prod_bind, refProg, BitProg.law_readU]
  congr 1
  funext ts
  rw [BitProg.law_readU]
  rfl

/-- **The reference leaf** (with dyadic data): the finite reference label law of
`KSAlgorithmLaw` is the law of the reference program. -/
theorem finRefLabelLaw_eq (hD : F.DyadicData) :
    F.finRefLabelLaw =
      (PMF.uniformOfFintype (RefTape n F.qG I.Kref × CoinTape n F.kRef)).map F.refOut := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hR, -⟩ := hD
  have hρ : ∀ y, F.roundKernelRef y =
      KSWalkSim.coinLaw (fun i => (F.roundNumRef y i : ℝ) / KSFinite.gridSize F.kRef) := by
    intro y
    rw [F.roundKernelRef_apply]
    congr 1
    funext i
    obtain ⟨a, -, ha⟩ := hR y i
    unfold roundNumRef
    rw [ha, floor_grid rfl]
  apply PMF.toMeasure_injective
  rw [finRefLabelLaw, Measure.toPMF_toMeasure, finRefMeasure,
    KSRefSim.finiteRefLabel_eq_tape F.qG F.kRef F.approxG F.shat I.R I.Kref F.roundNumRef
      F.roundKernelRef hρ, tapeLaw_eq, pi_uniform_toMeasure, KSFinite.unifFin,
    pi_uniform_toMeasure, prod_uniform_toMeasure, PMF.toMeasure_map _ _ (measurable_of_countable _)]
  rfl

/-- Budget of the reference program. -/
theorem fits_refProg : F.refProg.Fits (refBits n F.qG I.Kref + coinBits n F.kRef) := by
  rw [← refCodec_bits, ← coinCodec_bits, ← add_zero (coinCodec n F.kRef).bits]
  exact BitProg.fits_readU _ fun _ => BitProg.fits_readU _ fun _ => trivial

/-- **Step 3 of Algorithm A.37, reference branch**: the dyadic coin `ρ̂` of (A.55) chooses the
finite reference sampler or `n` uniform signs; then canonicalize. -/
def refBranchProg : BitProg (KS.CanonicalLabel n) :=
  coinProg F.bR F.numR fun u =>
    if u then F.refProg.map (KS.canonicalize n)
    else (BitProg.read n BitProg.ret).map (KS.canonicalize n)

/-- The reference branch program has the law `finRefBranch`. -/
theorem law_refBranchProg (hD : F.DyadicData) : F.refBranchProg.law = F.finRefBranch := by
  rw [refBranchProg, law_coinProg, finRefBranch]
  congr 1
  funext u
  cases u
  · simp only [Bool.false_eq_true, if_false]
    rw [BitProg.law_map]
    congr 1
    exact PMF.bind_pure _
  · simp only [if_true]
    rw [BitProg.law_map, F.law_refProg, F.finRefLabelLaw_eq hD]

/-- Budget of the reference branch. -/
theorem fits_refBranchProg :
    F.refBranchProg.Fits (F.bR + (refBits n F.qG I.Kref + coinBits n F.kRef + n)) := by
  refine fits_coinProg fun u => ?_
  cases u
  · exact ((BitProg.fits_read_ret (k := n) id).map _).mono (by omega)
  · exact (F.fits_refProg.map _).mono (by omega)

end Reference

/-- **The number of fair bits of Algorithm A.37**: `31n` (the `29n`-bit repair coin, `n − 1`
bits of uniform canonical labels, `n` uniform signs), the three branch coins, the sketch (`mS`),
the walk (`walkBits mT`: start tape, `N` steps of `stepBits` bits and two cache tapes of `mT`
bits, rounding coins), and the reference (`K_ref` Gaussian tapes and `n` rounding integers). -/
def bitsA37 (mS mT : ℕ) : ℕ :=
  31 * n + F.bV + F.bL + F.bR + mS + F.walkBits mT + refBits n F.qG I.Kref + coinBits n F.kRef

/-- `bitsA37` written out in `n` and the public parameters. -/
theorem bitsA37_eq (mS mT : ℕ) :
    F.bitsA37 mS mT = 31 * n + F.bV + F.bL + F.bR + mS +
      (KSFinite.numPairs n * (16 * F.qR) + 8 * F.qR) +
      I.N * (1 + (KSFinite.numPairs n * (16 * F.qℓ) + 8 * F.qℓ) + 8 * F.kW + 2 * mT) +
      n * (8 * F.kW) + I.Kref * (KSFinite.numPairs n * (16 * F.qG)) + n * (8 * F.kRef) := by
  simp only [bitsA37, walkBits, ballBits, stepBits, coinBits, refBits, gaussBits]
  ring

section Certified

variable [Nonempty Tp] {mS mT : ℕ} (eS : Sk ≃ (Fin mS → Bool)) (eT : Tp ≃ (Fin mT → Bool))

/-- **Step 5 of Algorithm A.37**: draw the sketch `T` (uniform, from `mS` bits through `eS`),
then run the finite cached walk on the next `walkBits mT` bits, with the lazy cache (one block
of `mT` bits per new key, decoded through `eT`). -/
def posProg (G : KSMain.Graph n) : BitProg (Fin n → Bool) :=
  BitProg.readU ⟨mS, eS⟩ fun T =>
    BitProg.read (F.walkBits mT) fun blk => .ret ((F.walkProg G T).run mT eT.symm (List.ofFn blk))

/-- **Steps 4–6 of Algorithm A.37**: the dyadic inner repair coin `λ̂` (A.51) with uniform
canonical labels on its uniform branch, otherwise the walk and one canonicalization. -/
def certProg (G : KSMain.Graph n) : BitProg (KS.CanonicalLabel n) :=
  coinProg F.bL F.numL fun u =>
    if u then readUC n else (F.posProg eS eT G).map (KS.canonicalize n)

/-- **Steps 2–6 of Algorithm A.37**: the exact rational zero test of the depth `d̃(G)`; on
`d̃(G) > 0` the dyadic extension coin `v̂(d̃(G))` chooses the certified branch, otherwise (and
always when `d̃(G) = 0`) the reference branch. -/
def pfinProg (G : KSMain.Graph n) : BitProg (KS.CanonicalLabel n) :=
  if certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G) then
    coinProg F.bV (F.numV (I.depthQ G)) fun c => if c then F.certProg eS eT G else F.refBranchProg
  else F.refBranchProg

/-- **Algorithm A.37 as a program reading one tape**: steps 1–6, released through
`canonicalToLabel` (first label `+1`). -/
def a37Prog (cutoff q0 : ℕ) (G : KSMain.Graph n) : BitProg (KSMain.Label n) :=
  (finalProg n cutoff q0 (F.pfinProg eS eT G)).map (KSGlue.canonicalToLabel n)

/-- **Algorithm A.37 as a function of one tape of `bitsA37` fair bits.** -/
def a37Run (cutoff q0 : ℕ) (G : KSMain.Graph n) (tape : Fin (F.bitsA37 mS mT) → Bool) :
    KSMain.Label n :=
  (F.a37Prog eS eT cutoff q0 G).run (List.ofFn tape)

/-- Budget of step 5. -/
theorem fits_posProg (G : KSMain.Graph n) : (F.posProg eS eT G).Fits (mS + F.walkBits mT) :=
  BitProg.fits_readU (c := ⟨mS, eS⟩) fun _ => BitProg.fits_read_ret _

/-- Budget of steps 4–6. -/
theorem fits_certProg (G : KSMain.Graph n) :
    (F.certProg eS eT G).Fits (F.bL + (n + mS + F.walkBits mT)) := by
  refine fits_coinProg fun u => ?_
  cases u
  · exact ((F.fits_posProg eS eT G).map _).mono (by omega)
  · exact (fits_readUC n).mono (by omega)

/-- Budget of steps 2–6. -/
theorem fits_pfinProg (G : KSMain.Graph n) :
    (F.pfinProg eS eT G).Fits (F.bV + (F.bL + (n + mS + F.walkBits mT)) +
      (F.bR + (refBits n F.qG I.Kref + coinBits n F.kRef + n))) := by
  unfold pfinProg
  split_ifs
  · refine (fits_coinProg (T := F.bL + (n + mS + F.walkBits mT) +
      (F.bR + (refBits n F.qG I.Kref + coinBits n F.kRef + n))) fun c => ?_).mono (by omega)
    cases c
    · exact F.fits_refBranchProg.mono (by omega)
    · exact (F.fits_certProg eS eT G).mono (by omega)
  · exact F.fits_refBranchProg.mono (by omega)

/-- **Every path of Algorithm A.37 reads at most `bitsA37 mS mT` bits.** -/
theorem fits_a37Prog (cutoff q0 : ℕ) (G : KSMain.Graph n) :
    (F.a37Prog eS eT cutoff q0 G).Fits (F.bitsA37 mS mT) := by
  refine BitProg.Fits.map _ ?_
  unfold finalProg bitsA37
  split_ifs
  · exact (fits_readUC n).mono (by omega)
  · refine (BitProg.fits_read (T := 2 * n + F.bV + F.bL + F.bR + mS + F.walkBits mT +
      refBits n F.qG I.Kref + coinBits n F.kRef) fun bits => ?_).mono (by omega)
    split_ifs
    · exact (fits_readUC n).mono (by omega)
    · exact (F.fits_pfinProg eS eT G).mono (by omega)

variable [Fintype Sk] [Nonempty Sk] [Fintype Tp]

/-- Step 5 has the law `finPosLaw`. -/
theorem law_posProg (hD : F.DyadicData) (G : KSMain.Graph n) :
    (F.posProg eS eT G).law = F.finPosLaw G := by
  rw [posProg, BitProg.law_readU, finPosLaw, sketchLaw]
  congr 1
  funext T
  rw [← F.walk_run_law hD eT G T, ← PMF.bind_pure_comp]
  rfl

/-- Steps 4–6 have the law `finCertBranch`. -/
theorem law_certProg (hD : F.DyadicData) (G : KSMain.Graph n) :
    (F.certProg eS eT G).law = F.finCertBranch G := by
  rw [certProg, law_coinProg, finCertBranch]
  congr 1
  funext u
  cases u
  · simp only [Bool.false_eq_true, if_false]
    rw [BitProg.law_map, F.law_posProg eS eT hD G]
  · simp only [if_true]
    exact law_readUC n

/-- Steps 2–6 have the law `Pfin`. -/
theorem law_pfinProg (hD : F.DyadicData) (G : KSMain.Graph n) :
    (F.pfinProg eS eT G).law = F.Pfin G := by
  unfold pfinProg Pfin
  split_ifs
  · rw [law_coinProg]
    congr 1
    funext c
    cases c
    · simp only [Bool.false_eq_true, if_false]
      exact F.law_refBranchProg hD
    · simp only [if_true]
      exact F.law_certProg eS eT hD G
  · exact F.law_refBranchProg hD

/-- **The program of Algorithm A.37 has the law `a37Law`.** -/
theorem law_a37Prog (hD : F.DyadicData) (cutoff q0 : ℕ) (G : KSMain.Graph n) :
    (F.a37Prog eS eT cutoff q0 G).law = F.a37Law cutoff q0 G := by
  rw [a37Prog, BitProg.law_map, law_finalProg, F.law_pfinProg eS eT hD G]
  rfl

/-- **Law identity of Algorithm A.37** (layer [F]): on every graph, running `a37Run` on a uniform
tape of `bitsA37 mS mT` fair bits has exactly the law `a37Law` of `KSAlgorithmLaw`, about which
all privacy and utility statements are made. -/
theorem a37Run_law (hD : F.DyadicData) (cutoff q0 : ℕ) (G : KSMain.Graph n) :
    (PMF.uniformOfFintype (Fin (F.bitsA37 mS mT) → Bool)).map (F.a37Run eS eT cutoff q0 G) =
      F.a37Law cutoff q0 G := by
  rw [← F.law_a37Prog eS eT hD cutoff q0 G]
  exact BitProg.run_law _ (F.fits_a37Prog eS eT cutoff q0 G)

end Certified

end A37Finite

/-- **Law identity for the dyadic instance** `dyadicFinite I` of `KSA35` (which satisfies
`FiniteSpec` and Lemma A.35): `a37Run` on a uniform tape has the law `a37Law`. -/
theorem a37Run_law_dyadicFinite {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp]
    [Nonempty Tp] (I : A37Inputs n Sk Tp) {mS mT : ℕ} (eS : Sk ≃ (Fin mS → Bool))
    (eT : Tp ≃ (Fin mT → Bool)) (cutoff q0 : ℕ) (G : KSMain.Graph n) :
    (PMF.uniformOfFintype (Fin ((dyadicFinite I).bitsA37 mS mT) → Bool)).map
        ((dyadicFinite I).a37Run eS eT cutoff q0 G) =
      (dyadicFinite I).a37Law cutoff q0 G :=
  (dyadicFinite I).a37Run_law eS eT (dyadicFinite_dyadicData I) cutoff q0 G

end

end PurePrivacy1694.KSA37
