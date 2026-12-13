module

public import ListDecoding.BlockPublicBits
public import ListDecoding.BlockPublicCounts
public import ListDecoding.TailPadding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-! Uniform configured padding from a public word bound on the realizable frames. -/

@[expose] public section

open Turing.MultiTapeTM ListDecoding.RawCertificate
open scoped Matrix

namespace ListDecoding

def preciseTailWorkSize (p : Parameters) (n d ell : ℕ) : ℕ :=
  (blockPublicBase n d p.t) ^ p.t * (ell + 1) * (⌈(1 : ℚ) / p.β⌉₊ + 1)

/-- A coefficient bound using only the public input length fits the work-size
bound simultaneously for all full input lengths above it. -/
theorem preciseTailWorkSize_absorbs (p : Parameters) (n d ellPub ell C b : ℕ)
    (hEll : ellPub ≤ ell) :
    (blockPublicBase n d p.t) ^ (C * p.t) * (ellPub + 1) ^ b * (⌈(1 : ℚ) / p.β⌉₊ + 1) ^ b ≤
      (preciseTailWorkSize p n d ell) ^ max C b := by
  have hBase : 1 ≤ blockPublicBase n d p.t := by unfold blockPublicBase; omega
  have hBasePow : 1 ≤ (blockPublicBase n d p.t) ^ p.t := Nat.one_le_pow _ _ hBase
  have hβ : 1 ≤ ⌈(1 : ℚ) / p.β⌉₊ + 1 := by omega
  have hEllPos : 1 ≤ ell + 1 := by omega
  unfold preciseTailWorkSize
  rw [Nat.mul_comm C p.t, pow_mul, mul_pow, mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hBasePow (le_max_left _ _))
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hEll 1) b).trans
      (Nat.pow_le_pow_right hEllPos (le_max_right _ _))))
    (Nat.pow_le_pow_right hβ (le_max_right _ _))

theorem preciseInput_publicRatBits_le {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) :
    scoreRatBits p.α + scoreRatBits p.ε + scoreRatBits p.β + scoreRatBits p.R ≤
      (encInput (mkInput p T X)).length := by
  change _ ≤ ((encPair encNat (encPair encBool (encPair encNat (encPair encNat (encPair encRat
    (encPair encRat (encPair encRat (encPair encRat encOutput))))))))
    (d, decide (p.model = .strong), p.t, T, p.α, p.ε, p.β, p.R,
      List.ofFn (fun i => List.ofFn (X i)))).length
  simp only [scoreRatBits, length_encPair]
  omega

/-- The family may have a smaller public frame cap. This special case charges it
to the same work-size parameters as the per-record data encoding. -/
structure TailPaddingInstance (frameCoefficient frameDegree : ℕ) where
  p : Parameters
  n : ℕ
  d : ℕ
  T : ℕ
  X : QData n d
  U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ
  valid : p.Valid n d 1
  shape : BlockShape p n T
  frameBits : (encOutput (projectionColumns U)).length ≤
    frameCoefficient * (preciseTailWorkSize p n d (encInput (mkInput p T X)).length) ^ frameDegree

/-- A public bound of the configured `bitBound` shape gives a frame admissible for
uniform finite padding, with parameters reusable for every data set. -/
def tailPaddingInstanceFromPublicFrame (p : Parameters) (n d T : ℕ) (X : QData n d)
    (U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ)
    (valid : p.Valid n d 1) (shape : BlockShape p n T) (K e : ℕ)
    (h : (encOutput (projectionColumns U)).length ≤ bitBound K e e n d p.t p.β
      (scoreRatBits p.α + scoreRatBits p.ε + scoreRatBits p.β + scoreRatBits p.R)) : TailPaddingInstance K e :=
  { p := p, n := n, d := d, T := T, X := X, U := U, valid := valid, shape := shape
    frameBits := by
      apply h.trans
      unfold bitBound
      rw [Nat.mul_assoc K, Nat.mul_assoc K]
      apply Nat.mul_le_mul_left
      simpa only [max_self, blockPublicBase, Nat.mul_comm e p.t] using
        preciseTailWorkSize_absorbs p n d _ _ e e (preciseInput_publicRatBits_le p T X) }

namespace TailPaddingInstance

def ell {K D : ℕ} (x : TailPaddingInstance K D) : ℕ := (encInput (mkInput x.p x.T x.X)).length

def workSize {K D : ℕ} (x : TailPaddingInstance K D) : ℕ := preciseTailWorkSize x.p x.n x.d x.ell

def data {K D : ℕ} (x : TailPaddingInstance K D) : Output := List.ofFn fun i => List.ofFn (x.X i)

private theorem workSize_components {K D : ℕ} (x : TailPaddingInstance K D) :
    let A := blockPublicBase x.n x.d x.p.t
    let V := ⌈(1 : ℚ) / x.p.β⌉₊ + 1
    2 ≤ A ∧ A ^ x.p.t ≤ x.workSize ∧ x.n ≤ x.workSize ∧ x.d ≤ x.workSize ∧
      x.p.t ≤ x.workSize ∧ x.ell ≤ x.workSize ∧ V ≤ x.workSize := by
  intro A V
  have hn := x.valid.1
  have hd := x.valid.2.1
  have ht := x.valid.2.2.1
  have hA : 2 ≤ A := by dsimp [A, blockPublicBase]; omega
  have hPow : A ≤ A ^ x.p.t := le_self_pow₀ (by omega) (by omega)
  have hPos : 0 < A ^ x.p.t := by positivity
  have he : x.workSize = A ^ x.p.t * (x.ell + 1) * V := rfl
  have hV : 1 ≤ V := by dsimp [V]; omega
  have hS : A ^ x.p.t ≤ x.workSize := by
    rw [he]
    exact (le_mul_of_one_le_right (Nat.zero_le _) (by omega)).trans
      (le_mul_of_one_le_right (Nat.zero_le _) hV)
  have hn' : x.n ≤ A := by dsimp [A, blockPublicBase]; omega
  have hdP : x.d ≤ x.d ^ x.p.t := le_self_pow₀ (by omega) (by omega)
  have hd' : x.d ≤ A := hdP.trans (by dsimp [A, blockPublicBase]; omega)
  have ht' : x.p.t ≤ A ^ x.p.t := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _)
  have hEll₁ : x.ell + 1 ≤ A ^ x.p.t * (x.ell + 1) := le_mul_of_one_le_left (Nat.zero_le _) hPos
  have hEll : x.ell ≤ x.workSize := (Nat.le_succ _).trans (hEll₁.trans
    ((le_mul_of_one_le_right (Nat.zero_le _) hV).trans_eq he.symm))
  have hVP : V ≤ x.workSize := by
    rw [he]
    exact le_mul_of_one_le_left (Nat.zero_le _) (by nlinarith only [hPos, Nat.zero_le x.ell])
  exact ⟨hA, hS, hn'.trans (hPow.trans hS), hd'.trans (hPow.trans hS), ht'.trans hS, hEll, hVP⟩

end TailPaddingInstance

private theorem encList_getD_length_le {A : Type} (enc : A ↪ List Bool) (xs : List A) (i : ℕ) (default : A) :
    (enc (xs.getD i default)).length ≤ (encList enc xs).length + (enc default).length := by
  unfold List.getD
  cases h : xs[i]? with
  | none => simp
  | some y =>
    have hy := List.mem_of_getElem? h
    simpa only [Option.getD_some] using (length_le_encList_of_mem enc hy).trans (Nat.le_add_right _ _)

private theorem blockPublicCounts {A : Type} (size : A → ℕ) (c : FiniteConstants)
    (p : A → Parameters) (n d T ell : A → ℕ)
    (hv : ∀ a, (p a).Valid (n a) (d a) 1)
    (hSize : ∀ a, 2 ≤ size a ∧ (blockPublicBase (n a) (d a) (p a).t) ^ (p a).t ≤ size a)
    (X : A → ℕ → ℕ → ℚ) (spread slack : A → ℚ) :
    let f := fun a => chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)
    PolyBounded size (fun a => (f a).block.layout.size) ∧
    PolyBounded size (fun a => (f a).block.moments) ∧
    PolyBounded size (fun a => blockAffineWidthBound (f a).block) ∧
    PolyBounded size (fun a => blockFixedRawTermBound (f a).block.layout) ∧
    PolyBounded size (fun a => (blockSolverRows (f a).block (X a) (spread a) (slack a)).length) := by
  intro f
  let B := fun a => blockPublicBase (n a) (d a) (p a).t
  let t := fun a => (p a).t
  have ht (a : A) : 2 ≤ t a := (hv a).2.2.1
  have hBase (a : A) : 2 ≤ B a := by dsimp [B, blockPublicBase]; have := (hv a).1; omega
  have hB (a : A) : B a ≤ size a := by
    have hPow : B a ≤ B a ^ t a := le_self_pow₀ (by have := hBase a; omega) (by have := ht a; omega)
    exact hPow.trans (hSize a).2
  have hm (a : A) : (f a).block.layout.records ≤ n a := Nat.div_le_self _ _
  have hq (a : A) : (f a).block.layout.dimension ≤ d a := min_le_right _ _
  have hLayout (a : A) : (f a).block.layout.size + 1 ≤ B a ^ 5 :=
    (blockLayout_size_bound (f a).block.layout (n a) (d a) (hv a).1 (hv a).2.1 (ht a) (hm a) (hq a)).2
  have hPower (a : A) : ((f a).block.layout.size + 1) ^ (f a).block.degree ≤ size a ^ (5 * c.degreeMultiplier) := by
    have hpow := Nat.pow_le_pow_left (hLayout a) ((f a).block.degree)
    change _ ≤ (B a ^ 5) ^ (c.degreeMultiplier * t a) at hpow
    have hEq : (B a ^ 5) ^ (c.degreeMultiplier * t a) = (B a ^ t a) ^ (5 * c.degreeMultiplier) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    exact hpow.trans (hEq.trans_le (Nat.pow_le_pow_left (hSize a).2 (5 * c.degreeMultiplier)))
  have hP : PolyBounded size (fun a => ((f a).block.layout.size + 1) ^ (f a).block.degree) :=
    ((PolyBounded.self (size := size)).pow (5 * c.degreeMultiplier)).mono hPower
  have hMCount : PolyBounded size (fun a => (f a).block.moments) := hP.mono (fun a =>
    (List.length_filter_le _ _).trans (SoS.Solver.Mono.length_all_le _ _))
  have hR : PolyBounded size (fun a => (f a).block.layout.records) := (PolyBounded.self (size := size)).mono
    (fun a => (hm a).trans ((by dsimp [B, blockPublicBase]; omega : n a ≤ B a).trans (hB a)))
  have hG : PolyBounded size (fun a => blockFixedRawTermBound (f a).block.layout) :=
    ((PolyBounded.self (size := size)).pow 6).mono (fun a => by
      have h := blockFixedRawTermBound_le_public (f a).block.layout (n a) (d a) (hv a).1 (hv a).2.1 (ht a) (hm a) (hq a)
      change _ ≤ B a ^ (6 * t a) at h
      rw [Nat.mul_comm 6, pow_mul] at h
      exact h.trans (Nat.pow_le_pow_left (hSize a).2 _))
  have hQ (a : A) : (f a).block.layout.dimension ≤ B a := by
    have h : d a ≤ d a ^ t a := le_self_pow₀ (by have := (hv a).2.1; omega) (by have := ht a; omega)
    exact (hq a).trans (h.trans (by dsimp only [B, t, blockPublicBase]; omega))
  have hQ' : PolyBounded size (fun a => (f a).block.layout.dimension) :=
    (PolyBounded.self (size := size)).mono (fun a => (hQ a).trans (hB a))
  have hHom : PolyBounded size (fun a => (homogeneousExponents (f a).block.layout.dimension (t a)).length) :=
    ((PolyBounded.self (size := size)).pow 2).mono fun a => by
      have hB2 : (f a).block.layout.dimension + 1 ≤ B a ^ 2 := by
        have h := Nat.mul_le_mul_right (B a) (hBase a)
        rw [← pow_two] at h
        have hq := hQ a
        have hBase' := hBase a
        omega
      exact (homogeneousExponents_length_le _ _).trans ((Nat.pow_le_pow_left hB2 _).trans (by
        rw [← pow_mul, Nat.mul_comm 2, pow_mul]
        exact Nat.pow_le_pow_left (hSize a).2 _))
  have hRows : PolyBounded size (fun a => (blockSolverRows (f a).block (X a) (spread a) (slack a)).length) := by
    refine ((PolyBounded.const 6).add (((PolyBounded.const 1).add (hR.add (hQ'.add hHom))).mul (PolyBounded.const 2))).mono ?_
    intro a
    rw [blockSolverRows_number]
    exact le_rfl
  exact ⟨((PolyBounded.self (size := size)).pow 5).mono (fun a =>
    (Nat.le_succ _).trans ((hLayout a).trans (Nat.pow_le_pow_left (hB a) _))),
    hMCount, (hP.add hR).add (PolyBounded.const 3), hG, hRows⟩

set_option maxHeartbeats 3000000 in
/-- The polynomial block width dictated by the solver, rational candidates and
DensestBall's coin contract may be chosen as the configured padding. -/
theorem exists_finiteTailPadding_from_frame_bit_bound (c : FiniteConstants) (frameK frameD K D : ℕ)
    {C : ℕ} (hC : 1 ≤ C) {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ∃ padK padD : ℕ, ∀ x : TailPaddingInstance frameK frameD,
      let cfg := chooseFiniteParameters {c with paddingConstant := padK, paddingExponent := padD}
        x.p x.n x.d x.T x.ell
      FiniteTailPadding solve (Cited.densestBallBudget K D) cfg x.U x.n x.T x.p.β x.data := by
  let I := TailPaddingInstance frameK frameD
  let A := I × List ℕ
  let size (a : A) := a.1.workSize
  let p (a : A) := a.1.p
  let n (a : A) := a.1.n
  let d (a : A) := a.1.d
  let T (a : A) := a.1.T
  let ell (a : A) := a.1.ell
  let f (a : A) := chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)
  let g (a : A) := (f a).block
  let hv (a : A) := a.1.valid
  let hs (a : A) := a.1.shape
  let read (a : A) (i : ℕ) :=
    List.ofFn (clipPoint (f a).Rbar (a.1.Uᵀ *ᵥ listPoint (d a) (a.1.data.getD i [])))
  let obs (a : A) (i j : ℕ) := ((a.2.map (read a)).getD i []).getD j 0
  let δ (a : A) := (f a).threshold ^ 2
  let spread (a : A) := blockSearchThreshold solve (g a) (obs a) (δ a)
  let slack (a : A) := blockSearchSlack (δ a)
  let tol (a : A) := blockSearchTolerance (g a) (δ a)
  let V (a : A) := ⌈(1 : ℚ) / (p a).β⌉₊ + 1
  have hSize (a : A) := a.1.workSize_components
  have h5 (a : A) : (blockPublicBase (n a) (d a) (p a).t) ^ (p a).t ≤ size a := (hSize a).2.1
  have h2 (a : A) : 2 ≤ size a := by
    have hB := (hSize a).1
    have ht : 2 ≤ (p a).t := (hv a).2.2.1
    have hPow : blockPublicBase (n a) (d a) (p a).t ≤ (blockPublicBase (n a) (d a) (p a).t) ^ (p a).t :=
      le_self_pow₀ (by exact Nat.le_of_succ_le hB) (by omega)
    exact hB.trans (hPow.trans (h5 a))
  have hId := PolyBounded.self (size := size)
  have hn : PolyBounded size n := hId.mono (fun a => (hSize a).2.2.1)
  have hd : PolyBounded size d := hId.mono (fun a => (hSize a).2.2.2.1)
  have ht : PolyBounded size (fun a => (p a).t) := hId.mono (fun a => (hSize a).2.2.2.2.1)
  have hV : PolyBounded size V := hId.mono (fun a => (hSize a).2.2.2.2.2.2)
  have hEll : PolyBounded size ell := hId.mono (fun a => (hSize a).2.2.2.2.2.1)
  have hInput (a : A) := preciseInput_ratFieldBits (p a) (T a) a.1.X
  have hα : RatBits size (fun a => (p a).α) := hEll.mono (fun a => (hInput a).1)
  have hε : RatBits size (fun a => (p a).ε) := hEll.mono (fun a => (hInput a).2.1)
  have hβ : RatBits size (fun a => (p a).β) := hEll.mono (fun a => (hInput a).2.2.1)
  have hR : RatBits size (fun a => (p a).R) := hEll.mono (fun a => (hInput a).2.2.2.1)
  obtain ⟨hLayout, hMom, hWidth, hTerms, hRows⟩ := blockPublicCounts size c p n d T ell hv
    (fun a => ⟨h2 a, h5 a⟩) obs spread slack
  obtain ⟨hWords, hFar, hTau, hRequestRadius, hRequestEpsilon, hRequestBeta⟩ :=
    finiteBlockPublic_rationalBits size c p n d T ell hv hs hn hd ht hα hε hβ hR hLayout solve obs
  let Hpub (a : A) := blockSolverScalarWordSum (g a) (spread a) (slack a) (tol a)
  have hRaw (a : A) (i : ℕ) : (encList encRat (a.1.data.getD i [])).length ≤ ell a := by
    have h := encList_getD_length_le (encList encRat) a.1.data i []
    have h0 : (encList encRat ([] : List ℚ)).length = 0 := rfl
    have hh : (encList (encList encRat) a.1.data).length ≤ ell a := (hInput a).2.2.2.2
    omega
  obtain ⟨Kp, Dp, hP⟩ := clippedRecordBits_of_frame_bound
  let rawLen (a : A) := Kp * (2 * d a + 2 * (encRat (f a).Rbar).length +
    2 * (encOutput (projectionColumns a.1.U)).length + ell a + 6) ^ Dp
  have hFrame : PolyBounded size (fun a => (encOutput (projectionColumns a.1.U)).length) :=
    ((PolyBounded.const frameK).mul (hId.pow frameD)).mono fun a => a.1.frameBits
  have hRawLen : PolyBounded size rawLen := by
    have hIn := (((((PolyBounded.const 2).mul hd).add ((PolyBounded.const 2).mul hFar)).add
      ((PolyBounded.const 2).mul hFrame)).add hEll).add (PolyBounded.const 6)
    exact (PolyBounded.const Kp).mul (hIn.pow Dp)
  let H (a : A) := Hpub a + rawLen a + (encRat (0 : ℚ)).length
  have hH : PolyBounded size H := (hWords.add hRawLen).add (PolyBounded.const _)
  have hHpub (a : A) (z : ℚ) (hz : z ∈ blockSolverScalarWords (g a) (spread a) (slack a) (tol a)) :
      (encRat z).length ≤ H a := (blockSolverScalarWordSum_ge _ _ _ _ _ hz).trans (by
        change Hpub a ≤ Hpub a + rawLen a + (encRat (0 : ℚ)).length
        omega)
  have hObs (a : A) (i j : ℕ) : (encRat (obs a i j)).length ≤ H a := by
    have hrow : (encList encRat ((a.2.map (read a)).getD i [])).length ≤ rawLen a := by
      unfold List.getD
      cases h : (a.2.map (read a))[i]? with
      | none => simp [rawLen]
      | some y =>
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
        exact hP a.1.U (f a).Rbar (a.1.data.getD k []) _ _ _ le_rfl le_rfl (hRaw a k)
    have h := encList_getD_length_le encRat ((a.2.map (read a)).getD i []) j 0
    change (encRat (obs a i j)).length ≤ _ at h
    dsimp only [H]
    omega
  let requests (a : A) := blockSolverRows (g a) (obs a) (spread a) (slack a)
  let requestWord (a : A) := (encBlockAffineRequest (blockAffineRequest (g a).momentRadius (tol a) (requests a))).length
  have hWord : PolyBounded size requestWord := by
    have hEntry : PolyBounded size (fun a => blockAffineEntryBound (g a) (H a)) := by
      unfold blockAffineEntryBound
      have h := (((PolyBounded.const 5).mul ht).add (PolyBounded.const 11)).mul hH
      exact (PolyBounded.const 3).mul ((((PolyBounded.const 3).mul
        ((hTerms.mul h).add (PolyBounded.const 1))).add (PolyBounded.const 3)).add hH)
    have hMatrix : PolyBounded size (fun a => affineMatrixWordBound (blockAffineWidthBound (g a)) (blockAffineEntryBound (g a) (H a))) := by
      unfold affineMatrixWordBound
      exact hWidth.mul (((PolyBounded.const 2).mul (hWidth.mul (((PolyBounded.const 2).mul hEntry).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
    have hBlock : PolyBounded size (fun a => affineBlockWordBound (g a).moments
        (blockAffineWidthBound (g a)) (blockAffineEntryBound (g a) (H a))) := by
      unfold affineBlockWordBound
      exact ((((PolyBounded.const 2).mul hWidth).add ((PolyBounded.const 2).mul hMatrix)).add
        (hMom.mul (((PolyBounded.const 2).mul hMatrix).add (PolyBounded.const 1)))).add (PolyBounded.const 2)
    have hB : PolyBounded size (fun a => blockAffineRequestWordBound (g a) (H a) (requests a).length) := by
      unfold blockAffineRequestWordBound
      exact ((((PolyBounded.const 2).mul hMom).add ((PolyBounded.const 4).mul hH)).add (PolyBounded.const 3)).add
        (hRows.mul (((PolyBounded.const 2).mul hBlock).add (PolyBounded.const 1)))
    refine hB.mono (fun a => ?_)
    exact blockAffineRequest_length_le (g a) (obs a) (spread a) (slack a) (tol a) (H a)
      (fun z hz => hHpub a z (List.mem_append.mpr (Or.inl hz)))
      (hHpub a (tol a) (by simp [blockSolverScalarWords])) (fun i _ j _ => hObs a i j)
  obtain ⟨Ka, Da, hAffine⟩ := blockMoments_bits_of_request_bound hC hsolver
  let E₀ (a : A) := affineMomentReadbackBitBound (g a).moments (Ka * (requestWord a + 1) ^ Da)
  have hE₀ : PolyBounded size E₀ := by
    let L := max (encRat (0 : ℚ)).length (encRat (1 : ℚ)).length
    let hL : PolyBounded size (fun _ : A => L) := PolyBounded.const L
    have hRaw := (PolyBounded.const Ka).mul ((hWord.add (PolyBounded.const 1)).pow Da)
    change PolyBounded size (fun a => 3 * (L + 3 * ((g a).moments * (Ka * (requestWord a + 1)^Da + L) + 1) + 3))
    exact (PolyBounded.const 3).mul ((hL.add ((PolyBounded.const 3).mul
      ((hMom.mul (hRaw.add hL)).add (PolyBounded.const 1)))).add (PolyBounded.const 3))
  let E₁ (a : A) := blockCandidateCoordinateBound (g a).layout.dimension (E₀ a) (f a).radialAccuracy
  have hE₁ : PolyBounded size E₁ := by
    have hZ : PolyBounded size (fun a => (g a).layout.dimension) := hd.mono (fun _ => min_le_right _ _)
    have hCand := (PolyBounded.const 3).mul hE₀
    have hLen := (((PolyBounded.const 3).mul ((hZ.mul hCand).add (PolyBounded.const 1))).add
      (PolyBounded.const (3 + 3 * (encRat (1 : ℚ)).length))).add ((PolyBounded.const 2).mul hTau)
    have hR := (hCand.add ((PolyBounded.const 6).mul hLen)).add (PolyBounded.const 16)
    exact ((PolyBounded.const (encRat (0 : ℚ)).length).add hR).mono (fun a => by
      dsimp only [E₁, blockCandidateCoordinateBound, scoreRatBits]
      have heq : (encRat (chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)).radialAccuracy).length =
        (encRat (f a).radialAccuracy).length := rfl
      apply max_le <;> omega)
  obtain ⟨Kc, Dc, hCandidate⟩ := hE₁.exists_le
  let E (x : I) := Kc * (x.workSize + 1) ^ Dc
  have hCoords (a : A) (dt : List Bool) (i : ℕ) (z : List ℚ)
      (hz : z ∈ finiteBlockDecoder solve (f a) dt i (a.2.map (read a))) :
      ∀ x ∈ z, (encRat x).length ≤ E a.1 := by
    intro x hx
    have hraw (M : BlockMoments (g a).layout.records (g a).layout.dimension)
        (hM : solveBlockMoments solve (g a) (obs a) (δ a) = some M) :
        (∀ i, (encRat (M.weight i)).length ≤ E₀ a) ∧ (∀ i j, (encRat (M.numerator i j)).length ≤ E₀ a) :=
      hAffine (g a) (obs a) (δ a) M hM
    have hl := runBlockDecoder_coordinate_bound (g a) (obs a) (f a).threshold (f a).aggregation.bound
      (f a).radialAccuracy (f a).aggregation.candidatesPerBlock (f a).candidateDrawWidth (E₀ a)
      ((dt.drop (i * blockDrawBudget (f a))).take (blockDrawBudget (f a))) hraw z hz x hx
    exact hl.trans (hCandidate a)
  let headSize (a : A) := (Cited.encDensestBallInput ((f a).aggregation.densestInput [])).length
  have hHeadSize : PolyBounded size headSize := by
    have hDim : PolyBounded size (fun a => (encNat ((f a).aggregation.densestInput []).dimension).length) :=
      hd.mono (fun a => by
        change (encNat (min (finiteSketchRank (p a)) (d a))).length ≤ _
        exact (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans (min_le_right _ _))
    have h := ((PolyBounded.const 2).mul (((hDim.add hRequestRadius).add hRequestEpsilon).add hRequestBeta)).add
      (PolyBounded.const 4)
    exact h.mono (fun a => (densestInputHeader_length_eq (f a).aggregation).le)
  let M (a : A) := 1 + headSize a + E a.1 + (encRat (f a).aggregation.bound).length + n a + d a
  have hE : PolyBounded size (fun a => E a.1) := (PolyBounded.const Kc).mul ((hId.add (PolyBounded.const 1)).pow Dc)
  have hM : PolyBounded size M := (((((PolyBounded.const 1).add hHeadSize).add hE).add hR).add hn).add hd
  have hFinal := ((PolyBounded.const (K * (3200 * 650) ^ D)).mul (hM.pow (5 * D))).mul (hV.pow D)
  obtain ⟨coefficient, degree, hPad⟩ := hFinal.exists_le
  let padK := coefficient * 2 ^ degree
  refine ⟨padK, degree, ?_⟩
  intro x
  let c' := {c with paddingConstant := padK, paddingExponent := degree}
  let a : A := (x, [])
  have hWidth : (K * (3200 * 650) ^ D) * M a ^ (5 * D) * V a ^ D ≤
      (chooseFiniteParameters c' x.p x.n x.d x.T x.ell).aggregationWidth := by
    refine (hPad a).trans ?_
    change coefficient * (x.workSize + 1) ^ degree ≤
      bitBound padK degree degree x.n x.d x.p.t x.p.β x.ell
    calc
      coefficient * (x.workSize + 1) ^ degree ≤ coefficient * (2 * x.workSize) ^ degree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have hx : 2 ≤ x.workSize := h2 a; omega) _)
      _ = bitBound padK degree degree x.n x.d x.p.t x.p.β x.ell := by
        unfold padK TailPaddingInstance.workSize preciseTailWorkSize blockPublicBase bitBound
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm x.p.t degree]
        ring
  apply finiteTailPadding_of_coordinate_bound c' x.p x.n x.d x.T x.ell x.valid x.shape solve K D x.U x.data (E x)
  · dsimp only
    intro dt pt i rows _ z hz
    exact hCoords (x, rows) dt i z hz
  · have h := aggregationPadding_formula_le (K := K) (D := D) (H := headSize a) (E := E x)
      (R := (encRat (f a).aggregation.bound).length) (n := x.n) (d := x.d) (M := M a) (V := V a)
      (by dsimp [M]; omega) (by dsimp [M]; omega) (by dsimp [M, a]; omega) (by dsimp [M]; omega)
      (by dsimp [M, n, a]; omega) (by dsimp [M, d, a]; omega)
    exact h.trans hWidth

end ListDecoding
