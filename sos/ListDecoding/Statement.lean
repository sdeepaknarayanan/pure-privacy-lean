module

public import MaxCut.Statement
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import SumOfSquares.Calculus

/-!
# Section 11: private list-decodable mean estimation

The statements use indexed records, fixed-size replacement adjacency, and finite fair-coin
laws on lists of rational vectors. The precise machine statement takes its sample-size and
bit-complexity bounds from Appendix A.7 (`app:formal:listdecoding`). The distributional
statements place the universal quantifier over corruptions inside the good event of the clean
samples, as in `SparseMean/Statement.lean`. See `STATEMENT_NOTES.md` for the correspondence
with the paper and the input quantization.
-/

@[expose] public section

open Encoding MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ListDecoding

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Data (n d : ℕ) := Fin n → Vec d
abbrev QPoint (d : ℕ) := Fin d → ℚ
abbrev QData (n d : ℕ) := Fin n → QPoint d
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ

/-- The Euclidean vector specified by a rational coordinate tuple. -/
def ofRat {d : ℕ} (x : QPoint d) : Vec d :=
  WithLp.toLp 2 fun j => (x j : ℝ)

/-- The product law of `m` independent samples with law `ν`. -/
noncomputable def sampleLaw {d : ℕ} (ν : Measure (Vec d)) (m : ℕ) : Measure (Data m d) :=
  Measure.pi fun _ => ν

/-- The empirical mean of all the indexed records. -/
noncomputable def meanOf {m d : ℕ} (X : Data m d) : Vec d :=
  WithLp.toLp 2 fun j => (∑ i, X i j) / m

/-- The symbol `⟨x,v⟩` as a polynomial in the direction variables. -/
noncomputable def direction {d : ℕ} (x : Vec d) : Poly d :=
  ∑ j, MvPolynomial.C (x j) * MvPolynomial.X j

/-- The polynomial `‖v‖₂ˢ` at even `s`. -/
noncomputable def normPower (d s : ℕ) : Poly d :=
  (∑ j : Fin d, MvPolynomial.X j ^ 2) ^ (s / 2)

/-- The directional moment of the indexed submultiset, about the supplied center. -/
noncomputable def empiricalMoment {m d : ℕ} (X : Data m d) (I : Finset (Fin m))
    (μ : Vec d) (s : ℕ) : Poly d :=
  MvPolynomial.C ((I.card : ℝ)⁻¹) * ∑ i ∈ I, direction (X i - μ) ^ s

/-- The population directional moment, formed by integrating the polynomial's coefficients. -/
noncomputable def populationMoment {d : ℕ} (ν : Measure (Vec d)) (μ : Vec d)
    (s : ℕ) : Poly d :=
  ∑ a : Fin d → Fin (s + 1),
    let mon : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (a j).val)
    MvPolynomial.monomial mon (∫ x, (direction (x - μ) ^ s).coeff mon ∂ν)

/-- A degree-`s` derivation of nonnegativity from the empty SoS system. -/
def HasSoSCertificate {d : ℕ} (s : ℕ) (p : Poly d) : Prop :=
  ∃ (q : ℕ) (Z : ℝ), SoS.Derives (⟨∅, ∅⟩ : SoS.System (Fin d)) s q Z p

/-- A degree-`s` moment certificate with coefficient `B` in front of `‖v‖₂ˢ`. -/
def MomentBound {m d : ℕ} (X : Data m d) (I : Finset (Fin m))
    (μ : Vec d) (s : ℕ) (B : ℝ) : Prop :=
  HasSoSCertificate s (MvPolynomial.C B * normPower d s - empiricalMoment X I μ s)

/-- Definition 11.3 (`def:certmoments`), including finiteness of the moments. -/
def CertifiablyBoundedMoments {d : ℕ} (ν : Measure (Vec d)) (μ : Vec d) (t : ℕ) : Prop :=
  ∀ s : ℕ, 2 ≤ s → Even s → s ≤ t →
    Integrable (fun x => ‖x - μ‖ ^ s) ν ∧
      HasSoSCertificate s (MvPolynomial.C ((s : ℝ) ^ (s / 2)) * normPower d s -
        populationMoment ν μ s)

/-- A finite population covariance dominated by the identity at the population mean. -/
def unitCovariance {d : ℕ} (ν : Measure (Vec d)) (μ : Vec d) : Prop :=
  Integrable (fun x => ‖x - μ‖ ^ 2) ν ∧
    ∀ v : Vec d, (∫ x, (∑ j, (x j - μ j) * v j) ^ 2 ∂ν) ≤ ‖v‖ ^ 2

/-- Directional moment definition of sub-Gaussianity used by DHPT, Definition 1.1,
with the universal normalization absorbed into the positive scale `K`. -/
def IsSubGaussian {d : ℕ} (ν : Measure (Vec d)) (μ : Vec d) (K : ℝ) : Prop :=
  0 < K ∧ ∀ (m : ℕ), 1 ≤ m → ∀ v : Vec d,
    let f := fun x : Vec d => |∑ j, (x j - μ j) * v j| ^ m
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ (K * Real.sqrt m * ‖v‖) ^ m

/-- The two contamination models in Definitions 11.1 and 11.2. -/
inductive Model
  | additive
  | strong
  deriving DecidableEq

/-- A fixed-size pair that differs in exactly one indexed record. -/
def Replacement {E : Type} {n : ℕ} (X X' : Fin n → E) : Prop :=
  ∃ j, X j ≠ X' j ∧ ∀ i, i ≠ j → X i = X' i

/-- The exact inlier count `αn`. Public parameter conditions require it to be integral. -/
def inlierCount (α : ℚ) (n : ℕ) : ℕ := ⌊α * n⌋₊

/-- A latent witness for strong contamination agrees with the input on at least `m` records. -/
def AgreesOn {E : Type} {n : ℕ} (m : ℕ) (X Y : Fin n → E) : Prop :=
  ∃ I : Finset (Fin n), m ≤ I.card ∧ ∀ i ∈ I, X i = Y i

/-- Assumption 11.4 (`assump:moments`): the designated inlier subset has size exactly `αn`. -/
def AdditiveMoments {n d : ℕ} (m t : ℕ) (X : Data n d) (μ : Vec d) : Prop :=
  ∃ I : Finset (Fin n), I.card = m ∧
    ∀ s ∈ ({2, t} : Finset ℕ), MomentBound X I μ s ((s : ℝ) ^ (s / 2))

/-- Assumption 11.5 (`assump:strong`): the certificate is for all `n` latent clean records. -/
def StrongMoments {n d : ℕ} (m t : ℕ) (X : Data n d) (μ : Vec d) : Prop :=
  ∃ Y : Data n d, AgreesOn m X Y ∧
    ∀ s ∈ ({2, t} : Finset ℕ), MomentBound Y Finset.univ μ s ((s : ℝ) ^ (s / 2))

/-- The deterministic moment assumption appropriate to the chosen model. -/
def InputMoments {n d : ℕ} (model : Model) (m t : ℕ) (X : Data n d) (μ : Vec d) : Prop :=
  match model with
  | .additive => AdditiveMoments m t X μ
  | .strong => StrongMoments m t X μ

/-- The paper's public input parameters, common to both contamination models. -/
structure Parameters where
  model : Model
  t : ℕ
  α : ℚ
  ε : ℚ
  β : ℚ
  R : ℚ

/-- The common parameter bounds. The precise theorem takes `minR = 1`; the main theorems and
corollaries take `minR = 2`. -/
def Parameters.Valid (p : Parameters) (n d : ℕ) (minR : ℚ) : Prop :=
  0 < n ∧ 0 < d ∧ 2 ≤ p.t ∧ Even p.t ∧
  0 < p.α ∧ p.α ≤ 1 ∧ 0 < p.ε ∧ p.ε ≤ 1 ∧ 0 < p.β ∧ p.β ≤ 1 / 2 ∧
  minR ≤ p.R ∧ (inlierCount p.α n : ℝ) = (p.α : ℝ) * n

theorem Parameters.Valid.unitDimension {p : Parameters} {n d : ℕ} {r : ℚ}
    (h : p.Valid n d r) : p.Valid n 1 r := ⟨h.1, by decide, h.2.2⟩

/-- A raw bit-machine input contains the dimension, all public parameters, a block count and
the list of rational records. The number of records is read from the list. -/
abbrev Input := ℕ × (Bool × (ℕ × (ℕ × (ℚ × (ℚ × (ℚ × (ℚ × List (List ℚ))))))))

abbrev Output := List (List ℚ)

/-- The bit layout uses the binary framed encodings shared with MaxCut. -/
def encInput : Input ↪ List Bool :=
  encPair encNat <| encPair encBool <| encPair encNat <| encPair encNat <|
    encPair encRat <| encPair encRat <| encPair encRat <|
    encPair encRat (encList (encList encRat))

def encOutput : Output ↪ List Bool := encList (encList encRat)

/-- Encoding an indexed dataset for the implementation; `true` denotes strong contamination. -/
def mkInput {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) : Input :=
  (d, decide (p.model = .strong), p.t, T, p.α, p.ε, p.β, p.R,
    List.ofFn fun i => List.ofFn (X i))

/-- A finite program takes encoded rational data and a finite string of fair coins. -/
structure Program where
  run : List Bool → List Bool → Output
  coinCount : Input → ℕ

/-- MaxCut's exact-coin-length convention for specifying machine behavior. -/
abbrev CoinInput (A : Program) (valid : Input → Prop) :=
  {xc : Input × List Bool // valid xc.1 ∧ xc.2.length = A.coinCount xc.1}

/-- Time, work space and fair bits have the same bound. The machine is uniform over the
entire domain, and runs on precisely the coin lengths used by the output law. -/
def RunsWithin (A : Program) (valid : Input → Prop) (B : Input → ℕ) : Prop :=
  (∀ x, valid x → A.coinCount x ≤ B x) ∧
  Turing.MultiTapeTM.ComputableInTimeAndSpace
    (fun a : CoinInput A valid => A.run (encInput a.1.1) a.1.2)
    ((Function.Embedding.subtype _).trans (encPair encInput encBits)) encOutput
    (fun a => B a.1.1) (fun a => B a.1.1)

/-- The finite output law from fresh independent fair bits. -/
noncomputable def lawOf (A : Program) (x : Input) : PMF Output :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (A.coinCount x) → Bool)).map
    fun coins => A.run (encInput x) (List.ofFn coins)

/-- A useful rational output point has the correct dimension and is within the target radius. -/
def Hits {d : ℕ} (L : Output) (μ : Vec d) (err : ℝ) : Prop :=
  ∃ y ∈ L, ∃ v : QPoint d, List.ofFn v = y ∧ ‖ofRat v - μ‖ ≤ err

/-- The output is a list of vectors of dimension `d` within the advertised size cap. -/
def OutputSize (d : ℕ) (cap : ℝ) (L : Output) : Prop :=
  (L.length : ℝ) ≤ cap ∧ ∀ y ∈ L, y.length = d

/-- The pointwise privacy and list-size guarantees, holding on all fixed-size datasets. -/
def PrivateLists {E : Type} {n : ℕ} (P : (Fin n → E) → PMF Output)
    (d : ℕ) (ε cap : ℝ) : Prop :=
  Cslib.Privacy.DifferentiallyPrivate Replacement P ε 0 ∧
    ∀ X, ∀ L ∈ (P X).support, OutputSize d cap L

/-- Uniform bit time bound of Appendix A.7. The exponents `c` and `b` are absolute. -/
def bitBound (K c b n d t : ℕ) (β : ℚ) (ell : ℕ) : ℕ :=
  K * (n + d ^ t + 1) ^ (c * t) * (ell + 1) ^ b * (⌈(1 : ℚ) / β⌉₊ + 1) ^ b

/-- Subspace rank parameter `r` of Theorems 11.37 and 11.38. -/
noncomputable def rank (model : Model) (α : ℝ) (t : ℕ) : ℕ :=
  ⌈(if model = .additive then 12 else 17) * α ^ (-2 + 2 / (t : ℝ))⌉₊

/-- Recovery rank parameter `r₀` of the sketch. -/
noncomputable def recoveryRank (model : Model) (α : ℝ) (t : ℕ) : ℕ :=
  ⌈(if model = .additive then 324 else 784) * α ^ (-4 + 4 / (t : ℝ))⌉₊

/-- Appendix A.7 uses `r^t` for even `t ≥ 4`. Lemma 11.41 in the paper sharpens this to `r^(t/2)`. -/
def subsampleFactor (t r : ℕ) : ℕ := if t = 2 then r else r ^ t

/-- The sketch dimension of Appendix A.7 (`app:formal:listdecoding`), with failure budget `β/4`. -/
noncomputable def sketchDimension (C_RIP c_RIP : ℝ) (p : Parameters) (d : ℕ) : ℕ :=
  ⌈Real.sqrt (4 * C_RIP * d * recoveryRank p.model p.α p.t +
    (⌈Real.log (16 / (p.β : ℝ)) / Real.log 2⌉₊ : ℝ) / c_RIP)⌉₊ ^ 2

/-- The largest dyadic sketch tolerance below the cutoff of Appendix A.7. -/
noncomputable def sketchTolerance (p : Parameters) : ℝ :=
  let k : ℝ := if p.model = .additive then 2 else 4
  let cutoff := min ((p.t : ℝ) * (p.α : ℝ) ^ (1 - k / p.t) / 6) ((p.R : ℝ) ^ 2)
  (2 : ℝ) ^ (⌊Real.log cutoff / Real.log 2⌋ : ℤ)

/-- The first inequality of (A.1) with privacy `ε/2` and failure `β/4`. -/
noncomputable def subspaceThreshold (C_RIP c_RIP : ℝ) (p : Parameters) (d : ℕ) : ℝ :=
  let η := sketchTolerance p
  32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 3) *
    (sketchDimension C_RIP c_RIP p d * Real.log ((2 * (p.R : ℝ) ^ 2 + η) / η) +
      Real.log (12 / (p.β : ℝ)) + Real.log (32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 2)))

/-- The public block shape in Algorithm 11.46 and Appendix A.7. -/
def BlockShape (p : Parameters) (n T : ℕ) : Prop :=
  0 < T ∧ T ∣ n ∧ (T : ℝ) ≤ (p.α : ℝ) * n / 4

/-- All three sample conditions in (A.1) for the finite-bit form of Theorem 11.47. -/
def PreciseSamples (C_RIP c_RIP C : ℝ) (p : Parameters) (n d T : ℕ) : Prop :=
  let r := rank p.model p.α p.t
  subspaceThreshold C_RIP c_RIP p d ≤ n ∧
  C * r / ((p.ε : ℝ) * (p.α : ℝ) ^ 2) *
    Real.log (2 * n * d * (p.R : ℝ) / ((p.α : ℝ) * p.β)) ≤ T ∧
  C * subsampleFactor p.t r / (p.α : ℝ) * Real.log (3 * n / (p.β : ℝ)) ≤ (n : ℝ) / T

/-- The common deterministic error factor of Section 11. -/
noncomputable def errorFactor (model : Model) (t : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt t * α ^ (-(if model = .additive then 1 else 2) / (t : ℝ))

/-- Theorem 11.47 (`thm:mainprecise`) as stated in Appendix A.7, for both models. All public
parameters and points read by the machine are rational. Privacy and list size apply to every
dataset with valid public parameters and block shape. The machine bounds and utility use the
public size conditions in (A.1). -/
def Theorem11_58 : Prop :=
  ∃ (C_RIP c_RIP C : ℚ) (K c b : ℕ) (A : Program),
    0 < C_RIP ∧ 0 < c_RIP ∧ 0 < C ∧ 0 < K ∧ 0 < c ∧ 0 < b ∧
    RunsWithin A
      (fun x => ∃ (p : Parameters) (n d T : ℕ) (X : QData n d),
        p.Valid n d 1 ∧ BlockShape p n T ∧ PreciseSamples C_RIP c_RIP C p n d T ∧
        x = mkInput p T X)
      (fun x =>
        let (d, _, t, _, _, _, β, _, X) := x
        bitBound K c b X.length d t β (encInput x).length) ∧
    ∀ (p : Parameters) (n d T : ℕ), p.Valid n d 1 → BlockShape p n T →
      PrivateLists (fun X : QData n d => lawOf A (mkInput p T X)) d p.ε (162 / (p.α : ℝ)) ∧
      ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
        PreciseSamples C_RIP c_RIP C p n d T →
        InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ →
        (lawOf A (mkInput p T X)).toOuterMeasure
          {L | ¬ Hits L μ (91 * errorFactor p.model p.t p.α)} ≤ ENNReal.ofReal p.β

/-- Logarithmic factor for the bounded-covariance sampling corollary. -/
noncomputable def publicLog (p : Parameters) (d : ℕ) : ℝ :=
  1 + Real.log (d + 1) + Real.log (1 + Real.log p.R) +
    Real.log (1 / (p.α : ℝ)) + Real.log (1 / (p.ε : ℝ)) + Real.log (1 / (p.β : ℝ))

/-- Logarithms used by the two deterministic-input theorems. Evaluating at dimension one
leaves only an absolute additive constant and the four public parameter logarithms. -/
noncomputable abbrev mainPublicLog (p : Parameters) : ℝ := publicLog p 1

theorem mainPublicLog_le_publicLog (p : Parameters) {d : ℕ} (hd : 0 < d) :
    mainPublicLog p ≤ publicLog p d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold mainPublicLog publicLog
  push_cast
  gcongr

/-- The coefficient bounding `r Dₜ(r)/α³` for the Appendix A.7 versions of Theorems 11.6 and 11.7. -/
noncomputable def blockTerm (t : ℕ) (α : ℝ) : ℝ :=
  if t = 2 then 70 ^ 2 / α ^ 5
  else (70 : ℝ) ^ (t + 1) * α ^ (-2 * (t : ℝ) - 3 + 2 / (t : ℝ))

/-- A closed sufficient sample threshold of the displayed `ẼO` order. Its (t)-only
factor accounts for taking logarithms of the bound for the subsampling term. -/
noncomputable def mainThreshold (C : ℝ) (p : Parameters) (d : ℕ) : ℝ :=
  C * ((p.t : ℝ) + 1) ^ 2 * Real.log p.R * mainPublicLog p ^ 2 / (p.ε : ℝ) *
    (d * (p.α : ℝ) ^ (-7 + 4 / (p.t : ℝ)) + blockTerm p.t p.α)

/-- The same encoded interface, with the main algorithm choosing its own public block count.
The unused input field has value zero. -/
def MainInput (x : Input) : Prop :=
  ∃ (p : Parameters) (n d : ℕ) (X : QData n d), p.Valid n d 2 ∧ x = mkInput p 0 X

/-- The finite-bit main algorithm has the stated uniform bound on the rational interface.
Public inputs that fail the sample-size checks can take the paper's fixed fallback. -/
def MainRuntime (A : Program) : Prop :=
  ∃ K c b : ℕ, 0 < K ∧ 0 < c ∧ 0 < b ∧
    RunsWithin A MainInput (fun x =>
      let (d, _, t, _, _, _, β, _, X) := x
      bitBound K c b X.length d t β (encInput x).length)

/-- The error constant obtained by the factor-two rescaling and `α' ≥ α/2` in the main proof. -/
def mainErrorConstant (model : Model) : ℝ := if model = .additive then 258 else 364

/-- The common proposition for the fixed-model main theorems. The paper's
(O(1/α)) list size is at most `324/α` by the reduction to Theorem 11.47. -/
def MainTheorem (model : Model) : Prop :=
  ∃ (C : ℚ) (A : Program), 0 < C ∧ MainRuntime A ∧
    ∀ (p : Parameters) (n d : ℕ), p.model = model → p.Valid n d 2 →
      PrivateLists (fun X : QData n d => lawOf A (mkInput p 0 X)) d p.ε (324 / (p.α : ℝ)) ∧
      ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
        mainThreshold C p d ≤ n →
        InputMoments model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ →
        (lawOf A (mkInput p 0 X)).toOuterMeasure
          {L | ¬ Hits L μ (mainErrorConstant model * errorFactor model p.t p.α)} ≤
            ENNReal.ofReal p.β

/-- Theorem 11.6 (`thm:mainadditive`), on rational inputs for the machine. -/
def Theorem11_6 : Prop := MainTheorem .additive

/-- Theorem 11.7 (`thm:mainstrong`), on rational inputs for the machine. -/
def Theorem11_7 : Prop := MainTheorem .strong

/-! ### Distributional inputs and their rational preprocessing -/

/-- The public grid mesh `2^(-(d+4))`. Coordinate floor rounding has Euclidean error at
most `1/16` in positive dimension. -/
def dyadicDenom (d : ℕ) : ℕ := 2 ^ (d + 4)

/-- Recordwise rounding after division by the public positive scale `scale`.
The floor in each coordinate uses a public dyadic mesh. -/
noncomputable def roundPoint {d : ℕ} (scale : ℚ) (x : Vec d) : QPoint d :=
  fun j => ((⌊(dyadicDenom d : ℝ) * (x j / (scale : ℝ))⌋ : ℤ) : ℚ) / dyadicDenom d

/-- The deterministic SoS transfer obligation for the input quantizer. The quadratic
certificate has the covariance slack from Section 11. For higher even powers of two the
factor-two normalization gives the stronger slack shown below. The supplied witness
center is kept fixed. -/
def CertificateTransfer : Prop :=
  ∀ {n d : ℕ} (X : Data n d) (I : Finset (Fin n)) (μ : Vec d) (j : ℕ),
    0 < d → 1 ≤ j → I.Nonempty →
    let s : ℕ := 2 ^ j
    let B : ℝ := if s = 2 then 3 / 4 else
      (2 : ℝ) * (s : ℝ) ^ (s / 2) / 2 ^ s
    MomentBound X I μ s B →
    MomentBound (fun i => ofRat (roundPoint 1 (X i))) I μ s ((s : ℝ) ^ (s / 2))

/-- The size of the independent clean draw in Definitions 11.1 and 11.2. -/
def cleanSize (p : Parameters) (n : ℕ) : ℕ :=
  match p.model with
  | .additive => inlierCount p.α n
  | .strong => n

/-- An additive adversary may place the indexed inliers anywhere and append arbitrary records.
A strong adversary may replace records outside the retained set. -/
def Corrupts {n d : ℕ} (p : Parameters) (Y : Data (cleanSize p n) d) (X : Data n d) : Prop :=
  match h : p.model with
  | .additive => ∃ f : Fin (inlierCount p.α n) ↪ Fin n,
      ∀ i, X (f i) = Y (Fin.cast (by simp [cleanSize, h]) i)
  | .strong => AgreesOn (inlierCount p.α n) X (fun i => Y (Fin.cast (by simp [cleanSize, h]) i))

/-- The population mean, with integrability to exclude the default undefined integral. -/
def IsMean {d : ℕ} (ν : Measure (Vec d)) (μ : Vec d) : Prop :=
  Integrable (fun x => x) ν ∧ (∫ x, x ∂ν) = μ

/-- The statistical wrapper rounds each record to a rational vector, uses the rational
main algorithm, and multiplies each returned coordinate by the public scale. -/
noncomputable def roundedLaw {n d : ℕ} (A : Program) (p : Parameters) (scale : ℚ)
    (X : Data n d) : PMF Output :=
  (lawOf A (mkInput p 0 (fun i => roundPoint scale (X i)))).map
    (List.map (List.map (scale * ·)))

/-- Statistical failure with samples first, all corruptions inside the sample event, and fresh
algorithm coins after the corruption. The two right-hand sides bound the total failure by
their sum, without choosing a measurable adversary. -/
def StatisticalGuarantee {n d : ℕ} (p : Parameters) (ν : Measure (Vec d)) (μ : Vec d)
    (P : Data n d → PMF Output) (err sampleFailure coinFailure : ℝ) : Prop :=
  sampleLaw ν (cleanSize p n)
    {Y | ¬ ∀ X, Corrupts p Y X →
      (P X).toOuterMeasure {L | ¬ Hits L μ err} ≤ ENNReal.ofReal coinFailure} ≤
        ENNReal.ofReal sampleFailure

/-- The sampling threshold in the paragraph following Assumption 11.5. The lower bound
`d ≥ 2` makes this also sufficient for the quadratic Chebyshev step there. -/
def EmpiricalSamples (p : Parameters) (n d : ℕ) : Prop :=
  2 ≤ d ∧ 2 * d ^ (100 * p.t) ≤ cleanSize p n

/-- The paragraph “Samples from a distribution” after Assumption 11.5 for both models.
The clean draw contributes failure `3d⁻⁸` and an extra unit of error. -/
def CorollaryA : Prop :=
  ∃ (C : ℚ) (dMin : ℕ → ℕ) (A : Program), 0 < C ∧ MainRuntime A ∧
    ∀ (p : Parameters) (n d : ℕ) (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (μ : Vec d),
      p.Valid n d 2 → (∃ j : ℕ, 2 ≤ j ∧ p.t = 2 ^ j) → dMin p.t ≤ d →
      IsMean ν μ → ‖μ‖ ≤ (p.R : ℝ) → CertifiablyBoundedMoments ν μ (10 * p.t) →
      let P : Data n d → PMF Output := roundedLaw A p 2
      PrivateLists P d p.ε (324 / (p.α : ℝ)) ∧
      (EmpiricalSamples p n d → mainThreshold C p d ≤ n →
        StatisticalGuarantee p ν μ P
          (2 * mainErrorConstant p.model * errorFactor p.model p.t p.α + 1)
          (3 / (d : ℝ) ^ 8) p.β)

/-- Corollary 11.8's sufficient sample bound with an explicit polylogarithmic factor. -/
noncomputable def covarianceThreshold (C : ℝ) (p : Parameters) (d : ℕ) : ℝ :=
  C * publicLog p d ^ 2 *
    (d / (p.α : ℝ) + d * Real.log p.R / ((p.ε : ℝ) * (p.α : ℝ) ^ 5))

/-- Effective inlier fraction after invoking the DKP stability theorem. The split
`β/2 + β/2` budgets sampling and algorithm failure respectively. -/
def covarianceCall (p : Parameters) (n : ℕ) : Parameters :=
  { p with t := 2, α := ((inlierCount p.α n / 2 : ℕ) : ℚ) / n, β := p.β / 2 }

/-- Corollary 11.8 (`cor:ldme-boundedcov`) for both models. `H` is a positive absolute
normalization factor for the trimmed empirical covariance certificate. -/
def CorollaryB : Prop :=
  ∃ (C Cerror : ℚ) (H : ℕ) (A : Program),
    0 < C ∧ 0 < Cerror ∧ 0 < H ∧ MainRuntime A ∧
    ∀ (p : Parameters) (n d : ℕ) (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (μ : Vec d),
      p.Valid n d 2 → p.t = 2 → IsMean ν μ → ‖μ‖ ≤ (p.R : ℝ) → unitCovariance ν μ →
      let P : Data n d → PMF Output := fun X =>
        if inlierCount p.α n < 2 then PMF.pure [List.replicate d 0]
        else roundedLaw A (covarianceCall p n) H X
      PrivateLists P d p.ε (1296 / (p.α : ℝ)) ∧
      (covarianceThreshold C p d ≤ n →
        StatisticalGuarantee p ν μ P
          (Cerror * (p.α : ℝ) ^ (if p.model = .additive then (-1 / 2 : ℝ) else -1))
          ((p.β : ℝ) / 2) ((p.β : ℝ) / 2))

/-- The least power of two at least `max(4, 2 ⌈log₂(1/α)⌉)`. Taking an integer reciprocal
ceiling before the binary logarithm permits exact computation from rational `α`. -/
def gaussianDegree (α : ℚ) : ℕ :=
  2 ^ Nat.clog 2 (max 4 (2 * Nat.clog 2 ⌈α⁻¹⌉₊))

/-- The model-independent sample term is `2d^(100t)/α`, which also suffices in the strong
model. The other terms are those of the main theorem with the Gaussian degree. -/
noncomputable def gaussianThreshold (C : ℝ) (p : Parameters) (d : ℕ) : ℝ :=
  2 * (d : ℝ) ^ (100 * p.t) / (p.α : ℝ) + mainThreshold C p d

/-- Corollary 11.9 (`cor:ldme-gaussian`) for identity-covariance Gaussian inliers in both
models. The degree choice makes the rational algorithm quasi-polynomial in the sample
size, with the input bit length factor from Appendix A.7. -/
def CorollaryC : Prop :=
  ∃ (C Cerror : ℚ) (dMin : ℕ → ℕ) (A : Program),
    0 < C ∧ 0 < Cerror ∧ MainRuntime A ∧
    ∀ (p : Parameters) (n d : ℕ) (μ : Vec d),
      p.Valid n d 2 → p.α ≤ 1 / 2 → p.t = gaussianDegree p.α → 2 ≤ d → dMin p.t ≤ d →
      ‖μ‖ ≤ (p.R : ℝ) →
      let ν := multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)
      let P : Data n d → PMF Output := roundedLaw A p 2
      PrivateLists P d p.ε (324 / (p.α : ℝ)) ∧
      (gaussianThreshold C p d ≤ n →
        StatisticalGuarantee p ν μ P
          (Cerror * Real.sqrt (Real.log (1 / (p.α : ℝ)))) (3 / (d : ℝ) ^ 8) p.β)

/-- A positive rational dyadic upper scale, within a factor of two of its positive argument. -/
noncomputable def dyadicCeil (x : ℝ) : ℚ :=
  (2 : ℚ) ^ (⌈Real.log x / Real.log 2⌉ : ℤ)

/-- The sub-Gaussian extension after Corollary 11.9. Here `p.R` bounds the norm of the
mean in normalized units. The public dyadic `S` absorbs the absolute certifiability
constant of DHPT before the factor-two normalization from the sampling paragraph. -/
def CorollaryD : Prop :=
  ∃ (C Cerror Cscale : ℚ) (dMin : ℕ → ℕ) (A : Program),
    0 < C ∧ 0 < Cerror ∧ 1 ≤ Cscale ∧ MainRuntime A ∧
    ∀ (p : Parameters) (n d : ℕ) (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
      (μ : Vec d) (K : ℝ),
      p.Valid n d 2 → p.α ≤ 1 / 2 → p.t = gaussianDegree p.α → 2 ≤ d → dMin p.t ≤ d →
      IsMean ν μ → IsSubGaussian ν μ K →
      let S := dyadicCeil ((Cscale : ℝ) * K)
      ‖μ‖ ≤ (S : ℝ) * (p.R : ℝ) →
      let P : Data n d → PMF Output := roundedLaw A p (2 * S)
      PrivateLists P d p.ε (324 / (p.α : ℝ)) ∧
      (gaussianThreshold C p d ≤ n →
        StatisticalGuarantee p ν μ P
          (Cerror * K * Real.sqrt (Real.log (1 / (p.α : ℝ)))) (3 / (d : ℝ) ^ 8) p.β)

end ListDecoding
