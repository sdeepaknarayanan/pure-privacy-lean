module

public import ListDecoding.PublicRecoveryGrid
public import ListDecoding.RecoveryCodecRuntime
public import SumOfSquaresSolver.Algorithm.Budget

/-! A public packet-size cap for every frame the finite recovery can return. -/

@[expose] public section

namespace ListDecoding

open Matrix Turing.MultiTapeTM Recovery SpectralDecode NumericalDecode

private def listBound (n b : ℕ) := n * (2 * b + 1)

private theorem length_encFinList_le {A : Type*} (enc : A ↪ List Bool) {n b : ℕ} (f : Fin n → A)
    (h : ∀ i, (enc (f i)).length ≤ b) : (encList enc (List.ofFn f)).length ≤ listBound n b := by
  have hb := length_encList_uniform_le enc (List.ofFn f) b (fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h i)
  simpa only [List.length_ofFn, listBound] using hb

private theorem listBound_polyBounded {I : Type*} {size n b : I → ℕ}
    (hn : PolyBounded size n) (hb : PolyBounded size b) : PolyBounded size (fun x => listBound (n x) (b x)) :=
  hn.mul (((PolyBounded.const 2).mul hb).add (PolyBounded.const 1))

private def pairBound (a b : ℕ) := 2 * a + 1 + b

private theorem pairBound_polyBounded {I : Type*} {size a b : I → ℕ}
    (ha : PolyBounded size a) (hb : PolyBounded size b) : PolyBounded size (fun x => pairBound (a x) (b x)) :=
  (((PolyBounded.const 2).mul ha).add (PolyBounded.const 1)).add hb

namespace RecoveryGridInput

variable {c : FiniteConstants}

def packedRecovery (x : RecoveryGridInput c) : RecoveryListInput :=
  packRecoveryInput x.Z x.query (4 * x.p.R ^ 2) (3 * x.score.tolerance / 2) (x.score.tolerance / 16)

def recoveryMatrixOutputBits (solve : SoS.Solver.Input → SoS.Solver.Output)
    (x : RecoveryGridInput c) : ℕ := (encOption (encList (encList encRat))
      (runRecoveryMatrixL solve x.packedRecovery)).length

def errorBits (x : RecoveryGridInput c) : ℕ :=
  scoreRatBits x.score.tolerance + 2 * scoreRatBits 16 + 2 * (2 * x.d + 4)

theorem errorBits_le (x : RecoveryGridInput c) : scoreRatBits (x.score.tolerance / 16 / (x.d : ℚ)) ≤ x.errorBits := by
  refine (length_encRat_div_le _ _).trans ?_
  exact Nat.add_le_add (length_encRat_div_le _ _) (Nat.mul_le_mul_left 2 (scoreRatBits_natCast_le x.d))

theorem errorBits_polyBounded : PolyBounded (scale (c := c)) (errorBits (c := c)) := by
  let size := scale (c := c)
  have hd : PolyBounded size (fun x => x.d) := PolyBounded.self.mono fun x => x.d_le_scale
  exact (toleranceBits_polyBounded.add (PolyBounded.const (2 * scoreRatBits 16))).add
    ((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hd).add (PolyBounded.const 4)))

theorem packedRecoveryBits_polyBounded (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    PolyBounded (scale (c := c)) (fun x => (encRecoveryListInput x.packedRecovery).length) := by
  let size := scale (c := c)
  have hd : PolyBounded size (fun x => x.d) := PolyBounded.self.mono fun x => x.d_le_scale
  have hs : PolyBounded size (fun x => x.side ^ 2) := (side_polyBounded hc hc').pow 2
  have hZ := listBound_polyBounded hs (listBound_polyBounded hd (listBound_polyBounded hd
    (signCoordinateBound_polyBounded hc hc')))
  have hq := listBound_polyBounded hs (queryCoordinateBound_polyBounded hc hc')
  have hB := (PolyBounded.const (scoreRatBits 4 + 6)).add ((PolyBounded.const 2).mul (Rbits_polyBounded (c := c)))
  have hr := (PolyBounded.const (scoreRatBits 3 + 2 * scoreRatBits 2)).add (toleranceBits_polyBounded (c := c))
  have hδ := (toleranceBits_polyBounded (c := c)).add (PolyBounded.const (2 * scoreRatBits 16))
  apply (pairBound_polyBounded hd (pairBound_polyBounded hZ (pairBound_polyBounded hq
    (pairBound_polyBounded hB (pairBound_polyBounded hr hδ))))).mono
  intro x
  have hZ' : (encList (encList (encList encRat))
      (List.ofFn fun l : Fin (x.side ^ 2) => List.ofFn fun i : Fin x.d => List.ofFn (x.Z l i))).length ≤
      listBound (x.side ^ 2) (listBound x.d (listBound x.d x.signCoordinateBound)) := by
    apply length_encFinList_le
    intro l
    apply length_encFinList_le
    intro i
    apply length_encFinList_le
    exact x.signCoordinate_le l i
  have hq' : (encList encRat (List.ofFn x.query)).length ≤ listBound (x.side ^ 2) x.queryCoordinateBound :=
    length_encFinList_le _ _ (x.queryCoordinate_le hc hc')
  have hB' : scoreRatBits (4 * x.p.R ^ 2) ≤ scoreRatBits 4 + 6 + 2 * scoreRatBits x.p.R :=
    (length_encRat_mul_le _ _).trans (by
      have h := scoreRatBits_pow_le x.p.R 2
      change scoreRatBits 4 + scoreRatBits (x.p.R ^ 2) ≤ _
      omega)
  have hr' : scoreRatBits (3 * x.score.tolerance / 2) ≤
      scoreRatBits 3 + 2 * scoreRatBits 2 + scoreRatBits x.score.tolerance :=
    (length_encRat_div_le _ _).trans (by
      have h : scoreRatBits (3 * x.score.tolerance) ≤ scoreRatBits 3 + scoreRatBits x.score.tolerance :=
        length_encRat_mul_le _ _
      change scoreRatBits (3 * x.score.tolerance) + 2 * scoreRatBits 2 ≤ _
      omega)
  have hδ' : scoreRatBits (x.score.tolerance / 16) ≤ scoreRatBits x.score.tolerance + 2 * scoreRatBits 16 :=
    length_encRat_div_le _ _
  simp only [packedRecovery, packRecoveryInput, encRecoveryListInput, length_encPair,
    encUnary_apply, List.length_replicate, pairBound]
  have monoPair {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) : 2 * a + 1 + b ≤ 2 * A + 1 + B :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1) hb
  exact monoPair le_rfl (monoPair hZ' (monoPair hq' (monoPair hB' (monoPair hr' hδ'))))

theorem recoveryMatrixOutputBits_polyBounded (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP)
    {C : ℕ} (hC : 1 ≤ C) {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    PolyBounded (scale (c := c)) (recoveryMatrixOutputBits solve) :=
  (runRecoveryMatrixL_polyTime hC hsolve).polyBounded_length.comp (packedRecoveryBits_polyBounded hc hc')

theorem recoveryMatrixEntryBits_le (x : RecoveryGridInput c) (solve : SoS.Solver.Input → SoS.Solver.Output)
    (out : SoS.Solver.RawPoly)
    (h : runRecoveryWith solve x.Z x.query (3 * x.score.tolerance / 2) (4 * x.p.R ^ 2)
      (x.score.tolerance / 16) = some out) (i j : Fin x.d) :
    scoreRatBits (readRecovery x.d out i j) ≤ x.recoveryMatrixOutputBits solve := by
  let A := readRecovery x.d out
  let rows := List.ofFn fun i : Fin x.d => List.ofFn (A i)
  have he : runRecoveryMatrixL solve x.packedRecovery = some rows := by
    unfold packedRecovery
    rw [runRecoveryMatrixL_eq solve x.Z x.query, h]
    rfl
  unfold recoveryMatrixOutputBits
  rw [he, encOption_some, List.length_cons]
  have hi : List.ofFn (A i) ∈ rows := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hj : A i j ∈ List.ofFn (A i) := List.mem_ofFn.mpr ⟨j, rfl⟩
  exact (SoS.Solver.Correctness.length_encList_le_of_mem encRat hj).trans
    ((SoS.Solver.Correctness.length_encList_le_of_mem (encList encRat) hi).trans (Nat.le_succ _))

end RecoveryGridInput

private theorem recoveryPublicScale_pos (p : Parameters) (n d : ℕ) : 0 < recoveryPublicScale p n d := by
  unfold recoveryPublicScale
  positivity

private theorem publicFrameBitBound_le (p : Parameters) {n d : ℕ} (K e : ℕ) (ht : 1 ≤ p.t) :
    K * (recoveryPublicScale p n d + 1) ^ e ≤ bitBound (K * 2 ^ e) e e n d p.t p.β (recoveryPublicBits p) := by
  have hz := recoveryPublicScale_pos p n d
  calc
    _ ≤ K * (2 * recoveryPublicScale p n d) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (K * 2 ^ e) * recoveryPublicScale p n d ^ e := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      have hp : (n + d ^ p.t + 1) ^ e ≤ (n + d ^ p.t + 1) ^ (e * p.t) :=
        Nat.pow_le_pow_right (by omega) (by simpa only [mul_one] using Nat.mul_le_mul_left e ht)
      unfold recoveryPublicScale bitBound
      simp only [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)) |>.trans_eq
        (by simp only [mul_assoc])

/-- A single data-independent cap covers every executable recovery frame
returned from a validated score grid and the public sign sketch. -/
theorem exists_publicRecoveryFrameBound (c : FiniteConstants) (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP)
    {C : ℕ} (hC : 1 ≤ C) {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ∃ K e : ℕ, ∀ (x : RecoveryGridInput c) (T ell : ℕ),
      let cfg := chooseFiniteParameters c x.p x.n x.d T ell
      ∀ U : Matrix (Fin x.d) (Fin (min cfg.rank x.d)) ℚ,
        finiteRecoverWithMap solve cfg x.d rfl x.Z x.query = some U →
        (encOutput (projectionColumns U)).length ≤ bitBound K e e x.n x.d x.p.t x.p.β (recoveryPublicBits x.p) := by
  let size := RecoveryGridInput.scale (c := c)
  have hd : PolyBounded size (fun x => x.d) := PolyBounded.self.mono fun x => x.d_le_scale
  have hb := RecoveryGridInput.recoveryMatrixOutputBits_polyBounded hc hc' hC hsolve
  obtain ⟨B, e, hB⟩ := (spectralFrameLengthBound_polyBounded hd hb (RecoveryGridInput.errorBits_polyBounded (c := c))).exists_le
  refine ⟨B * 2 ^ e, e, ?_⟩
  intro x T ell cfg U h
  let η := x.score.tolerance
  let δ := η / 16
  let out := runRecoveryWith solve x.Z x.query (3 * η / 2) (4 * x.p.R ^ 2) δ
  have h' : out.map (fun raw => rationalSpectralColumns (readRecovery x.d raw) (δ / (x.d : ℚ)) cfg.rank) = some U := h
  cases ho : out with
  | none => simp [ho] at h'
  | some raw =>
    rw [ho, Option.map_some, Option.some.injEq] at h'
    have he := rationalSpectralColumns_encodedLength_le (readRecovery x.d raw) (δ / (x.d : ℚ)) cfg.rank
      (x.recoveryMatrixOutputBits solve) x.errorBits (x.recoveryMatrixEntryBits_le solve raw ho) x.errorBits_le
    rw [h'] at he
    have ht : 1 ≤ x.p.t := by have h := x.valid.2.2.1; omega
    exact he.trans ((hB x).trans (publicFrameBitBound_le x.p B e ht))

end ListDecoding
