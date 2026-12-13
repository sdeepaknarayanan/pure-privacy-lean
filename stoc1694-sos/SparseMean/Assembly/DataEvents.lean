import SparseMean.GaussianCore
import SparseMean.Bit.Records
import SparseMean.Bit.GaussTail
import SparseMean.Assembly.Constants

/-!
# The data event of the utility statement (`ASSEMBLY_PLAN.md`, utility chain, steps 1–3)

For the parameters of the frozen statement (`SparseMean/Bit/Statement.lean`, `Theorem10_1`), a
`k`-sparse `μ⋆` with `‖μ⋆‖ ≤ R` and an admissible `R̄`, the data event is
`Gdata = CoreEvent(η̂/4) ∩ {‖X⋆ᵢ‖_∞ ≤ R̄}` with `η̂ = etaQ c α`. `GaussianCore` at level `η̂/4`
with failure `β/4` and `GaussTail` with failure `β/8` give `P(Gdataᶜ) ≤ 3β/8 ≤ β/2`.

## Main results

* `GaussianCoreWith C C_res`: the body of `GaussianCore` with explicit constants;
  `gaussianCoreWith_of_core` extracts them from `GaussianCore`.
* `etaQ_facts`: for `0 < c ≤ 1/4` and `0 < α ≤ c`, `0 < η ≤ η̂ ≤ 2η ≤ 1/8` with `η = etaOf c α`.
* `psi_etaOf_le`: `ψ(η) ≤ 4 ψ(η̂/4)` (monotonicity of `ψ` and `ψ(η̂) ≤ 4 ψ(η̂/4)`).
* `dataEvent_compl_le`: `P(Gdataᶜ) ≤ β/2` under the sample-size condition
  `16 C (k² log d + log(4/β)) / ψ(η)² ≤ n`.
* `dataEvent_core`, `dataEvent_bound`: the two parts of the event.
* `dataEvent_resilient`: the records `π(X⋆)` are `η̂`-resilient with the constant `2 C_res + 1`
  (`resilient_of_core`, `resilient_records`).
* `dataEvent_corruption`: for `η₀ ≤ η`, the records of an `η₀`-corruption are an `η̂`-corruption
  of the records `π(X⋆)` (`corruption_records`, `IsCorruption.mono`).
* `exists_dataEvent`: all of it in the shape of `Theorem10_1`'s utility clause.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit

/-! ### `GaussianCore` with explicit constants -/

/-- The body of `GaussianCore` with the constants `C`, `C_res`. -/
def GaussianCoreWith (C Cres : ℝ) : Prop :=
  ∀ (n d k : ℕ) (η β : ℝ) (μs : Vec d), 1 ≤ k → k ≤ d → 2 ≤ d → 0 < η → η ≤ 1 / 8 →
    0 < β → β < 1 → C * (k ^ 2 * Real.log d + Real.log (1 / β)) / psi η ^ 2 ≤ n →
    sampleLaw μs n {Xs | ¬ CoreEvent k η Cres μs Xs} ≤ ENNReal.ofReal β

theorem gaussianCoreWith_of_core (hG : GaussianCore) :
    ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ GaussianCoreWith C Cres :=
  hG

/-! ### The rational `η̂` -/

theorem one_le_log_four : 1 ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- For `0 < c ≤ 1/4` and `0 < α ≤ c`: `0 < η ≤ η̂ ≤ 2η ≤ 1/8` with `η = etaOf c α` and
`η̂ = etaQ c α`, and `η̂ > 0` as a rational. -/
theorem etaQ_facts {c α : ℚ} (hc0 : 0 < c) (hc : (c : ℝ) ≤ 1 / 4) (hα0 : 0 < α)
    (hαc : (α : ℝ) ≤ c) :
    0 < etaOf c α ∧ etaOf c α ≤ ((etaQ c α : ℚ) : ℝ) ∧
      ((etaQ c α : ℚ) : ℝ) ≤ 2 * etaOf c α ∧ 2 * etaOf c α ≤ 1 / 8 ∧ 0 < etaQ c α := by
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hα4 : (α : ℝ) ≤ 1 / 4 := hαc.trans hc
  have hα4q : α ≤ 1 / 4 := by
    have h := hα4
    rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by push_cast; ring] at h
    exact_mod_cast h
  obtain ⟨hb1, hb2⟩ := etaQ_bounds hc0.le hα0 hα4q
  have hinv : (4 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0']; linarith
  have hlog : 1 ≤ Real.log (1 / (α : ℝ)) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) hinv)
  have hsq : 1 ≤ Real.sqrt (Real.log (1 / (α : ℝ))) := Real.one_le_sqrt.2 hlog
  have hpos : 0 < etaOf c α := by
    unfold etaOf
    exact div_pos (mul_pos hc0' hα0') (by linarith)
  have hle : etaOf c α ≤ (c : ℝ) * α := by
    unfold etaOf
    exact div_le_self (mul_pos hc0' hα0').le hsq
  have hca : (c : ℝ) * α ≤ 1 / 16 := by nlinarith
  refine ⟨hpos, hb1, hb2, by linarith, ?_⟩
  have : (0 : ℝ) < ((etaQ c α : ℚ) : ℝ) := hpos.trans_le hb1
  exact_mod_cast this

/-- `ψ(η) ≤ 4 ψ(η̂/4)` for `0 < η ≤ η̂ ≤ 1/8`. -/
theorem psi_le_four_psi_quarter {η ηh : ℝ} (hη : 0 < η) (hηh : η ≤ ηh) (hηh8 : ηh ≤ 1 / 8) :
    psi η ≤ 4 * psi (ηh / 4) := by
  have hηh0 : 0 < ηh := hη.trans_le hηh
  have h1 := psi_mono hη hηh hηh8
  have h2 := psi_le_ratio (x := ηh / 4) (y := ηh) (by positivity) (by linarith)
  have e : ηh / (ηh / 4) = 4 := by field_simp
  rw [e] at h2
  linarith

/-! ### The data event -/

/-- **The data event** `Gdata = CoreEvent(η̂/4) ∩ {‖X⋆ᵢ‖_∞ ≤ R̄}`, `η̂ = etaQ c α`. -/
def dataEvent (n : ℕ) {d : ℕ} (k : ℕ) (c α : ℚ) (Cres : ℝ) (μs : Vec d) (Rb : ℚ) :
    Set (Fin n → Vec d) :=
  {Xs | CoreEvent k (((etaQ c α : ℚ) : ℝ) / 4) Cres μs Xs ∧ ∀ i j, |Xs i j| ≤ (Rb : ℝ)}

theorem dataEvent_core {n d k : ℕ} {c α : ℚ} {Cres : ℝ} {μs : Vec d} {Rb : ℚ}
    {Xs : Fin n → Vec d} (h : Xs ∈ dataEvent n k c α Cres μs Rb) :
    CoreEvent k (((etaQ c α : ℚ) : ℝ) / 4) Cres μs Xs :=
  h.1

theorem dataEvent_bound {n d k : ℕ} {c α : ℚ} {Cres : ℝ} {μs : Vec d} {Rb : ℚ}
    {Xs : Fin n → Vec d} (h : Xs ∈ dataEvent n k c α Cres μs Rb) :
    ∀ i j, |Xs i j| ≤ (Rb : ℝ) :=
  h.2

/-- **The failure probability of the data event.** For the parameters of `Theorem10_1`
(`1 ≤ k ≤ d`, `2 ≤ d`, `0 < β < 1/10`, `0 < α ≤ c ≤ 1/4`), `‖μ⋆‖ ≤ R`, an admissible `R̄`, and
`n ≥ 16 C (k² log d + log(4/β)) / ψ(η)²` with `η = etaOf c α` and `C` the constant of
`GaussianCore`: `P(Gdataᶜ) ≤ β/2`. -/
theorem dataEvent_compl_le {C Cres : ℝ} (hG : GaussianCoreWith C Cres) (hC : 0 < C)
    {n d k : ℕ} {c α β : ℚ} {R : ℝ} {Rb : ℚ} (μs : Vec d) (hk : 1 ≤ k) (hkd : k ≤ d)
    (hd : 2 ≤ d) (hc0 : 0 < c) (hc : (c : ℝ) ≤ 1 / 4) (hα0 : 0 < α) (hαc : (α : ℝ) ≤ c)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 10) (hμR : ‖μs‖ ≤ R) (hRb : RbarOK R n d β Rb)
    (hn : 16 * C * (k ^ 2 * Real.log d + Real.log (4 / β)) / psi (etaOf c α) ^ 2 ≤ n) :
    sampleLaw μs n (dataEvent n k c α Cres μs Rb)ᶜ ≤ ENNReal.ofReal (β / 2) := by
  obtain ⟨hη, hηh, hηh2, hη8, -⟩ := etaQ_facts hc0 hc hα0 hαc
  set η := etaOf c α with hηdef
  set ηh : ℝ := ((etaQ c α : ℚ) : ℝ) with hηhdef
  have hβ0' : (0 : ℝ) < β := by exact_mod_cast hβ0
  have hβ1' : (β : ℝ) < 1 / 10 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hβ1
    push_cast at h
    exact h
  have hηh8 : ηh ≤ 1 / 8 := hηh2.trans hη8
  have hηh0 : 0 < ηh := hη.trans_le hηh
  -- the sample-size condition of `GaussianCore` at `η̂/4` and `β/4`
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlogd : 0 < Real.log d := Real.log_pos hd'
  have hlogb : 0 < Real.log (4 / (β : ℝ)) :=
    Real.log_pos (by rw [lt_div_iff₀ hβ0']; linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set X := (k : ℝ) ^ 2 * Real.log d + Real.log (4 / (β : ℝ)) with hX
  have hX0 : 0 < X := by positivity
  have hpη : 0 < psi η := psi_pos hη (by linarith)
  have hpq : 0 < psi (ηh / 4) := psi_pos (by positivity) (by linarith)
  have hpsi : psi η ≤ 4 * psi (ηh / 4) := psi_le_four_psi_quarter hη hηh hηh8
  have hpsi2 : psi η ^ 2 / 16 ≤ psi (ηh / 4) ^ 2 := by nlinarith
  have hsize : C * ((k : ℝ) ^ 2 * Real.log d + Real.log (1 / ((β : ℝ) / 4))) /
      psi (ηh / 4) ^ 2 ≤ n := by
    rw [one_div_div]
    refine le_trans ?_ hn
    rw [← hX, show 16 * C * X / psi η ^ 2 = C * X / (psi η ^ 2 / 16) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpsi2
  have hcore := hG n d k (ηh / 4) ((β : ℝ) / 4) μs hk hkd hd (by positivity) (by linarith)
    (by positivity) (by linarith) hsize
  -- `n ≥ 1`
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have htail := sampleLaw_coord_bound n d hn1 (by omega) hβ0' (by linarith) μs R hμR
  -- the union bound
  have hsub : (dataEvent n k c α Cres μs Rb)ᶜ ⊆ {Xs | ¬ CoreEvent k (ηh / 4) Cres μs Xs} ∪
      {X | ∃ i j, R + 2 * Real.sqrt d + Real.sqrt (2 * Real.log (8 * n / (β : ℝ))) < |X i j|} := by
    intro Xs hXs
    simp only [dataEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall,
      not_le] at hXs
    rcases hXs with h | ⟨i, j, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, j, lt_of_le_of_lt hRb.1 h⟩
  calc sampleLaw μs n (dataEvent n k c α Cres μs Rb)ᶜ
      ≤ sampleLaw μs n ({Xs | ¬ CoreEvent k (ηh / 4) Cres μs Xs} ∪
          {X | ∃ i j, R + 2 * Real.sqrt d + Real.sqrt (2 * Real.log (8 * n / (β : ℝ))) <
            |X i j|}) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((β : ℝ) / 4) + ENNReal.ofReal ((β : ℝ) / 8) :=
        (measure_union_le _ _).trans (add_le_add hcore htail)
    _ = ENNReal.ofReal ((β : ℝ) / 4 + (β : ℝ) / 8) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((β : ℝ) / 2) := ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Consequences on the records -/

/-- **Resilience of the records** on the data event: `π(X⋆)` is `η̂`-resilient with the constant
`2 C_res + 1`. -/
theorem dataEvent_resilient {n d k : ℕ} {c α : ℚ} {Cres : ℝ} {μs : Vec d} {Rb : ℚ}
    {Xs : Fin n → Vec d} (hn : 0 < n) (hk : 1 ≤ k) (hkd : k ≤ d) (hc0 : 0 < c)
    (hc : (c : ℝ) ≤ 1 / 4) (hα0 : 0 < α) (hαc : (α : ℝ) ≤ c)
    (h : Xs ∈ dataEvent n k c α Cres μs Rb) :
    Resilient k (etaQ c α) (2 * Cres + 1) μs
      (fun i => recReal (meshOf k (etaQ c α)) Rb (Xs i)) := by
  obtain ⟨hη, hηh, hηh2, hη8, hq⟩ := etaQ_facts hc0 hc hα0 hαc
  have hηh8 : ((etaQ c α : ℚ) : ℝ) ≤ 1 / 8 := hηh2.trans hη8
  have hηh0 : (0 : ℝ) < ((etaQ c α : ℚ) : ℝ) := hη.trans_le hηh
  have hres := resilient_of_core hn hk (by positivity) (by linarith) h.1
  exact resilient_records hk hkd hq hηh8 Rb hres h.2

/-- **Corruptions of the records**: for `η₀ ≤ η = etaOf c α`, the records of an `η₀`-corruption
`X` of `X⋆` are an `η̂`-corruption of the records of `X⋆`, for every mesh `ℓ₀`. -/
theorem corruption_records_etaQ {n d : ℕ} {c α : ℚ} (hc0 : 0 < c) (hc : (c : ℝ) ≤ 1 / 4)
    (hα0 : 0 < α) (hαc : (α : ℝ) ≤ c) (ℓ₀ : ℕ) (Rb : ℚ) {η₀ : ℝ} (hη₀ : η₀ ≤ etaOf c α)
    {Xs X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X) :
    IsCorruption ((etaQ c α : ℚ) : ℝ) (fun i => recReal ℓ₀ Rb (Xs i))
      (fun i => recReal ℓ₀ Rb (X i)) :=
  SparseMean.Bit.IsCorruption.mono (corruption_records ℓ₀ Rb hX)
    (hη₀.trans (etaQ_facts hc0 hc hα0 hαc).2.1)

/-- `dataEvent_corruption`: `corruption_records_etaQ` at the mesh `meshOf k η̂`. -/
theorem dataEvent_corruption {n d k : ℕ} {c α : ℚ} (hc0 : 0 < c) (hc : (c : ℝ) ≤ 1 / 4)
    (hα0 : 0 < α) (hαc : (α : ℝ) ≤ c) (Rb : ℚ) {η₀ : ℝ} (hη₀ : η₀ ≤ etaOf c α)
    {Xs X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X) :
    IsCorruption ((etaQ c α : ℚ) : ℝ) (fun i => recReal (meshOf k (etaQ c α)) Rb (Xs i))
      (fun i => recReal (meshOf k (etaQ c α)) Rb (X i)) :=
  corruption_records_etaQ hc0 hc hα0 hαc _ Rb hη₀ hX

/-! ### All together -/

/-- **The data event, packaged.** Under the hypotheses of `dataEvent_compl_le`, there is a set
`Gdata` with `P(Gdataᶜ) ≤ β/2` such that every `X⋆ ∈ Gdata` satisfies `CoreEvent(η̂/4)`,
`‖X⋆ᵢ‖_∞ ≤ R̄`, has `η̂`-resilient records with `2 C_res + 1`, and the records of every
`η₀`-corruption (`η₀ ≤ η`) are an `η̂`-corruption of its records. -/
theorem exists_dataEvent {C Cres : ℝ} (hG : GaussianCoreWith C Cres) (hC : 0 < C)
    {n d k : ℕ} {c α β : ℚ} {R : ℝ} {Rb : ℚ} (μs : Vec d) (hk : 1 ≤ k) (hkd : k ≤ d)
    (hd : 2 ≤ d) (hc0 : 0 < c) (hc : (c : ℝ) ≤ 1 / 4) (hα0 : 0 < α) (hαc : (α : ℝ) ≤ c)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 10) (hμR : ‖μs‖ ≤ R) (hRb : RbarOK R n d β Rb)
    (hn : 16 * C * (k ^ 2 * Real.log d + Real.log (4 / β)) / psi (etaOf c α) ^ 2 ≤ n) :
    ∃ Gdata : Set (Fin n → Vec d), sampleLaw μs n Gdataᶜ ≤ ENNReal.ofReal (β / 2) ∧
      ∀ Xs ∈ Gdata, CoreEvent k (((etaQ c α : ℚ) : ℝ) / 4) Cres μs Xs ∧
        (∀ i j, |Xs i j| ≤ (Rb : ℝ)) ∧
        Resilient k (etaQ c α) (2 * Cres + 1) μs
          (fun i => recReal (meshOf k (etaQ c α)) Rb (Xs i)) ∧
        ∀ η₀ : ℝ, η₀ ≤ etaOf c α → ∀ X : Fin n → Vec d, IsCorruption η₀ Xs X →
          IsCorruption ((etaQ c α : ℚ) : ℝ) (fun i => recReal (meshOf k (etaQ c α)) Rb (Xs i))
            (fun i => recReal (meshOf k (etaQ c α)) Rb (X i)) := by
  have hn0 : 0 < n := by
    have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have hlogd : 0 < Real.log d := Real.log_pos hd'
    have hβ0' : (0 : ℝ) < β := by exact_mod_cast hβ0
    have hβ1' : (β : ℝ) < 1 / 10 := by
      have h := (Rat.cast_lt (K := ℝ)).mpr hβ1
      push_cast at h
      exact h
    have hlogb : 0 < Real.log (4 / (β : ℝ)) :=
      Real.log_pos (by rw [lt_div_iff₀ hβ0']; linarith)
    obtain ⟨hη, -, -, hη8, -⟩ := etaQ_facts hc0 hc hα0 hαc
    have hp : 0 < psi (etaOf c α) := psi_pos hη (by linarith)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  refine ⟨dataEvent n k c α Cres μs Rb,
    dataEvent_compl_le hG hC μs hk hkd hd hc0 hc hα0 hαc hβ0 hβ1 hμR hRb hn,
    fun Xs hXs => ⟨hXs.1, hXs.2,
      dataEvent_resilient hn0 hk hkd hc0 hc hα0 hαc hXs,
      fun η₀ hη₀ X hX => dataEvent_corruption hc0 hc hα0 hαc Rb hη₀ hX⟩⟩

end SparseMean.Assembly
