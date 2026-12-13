module

public import Solutions.SBMDyadicSampler
public import Solutions.SBMDyadicApproximation
public import Solutions.SBMFiniteWalk

@[expose] public section

set_option autoImplicit false

/-!
Executable cumulative-table transitions connected to the finite walk of A.16.
The integer table and its interpretation are supplied explicitly; constructing
certified score/exponential intervals remains a separate obligation.
-/

namespace PurePrivacy1694.SBM

open SBM1694FiniteWalk

/-- One transition: interpret the supplied bits, scan the local table, decode its index. -/
def cumulativeStep {S : Type*} {q : ℕ} (counts : S → List ℕ)
    (decode : S → ℕ → S) (s : S) (bits : BitBlock q) : S :=
  decode s (selectTicket (counts s) (blockEquivFin q bits).val)

/-- The actual Boolean implementation has exactly the integer-table probability law. -/
theorem cumulativeStep_kernel {S : Type*} {q : ℕ} (counts : S → List ℕ)
    (decode : S → ℕ → S) (hsum : ∀ s, (counts s).sum = 2 ^ q) (s : S) :
    kernel (cumulativeStep (q := q) counts decode) s =
      (ticketLaw (counts s) (by rw [hsum s]; positivity)).map (decode s) := by
  unfold cumulativeStep
  rw [kernel_from_uniform_integer (fun x r => decode x (selectTicket (counts x) r.val)) s]
  rw [← dyadicSample_law q (counts s) (hsum s)]
  rw [← ticketOfBits_uniform q]
  simp only [PMF.map_comp]
  rfl

/-- No out-of-table index occurs on any supplied binary block. -/
theorem cumulativeStep_valid_index {S : Type*} {q : ℕ} (counts : S → List ℕ)
    (hsum : ∀ s, (counts s).sum = 2 ^ q) (s : S) (bits : BitBlock q) :
    selectTicket (counts s) (blockEquivFin q bits).val < (counts s).length := by
  apply selectTicket_lt_length
  rw [hsum s]
  exact (blockEquivFin q bits).isLt

/-- Executable local table: floor the non-self-loop lower endpoints and assign the rest
to the final, stay-put entry. Its decoder must interpret that entry as the current state. -/
def roundedTableStep {S : Type*} {q m : ℕ} (lower : S → Fin m → ℚ)
    (decode : S → ℕ → S) : S → BitBlock q → S :=
  cumulativeStep (fun s => transitionCounts q (lower s)) decode

/-- This bound counts actual table inspections; it is not a bit-time claim. -/
theorem roundedTableStep_inspections {S : Type*} {q m : ℕ}
    (lower : S → Fin m → ℚ) (s : S) (bits : BitBlock q) :
    selectInspections (transitionCounts q (lower s)) (blockEquivFin q bits).val ≤ m + 1 := by
  have h := selectInspections_le (transitionCounts q (lower s)) (blockEquivFin q bits).val
  simpa [transitionCounts] using h

theorem roundedTableStep_kernel {S : Type*} {q m : ℕ}
    (lower : S → Fin m → ℚ) (decode : S → ℕ → S) (p : S → Fin m → ℝ)
    (hp : ∀ s i, 0 ≤ p s i) (hlower : ∀ s i, (lower s i : ℝ) ≤ p s i)
    (hsum : ∀ s, ∑ i, p s i ≤ 1) (s : S) :
    kernel (roundedTableStep (q := q) lower decode) s =
      (ticketLaw (transitionCounts q (lower s))
        (by rw [transitionCounts_sum q (lower s) (p s) (hp s) (hlower s) (hsum s)];
            positivity)).map (decode s) := by
  apply cumulativeStep_kernel
  intro x
  exact transitionCounts_sum q (lower x) (p x) (hp x) (hlower x) (hsum x)

/-- Joint law of the executable rounded-table walk; no ideal real-valued sampling is used. -/
theorem roundedTableStep_run_law {S : Type*} {q m : ℕ}
    (lower : S → Fin m → ℚ) (decode : S → ℕ → S) (T : ℕ) (s : S) :
    (tapeLaw q T).map (run (roundedTableStep lower decode) s) =
      walkLaw (kernel (roundedTableStep (q := q) lower decode)) T s :=
  run_law _ T s

end PurePrivacy1694.SBM
