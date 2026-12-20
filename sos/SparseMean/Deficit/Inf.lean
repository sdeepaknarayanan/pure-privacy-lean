import SparseMean.Deficit.Defs

/-!
# Thresholds as infima over `[0, n]`

The deficit and the profile have the shape `thr Q = inf {T ∈ [0, n] : Q T}` (and `n` if the set is
empty) for a predicate `Q` that is upward closed in `T`. This file proves the generic facts that
the five properties of the deficit (`DEFICIT.md` §3) reduce to.
-/

noncomputable section

namespace SparseMean.Deficit

open Classical in
/-- `inf {T ∈ [0, n] : Q T}`, and `n` if there is no such `T`. -/
def thr (n : ℝ) (Q : ℝ → Prop) : ℝ :=
  if ∃ T ∈ Set.Icc (0 : ℝ) n, Q T then sInf {T | T ∈ Set.Icc (0 : ℝ) n ∧ Q T} else n

variable {n : ℝ} {Q Q' : ℝ → Prop}

theorem thr_def (n : ℝ) (Q : ℝ → Prop) [Decidable (∃ T ∈ Set.Icc (0 : ℝ) n, Q T)] :
    thr n Q = if ∃ T ∈ Set.Icc (0 : ℝ) n, Q T then
      sInf {T | T ∈ Set.Icc (0 : ℝ) n ∧ Q T} else n := by
  unfold thr; congr

theorem bddBelow_set : BddBelow {T | T ∈ Set.Icc (0 : ℝ) n ∧ Q T} :=
  ⟨0, fun _ hT => hT.1.1⟩

/-- `thr n Q ∈ [0, n]` for `n ≥ 0`. -/
theorem thr_mem_Icc (hn : 0 ≤ n) : thr n Q ∈ Set.Icc (0 : ℝ) n := by
  classical
  unfold thr
  split_ifs with h
  · obtain ⟨T, hT, hQ⟩ := h
    exact ⟨le_csInf ⟨T, hT, hQ⟩ fun _ h => h.1.1, csInf_le bddBelow_set ⟨hT, hQ⟩ |>.trans hT.2⟩
  · exact ⟨hn, le_rfl⟩

/-- A witness bounds the threshold. -/
theorem thr_le {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) n) (hQ : Q T) : thr n Q ≤ T := by
  classical
  unfold thr
  split_ifs with h
  · exact csInf_le bddBelow_set ⟨hT, hQ⟩
  · exact absurd ⟨T, hT, hQ⟩ h

/-- Upward closure: above the threshold, `Q` holds. -/
theorem of_thr_lt (hup : ∀ T T', Q T → T ≤ T' → T' ≤ n → Q T') {T : ℝ} (hlt : thr n Q < T)
    (hTn : T ≤ n) : Q T := by
  classical
  unfold thr at hlt
  split_ifs at hlt with h
  · obtain ⟨T₀, ⟨hT₀, hQ₀⟩, hlt₀⟩ := exists_lt_of_csInf_lt (by
      obtain ⟨T, hT, hQ⟩ := h; exact ⟨T, hT, hQ⟩) hlt
    exact hup T₀ T hQ₀ hlt₀.le hTn
  · exact absurd hTn (not_le.2 hlt)

/-- **Transfer.** If `Q T` gives `Q' (T + c)` on `[0, n]` (with `c ≥ 0`) and `Q` is upward closed,
then `thr n Q' ≤ thr n Q + c`. -/
theorem thr_le_add (hn : 0 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (hup : ∀ T T', Q T → T ≤ T' → T' ≤ n → Q T')
    (htr : ∀ T, 0 ≤ T → T + c ≤ n → Q T → Q' (T + c)) : thr n Q' ≤ thr n Q + c := by
  by_contra hcon
  push Not at hcon
  have hmem := thr_mem_Icc (Q := Q') hn
  -- `thr Q + c < thr Q' ≤ n`; pick `T` strictly between `thr Q` and `thr Q' - c`
  obtain ⟨T, h1, h2⟩ := exists_between (show thr n Q < thr n Q' - c by linarith)
  have hQmem := thr_mem_Icc (Q := Q) hn
  have hT0 : 0 ≤ T := le_trans hQmem.1 h1.le
  have hTc : T + c ≤ n := by linarith [hmem.2]
  have hQT : Q T := of_thr_lt hup h1 (by linarith)
  have := thr_le ⟨by linarith, hTc⟩ (htr T hT0 hTc hQT)
  linarith

/-- The threshold of a stronger predicate is larger. -/
theorem thr_mono (hn : 0 ≤ n) (hup : ∀ T T', Q T → T ≤ T' → T' ≤ n → Q T')
    (himp : ∀ T, 0 ≤ T → T ≤ n → Q T → Q' T) : thr n Q' ≤ thr n Q := by
  have := thr_le_add (c := 0) hn le_rfl hup (fun T h0 h1 hQ => by
    rw [add_zero] at h1 ⊢; exact himp T h0 h1 hQ)
  linarith

end SparseMean.Deficit
