import Solutions.SBMPartialParameters
import Solutions.KSRunTape

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open KST81 KSA37

/-- The public tape length and sampler are the uniform interface between the
bit-cost proof and the law-level privacy and recovery proof. -/
structure TapeImplementation where
  bits : ℕ → ℕ → ℕ
  run : (n m : ℕ) → KSMain.Graph n → (Fin (bits n m) → Bool) → KSMain.Label n

namespace TapeImplementation

noncomputable def labelLaw (I : TapeImplementation) {n : ℕ} (m : ℕ) (G : KSMain.Graph n) :
    PMF (KSMain.Label n) :=
  (PMF.uniformOfFintype (Fin (I.bits n m) → Bool)).map (I.run n m G)

/-- The same bit program serves all graph sizes, public accuracies, and tapes.
The bound may include a suffix of unused independent fair bits. -/
structure Computable (I : TapeImplementation) : Prop where
  assemble : ∃ f : List Bool × List Bool → List Bool, ∃ P : Polynomial ℕ,
    PolyComputable (Codec.bits.prod Codec.bits) Codec.bits f ∧
    ∀ n m (G : KSMain.Graph n), 2 ≤ n → 0 < m →
      I.bits n m ≤ P.eval (input m G).length ∧
      ∀ tape : Fin (P.eval (input m G).length) → Bool,
        f (input m G, List.ofFn tape) = List.ofFn (I.run n m G (takeBlock (I.bits n m) (List.ofFn tape)))

private theorem decodeLabel_ofFn {n : ℕ} (x : KSMain.Label n) :
    KSMain.decodeLabel n (List.ofFn x) = x := by
  funext i
  simp [KSMain.decodeLabel]

/-- A polynomial-bit implementation has exactly the sampler's label law on
all valid public input sizes. -/
theorem randAlg (I : TapeImplementation) (hI : I.Computable) :
    ∃ A : RandAlg, ∀ n m (G : KSMain.Graph n), 2 ≤ n → 0 < m →
      (∀ tape : Fin (A.bits.eval (input m G).length) → Bool,
        (A.run (input m G) (List.ofFn tape)).length = n) ∧
      SBMPartial.labelLaw A m G = I.labelLaw m G := by
  obtain ⟨f, P, hf, h⟩ := hI.assemble
  obtain ⟨machine, hpoly, he⟩ := hf
  refine ⟨⟨machine, P, hpoly⟩, ?_⟩
  intro n m G hn hm
  obtain ⟨hbits, hrun⟩ := h n m G hn hm
  have hexact (tape : Fin (P.eval (input m G).length) → Bool) :
      machine (bitPair (input m G) (List.ofFn tape)) =
        List.ofFn (I.run n m G (takeBlock (I.bits n m) (List.ofFn tape))) := by
    exact (he (input m G, List.ofFn tape)).trans (hrun tape)
  refine ⟨fun tape => ?_, ?_⟩
  · change (machine (bitPair (input m G) (List.ofFn tape))).length = n
    rw [hexact]
    simp
  · unfold SBMPartial.labelLaw RandAlg.law labelLaw
    rw [PMF.map_comp]
    have e :
      (KSMain.decodeLabel n ∘ (fun tape : Fin (P.eval (input m G).length) → Bool =>
        machine (bitPair (input m G) (List.ofFn tape)))) =
      I.run n m G ∘ (fun tape => takeBlock (I.bits n m) (List.ofFn tape)) := by
      funext tape
      simp only [Function.comp_apply, hexact, decodeLabel_ofFn]
    change (PMF.uniformOfFintype (Fin (P.eval (input m G).length) → Bool)).map
      (KSMain.decodeLabel n ∘ (fun tape => machine (bitPair (input m G) (List.ofFn tape)))) = _
    rw [e, ← PMF.map_comp, uniform_map_takeBlock hbits]

end TapeImplementation

/-- The output-law reduction for the exact frozen Theorem 7.1 statement. -/
theorem privatePartialRecovery_of_tape {C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ∃ I : TapeImplementation, I.Computable ∧
      ∀ α : ℝ, 0 < α → α < 1 / 2 → ∀ m : ℕ, AccuracyEncoding α m →
        ∀ n : ℕ, 2 ≤ n →
          KSMain.PureDP KSMain.EdgeAdjacent ε (fun G : KSMain.Graph n => I.labelLaw m G) ∧
          ∀ d γ : ℝ, 0 < d → 0 < γ → γ ≤ 1 → ValidSBM n d γ →
            C / α ^ 4 ≤ γ ^ 2 * d → C / α ^ 2 ≤ ε * γ * d →
            ∀ x : KSMain.Label n,
              1 - 10 * Real.exp (-(n : ℝ)) ≤
                KSMain.eventProb ((KSMain.sbmLaw d γ x).bind fun G => I.labelLaw m G)
                  {y | error y x ≤ α}) : PrivatePartialRecovery := by
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨I, hp, complete⟩ := h ε hε
  obtain ⟨A, hA⟩ := I.randAlg hp
  refine ⟨A, ?_⟩
  intro α hα hαhalf
  obtain ⟨m, hm⟩ := exists_accuracyEncoding hα hαhalf
  refine ⟨m, hm, ?_⟩
  have hmpos : 0 < m := by obtain ⟨k, rfl⟩ := hm.1; positivity
  intro n hn
  obtain ⟨hprivacy, hsuccess⟩ := complete α hα hαhalf m hm n hn
  have he : (fun G : KSMain.Graph n => labelLaw A m G) = fun G => I.labelLaw m G :=
    funext fun G => (hA n m G hn hmpos).2
  refine ⟨fun G => (hA n m G hn hmpos).1, ?_, ?_⟩
  · rw [he]
    exact hprivacy
  · intro d γ hd hγ hγ1 hvalid hsignal hthreshold x
    rw [he]
    exact hsuccess d γ hd hγ hγ1 hvalid hsignal hthreshold x

end PurePrivacy1694.SBMPartial
