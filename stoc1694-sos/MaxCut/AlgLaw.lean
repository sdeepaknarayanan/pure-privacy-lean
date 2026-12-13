module

public import MaxCut.Algorithm

@[expose] public section

/-!
# The law of the algorithm, stage by stage

`algCore_law`: on `n ≥ 1` vertices, with `coinsOf P n` fair coins, the output law of the algorithm
is the bind of

1. the executed release `relConc` (independent per-vertex draws);
2. the uniform sign array;
3. the executed grid walk `finiteGridLaw` with the certified table;
4. `J + 1` independent executed attempts from the decoded table;
5. the executed selection.

`lawOf_alg`: the law of `alg` in the sense of the statement (`MaxCut.lawOf`) is this law.
-/

set_option autoImplicit false

open SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial PurePrivacy1694.SBMPartial.Grid
  SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

open Classical

variable {n : ℕ}

/-- One attempt's law. -/
noncomputable def attemptLaw (hn : 0 < n) (P : Par) (T₀ : Tab n) (b : Fin n → ℚ) :
    PMF (Fin n → Bool) :=
  (coins (attemptCoins n P.qr P.t)).map (roundAttempt hn P.qr P.t (seedQ b) T₀)

/-- The selection's law, as an output list. -/
noncomputable def selLaw (P : Par) (G : SimpleGraph (Fin n)) (cuts : Fin (P.J + 1) → Fin n → Bool) :
    PMF (List Bool) :=
  ((blockLaw P.qS).map (catDraw (Nat.succ_pos P.J) P.qS (selProb P.βS cuts G))).map
    fun j ↦ List.ofFn (cuts j)

/-- The walk's law. -/
noncomputable def walkLaw (solve : Input → Output) (P : Par) (G : SimpleGraph (Fin n))
    (Z : Fin P.k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) : PMF (Vertex P.k P.M) :=
  finiteGridLaw P.lam P.Wq (walkTab solve G Z b P.lp P.D P.η₁ P.γ₁ P.θ₁ P.R P.lam P.N)
    (startV P.k P.M)

theorem coins_map_stage5 (hn : 0 < n) (P : Par) (T₀ : Tab n) (b : Fin n → ℚ) :
    (coins (P.c₅ n)).map (stage5 hn P T₀ b) =
      Cslib.Probability.PMF.pi fun _ : Fin (P.J + 1) ↦ attemptLaw hn P T₀ b := by
  have h : stage5 hn P T₀ b = (fun B j ↦ roundAttempt hn P.qr P.t (seedQ b) T₀ (List.ofFn (B j))) ∘
      vblocks (P.J + 1) (attemptCoins n P.qr P.t) := rfl
  rw [h, ← PMF.map_comp, Par.c₅, coins_map_vblocks, ← Cslib.Probability.PMF.pi_uniformOfFintype,
    ← Cslib.Probability.PMF.pi_map (fun _ ↦ Cslib.Probability.PMF.uniformOfFintype
      (BitBlock (attemptCoins n P.qr P.t)))
      (fun _ B ↦ roundAttempt hn P.qr P.t (seedQ b) T₀ (List.ofFn B))]
  congr 1
  funext j
  rw [attemptLaw, coins, PMF.map_comp]
  rfl

theorem coins_map_stage3 (solve : Input → Output) (P : Par) (G : SimpleGraph (Fin n))
    (Z : Fin P.k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) :
    (coins P.c₃).map (stage3 solve P G Z b) = walkLaw solve P G Z b := by
  have h : stage3 solve P G Z b = run (SBM.roundedNeighborStep (q := P.walkBits)
      (walkTab solve G Z b P.lp P.D P.η₁ P.γ₁ P.θ₁ P.R P.lam P.N) directionNext)
      (startV P.k P.M) ∘ toBlocks P.walkBits P.walkSteps := rfl
  rw [h, ← PMF.map_comp, Par.c₃, coins_map_toBlocks]
  rfl

theorem coins_map_stage6 (P : Par) (G : SimpleGraph (Fin n)) (cuts : Fin (P.J + 1) → Fin n → Bool) :
    (coins P.qS).map (stage6 P G cuts) = selLaw P G cuts := by
  have h : stage6 P G cuts = (fun j ↦ List.ofFn (cuts j)) ∘
      catDraw (Nat.succ_pos P.J) P.qS (selProb P.βS cuts G) ∘ blockOf P.qS := rfl
  rw [h, ← PMF.map_comp, ← PMF.map_comp, coins_map_blockOf]
  rfl

/-! ### The stages after each read -/

noncomputable def tail4 (solve : Input → Output) (P : Par) (hn : 0 < n) (G : SimpleGraph (Fin n))
    (z : Fin n → Fin n) (Z : Fin P.k → Fin n → Fin n → ℚ) (v : Vertex P.k P.M) (l₄ : List Bool) :
    List Bool :=
  stage6 P G (stage5 hn P (decTab solve P Z (weightsOf (3 * n ^ 2 * P.w) z) v) (weightsOf (3 * n ^ 2 * P.w) z)
    (l₄.take (P.c₅ n))) (l₄.drop (P.c₅ n))

noncomputable def tail3 (solve : Input → Output) (P : Par) (hn : 0 < n) (G : SimpleGraph (Fin n))
    (z : Fin n → Fin n) (Z : Fin P.k → Fin n → Fin n → ℚ) (l₃ : List Bool) : List Bool :=
  tail4 solve P hn G z Z (stage3 solve P G Z (weightsOf (3 * n ^ 2 * P.w) z) (l₃.take P.c₃))
    (l₃.drop P.c₃)

noncomputable def tail2 (solve : Input → Output) (P : Par) (hn : 0 < n) (G : SimpleGraph (Fin n))
    (z : Fin n → Fin n) (l₂ : List Bool) : List Bool :=
  tail3 solve P hn G z (signZ P.s (signsOf P.k n (l₂.take (P.c₂ n)))) (l₂.drop (P.c₂ n))

theorem algCore_eq (solve : Input → Output) (P : Par) (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    algCore solve P hn G = fun l ↦
      tail2 solve P hn G (relDraw hn P.qR P.βR G (vblocks n P.qR (l.take (P.c₁ n))))
        (l.drop (P.c₁ n)) := rfl

theorem bind_map_coins {α β : Type*} (c : ℕ) (f : List Bool → α) (K : α → PMF β) :
    (coins c).bind (fun r ↦ K (f r)) = ((coins c).map f).bind K := (PMF.bind_map _ _ _).symm

/-- **The law of the algorithm, stage by stage.** -/
theorem algCore_law (solve : Input → Output) (P : Par) (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    (coins (coinsOf P n)).map (algCore solve P hn G) =
      (relConc hn P.qR P.βR G).bind fun z ↦
        (Cslib.Probability.PMF.uniformOfFintype (Fin P.k → Fin n → Fin n → Bool)).bind fun ξ ↦
          (walkLaw solve P G (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z)).bind fun v ↦
            (Cslib.Probability.PMF.pi fun _ : Fin (P.J + 1) ↦ attemptLaw hn P
              (decTab solve P (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v)
              (weightsOf (3 * n ^ 2 * P.w) z)).bind fun cuts ↦
              selLaw P G cuts := by
  unfold coinsOf
  rw [algCore_eq, coins_take_drop (P.c₁ n) _
    (fun r l' ↦ tail2 solve P hn G (relDraw hn P.qR P.βR G (vblocks n P.qR r)) l'),
    bind_map_coins (P.c₁ n) (fun r ↦ relDraw hn P.qR P.βR G (vblocks n P.qR r))
      (fun z ↦ (coins _).map (tail2 solve P hn G z))]
  have hrel : (coins (P.c₁ n)).map (fun r ↦ relDraw hn P.qR P.βR G (vblocks n P.qR r)) =
      relConc hn P.qR P.βR G := by
    rw [show (fun r ↦ relDraw hn P.qR P.βR G (vblocks n P.qR r)) =
      relDraw hn P.qR P.βR G ∘ vblocks n P.qR from rfl, ← PMF.map_comp, Par.c₁,
      coins_map_vblocks]
    rfl
  rw [hrel]
  refine congrArg _ (funext fun z ↦ ?_)
  -- stage 2
  rw [show tail2 solve P hn G z = fun l₂ ↦ tail3 solve P hn G z
      (signZ P.s (signsOf P.k n (l₂.take (P.c₂ n)))) (l₂.drop (P.c₂ n)) from rfl,
    coins_take_drop (P.c₂ n) _ (fun r l' ↦ tail3 solve P hn G z (signZ P.s (signsOf P.k n r)) l'),
    bind_map_coins (P.c₂ n) (signsOf P.k n)
      (fun ξ ↦ (coins _).map (tail3 solve P hn G z (signZ P.s ξ))), Par.c₂, coins_map_signsOf]
  refine congrArg _ (funext fun ξ ↦ ?_)
  -- stage 3
  rw [show tail3 solve P hn G z (signZ P.s ξ) = fun l₃ ↦ tail4 solve P hn G z (signZ P.s ξ)
      (stage3 solve P G (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) (l₃.take P.c₃)) (l₃.drop P.c₃) from rfl,
    coins_take_drop P.c₃ _ (fun r l' ↦ tail4 solve P hn G z (signZ P.s ξ)
      (stage3 solve P G (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) r) l'),
    bind_map_coins P.c₃ (stage3 solve P G (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z))
      (fun v ↦ (coins _).map (tail4 solve P hn G z (signZ P.s ξ) v)), coins_map_stage3]
  refine congrArg _ (funext fun v ↦ ?_)
  -- stages 5 and 6
  rw [show tail4 solve P hn G z (signZ P.s ξ) v = fun l₄ ↦ stage6 P G
      (stage5 hn P (decTab solve P (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v)
        (weightsOf (3 * n ^ 2 * P.w) z) (l₄.take (P.c₅ n))) (l₄.drop (P.c₅ n)) from rfl,
    coins_take_drop (P.c₅ n) P.qS (fun r l' ↦ stage6 P G
      (stage5 hn P (decTab solve P (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v)
        (weightsOf (3 * n ^ 2 * P.w) z) r) l'),
    bind_map_coins (P.c₅ n) (stage5 hn P (decTab solve P (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v)
        (weightsOf (3 * n ^ 2 * P.w) z)) (fun cuts ↦ (coins P.qS).map (stage6 P G cuts)),
    coins_map_stage5]
  refine congrArg _ (funext fun cuts ↦ ?_)
  exact coins_map_stage6 P G cuts

/-! ### The law in the sense of the statement -/

theorem le_encGraph_length (n : ℕ) (G : SimpleGraph (Fin n)) : n ≤ (encGraph ⟨n, G⟩).length := by
  have h1 : (adjTable ⟨n, G⟩).length = n * n := by simp [adjTable]
  have h2 : (encGraph ⟨n, G⟩).length = (Encoding.frame (Encoding.encNat n)).length +
      (adjTable ⟨n, G⟩).length := by
    show (Encoding.frame (Encoding.encNat n) ++ Encoding.encBits (adjTable ⟨n, G⟩)).length = _
    rw [List.length_append]; rfl
  rw [h2, h1]
  rcases Nat.eq_zero_or_pos n with h | h
  · omega
  · nlinarith

theorem coinsOf_le_coinsFn (Pf : ℕ → Par) (n : ℕ) (G : SimpleGraph (Fin n)) :
    coinsOf (Pf n) n ≤ coinsFn Pf (encGraph ⟨n, G⟩).length :=
  Finset.le_sup (f := fun n ↦ coinsOf (Pf n) n)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (le_encGraph_length n G)))

/-- **The law of the algorithm**, in the sense of `MaxCut.lawOf`. -/
theorem lawOf_alg (solve : Input → Output) (Pf : ℕ → Par) {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) :
    lawOf (alg solve Pf) (coinsFn Pf) ⟨n, G⟩ =
      (coins (coinsOf (Pf n) n)).map (algCore solve (Pf n) hn G) := by
  set N := coinsFn Pf (encGraph ⟨n, G⟩).length
  set c := coinsOf (Pf n) n
  have hc : c ≤ N := coinsOf_le_coinsFn Pf n G
  have h1 : lawOf (alg solve Pf) (coinsFn Pf) ⟨n, G⟩ =
      (coins N).map fun l ↦ alg solve Pf (⟨n, G⟩, l) := by
    rw [lawOf, coins, PMF.map_comp]; rfl
  have h2 : (fun l ↦ alg solve Pf (⟨n, G⟩, l)) = algCore solve (Pf n) hn G ∘ List.take c := by
    funext l
    simp only [alg, Function.comp]
    rw [dif_pos hn]
  rw [h1, h2, ← PMF.map_comp, show N = c + (N - c) by omega, coins_map_take]

end MaxCut
