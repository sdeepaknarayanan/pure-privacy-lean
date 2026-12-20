import Solutions.KSA28Instance
import Solutions.KSA28NameBound

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A28

open KSA37 Polynomial

variable {d γ ε : ℝ} (pub : A37Public d γ ε)

/-- The key-box test gives one query length bound at each graph order, for every graph. -/
theorem cacheVolumeQuery_length_le (B : ℕ) :
    ∃ P : Polynomial ℕ, ∀ (n : ℕ) (G : KSMain.Graph n)
      (T : SignSketch pub.prm.CT n) (g : Fin n → ℤ),
      g ∈ keyBoxAt pub n → (cacheVolumeQuery pub B (cacheName pub G T g)).length ≤ P.eval n := by
  obtain ⟨k, hk⟩ := cacheName_length_le pub
  obtain ⟨f, hf, ef⟩ := pc_cacheVolumeQuery pub B
  obtain ⟨p, hp⟩ := hf.length_le
  refine ⟨p.comp k, fun n G T g hg => ?_⟩
  rw [eval_comp]
  let w := cacheName pub G T g
  have e : f w = cacheVolumeQuery pub B w := ef w
  rw [← e]
  exact (hp w).trans (polyEval_mono p (hk n G T g hg))

/-- Exact rational payloads have polynomial encoding length on every graph. The bound uses the
bit-time guarantees of the three maps. -/
theorem graphRationalData_length_le
    (o : A24Outputs) (ho : o.Computable)
    (Q : (n : ℕ) → KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ)
    {f : List Bool → List Bool} (hf : PolyBit f)
    (ef : ∀ (n : ℕ) (G : KSMain.Graph n), f (KSMain.encodeGraph G) = encQMat (Q n G)) :
    ∃ P : Polynomial ℕ, ∀ (n : ℕ) (G : KSMain.Graph n),
      (encQMat (Q n G)).length + (encQMat (o.Xbar n G)).length +
        (encQVec (KSLocal.rationalAnchor (o.Xbar n G) pub.prm.r)).length ≤ P.eval n := by
  obtain ⟨a, ha, ea⟩ := ho
  obtain ⟨q, hq, eq⟩ := A26.poly_rationalAnchorWord pub.prm.r
  let x := fun w => bitSnd (bitSnd (a w))
  have hx : PolyBit x := PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd ha)
  let r := fun w => q (bitPair (runGraphSize w) (x w))
  have hr : PolyBit r := PolyBit.comp hq (PolyBit.pair poly_runGraphSize hx)
  obtain ⟨P, hP⟩ := hf.length_le
  obtain ⟨S, hS⟩ := hx.length_le
  obtain ⟨R, hR⟩ := hr.length_le
  refine ⟨(P + S + R).comp (X + 1 + X * X), fun n G => ?_⟩
  let w := KSMain.encodeGraph G
  have e1 : f w = encQMat (Q n G) := ef n G
  have e2 : x w = encQMat (o.Xbar n G) := by simp [x, w, ea n G]
  have e3 : r w = encQVec (KSLocal.rationalAnchor (o.Xbar n G) pub.prm.r) := by
    change q (bitPair (runGraphSize (KSMain.encodeGraph G)) (x w)) = _
    rw [runGraphSize_encode G, e2, eq n (o.Xbar n G)]
  rw [← e1, ← e2, ← e3]
  simpa [w, KSMain.encodeGraph_length, eval_comp] using
    Nat.add_le_add (Nat.add_le_add (hP w) (hS w)) (hR w)

end PurePrivacy1694.KST81.A28
