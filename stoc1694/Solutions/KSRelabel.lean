import Solutions.KSCertificateEvent

set_option autoImplicit false

/-!
# Relabelling the vertices of a graph

Interface for the symmetry arguments in Lemma 8.8 and Proposition 8.5 of STOC
2027 submission 1694 (printed pp.68-70): "all operations are
permutation-equivariant, so the probability estimates are uniform over
balanced planted vectors", and the community-exchange symmetry behind (8.16).

`relabel π G` renames vertex `i` of `G` to `π i`. A matrix-valued map `F` of
graphs is `MatEquivariant` when `F (relabel π G)` is `F G` with rows and
columns renamed in the same way.

This file contains the two definitions and concrete checks only.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-- Rename vertex `i` of `G` to `π i`: the pair `{i, j}` is an edge of
`relabel π G` exactly when `{π⁻¹ i, π⁻¹ j}` is an edge of `G`. -/
def relabel (π : Equiv.Perm (Fin n)) (G : Graph n) : Graph n :=
  fun e => adj G (π.symm e.val.1) (π.symm e.val.2)

/-- `F (relabel π G)` is `F G` with rows and columns renamed by `π`. -/
def MatEquivariant (F : Graph n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (G : Graph n) (i j : Fin n),
    F (relabel π G) i j = F G (π.symm i) (π.symm j)

/-! Concrete check: the path `0 - 1` on three vertices, with `0` and `2`
exchanged, becomes the path `2 - 1`, that is, the single pair `(1, 2)`. -/

private def P3 : Graph 3 := fun e => decide (e.val = (0, 1))

#guard ((List.finRange 3).map fun i => (List.finRange 3).map fun j =>
    adj (relabel (Equiv.swap (0 : Fin 3) 2) P3) i j) ==
  [[false, false, false], [false, false, true], [false, true, false]]

end PurePrivacy1694.KSCert
