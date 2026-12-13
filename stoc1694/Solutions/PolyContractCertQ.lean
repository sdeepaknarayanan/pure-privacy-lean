import Solutions.KSTheorem81
import Solutions.PolyCertificate

set_option autoImplicit false

namespace PurePrivacy1694.KST81

open KSA37
open PolyRational (citedCodec)
open PolyElimination (gridCodec)
open PolyMatrix (encodeRect)
open PolyCertificate (certQRat certQRat_cast poly_certQ)

/-- The certificate grid and the final statement use the same encoding for rational matrices. -/
theorem gridCodec_encodeRect_eq_encQMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    gridCodec.encode (encodeRect Q) = encQMat Q := by
  change (Codec.list (Codec.list citedCodec)).encode (List.ofFn fun i => List.ofFn (Q i)) =
    encList (encList Cited.encRat) (List.ofFn fun i => List.ofFn (Q i))
  rw [listEncode_eq_encList]
  have h : (Codec.list citedCodec).encode = encList Cited.encRat :=
    funext (listEncode_eq_encList citedCodec)
  rw [h]

/-- Discharge the certificate computation contract of Theorem 8.1. -/
theorem contractCertQ {d γ ε : ℝ} : ∀ pub : A37Public d γ ε, ContractCertQ pub := by
  intro pub
  obtain ⟨f, hf, he⟩ := poly_certQ pub.B pub.ℓ pub.k pub.t pub.s₀
  refine ⟨f, hf, fun _ G => ⟨certQRat pub.B pub.ℓ pub.k pub.t pub.s₀ G, ?_, ?_⟩⟩
  · exact certQRat_cast pub.B pub.ℓ pub.k pub.t pub.s₀ G
  · exact (he G).trans (gridCodec_encodeRect_eq_encQMat _)

end PurePrivacy1694.KST81
