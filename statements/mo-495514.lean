import Mathlib

namespace OMA.S_mo_495514

/-!
MathOverflow 495514: Local Artinian ring as an algebra over its residue field.

Let A be an equicharacteristic local Artinian ring and let k be its residue field. Given two
sections sigma, tau : k ->+* A of the quotient map A -> k, does there always exist a ring
automorphism phi of A such that tau = phi.comp sigma?
-/

theorem main :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsArtinianRing A],
      ringChar A = ringChar (IsLocalRing.ResidueField A) →
      ∀ (σ τ : IsLocalRing.ResidueField A →+* A),
        (IsLocalRing.residue A).comp σ = RingHom.id _ →
        (IsLocalRing.residue A).comp τ = RingHom.id _ →
        ∃ φ : A ≃+* A, τ = φ.toRingHom.comp σ := by
  sorry

end OMA.S_mo_495514
