import Mathlib

/-! # How do I check if an abelian variety is principally polarized?
https://mathoverflow.net/questions/282245

Lattice criterion: a polarization is principal when its integral pairing identifies the period lattice with its integral dual. We work directly on the period lattice, in an adapted basis as in the question; no complex structure is needed for the test. -/
namespace OMA.S_mo_282245

theorem main : ∀ {g : ℕ}, 0 < g → ∀ {L : Type*} [AddCommGroup L] [Module ℤ L]
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ L) (E : L →ₗ[ℤ] Module.Dual ℤ L)
    (d : Fin g → ℤ) (hd : ∀ i, 0 < d i) (hdiv : ∀ i j, i ≤ j → d i ∣ d j)
    (h_left : ∀ x i, E x (b (.inl i)) = -d i * b.repr x (.inr i))
    (h_right : ∀ x i, E x (b (.inr i)) = d i * b.repr x (.inl i)),
    Function.Bijective E ↔ ∀ i, d i = 1 := by sorry
end OMA.S_mo_282245
