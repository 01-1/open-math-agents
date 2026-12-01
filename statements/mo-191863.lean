import Mathlib

/-! # Showing that a crypto hash function is not permutation, possibly conditionally?
https://mathoverflow.net/questions/191863

One concrete choice is Monero's hash_to_scalar (cn_fast_hash followed by
sc_reduce32). Model 32-byte strings by their little-endian unsigned integers.
The digest before reduction may be *any* function, in particular Keccak-256.
The canonically encoded reduced scalar is a 32-byte result again.
-/
namespace OMA.S_mo_191863

def order : ℕ := 2^252 + 27742317777372353535851937790883648493

def hashToScalar (digest : Fin (2^256) → Fin (2^256)) (x : Fin (2^256)) : Fin (2^256) :=
  ⟨(digest x).val % order, lt_of_le_of_lt (Nat.mod_le _ _) (digest x).isLt⟩

theorem main : ∀ digest, ∃ x y, x ≠ y ∧ hashToScalar digest x = hashToScalar digest y := by sorry

end OMA.S_mo_191863
