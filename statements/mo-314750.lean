import Mathlib
/-! # Interesting Subgroups of SU(2^n)
https://mathoverflow.net/questions/314750
-/
namespace OMA.S_mo_314750
open Matrix
abbrev Q := Fin 2
/-- Basis of a register of `n+1` qubits. -/
def Reg : ℕ → Type
| 0 => Q
| n+1 => Reg n ⊕ Reg n
instance decReg (n : ℕ) : DecidableEq (Reg n) := by induction n with | zero => exact inferInstanceAs (DecidableEq Q) | succ n ih => exact inferInstanceAs (DecidableEq (Reg n ⊕ Reg n))
instance finReg (n : ℕ) : Fintype (Reg n) := by induction n with | zero => exact inferInstanceAs (Fintype Q) | succ n ih => exact inferInstanceAs (Fintype (Reg n ⊕ Reg n))
abbrev SU (I : Type) [Fintype I] [DecidableEq I] := specialUnitaryGroup I ℂ
/-- Membership in the local tensor product group, using the block formula for Kronecker products. -/
def Local : (n : ℕ) → Matrix (Reg n) (Reg n) ℂ → Prop
| 0, M => M ∈ SU Q
| n+1, M => ∃ A : SU Q, ∃ B, Local n B ∧ M = fromBlocks ((A.val 0 0) • B) ((A.val 0 1) • B) ((A.val 1 0) • B) ((A.val 1 1) • B)
theorem main : ∀ n : ℕ, ∃ f : SU (Reg n) →* SU (Reg (n+1)), Function.Injective f ∧ ∀ U, Local (n+1) (f U).val → U = 1 := by sorry
end OMA.S_mo_314750
