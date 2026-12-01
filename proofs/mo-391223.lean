import OMAStatements.S_mo_391223
import Mathlib
open OMA.S_mo_391223
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391223.main) := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hn, he⟩ := h 3 4 10 10 (by decide) (by decide) (by decide) 10 10 (by decide) (by decide) (by decide) rfl
  rw [div_self hn] at he
  have heq : (1 : ℚ_[3]) - ((10 : ℕ) : ℚ_[3]) = -(((3 : ℕ) : ℚ_[3])^2) := by norm_num
  rw [heq, norm_neg, norm_pow, Padic.norm_p] at he
  norm_num at he
