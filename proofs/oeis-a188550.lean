import OMAStatements.S_oeis_a188550
import Mathlib

namespace OMA.P_oeis_a188550

open OMA.S_oeis_a188550

theorem sqrt208 : Nat.sqrt 208 = 14 := by
  symm
  rw [Nat.eq_sqrt']
  norm_num

theorem a208_le : a 208 ≤ 4 := by
  unfold a
  rw [sqrt208, Finset.sup_le_iff]
  decide +kernel

theorem cnt208 : cnt 208 16 = 6 := by
  decide +kernel

theorem b208_ge : 6 ≤ b 208 := by
  rw [← cnt208]
  unfold b
  exact Finset.le_sup (f := cnt 208) (by decide)

end OMA.P_oeis_a188550

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188550.main) := by
  intro h
  have h1 := h 208 (by norm_num)
  have h2 := OMA.P_oeis_a188550.a208_le
  have h3 := OMA.P_oeis_a188550.b208_ge
  omega
