import OMAStatements.S_mo_223661

open OMA.S_mo_223661

theorem OMA.solution : type_of% @OMA.S_mo_223661.main := by
  intro n l hl he ρ hρ
  have hsub : n + 1 - (l + 1) = n - l := by omega
  have hsum : (n + 1 + (l + 1)) / 2 = (n + l) / 2 + 1 := by omega
  have hroot : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
  simp only [zernike4, zernike2, hsub, he, if_true, hsum, hroot, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring
