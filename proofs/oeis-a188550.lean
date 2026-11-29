import OMAStatements.S_oeis_a188550

open OMA.S_oeis_a188550

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188550.main) := by
  intro h
  have ha : a 208 ≤ 4 := by
    unfold a
    have hs : Nat.sqrt 208 = 14 := by
      symm
      rw [Nat.eq_sqrt']
      norm_num
    rw [hs, Finset.sup_le_iff]
    decide +kernel
  have hb : 6 ≤ b 208 :=
    (show 6 ≤ cnt 208 16 by decide +kernel).trans (Finset.le_sup (f := cnt 208) (by decide))
  have := h 208 (by decide)
  omega
