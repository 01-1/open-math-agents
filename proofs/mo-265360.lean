import OMAStatements.S_mo_265360

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x hq ha hx
  constructor
  · intro h
    have hd : q ∣ a * x := Nat.dvd_of_mod_eq_zero h
    have : q ∣ x := (Nat.Coprime.symm ha).dvd_of_dvd_mul_left hd
    exact Nat.eq_zero_of_dvd_of_lt this hx
  · rintro rfl; simp
