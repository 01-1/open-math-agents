import OMAStatements.S_oeis_a306828

open OMA.S_oeis_a306828

/-- The smaller of two positive naturals with equal odd part divides the larger. -/
private theorem dvd_of_le_of_od_eq {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (h : od a = od b) : a ∣ b := by
  have ha_split : 2 ^ a.factorization 2 * od a = a :=
    Nat.ordProj_mul_ordCompl_eq_self a 2
  have hb_split : 2 ^ b.factorization 2 * od a = b := by
    rw [h]
    exact Nat.ordProj_mul_ordCompl_eq_self b 2
  have hmul : 2 ^ a.factorization 2 * od a ≤ 2 ^ b.factorization 2 * od a := by
    calc
      _ = a := ha_split
      _ ≤ b := hab
      _ = _ := hb_split.symm
  have hpow := le_of_mul_le_mul_right hmul (Nat.ordCompl_pos 2 ha.ne')
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  rw [← ha_split, ← hb_split]
  exact mul_dvd_mul (Nat.pow_dvd_pow 2 hexp) dvd_rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a306828.main := by
  intro lehmer m hm h
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (Nat.zero_lt_of_lt hm.1)
  have hlt : m.totient < m := Nat.totient_lt m hm.1
  have hle : m.totient ≤ m - 1 := by omega
  exact lehmer m hm (dvd_of_le_of_od_eq hpos hle h)
