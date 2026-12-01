import OMAStatements.S_mo_10889

open OMA.S_mo_10889 in
theorem OMA.solution : type_of% @OMA.S_mo_10889.main := by
  intro Lo M a b hab hmax c d T hcd hrec
  unfold Admissible at hab hcd
  obtain ⟨P, rfl⟩ : ∃ P, M = P + 2 := ⟨M - 2, by omega⟩
  have hP : 1 ≤ P := by omega
  have hcop : Nat.Coprime P (P + 1) := by simp
  have hM := hmax P (P + 1) ⟨by omega, by omega, by omega⟩
  rw [hcop.lcm_eq_mul] at hM
  have hlab : Nat.lcm a b ≤ a * b := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul a b)
  have hb1 : b ≤ P + 1 := by omega
  have hprod : P * (P + 1) ≤ a * b := le_trans hM hlab
  have ha : a = P := by
    have : P * (P + 1) ≤ a * (P + 1) := le_trans hprod (Nat.mul_le_mul_left _ hb1)
    have := Nat.le_of_mul_le_mul_right this (by omega)
    omega
  subst ha
  have hb : b = a + 1 := by
    have := Nat.le_of_mul_le_mul_left hprod (by omega)
    omega
  subst hb
  -- the threshold is below d
  have hTd : T < d := by
    by_contra hT
    push Not at hT
    have := @hrec (⟨d, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨c, by omega⟩)
      (by simp only; ring)
    have := congrArg (fun p => p.1.val) this
    simp at this
    omega
  intro x y hxy
  obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := x
  obtain ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ := y
  simp only at hxy
  have hz : (a : ℤ) * ((x1 : ℤ) - x2) = ((a : ℤ) + 1) * ((y2 : ℤ) - y1) := by
    have : ((a * x1 + (a + 1) * y1 : ℕ) : ℤ) = ((a * x2 + (a + 1) * y2 : ℕ) : ℤ) := by
      rw [hxy]
    push_cast at this
    linarith
  have hdvd : ((a : ℤ) + 1) ∣ (a : ℤ) * ((x1 : ℤ) - x2) := ⟨(y2 : ℤ) - y1, hz⟩
  have hcopZ : IsCoprime ((a : ℤ) + 1) (a : ℤ) := ⟨1, -1, by ring⟩
  have hd2 := hcopZ.dvd_of_dvd_mul_left hdvd
  have hx : (x1 : ℤ) - x2 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd2
    rw [abs_lt]
    constructor <;> push_cast <;> omega
  have hy : (y2 : ℤ) - y1 = 0 := by
    rw [hx, mul_zero] at hz
    rcases mul_eq_zero.mp hz.symm with h | h
    · omega
    · exact h
  have e1 : x1 = x2 := by omega
  have e2 : y1 = y2 := by omega
  subst e1; subst e2; rfl
