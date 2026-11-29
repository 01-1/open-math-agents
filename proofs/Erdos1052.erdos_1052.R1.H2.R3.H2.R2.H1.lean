import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2
-- Credit: @jaredwilder
-- H1 := ∀ p e : ℕ,     (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧     ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H1 := by
  intro p e
  have hpow : (1+p^e)%3 = (1+(p%3)^e)%3 := by
    rw [Nat.add_mod, Nat.add_mod (a:=1) (b:=(p%3)^e), Nat.pow_mod p]
  have hEven (h : Even e) : 2^e % 3 = 1 := by
    obtain ⟨k,rfl⟩ := h
    rw [← two_mul,pow_mul,Nat.pow_mod]
    norm_num
  have hOdd (h : Odd e) : 2^e % 3 = 2 := by
    obtain ⟨k,rfl⟩ := h
    rw [pow_succ, Nat.mul_mod, pow_mul]
    rw [Nat.pow_mod (a:=2^2)]
    norm_num
  constructor
  · rintro ⟨hp,he⟩
    rw [Nat.dvd_iff_mod_eq_zero,hpow,hp,Nat.add_mod,hOdd he]
  · intro h hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [hpow] at hm
    rcases h with hp | ⟨hp,he⟩
    · rw [hp,one_pow] at hm
      norm_num at hm
    · rw [hp,Nat.add_mod,hEven he] at hm
      norm_num at hm
