import OMAReductions.R_Erdos1059_erdos_1059_R1

theorem OMA.solution : OMA.R_Erdos1059_erdos_1059_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hpN, hp, hfactor⟩ := h (N + 1)
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  intro d hd
  change d < p ∧ Erdos1059.IsFactorial d at hd
  obtain ⟨hdlt, ⟨k, rfl⟩⟩ := hd
  have hsame : (max 1 k).factorial = k.factorial := by
    cases k with
    | zero => rfl
    | succ k => rw [max_eq_right (Nat.succ_pos k)]
  obtain ⟨a, b, ha, hb, hab⟩ :=
    hfactor (max 1 k) (le_max_left _ _) (by rwa [hsame])
  rw [hsame] at hab
  rw [← hab]
  have hmul : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
  exact ⟨by omega, Nat.not_prime_of_dvd_of_lt ⟨b, rfl⟩ ha (by omega)⟩
