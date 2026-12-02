import OMAReductions.R_oeis_a221902_R1

-- Reducing the quadratic modulo 3 rules out the residue assumed in this branch.
theorem OMA.solution : OMA.R_oeis_a221902_R1.H2 := by
  intro n _ _ _ h
  unfold OMA.S_oeis_a221902.f at h
  rw [Nat.add_mod_right, Nat.add_mod, Nat.mul_mod 2, Nat.pow_mod, Nat.mul_mod 10] at h
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hr | hr | hr <;>
    simp [hr] at h
