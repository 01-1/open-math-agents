import OMAReductions.R_Erdos368_erdos_368_lower_bound_R1

-- Step Erdos368.erdos_368.lower_bound.R1.H2: for n at least 1, n(n+1) exceeds 1, so its
-- greatest prime factor is a prime and hence positive.

theorem OMA.solution : OMA.R_Erdos368_erdos_368_lower_bound_R1.H2 := by
  intro n hn
  have h1 : 1 < n * (n + 1) := by nlinarith
  have hp := Nat.prime_maxPrimeFac_of_one_lt _ h1
  have h2 : 0 < Erdos368.F n := by
    unfold Erdos368.F
    exact Nat.pos_of_ne_zero hp.ne_zero
  exact_mod_cast h2
