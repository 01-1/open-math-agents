import OMAStatements.S_mo_42981

theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G _ hG r hre has htr hmul a b hab
  let d := a⁻¹ * b
  have h1 : r 1 d := by simpa [d] using hmul a⁻¹ a b hab
  have hp (n : ℕ) : r 1 (d ^ n) := by
    induction n with
    | zero => simpa using hre 1
    | succ n ih =>
      exact htr _ _ _ ih (by simpa only [mul_one, ← pow_succ] using hmul (d ^ n) 1 d h1)
  obtain ⟨n, hn, he⟩ := (hG d).exists_pow_eq_one
  have hn' : n - 1 + 1 = n := by omega
  have h2 : r d 1 := by
    simpa only [mul_one, ← pow_succ', hn', he] using hmul d 1 (d ^ (n-1)) (hp (n-1))
  have hD := has 1 d h1 h2
  have hh := congrArg (a * ·) hD
  simpa [d] using hh
