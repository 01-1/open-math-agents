import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2

/-! Following @Salofe's prime-divisibility argument, extract the common cube (a*b*c)^3. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2.H2 := by
  intro a b c _ _ _ p hp
  obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hp
  have bases : p ∣ a * b * c := by
    simpa (disch := decide) only [prime.dvd_mul, prime.prime.dvd_pow_iff_dvd] using divides
  exact (pow_dvd_pow_of_dvd bases 3).trans ⟨b * c ^ 2, by ring⟩
