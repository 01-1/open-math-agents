import FormalConjectures.Wikipedia.EswarathasanLevineConjecture

-- Builds on @joshuadc11's merged valuation argument, commit d0f0dc6be6e33086756607e1ff60cc65544f8651.
-- For n >= 2, the negative 2-adic valuation forces an even denominator.
-- The reduced numerator is then odd; n = 1 is immediate.
theorem OMA.solution : type_of% @EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨hn, hd⟩
  obtain rfl | hn := eq_or_lt_of_le hn
  · norm_num [harmonic] at hd
  have h := padicValRat_two_harmonic n
  have hl := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n)
  rw [padicValRat, padicValInt] at h
  exact Nat.not_coprime_of_dvd_of_dvd (by decide) (Int.natCast_dvd.mp hd)
    (dvd_of_one_le_padicValNat (by omega)) (harmonic n).reduced
