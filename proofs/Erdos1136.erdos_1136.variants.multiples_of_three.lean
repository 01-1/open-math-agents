import FormalConjectures.ErdosProblems.«1136»

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.multiples_of_three := by
  refine ⟨fun a ha b hb k h => absurd (Nat.prime_three.dvd_of_dvd_pow (h ▸ dvd_add ha hb)) (by decide), ?_⟩
  have (n : ℕ) : ({m : ℕ | 3 ∣ m} ∩ Set.Iio n).ncard = ⌈(1/3 : ℝ) * n⌉₊ := by
    have h := Nat.count_modEq_card_eq_ceil (b := n) (r := 3) (by norm_num) 0
    rw [Nat.count_eq_card_filter_range, ← Rat.ceil_cast (α := ℝ), ← Set.ncard_coe_finset] at h
    rw [← Nat.cast_inj (R := ℤ), Int.natCast_ceil_eq_ceil (by positivity)]
    convert h using 3 <;> first | rfl | (ext; simp [Nat.modEq_zero_iff_dvd, and_comm]) | (push_cast; ring)
  simpa [Set.HasDensity, Set.partialDensity, this, Function.comp_def] using (tendsto_nat_ceil_mul_div_atTop (a := (1 / 3 : ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop
