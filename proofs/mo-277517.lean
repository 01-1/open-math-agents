import OMAStatements.S_mo_277517

open OMA.S_mo_277517

private lemma fin1_univ : (Finset.univ : Finset (Fin 1)) = {0} := by
  ext ⟨v, hv⟩
  have : v = 0 := by omega
  subst this
  simp

private lemma sum_fin_one {M : Type*} [AddCommMonoid M] (f : Fin 1 → M) :
    ∑ j : Fin 1, f j = f 0 := by
  rw [fin1_univ, Finset.sum_singleton]

private lemma fin2_univ : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp

private lemma sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ j : Fin 2, f j = f 0 + f 1 := by
  rw [fin2_univ, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private def p1 : Multiplicities 1 := fun _ => ⟨1, by omega⟩

private def p2A : Multiplicities 2 :=
  fun j => if j.val = 0 then ⟨2, by omega⟩ else ⟨0, by omega⟩

private def p2B : Multiplicities 2 :=
  fun j => if j.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩

private lemma partitions_one : partitions 1 = {p1} := by
  ext a
  simp only [partitions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    sum_fin_one]
  constructor
  · intro h
    funext j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    exact Fin.ext (by simp [p1]; omega)
  · rintro rfl
    rfl

private lemma present_p1 : present p1 = {0} := by
  ext j
  have hj : j = 0 := Fin.ext (by omega)
  subst hj
  simp [present, p1]

private lemma weight_p1 : weight p1 0 = 1 := by
  simp [weight, p1]

private lemma seriesPower_macMahon_one : seriesPower (macMahon 1) 1 1 = 1 := by
  simp [seriesPower, macMahon, multiply, unitSeries, Finset.sum_range_succ]

private lemma number_one : number 1 = 1 := by
  simp only [number, partitions_one, Finset.sum_singleton, present_p1, Finset.card_singleton,
    Finset.prod_singleton, weight_p1, sum_fin_one]
  have hp1 : (p1 0).val = 1 := rfl
  rw [hp1, seriesPower_macMahon_one]
  simp

private lemma partitions_two : partitions 2 = {p2A, p2B} := by
  ext a
  simp only [partitions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, sum_fin_two]
  constructor
  · intro h
    have h0 : (a 0).val + 2 * (a 1).val = 2 := by
      simpa using h
    have ha1 : (a 1).val = 0 ∨ (a 1).val = 1 := by omega
    rcases ha1 with h1 | h1
    · left
      funext j
      have hj : j = 0 ∨ j = 1 := by
        rcases j with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · left; rfl
        · right; rfl
      rcases hj with rfl | rfl
      · exact Fin.ext (by simp [p2A]; omega)
      · exact Fin.ext (by simp [p2A]; omega)
    · right
      funext j
      have hj : j = 0 ∨ j = 1 := by
        rcases j with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · left; rfl
        · right; rfl
      rcases hj with rfl | rfl
      · exact Fin.ext (by simp [p2B]; omega)
      · exact Fin.ext (by simp [p2B]; omega)
  · rintro (rfl | rfl) <;> rfl

private lemma p2A_ne_p2B : p2A ≠ p2B := by
  intro h
  have := congrArg (fun f => (f 0).val) h
  simp [p2A, p2B] at this

private lemma present_p2A : present p2A = {0} := by
  ext j
  rcases j with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp [present, p2A]

private lemma present_p2B : present p2B = {1} := by
  ext j
  rcases j with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp [present, p2B]

private lemma weight_p2A : weight p2A 0 = 2 := by
  simp [weight, p2A, sum_fin_two]

private lemma weight_p2B : weight p2B 1 = 2 := by
  simp [weight, p2B, sum_fin_two]

private lemma seriesPower_macMahon_two_2 : seriesPower (macMahon 2) 2 2 = 7 := by
  simp [seriesPower, macMahon, multiply, unitSeries, Finset.sum_range_succ]

private lemma seriesPower_macMahon_two_1 : seriesPower (macMahon 2) 2 1 = 2 := by
  simp [seriesPower, macMahon, multiply, unitSeries, Finset.sum_range_succ]

private lemma rat_two_ne_zero : (2 : ℚ) ≠ 0 := by
  simp

private lemma rat_four_ne_zero : (4 : ℚ) ≠ 0 := by
  simp

private lemma rat_four_eq : (4 : ℚ) = 2 * 2 := by
  have h : ((4 : ℕ) : ℚ) = ((2 * 2 : ℕ) : ℚ) := rfl
  rw [Nat.cast_mul] at h
  exact h

private lemma four_mul_number_two : (4 : ℚ) * number 2 = 11 := by
  have hnum : number 2 = (((1 : ℚ) / 2) * 7 + ((1 : ℚ) / 1) * 2) / 2 := by
    simp only [number, partitions_two, Finset.sum_pair p2A_ne_p2B, present_p2A, present_p2B,
      Finset.card_singleton, Finset.prod_singleton, weight_p2A, weight_p2B, sum_fin_two]
    have hA0 : (p2A 0).val = 2 := rfl
    have hA1 : (p2A 1).val = 0 := rfl
    have hB0 : (p2B 0).val = 0 := rfl
    have hB1 : (p2B 1).val = 1 := rfl
    rw [hA0, hA1, hB0, hB1, seriesPower_macMahon_two_2, seriesPower_macMahon_two_1]
    simp
  rw [hnum]
  have h74 : (7 : ℚ) + 4 = 11 := by
    change ((7 : ℕ) : ℚ) + ((4 : ℕ) : ℚ) = ((11 : ℕ) : ℚ)
    rw [← Nat.cast_add]
  calc
    (4 : ℚ) * (((1 : ℚ) / 2 * 7 + 1 / 1 * 2) / 2)
        = 2 * (2 * (((1 : ℚ) / 2 * 7 + 1 / 1 * 2) / 2)) := by
          rw [rat_four_eq, mul_assoc]
    _ = 2 * ((1 : ℚ) / 2 * 7 + 1 / 1 * 2) := by
          rw [mul_div_cancel₀ _ rat_two_ne_zero]
    _ = 2 * ((1 : ℚ) / 2 * 7) + 2 * (1 / 1 * 2) := by
          rw [mul_add]
    _ = (2 * ((1 : ℚ) / 2)) * 7 + 4 := by
          rw [← mul_assoc, div_one, one_mul, ← rat_four_eq]
    _ = 7 + 4 := by
          rw [mul_div_cancel₀ _ rat_two_ne_zero, one_mul]
    _ = 11 := h74

private lemma divisors_two : (2 : ℕ).divisors = {1, 2} := by
  decide

private lemma four_mul_mobiusCorrection_two : (4 : ℚ) * mobiusCorrection 2 = 10 := by
  have hmc : mobiusCorrection 2 = (1 : ℚ) / 1 ^ 2 * number 2 + (-1 : ℚ) / 2 ^ 2 * number 1 := by
    simp only [mobiusCorrection, divisors_two, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    have h21 : (2 : ℕ) / 1 = 2 := rfl
    have h22 : (2 : ℕ) / 2 = 1 := rfl
    rw [h21, h22]
    simp
  rw [hmc, number_one, mul_add]
  have h1 : (4 : ℚ) * ((1 : ℚ) / 1 ^ 2 * number 2) = 11 := by
    simp [four_mul_number_two]
  have h2 : (4 : ℚ) * ((-1 : ℚ) / 2 ^ 2 * 1) = -1 := by
    rw [mul_one, sq, ← rat_four_eq, mul_div_cancel₀ _ rat_four_ne_zero]
  rw [h1, h2]
  have h11 : ((11 : ℤ) : ℚ) + ((-1 : ℤ) : ℚ) = ((10 : ℤ) : ℚ) := by
    rw [← Int.cast_add]
    rfl
  simpa using h11

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277517.main) := by
  intro h
  have hden : (mobiusCorrection 2).den = 1 := h 2 (by omega)
  have hq : ((mobiusCorrection 2).num : ℚ) = mobiusCorrection 2 := by
    have hnd := Rat.num_div_den (mobiusCorrection 2)
    rw [hden, Nat.cast_one, div_one] at hnd
    exact hnd
  have h4q : ((4 * (mobiusCorrection 2).num : ℤ) : ℚ) = ((10 : ℤ) : ℚ) := by
    rw [Int.cast_mul, hq]
    simpa using four_mul_mobiusCorrection_two
  have hint : (4 : ℤ) * (mobiusCorrection 2).num = 10 := Int.cast_injective h4q
  omega
