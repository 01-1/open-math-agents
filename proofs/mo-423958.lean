import OMAStatements.S_mo_423958

namespace Proof_S_mo_423958

open Finset Polynomial
open OMA.S_mo_423958 (M)

/-- A path with `i` up steps is encoded by its `2 * i` non-flat positions and its Dyck word. -/
def pathCount (m i : ℕ) : ℕ := m.choose (2 * i) * catalan i

lemma summand_eq_pathCount {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (1 : ℚ) / ((m : ℚ) - i) * ((m - i).choose i : ℚ) * (m.choose (i + 1) : ℚ) =
      (pathCount m i : ℚ) := by
  by_cases hi : 2 * i ≤ m
  · have him : i ≤ m := by omega
    have hden : (m : ℚ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ i by omega))
    have hsucc : (i : ℚ) + 1 ≠ 0 := by positivity
    have hstep : (m.choose (i + 1) : ℚ) * ((i : ℚ) + 1) =
        (m.choose i : ℚ) * ((m : ℚ) - i) := by
      rw [← Nat.cast_sub him]
      exact_mod_cast Nat.choose_succ_right_eq m i
    have hsplit : (m.choose (2 * i) : ℚ) * ((2 * i).choose i : ℚ) =
        (m.choose i : ℚ) * ((m - i).choose i : ℚ) := by
      exact_mod_cast (show m.choose (2 * i) * (2 * i).choose i =
          m.choose i * (m - i).choose i from by
        simpa only [show 2 * i - i = i by omega] using
          (Nat.choose_mul (n := m) (k := 2 * i) (s := i) (by omega)))
    have hcat : ((i : ℚ) + 1) * (catalan i : ℚ) = ((2 * i).choose i : ℚ) := by
      exact_mod_cast (show (i + 1) * catalan i = (2 * i).choose i from
        succ_mul_catalan_eq_centralBinom i)
    calc
      _ = ((m.choose i : ℚ) * ((m - i).choose i : ℚ)) / ((i : ℚ) + 1) := by
        rw [(eq_div_iff hsucc).mpr hstep]
        field_simp [hden, hsucc]
      _ = _ := by
        rw [← hsplit, ← hcat, pathCount, Nat.cast_mul]
        field_simp [hsucc]
  · have ha : (m - i).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hb : m.choose (2 * i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [pathCount, ha, hb]

lemma coeff_eq_pathCount (m i : ℕ) : (M (m + 1)).coeff i = (pathCount m i : ℚ) := by
  by_cases hm : m = 0
  · subst m
    cases i with
    | zero => simp [M, pathCount]
    | succ i =>
      have hz : (0 : ℕ).choose (2 * (i + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [M, pathCount, Polynomial.coeff_one, hz]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [M, if_neg (show ¬ m + 1 ≤ 1 by omega), Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq]
    by_cases hi : i ∈ range ((m + 1) / 2 + 1)
    · rw [if_pos hi]
      simpa using summand_eq_pathCount hpos i
    · have hlt : m < 2 * i := by
        rw [mem_range] at hi
        omega
      simp [hi, pathCount, Nat.choose_eq_zero_of_lt hlt]

/-- Concatenating Dyck words of prescribed lengths is injective because the cut is fixed. -/
lemma catalan_mul_le (i j : ℕ) : catalan i * catalan j ≤ catalan (i + j) := by
  let append :
      {p : DyckWord // p.semilength = i} × {p : DyckWord // p.semilength = j} →
        {p : DyckWord // p.semilength = i + j} :=
    fun p => ⟨p.1.val + p.2.val, by rw [DyckWord.semilength_add, p.1.property, p.2.property]⟩
  have hinj : Function.Injective append := by
    intro p q h
    have hwords : p.1.val.toList ++ p.2.val.toList = q.1.val.toList ++ q.2.val.toList :=
      congrArg (fun w => w.val.toList) h
    have hlength : p.1.val.toList.length = q.1.val.toList.length := by
      rw [← p.1.val.two_mul_semilength_eq_length, ← q.1.val.two_mul_semilength_eq_length,
        p.1.property, q.1.property]
    obtain ⟨hleft, hright⟩ := List.append_inj hwords hlength
    exact Prod.ext (Subtype.ext (DyckWord.ext hleft)) (Subtype.ext (DyckWord.ext hright))
  simpa only [Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan] using
    Fintype.card_le_of_injective append hinj

/-- The even splits in Vandermonde's identity count the possible non-flat positions
on either side of the fixed cut. -/
lemma sum_choose_even_le (a b i : ℕ) :
    (∑ p ∈ antidiagonal i, a.choose (2 * p.1) * b.choose (2 * p.2)) ≤
      (a + b).choose (2 * i) := by
  let double : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun p => (2 * p.1, 2 * p.2), by
      intro p q h
      have hleft := congrArg Prod.fst h
      have hright := congrArg Prod.snd h
      change 2 * p.1 = 2 * q.1 at hleft
      change 2 * p.2 = 2 * q.2 at hright
      exact Prod.ext (by omega) (by omega)⟩
  have hsub : (antidiagonal i).map double ⊆ antidiagonal (2 * i) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    change 2 * q.1 + 2 * q.2 = 2 * i
    omega
  rw [Nat.add_choose_eq]
  calc
    _ = ∑ p ∈ (antidiagonal i).map double, a.choose p.1 * b.choose p.2 := by
      rw [Finset.sum_map]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

lemma sum_pathCount_le (a b i : ℕ) :
    (∑ p ∈ antidiagonal i, pathCount a p.1 * pathCount b p.2) ≤ pathCount (a + b) i := by
  calc
    _ ≤ ∑ p ∈ antidiagonal i, (a.choose (2 * p.1) * b.choose (2 * p.2)) * catalan i := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hcat := catalan_mul_le p.1 p.2
      rw [hp'] at hcat
      simpa only [pathCount, mul_mul_mul_comm] using
        Nat.mul_le_mul_left (a.choose (2 * p.1) * b.choose (2 * p.2)) hcat
    _ ≤ _ := by
      rw [← Finset.sum_mul, pathCount]
      exact Nat.mul_le_mul_right (catalan i) (sum_choose_even_le a b i)

lemma coeff_mul_le (a b i : ℕ) :
    (M (a + 1) * M (b + 1)).coeff i ≤ (M (a + b + 1)).coeff i := by
  rw [Polynomial.coeff_mul, coeff_eq_pathCount]
  simp only [coeff_eq_pathCount, ← Nat.cast_mul, ← Nat.cast_sum]
  exact_mod_cast sum_pathCount_le a b i

end Proof_S_mo_423958

theorem OMA.solution : type_of% @OMA.S_mo_423958.main := by
  intro n k hk hnk i
  have ha : k - 1 + 1 = k := by omega
  have hb : n - k - 1 + 1 = n - k := by omega
  have hab : k - 1 + (n - k - 1) + 1 = n - 1 := by omega
  simpa only [ha, hb, hab] using Proof_S_mo_423958.coeff_mul_le (k - 1) (n - k - 1) i
