import OMAStatements.S_mo_273697
import Mathlib
open PowerSeries OMA.S_mo_273697
private lemma vanish (h : PowerSeries ℂ) (hz : coeff 0 h = 0) (k n : ℕ) (hlt : n < k) : coeff n (h^k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h0 : p.2 = 0
    · simp [h0, hz]
    · rw [ih _ (by omega), zero_mul]
private lemma comp (h : PowerSeries ℂ) (hz : constantCoeff h = 0) (n : ℕ) : coeff n (subst h h) = ∑ d ∈ Finset.range (n+1), coeff d h * coeff n (h^d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hz)]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra hn
  have hl : n < k := by simpa [Nat.lt_succ_iff] using hn
  exact hk (by simp [vanish h (by simpa [coeff_zero_eq_constantCoeff] using hz) k n hl])
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273697.main) := by
  rintro ⟨h,hz,he⟩
  have h0 : coeff 0 h = 0 := by simpa [coeff_zero_eq_constantCoeff] using hz
  have h1 := comp h hz 1
  rw [he] at h1
  norm_num [shifted, coeff_mk, Finset.sum_range_succ, h0] at h1
  have h2 := comp h hz 2
  rw [he] at h2
  have hh : coeff 2 (h^2) = 0 := by
    rw [pow_two, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have he' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ 2 := by omega
    interval_cases p.1 <;> simp_all [h0, h1]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  norm_num [shifted, coeff_mk, Finset.sum_range_succ, h0, h1, hh, hp, Nat.factorial] at h2
