import OMAStatements.S_mo_348858

namespace OMA.S_mo_348858

open MvPowerSeries

private def inBox (p : ℕ) (d : ℕ →₀ ℕ) : Prop :=
  ∀ i, d i < p ^ (i + 1)

/-- Series vanishing on the exponent box form an ideal. -/
private def boxIdeal (K : Type*) [Field K] (p : ℕ) : Ideal (MvPowerSeries ℕ K) where
  carrier := {f | ∀ d, inBox p d → coeff d f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg d hd
    change coeff d (f + g) = 0
    rw [map_add, hf d hd, hg d hd, add_zero]
  smul_mem' := by
    classical
    intro g f hf d hd
    change coeff d (g * f) = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    have hle : uv.2 ≤ d := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp huv]
      exact le_add_of_nonneg_left zero_le
    rw [hf _ (fun i => (hle i).trans_lt (hd i)), mul_zero]

private theorem exists_coeff_of_not_mem {K : Type*} [Field K] {p : ℕ}
    {f : MvPowerSeries ℕ K} (hf : f ∉ boxIdeal K p) :
    ∃ d, inBox p d ∧ coeff d f ≠ 0 := by
  change ¬ (∀ d, inBox p d → coeff d f = 0) at hf
  push Not at hf
  exact hf

/-- Every exponent of a nonzero coefficient in a Frobenius power is divisible by that power. -/
private theorem dvd_of_coeff_pow_ne_zero {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
    (hp : p ≠ 0) {g : MvPowerSeries ℕ K} {n : ℕ} {d : ℕ →₀ ℕ}
    (h : coeff d (g ^ p ^ n) ≠ 0) (i : ℕ) : p ^ n ∣ d i := by
  by_contra hi
  apply h
  rw [← map_iterateFrobenius_expand p hp, coeff_map, coeff_expand_of_not_dvd _ _ _ hi, map_zero]

/-- A factor outside the radical can be cancelled modulo the box ideal. -/
private theorem mem_of_mul_mem_boxIdeal {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
    (hp : 0 < p) {f g : MvPowerSeries ℕ K}
    (hfg : f * g ∈ boxIdeal K p) (hg : g ∉ (boxIdeal K p).radical) : f ∈ boxIdeal K p := by
  classical
  by_contra hf
  obtain ⟨d, hd, hfd⟩ := exists_coeff_of_not_mem hf
  let n := d.support.sup (fun i => i + 1)
  let g' := g ^ p ^ n
  have hg' : g' ∉ boxIdeal K p := fun h => hg (Ideal.mem_radical_iff.mpr ⟨p ^ n, h⟩)
  obtain ⟨e, ⟨he, hge⟩, hmin⟩ :=
    WellFoundedLT.exists_minimal (inferInstance : WellFoundedLT (ℕ →₀ ℕ))
      {v | inBox p v ∧ coeff v g' ≠ 0} (exists_coeff_of_not_mem hg')
  -- Inside the box, a surviving term of the power avoids the support of d.
  have hdisjoint {v : ℕ →₀ ℕ} (hv : inBox p v) (hgv : coeff v g' ≠ 0)
      {i : ℕ} (hi : i ∈ d.support) : v i = 0 := by
    have hle : i + 1 ≤ n := Finset.le_sup (f := fun j => j + 1) hi
    exact Nat.eq_zero_of_dvd_of_lt (dvd_of_coeff_pow_ne_zero hp.ne' hgv i)
      ((hv i).trans_le (Nat.pow_le_pow_right hp hle))
  have hde : inBox p (d + e) := by
    intro i
    by_cases hi : i ∈ d.support
    · simpa [Finsupp.add_apply, hdisjoint he hge hi] using hd i
    · simpa [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hi] using he i
  have hfg' : f * g' ∈ boxIdeal K p :=
    (boxIdeal K p).mem_of_dvd (mul_dvd_mul_left f (dvd_pow_self g (pow_ne_zero n hp.ne'))) hfg
  have hz : coeff (d + e) (f * g') = 0 := hfg' _ hde
  rw [coeff_mul, Finset.sum_eq_single (d, e)] at hz
  · exact mul_ne_zero hfd hge hz
  · rintro ⟨u, v⟩ huv hne
    suffices coeff v g' = 0 by simp [this]
    by_contra hgv
    have huv' : u + v = d + e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    have hle : v ≤ d + e := by
      rw [← huv']
      exact le_add_of_nonneg_left zero_le
    have hv : inBox p v := fun i => (hle i).trans_lt (hde i)
    -- Minimality of e makes (d, e) the only nonzero contribution.
    have hve : v ≤ e := by
      intro i
      by_cases hi : i ∈ d.support
      · simp [hdisjoint hv hgv hi]
      · simpa [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hi] using hle i
    have hEq : v = e := le_antisymm hve (hmin ⟨hv, hgv⟩ hve)
    subst v
    exact hne (Prod.ext (add_right_cancel huv') rfl)
  · simp

end OMA.S_mo_348858

open OMA.S_mo_348858 MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_348858.main := by
  intro K _ p _ hp
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have : ExpChar K p := ExpChar.prime (CharP.char_is_prime_of_two_le K p hp.le)
  change (Ideal.span (boxIdeal K p : Set (MvPowerSeries ℕ K))).radical.IsPrime
  rw [Ideal.span_eq]
  refine ⟨?_, ?_⟩
  · rw [ne_eq, Ideal.radical_eq_top]
    apply (Ideal.ne_top_iff_one _).mpr
    intro h
    have h0 : inBox p 0 := fun i => by simpa using pow_pos hp0 (i + 1)
    have hzero : coeff 0 (1 : MvPowerSeries ℕ K) = 0 := h 0 h0
    rw [coeff_zero_one] at hzero
    exact one_ne_zero hzero
  · intro f g hfg
    by_cases hg : g ∈ (boxIdeal K p).radical
    · exact Or.inr hg
    refine Or.inl (Ideal.mem_radical_iff.mpr ?_)
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hfg
    rw [mul_pow] at hn
    exact ⟨n, mem_of_mul_mem_boxIdeal hp0 hn fun h => hg (Ideal.mem_radical_of_pow_mem h)⟩
