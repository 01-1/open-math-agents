import OMAReductions.R_Erdos125_erdos_125_variants_positive_upper_density_R1
import Mathlib

-- Step Erdos125.erdos_125.variants.positive_upper_density.R1.H1: hypothesis H1 of reduction Erdos125.erdos_125.variants.positive_upper_density.R1
-- Credit: @ehsanmok

open Filter

theorem OMA.digits01 (b : ℕ) (hb : 2 ≤ b) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, f i ≤ 1) →
    (Nat.digits b (∑ i ∈ Finset.range n, f i * b ^ i)).toFinset ⊆ {0, 1} := by
  intro n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    have hrw : ∑ i ∈ Finset.range (n + 1), f i * b ^ i
        = f 0 + b * ∑ i ∈ Finset.range n, f (i + 1) * b ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro i _
        ring
    rw [hrw]
    have ih' := ih (fun i => f (i + 1)) (fun i => hf (i + 1))
    set m := ∑ i ∈ Finset.range n, f (i + 1) * b ^ i with hm
    have hf0 : f 0 < b := lt_of_le_of_lt (hf 0) (by omega)
    rcases Nat.eq_zero_or_pos (f 0 + b * m) with h0 | hpos
    · rw [h0]; simp
    · rw [Nat.digits_def' (by omega) hpos]
      have h1 : (f 0 + b * m) % b = f 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
      have h2 : (f 0 + b * m) / b = m := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hf0, zero_add]
      rw [h1, h2]
      intro x hx
      rw [List.toFinset_cons, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have := hf 0
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega
      · exact ih' hx

theorem OMA.digits01_sum (b : ℕ) (hb : 2 ≤ b) (s : Finset ℕ) :
    (Nat.digits b (∑ i ∈ s, b ^ i)).toFinset ⊆ {0, 1} := by
  classical
  have hsub : s ⊆ Finset.range (s.sup id + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have h := OMA.digits01 b hb (s.sup id + 1) (fun i => if i ∈ s then 1 else 0)
    (fun i => by split_ifs <;> omega)
  have he : ∑ i ∈ Finset.range (s.sup id + 1), (if i ∈ s then 1 else 0) * b ^ i
      = ∑ i ∈ s, b ^ i := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [he] at h
  exact h

theorem OMA.key (T : Set ℕ) (c N : ℕ) (S : Finset ℕ) (hc : 1 ≤ c) (hN : 1 ≤ N)
    (hS : ∀ m ∈ S, m < N ∧ m ∈ T) (hle : N ≤ c * S.card) :
    (1 : ℝ) / c ≤ T.partialDensity Set.univ N := by
  have hsub : ((S : Finset ℕ) : Set ℕ) ⊆ (T ∩ Set.univ) ∩ Set.Iio N := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n (Finset.mem_coe.mp hn)
    exact ⟨⟨h2, Set.mem_univ _⟩, h1⟩
  have hfin : ((T ∩ Set.univ) ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  have hcard : S.card ≤ ((T ∩ Set.univ) ∩ Set.Iio N).ncard := by
    have h2 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at h2
    exact h2
  have hden : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : (N : ℝ) ≤ c * ((T ∩ Set.univ) ∩ Set.Iio N).ncard := by
    have : N ≤ c * ((T ∩ Set.univ) ∩ Set.Iio N).ncard :=
      hle.trans (Nat.mul_le_mul_left c hcard)
    exact_mod_cast this
  show (1 : ℝ) / c ≤
    (((T ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / (((Set.univ : Set ℕ) ∩ Set.Iio N).ncard : ℝ)
  rw [hden, div_le_div_iff₀ hcR hNR]
  linarith

open scoped Pointwise Classical in
theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1.H1 := by
  rintro ⟨c, hc, h⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hfreq : ∃ᶠ N in atTop, (1 : ℝ) / c ≤
      ({ x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0, 1} } +
        { x : ℕ | (Nat.digits 4 x).toFinset ⊆ {0, 1} }).partialDensity Set.univ N := by
    rw [frequently_atTop]
    intro a
    obtain ⟨N, haN, hN, hle⟩ := h a
    refine ⟨N, haN, ?_⟩
    refine OMA.key _ c N _ hc hN ?_ hle
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    refine ⟨Finset.mem_range.mp hm'.1, ?_⟩
    obtain ⟨s, t, rfl⟩ := hm'.2
    exact Set.add_mem_add (OMA.digits01_sum 3 (by norm_num) s) (OMA.digits01_sum 4 (by norm_num) t)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => ({ x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0, 1} } +
        { x : ℕ | (Nat.digits 4 x).toFinset ⊆ {0, 1} }).partialDensity Set.univ N) :=
    isBoundedUnder_of ⟨1, fun N => Set.partialDensity_le_one _ _ N⟩
  have hlim := le_limsup_of_frequently_le hfreq hbdd
  have hpos : (0 : ℝ) < 1 / c := by positivity
  exact lt_of_lt_of_le hpos hlim
