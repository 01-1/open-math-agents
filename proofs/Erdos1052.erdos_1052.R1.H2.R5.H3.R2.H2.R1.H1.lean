import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R5.H3.R2.H2.R1.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R5.H3.R2.H2.R1. Credit: @palvimaki.
-- H1 : every finite product of factors 1 + 1 / p ^ e p with p at least 5 and e p at least 2
--      is at most 5 / 4.
--
-- Idea (the comment of the reduction). Put g n = n ^ 2 / (n ^ 2 - 1) = (n / (n - 1)) * (n / (n + 1)).
-- 1. Each factor is at most 1 + 1 / p ^ 2, because e p is at least two and p is at least five.
--    For p at least five, 1 + 1 / p ^ 2 is at most g p.
-- 2. Each g n is at least one. Thus the product on S is at most the product on the interval from 5 to M,
--    where M is the largest element of S.
-- 3. On that interval the product telescopes to 5 * M / (4 * (M + 1)). This is at most 5 / 4.

namespace OMA.Erdos1052Product

/-- The telescoping factor n ^ 2 / (n ^ 2 - 1). -/
def g (n : ℕ) : ℚ := (n : ℚ) ^ 2 / ((n : ℚ) ^ 2 - 1)

private theorem g_eq_one_add {n : ℕ} (hn : 2 ≤ n) : g n = 1 + 1 / ((n : ℚ) ^ 2 - 1) := by
  have hn2 : (1 : ℚ) < (n : ℚ) ^ 2 := by
    calc (1 : ℚ) < (2 : ℚ) ^ 2 := by norm_num
      _ ≤ (n : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 2
  have hd : (n : ℚ) ^ 2 - 1 ≠ 0 := ne_of_gt (by linarith)
  unfold g
  field_simp
  ring

private theorem g_one_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ g n := by
  have hn2 : (1 : ℚ) < (n : ℚ) ^ 2 := by
    calc (1 : ℚ) < (2 : ℚ) ^ 2 := by norm_num
      _ ≤ (n : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 2
  rw [g_eq_one_add hn]
  have := one_div_pos.2 (show (0 : ℚ) < (n : ℚ) ^ 2 - 1 by linarith)
  linarith

private theorem prod_g {M : ℕ} (hM : 5 ≤ M) :
    ∏ n ∈ Finset.Ico 5 (M + 1), g n = 5 * M / (4 * (M + 1)) := by
  induction M, hM using Nat.le_induction with
  | base =>
      rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
      norm_num [g]
  | succ M hM ih =>
      rw [Finset.prod_Ico_succ_top (by omega), ih]
      have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hsq : ((M + 1 : ℕ) : ℚ) ^ 2 - 1 = M * (M + 2) := by push_cast; ring
      unfold g
      rw [hsq]
      have h2 : (M : ℚ) * (M + 2) ≠ 0 := mul_ne_zero hM0 (by positivity)
      field_simp <;> push_cast
      ring

private theorem factor_le {p k : ℕ} (hp : 5 ≤ p) (hk : 2 ≤ k) :
    (1 : ℚ) + 1 / (p : ℚ) ^ k ≤ g p := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp2 : (0 : ℚ) < (p : ℚ) ^ 2 := pow_pos (by linarith) 2
  have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have h1 : 1 / (p : ℚ) ^ k ≤ 1 / (p : ℚ) ^ 2 := one_div_le_one_div_of_le hp2 hpow
  have hpq : (25 : ℚ) ≤ (p : ℚ) ^ 2 := by
    calc (25 : ℚ) = (5 : ℚ) ^ 2 := by norm_num
      _ ≤ (p : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) 2
  have hden : (0 : ℚ) < (p : ℚ) ^ 2 - 1 := by linarith
  unfold g
  calc (1 : ℚ) + 1 / (p : ℚ) ^ k ≤ (1 : ℚ) + 1 / (p : ℚ) ^ 2 := by linarith
    _ ≤ (p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1) := by
        rw [le_div_iff₀' hden, mul_comm]
        have h2 : (1 + 1 / (p : ℚ) ^ 2) * ((p : ℚ) ^ 2 - 1)
            = ((p : ℚ) ^ 2 + 1) * ((p : ℚ) ^ 2 - 1) / (p : ℚ) ^ 2 := by
          field_simp
        rw [h2, div_le_iff₀ hp2]
        nlinarith

end OMA.Erdos1052Product

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1.H1 := by
  intro S e h
  by_cases hne : S.Nonempty
  · obtain ⟨M, hMmem, hMle⟩ : ∃ M ∈ S, ∀ p ∈ S, p ≤ M :=
      ⟨S.max' hne, Finset.max'_mem S hne, fun p hp => Finset.le_max' S p hp⟩
    have hM5 : 5 ≤ M := (h M hMmem).1
    have hstage1 : ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p) ≤ ∏ p ∈ S, OMA.Erdos1052Product.g p :=
      Finset.prod_le_prod (fun p _ => by positivity)
        fun p hp => OMA.Erdos1052Product.factor_le (h p hp).1 (h p hp).2
    have hsub : S ⊆ Finset.Ico 5 (M + 1) := by
      intro p hp
      simp only [Finset.mem_Ico]
      exact ⟨(h p hp).1, by have := hMle p hp; omega⟩
    have hstage2 : (∏ p ∈ S, OMA.Erdos1052Product.g p)
        ≤ ∏ n ∈ Finset.Ico 5 (M + 1), OMA.Erdos1052Product.g n := by
      have hgl : ∀ n ∈ Finset.Ico 5 (M + 1) \ S, 1 ≤ OMA.Erdos1052Product.g n := by
        intro n hn
        have : 5 ≤ n := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hn).1).1
        exact OMA.Erdos1052Product.g_one_le (by omega)
      rw [← Finset.prod_sdiff hsub]
      have h1 : (1 : ℚ) ≤ ∏ n ∈ Finset.Ico 5 (M + 1) \ S, OMA.Erdos1052Product.g n := by
        rw [← Finset.prod_const_one]
        exact Finset.prod_le_prod (fun n _ => zero_le_one) hgl
      have h0 : (0 : ℚ) ≤ ∏ p ∈ S, OMA.Erdos1052Product.g p :=
        Finset.prod_nonneg fun p hp =>
          zero_le_one.trans (OMA.Erdos1052Product.g_one_le (by have := (h p hp).1; omega))
      exact le_mul_of_one_le_left h0 h1
    have hstage3 : (5 * M / (4 * (M + 1)) : ℚ) ≤ 5 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hstage1.trans (hstage2.trans ((OMA.Erdos1052Product.prod_g hM5).le.trans hstage3))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    norm_num
