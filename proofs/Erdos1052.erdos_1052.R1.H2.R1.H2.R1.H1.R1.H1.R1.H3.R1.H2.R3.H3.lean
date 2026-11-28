import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H3: with k = |S| >= 21, the first product gives sum (k+3)/z <= 4/2097, hence sum 5/z <= 5/12582,
-- and prod (1 + 5/z) * (1 - sum 5/z) <= 1 contradicts the lower bound 2501/2500.

namespace OMA.P_Erdos1052_cardBound

lemma one_add_sum_le (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i ∧ 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h0 := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    constructor
    · linarith [h.1]
    · nlinarith [h.1, h.2, mul_nonneg h0 h.1]

lemma prod_mul_le (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i ∧ 0 ≤ ∏ i ∈ s, (1 + f i) ∧
      (∏ i ∈ s, (1 + f i)) * (1 - ∑ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h0 := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨by linarith, mul_nonneg (by linarith) h2, ?_⟩
    nlinarith [mul_nonneg h2 (mul_nonneg h0 h0), mul_nonneg h2 (mul_nonneg h0 h1)]

theorem card_le : ∀ S : Finset ℕ,
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 := by
  intro S hz hprod hbig
  by_contra hcon
  have hk : (21 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast (by omega : 21 ≤ S.card)
  have hzq : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ (z : ℚ) := fun z h => by exact_mod_cast hz z h
  have hstep : ∀ z ∈ S, 1 + ((S.card : ℚ) + 3) / (z : ℚ) ≤
      ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z h
    have h1 := hzq z h
    have hzpos : (0 : ℚ) < z := by linarith
    have hd : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    rw [le_div_iff₀ hd]
    have h2 : ((S.card : ℚ) + 3) / (z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)) ≤ (S.card : ℚ) + 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hzpos]
      nlinarith
    linarith
  have hnn : ∀ z ∈ S, 0 ≤ ((S.card : ℚ) + 3) / (z : ℚ) := fun z h => by
    have h1 := hzq z h
    exact div_nonneg (by linarith) (by linarith)
  have hsum := (one_add_sum_le S (fun z => ((S.card : ℚ) + 3) / (z : ℚ)) hnn).2
  have hle : ∏ z ∈ S, (1 + ((S.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod (fun z h => by linarith [hnn z h]) hstep
  have hS : ∑ z ∈ S, ((S.card : ℚ) + 3) / (z : ℚ) ≤ 4 / 2097 := by linarith
  have h5 : ∑ z ∈ S, 5 / (z : ℚ) ≤ 5 / 24 * ∑ z ∈ S, ((S.card : ℚ) + 3) / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z h
    have h1 := hzq z h
    have hzpos : (0 : ℚ) < z := by linarith
    rw [div_le_iff₀ hzpos, mul_assoc, div_mul_cancel₀ _ hzpos.ne']
    linarith
  have h5nn : ∀ z ∈ S, 0 ≤ 5 / (z : ℚ) := fun z h => by
    have h1 := hzq z h
    exact div_nonneg (by norm_num) (by linarith)
  obtain ⟨_, hP0, hPle⟩ := prod_mul_le S (fun z => 5 / (z : ℚ)) h5nn
  have hσ : ∑ z ∈ S, 5 / (z : ℚ) ≤ 5 / 12582 := by linarith
  nlinarith

end OMA.P_Erdos1052_cardBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.H3 :=
  OMA.P_Erdos1052_cardBound.card_le
