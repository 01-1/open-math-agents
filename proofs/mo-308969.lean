import OMAStatements.S_mo_308969
import Mathlib
open OMA.S_mo_308969 Filter
private lemma bounded : ∃ B : ℝ, ∀ n : ℕ, |Real.log n.factorial - f n| ≤ B := by
  have ht := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have ht' := ht.add_const (Real.log 2 / 2)
  obtain ⟨B,hB⟩ := ht'.norm.bddAbove_range
  refine ⟨max 0 B, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn,f]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := hB (Set.mem_range_self n)
  change ‖Real.log (Stirling.stirlingSeq n) + Real.log 2 / 2‖ ≤ B at h
  rw [Real.norm_eq_abs, Stirling.stirlingSeq, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hn'.ne', Real.log_pow, Real.log_div hn'.ne' (by positivity), Real.log_exp] at h
  apply le_trans _ (le_max_right 0 B)
  unfold f
  ring_nf at h ⊢
  exact h
private lemma fits (N k i : ℕ) : t N k i ≤ m N i := by
  cases i with
  | zero => simp [t,m]
  | succ i =>
    simp [t,m,Nat.choose_succ_succ]
    have := Nat.choose_le_choose i (Nat.sub_le N k)
    omega
theorem OMA.solution : type_of% @OMA.S_mo_308969.main := by
  obtain ⟨B,hB⟩ := bounded
  refine ⟨3*B, ?_⟩
  intro N k hk hkN
  unfold S approxS
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (N+1), |Real.log (((m N i).choose (t N k i) : ℕ) : ℝ) - (f (m N i) - f (t N k i) - f (m N i - t N k i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (N+1), (3*B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hab := fits N k i
      generalize ha : m N i = a at *
      generalize hb : t N k i = b at *
      have he := Nat.choose_mul_factorial_mul_factorial hab
      have he' := congrArg (fun n : ℕ => Real.log (n:ℝ)) he
      change Real.log (((a.choose b * b.factorial * (a-b).factorial : ℕ):ℝ)) = _ at he'
      simp only [Nat.cast_mul] at he'
      rw [Real.log_mul (by exact mul_ne_zero (by exact_mod_cast (Nat.choose_pos hab).ne') (by positivity)) (by positivity), Real.log_mul (by exact_mod_cast (Nat.choose_pos hab).ne') (by positivity)] at he'
      have h1 := abs_le.mp (hB a)
      have h2 := abs_le.mp (hB b)
      have h3 := abs_le.mp (hB (a-b))
      apply abs_le.mpr
      constructor <;> linarith
    _ = _ := by simp; ring
