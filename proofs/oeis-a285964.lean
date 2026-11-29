import OMAStatements.S_oeis_a285964
import Mathlib

namespace OMA.S_oeis_a285964

lemma a_ge (hinf : (setOf (fun i => 1 ≤ i ∧ A285963 i = 0)).Infinite) (n : ℕ) : n - 1 ≤ a n :=
  Nat.le_nth (fun hf => absurd hf hinf)

end OMA.S_oeis_a285964

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285964.main) := by
  intro h
  by_cases hinf : (setOf (fun i => 1 ≤ i ∧ OMA.S_oeis_a285964.A285963 i = 0)).Infinite
  · have h1 : ∀ᶠ n : ℕ in Filter.atTop, ((OMA.S_oeis_a285964.a n : ℕ) : ℝ) / n < 9 / 10 :=
      h.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h1
    have h2 := hN (max N 10) (le_max_left _ _)
    have ha := OMA.S_oeis_a285964.a_ge hinf (max N 10)
    have hn10 : (10 : ℝ) ≤ ((max N 10 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 10
    have hpos : (0 : ℝ) < ((max N 10 : ℕ) : ℝ) := by linarith
    rw [div_lt_iff₀ hpos] at h2
    have hb : (((max N 10 : ℕ) - 1 : ℕ) : ℝ) = ((max N 10 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (le_trans (by norm_num) (le_max_right N 10))]; simp
    have hc : (((max N 10 : ℕ) - 1 : ℕ) : ℝ) ≤ ((OMA.S_oeis_a285964.a (max N 10) : ℕ) : ℝ) := by
      exact_mod_cast ha
    nlinarith
  · have hfin : (setOf (fun i => 1 ≤ i ∧ OMA.S_oeis_a285964.A285963 i = 0)).Finite := Set.not_infinite.1 hinf
    have hz : ∀ n : ℕ, hfin.toFinset.card + 1 ≤ n → OMA.S_oeis_a285964.a n = 0 := by
      intro n hn
      unfold OMA.S_oeis_a285964.a
      exact Nat.nth_of_card_le hfin (Nat.le_sub_of_add_le hn)
    have h0 : Filter.Tendsto (fun n : ℕ => ((OMA.S_oeis_a285964.a n : ℕ) : ℝ) / n) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨hfin.toFinset.card + 1, fun n hn => ?_⟩)
      beta_reduce
      rw [hz n hn]; simp
    have := tendsto_nhds_unique h h0
    norm_num at this
