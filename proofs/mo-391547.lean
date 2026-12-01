import OMAStatements.S_mo_391547

namespace OMA.X_mo_391547

open OMA.S_mo_391547

theorem fin_check : ∀ n : ℕ, n ≤ 7 → ∀ k : ℕ, k ≤ 7 →
    ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length = k)).length =
      ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length = k)).length := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem bound_check : ∀ n : ℕ, n ≤ 7 → ∀ p ∈ (List.range' 1 n).permutations',
    (peaks p).length ≤ 7 ∧ (peaks (runsort p)).length ≤ 7 := by
  decide +kernel

end OMA.X_mo_391547

open OMA.X_mo_391547 in
theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  by_cases hk : k ≤ 7
  · exact fin_check n hn k hk
  · have h1 : ((List.range' 1 n).permutations'.filter
        (fun p => (OMA.S_mo_391547.peaks p).length = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have := (bound_check n hn p hp).1
      simp only [decide_eq_true_eq]
      omega
    have h2 : ((List.range' 1 n).permutations'.filter
        (fun p => (OMA.S_mo_391547.peaks (OMA.S_mo_391547.runsort p)).length = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have := (bound_check n hn p hp).2
      simp only [decide_eq_true_eq]
      omega
    rw [h1, h2]
