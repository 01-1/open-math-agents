import OMAStatements.S_mo_282089

open Finset Polynomial OMA.S_mo_282089

/- A balanced subset has exactly half the total weight. Expand the generating
polynomial over subsets only in the even case; in the odd case the filter is empty. -/
theorem OMA.solution : type_of% @OMA.S_mo_282089.main := by
  intro n
  have ht := sum_range_id (n + 1)
  rw [sum_range_succ'] at ht
  have split (s : Finset ℕ) (hs : s ∈ (range n).powerset) :
      weight (range n \ s) + weight s = n * (n + 1) / 2 := by
    unfold weight
    rw [sum_sdiff (mem_powerset.mp hs)]
    simpa [Nat.mul_comm] using ht
  unfold ways
  split_ifs
  · rw [generating, prod_one_add, finsetSum_coeff]
    simp only [prod_pow_eq_pow_sum, coeff_X_pow]
    simp only [sum_boole]
    apply congrArg Finset.card
    apply filter_congr
    intro s hs
    have := split s hs
    unfold weight at *
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro s hs
    have := split s hs
    omega
