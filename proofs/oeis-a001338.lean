import OMAStatements.S_oeis_a001338

/-! The first differences of a are the factorial-weighted binomial sums e.
The third-order recurrence is the difference of successive inhomogeneous second-order identities. -/

open OMA.S_oeis_a001338

namespace P_oeis_a001338

def b (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (k.factorial : ℤ) * (n.choose (k + 1) : ℤ)

def e (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (k.factorial : ℤ) * (n.choose k : ℤ)

lemma a_eq (n : ℕ) : a (n + 1) = -1 + b (n + 1) := by
  unfold a b
  simp only [Nat.add_one_ne_zero, if_false]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_cancel_left,add_comm 1 k]

lemma b_succ (n : ℕ) : b (n + 1) = b n + e n := by
  unfold b e
  have key : ∀ k ∈ Finset.range (n + 1),
      (k.factorial : ℤ) * ((n + 1).choose (k + 1) : ℤ)
        = (k.factorial : ℤ) * (n.choose k : ℤ) + (k.factorial : ℤ) * (n.choose (k + 1) : ℤ) := by
    intro k _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun k => (k.factorial : ℤ) * (n.choose (k + 1) : ℤ)) n]
  simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, add_zero]
  ring

lemma e_succ (n : ℕ) : e (n + 1) = ((n : ℤ) + 1) * e n + 1 := by
  unfold e
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have key : ∀ k ∈ Finset.range (n + 1),
      ((k + 1).factorial : ℤ) * ((n + 1).choose (k + 1) : ℤ)
        = ((n : ℤ) + 1) * ((k.factorial : ℤ) * (n.choose k : ℤ)) := by
    intro k _
    have h := congrArg (fun x : ℕ => (x : ℤ)) (Nat.add_one_mul_choose_eq n k)
    rw [Nat.factorial_succ]
    push_cast at h ⊢
    linear_combination (- (k.factorial : ℤ)) * h
  rw [Finset.sum_congr rfl key]
  simp

private theorem firstDiff (n : ℕ) : a (n+2) - a (n+1) = e (n+1) := by
  rw [a_eq (n+1),a_eq n,b_succ (n+1)]
  ring

private theorem secondOrder (n : ℕ) :
    a (n+3) - a (n+2) - ((n:ℤ)+2)*(a (n+2)-a (n+1)) = 1 := by
  rw [firstDiff (n+1),firstDiff n,e_succ (n+1)]
  push_cast
  ring

theorem main_proved : type_of% @OMA.S_oeis_a001338.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 m,
    show m+4-1=m+3 by omega,show m+4-2=m+2 by omega,show m+4-3=m+1 by omega]
  have h := secondOrder (m+1)
  push_cast at h ⊢
  linear_combination h - secondOrder m

end P_oeis_a001338

theorem OMA.solution : type_of% @OMA.S_oeis_a001338.main := P_oeis_a001338.main_proved
