import OMAStatements.S_oeis_a195531
-- oeis-a195531: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- CI revalidation after exact statement oeis-a195531 merged upstream in PR #43379.

namespace MSL531
open OMA.S_oeis_a195531

private theorem hyp_odd_true (n : ℕ) :
  2 * oddHyp (evenConvergent n) =
    (oddConvergent n).1^2 + (oddConvergent n).2^2 := by
  simp only [oddHyp,oddConvergent]
  ring

private theorem pell_even (n : ℕ) :
    (evenConvergent n).1^2 - 3*(evenConvergent n).2^2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (stride (evenConvergent n)).1^2 -
      3*(stride (evenConvergent n)).2^2 = 1
    dsimp [stride]
    nlinarith [ih]

private theorem parity_even (n : ℕ) :
    ((evenConvergent n).1%2=0 ∧ (evenConvergent n).2%2=1) ∨
    ((evenConvergent n).1%2=1 ∧ (evenConvergent n).2%2=0) := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    change ((2*(evenConvergent n).1+3*(evenConvergent n).2)%2=0 ∧
       ((evenConvergent n).1+2*(evenConvergent n).2)%2=1) ∨
      ((2*(evenConvergent n).1+3*(evenConvergent n).2)%2=1 ∧
       ((evenConvergent n).1+2*(evenConvergent n).2)%2=0)
    omega

private theorem parity_odd (n : ℕ) :
    (oddConvergent n).1%2=1 ∧ (oddConvergent n).2%2=1 := by
  obtain h|h := parity_even n
  · dsimp [oddConvergent]; omega
  · dsimp [oddConvergent]; omega

private theorem b_even (k : ℕ) :
    b (2*k) = evenHyp (evenConvergent k) := by
  simp [b]

private theorem b_odd (k : ℕ) :
    b (2*k+1) = oddHyp (evenConvergent k) := by
  have hd : (2*k+1)/2=k := by omega
  simp [b,hd]

private theorem hyp_step_even (z : Pair) :
    oddHyp (stride z) =
      3 * evenHyp (stride z) + 3 * oddHyp z - evenHyp z := by
  dsimp [stride, evenHyp, oddHyp]
  ring

private theorem hyp_step_odd (z : Pair) :
    evenHyp (stride (stride z)) =
      3*oddHyp (stride z) + 3*evenHyp (stride z)-oddHyp z := by
  dsimp [stride, evenHyp, oddHyp]
  ring

private theorem rec_even (k : ℕ) :
    b (2*k+3)=3*b (2*k+2)+3*b (2*k+1)-b (2*k) := by
  rw [show 2*k+3=2*(k+1)+1 by omega,
      show 2*k+2=2*(k+1) by omega,
      b_odd, b_even, b_odd, b_even]
  change oddHyp (stride (evenConvergent k)) =
    3*evenHyp (stride (evenConvergent k))+
    3*oddHyp (evenConvergent k)-evenHyp (evenConvergent k)
  exact hyp_step_even (evenConvergent k)

private theorem rec_odd (k : ℕ) :
    b (2*k+4)=3*b (2*k+3)+3*b (2*k+2)-b (2*k+1) := by
  rw [show 2*k+4=2*(k+2) by omega,
      show 2*k+3=2*(k+1)+1 by omega,
      show 2*k+2=2*(k+1) by omega,
      b_even,b_odd,b_even,b_odd]
  change evenHyp (stride (stride (evenConvergent k))) =
    3*oddHyp (stride (evenConvergent k))+
    3*evenHyp (stride (evenConvergent k))-oddHyp (evenConvergent k)
  exact hyp_step_odd (evenConvergent k)

theorem b_rec (n : ℕ) :
    b (n+3)=3*b (n+2)+3*b (n+1)-b n := by
  by_cases h : n%2=0
  · have he : n=2*(n/2) := by omega
    rw [he]
    exact rec_even (n/2)
  · have ho : n=2*(n/2)+1 := by omega
    rw [ho]
    exact rec_odd (n/2)

theorem a_rec (n : ℕ) :
    a (n+4)=3 * a (n+3)+3 * a (n+2)-a (n+1) := by
  dsimp [a]
  have hn1 : n+1≠0 := by omega
  have hn2 : n+2≠0 := by omega
  have hn3 : n+3≠0 := by omega
  have hn4 : n+4≠0 := by omega
  have hr := b_rec n
  convert hr using 1


open PowerSeries

theorem gf :
    (((1-3*X-3*X^2+X^3)*mk a : ℤ⟦X⟧) =
       X*(5+2*X-X^2)) := by
  calc
    (((1-3*X-3*X^2+X^3)*mk a : ℤ⟦X⟧)) =
      mk a - C (3:ℤ)*(X^1*mk a) -
      C (3:ℤ)*(X^2*mk a) + X^3*mk a := by simp; ring
    _ = ((C (5:ℤ)*X)+(C (2:ℤ)*X^2)-X^3 : ℤ⟦X⟧) := by
      apply PowerSeries.ext
      intro n
      simp only [map_add, map_sub, PowerSeries.coeff_mk]
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
      by_cases h : n<4
      · interval_cases n <;> norm_num [a,b,evenConvergent,stride,evenHyp,oddHyp]
      · have h4 : (n-4)+4=n := by omega
        have h3 : (n-4)+3=n-1 := by omega
        have h2 : (n-4)+2=n-2 := by omega
        have h1 : (n-4)+1=n-3 := by omega
        have hr := a_rec (n-4)
        rw [h4,h3,h2,h1] at hr
        have hn3 : 3≤n := by omega
        have hn2 : 2≤n := by omega
        have hn1 : 1≤n := by omega
        simp only [if_pos hn3,if_pos hn2,if_pos hn1]
        omega
    _ = X*(5+2*X-X^2) := by simp; ring

theorem main531 :
  (∀ n : ℕ, a (n+4)=3 * a (n+3)+3 * a (n+2)-a (n+1)) ∧
  (((1-3*X-3*X^2+X^3)*mk a : ℤ⟦X⟧) = X*(5+2*X-X^2)) := by
  exact ⟨a_rec,gf⟩


private theorem odd_pell (n : ℕ) :
    (oddConvergent n).1^2 - 3*(oddConvergent n).2^2 = -2 := by
  have h := pell_even n
  dsimp [oddConvergent]
  nlinarith [h]

end MSL531

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a195531.main := MSL531.main531
