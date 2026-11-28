import OMAStatements.S_oeis_a089941
import Mathlib

namespace LTS_A089941

open Finset OMA.S_oeis_a089941

def F (n : ℕ) : ℤ := ∑ j ∈ range (n/4+1), (Nat.choose (n-2*j) j : ℤ)

def c (n : ℕ) : ℤ := Nat.centralBinom n

def e (n : ℕ) : ℤ :=
  if n%4=0 then (Nat.choose (2*(n/4)-1) (n/4) : ℤ)
  else if n%4=3 then -c (n/4) else 0

theorem parity_sum (n : ℕ) (hn : 0 < n) (f : ℕ → ℤ) :
    (∑ j ∈ range (n+1), f j) =
    (∑ j ∈ range (n/2+1), f (2*j)) + ∑ j ∈ range ((n-1)/2+1), f (2*j+1) := by
  have he : (∑ j ∈ (range (n+1)).filter (fun j => j%2=0), f j) =
      ∑ j ∈ range (n/2+1), f (2*j) := by
    refine sum_bij (fun j _ => j/2) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    · intro i hi j hj h
      simp only [mem_filter, mem_range] at hi hj
      omega
    · intro j hj
      have h := mem_range.mp hj
      refine ⟨2*j, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      omega
    · intro j hj
      have h := (mem_filter.mp hj).2
      rw [show 2*(j/2)=j by omega]
  have ho : (∑ j ∈ (range (n+1)).filter (fun j => ¬j%2=0), f j) =
      ∑ j ∈ range ((n-1)/2+1), f (2*j+1) := by
    refine sum_bij (fun j _ => j/2) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    · intro i hi j hj h
      simp only [mem_filter, mem_range] at hi hj
      omega
    · intro j hj
      have h := mem_range.mp hj
      refine ⟨2*j+1, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      omega
    · intro j hj
      have h := (mem_filter.mp hj).2
      rw [show 2*(j/2)+1=j by omega]
  rw [← he, ← ho, sum_filter_add_sum_filter_not]

theorem a_form (n : ℕ) (hn : 0 < n) : a n = F (2*n) + F (2*n-1) := by
  unfold a
  have hrev : (∑ k ∈ range (n+1), (Nat.choose (n+k) ((n-k)/2) : ℤ)) =
      ∑ d ∈ range (n+1), (Nat.choose (2*n-d) (d/2) : ℤ) := by
    refine sum_bij (fun k _ => n-k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_range] at hk ⊢
      omega
    · intro i hi j hj h
      simp only [mem_range] at hi hj
      omega
    · intro k hk
      have h := mem_range.mp hk
      exact ⟨n-k, mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have h := mem_range.mp hk
      rw [show 2*n-(n-k) = n+k by omega]
  rw [hrev, parity_sum n hn]
  unfold F
  rw [show (2*n)/4=n/2 by omega, show (2*n-1)/4=(n-1)/2 by omega]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [show 2*j/2=j by omega]
  · refine sum_congr rfl fun j _ => ?_
    rw [show (2*j+1)/2=j by omega, show 2*n-(2*j+1)=2*n-1-2*j by omega]

theorem F_pascal (n : ℕ) (hn : 3 ≤ n) :
    F n = (∑ j ∈ range (n/4+1), (Nat.choose (n-1-2*j) j : ℤ)) +
        ∑ j ∈ range (n/4), (Nat.choose (n-3-2*j) j : ℤ) := by
  have hpoint (j : ℕ) (hj : j ∈ range (n/4+1)) :
      (Nat.choose (n-2*j) j : ℤ) =
        (Nat.choose (n-1-2*j) j : ℤ) +
          if j=0 then 0 else Nat.choose (n-1-2*j) (j-1) := by
    cases j with
    | zero => simp
    | succ j =>
        have h := mem_range.mp hj
        rw [show n-2*(j+1)=n-1-2*(j+1)+1 by omega, Nat.choose_succ_succ']
        push_cast
        simp [add_comm]
  have hsum : F n = ∑ j ∈ range (n/4+1),
      ((Nat.choose (n-1-2*j) j : ℤ) +
        if j=0 then 0 else Nat.choose (n-1-2*j) (j-1)) :=
    sum_congr rfl hpoint
  rw [hsum, sum_add_distrib, sum_range_succ'
    (fun j : ℕ => ((if j=0 then 0 else Nat.choose (n-1-2*j) (j-1) : ℕ) : ℤ)) (n := n/4)]
  simp only [Nat.add_one_ne_zero, if_false, if_true, eq_self_iff_true, add_zero, Nat.add_sub_cancel, Nat.cast_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show n-1-2*(j+1)=n-3-2*j by omega]

theorem F_step (n : ℕ) (hn : 3 ≤ n) :
    F n = F (n-1) + F (n-3) + e n := by
  rw [F_pascal n hn]
  by_cases h0 : n%4=0
  · have h1 : (n-1)/4+1=n/4 := by omega
    have h3 : (n-3)/4+1=n/4 := by omega
    simp only [F, e, h0, if_true, h1, h3]
    rw [sum_range_succ, show n-1-2*(n/4)=2*(n/4)-1 by omega]
    ring
  · by_cases h3 : n%4=3
    · have h1 : (n-1)/4+1=n/4+1 := by omega
      have h2 : (n-3)/4+1=n/4+1 := by omega
      simp only [F, e, h0, h3, if_false, if_true, h1, h2]
      rw [sum_range_succ (fun j => (Nat.choose (n-3-2*j) j : ℤ)),
        show n-3-2*(n/4)=2*(n/4) by omega, c, Nat.centralBinom_eq_two_mul_choose]
      norm_num
      ring
    · have h1 : (n-1)/4+1=n/4+1 := by omega
      have h2 : (n-3)/4+1=n/4 := by omega
      simp [F,e,h0,h3,h1,h2]

theorem F_four (n : ℕ) (hn : 6 ≤ n) :
    F n - F (n-2) - 2*F (n-4) - F (n-6) = e n + e (n-1) + e (n-3) := by
  have h0 := F_step n (by omega)
  have h1 := F_step (n-1) (by omega)
  have h3 := F_step (n-3) (by omega)
  simp only [Nat.sub_sub] at h1 h3
  linarith

def B (n : ℕ) : ℤ := a n-a (n-1)-2*a (n-2)-a (n-3)

theorem drive (n : ℕ) (hn : 4 ≤ n) :
    B n = e (2*n)+2*e (2*n-1)+e (2*n-2)+e (2*n-3)+e (2*n-4) := by
  unfold B
  rw [a_form n (by omega), a_form (n-1) (by omega), a_form (n-2) (by omega), a_form (n-3) (by omega)]
  rw [show 2*(n-1)=2*n-2 by omega, show 2*(n-2)=2*n-4 by omega,
    show 2*(n-3)=2*n-6 by omega]
  have h0 := F_four (2*n) (by omega)
  have h1 := F_four (2*n-1) (by omega)
  simp only [Nat.sub_sub] at h1 ⊢
  linarith

theorem e0 (t : ℕ) : e (4*t) = (Nat.choose (2*t-1) t : ℤ) := by
  simp [e, show (4*t)%4=0 by omega, show (4*t)/4=t by omega]

theorem e1 (t : ℕ) : e (4*t+1) = 0 := by
  simp [e, show (4*t+1)%4=1 by omega]

theorem e2 (t : ℕ) : e (4*t+2) = 0 := by
  simp [e, show (4*t+2)%4=2 by omega]

theorem e3 (t : ℕ) : e (4*t+3) = -c t := by
  simp [e, show (4*t+3)%4=3 by omega, show (4*t+3)/4=t by omega]

theorem half (t : ℕ) (ht : 1 ≤ t) : 2*e (4*t) = c t := by
  rw [e0, c, Nat.centralBinom_eq_two_mul_choose]
  have hs := Nat.choose_symm_of_eq_add (show 2*t-1=(t-1)+t by omega)
  have h := Nat.choose_succ_succ' (2*t-1) (t-1)
  rw [show 2*t-1+1=2*t by omega, show t-1+1=t by omega] at h
  exact_mod_cast (show 2*(Nat.choose (2*t-1) t) = Nat.choose (2*t) t by omega)

theorem even_drive (t : ℕ) (ht : 2 ≤ t) : 2*B (2*t) = c t-3*c (t-1) := by
  have h := drive (2*t) (by omega)
  rw [show 2*(2*t)=4*t by omega, show 4*t-1=4*(t-1)+3 by omega,
    show 4*t-2=4*(t-1)+2 by omega, show 4*t-3=4*(t-1)+1 by omega,
    show 4*t-4=4*(t-1) by omega, e3, e2, e1] at h
  linarith [half t (by omega), half (t-1) (by omega)]

theorem odd_drive (t : ℕ) (ht : 2 ≤ t) : 2*B (2*t+1) = c t-2*c (t-1) := by
  have h := drive (2*t+1) (by omega)
  rw [show 2*(2*t+1)=4*t+2 by omega, show 4*t+2-1=4*t+1 by omega,
    show 4*t+2-2=4*t by omega, show 4*t+2-3=4*(t-1)+3 by omega,
    show 4*t+2-4=4*(t-1)+2 by omega, e2, e1, e3, e2] at h
  linarith [half t (by omega)]

theorem c_step (t : ℕ) (ht : 1 ≤ t) : (t:ℤ)*c t = (4*(t:ℤ)-2)*c (t-1) := by
  have h := Nat.succ_mul_centralBinom_succ (t-1)
  have hc : ((t-1:ℕ):ℤ) = (t:ℤ)-1 := Nat.cast_sub ht
  rw [show t-1+1=t by omega] at h
  have h' := congrArg (fun a : ℕ => (a:ℤ)) h
  push_cast at h'
  unfold c
  rw [hc] at h'
  linear_combination h'

theorem driven_recurrence (n : ℕ) (hn : 6 ≤ n) :
    (n:ℤ)*(n-5)*B n-2*(n-3)*B (n-1)-4*(n-3)*(n-4)*B (n-2) = 0 := by
  let t := n/2
  have ht : 3 ≤ t := by dsimp [t]; omega
  have h0 := c_step t (by omega)
  have h1 := c_step (t-1) (by omega)
  rw [Nat.cast_sub (by omega : 1≤t), show t-1-1=t-2 by omega] at h1
  by_cases he : n%2=0
  · have hn' : n=2*t := by dsimp [t]; omega
    have d0 := even_drive t (by omega)
    have d1 := odd_drive (t-1) (by omega)
    have d2 := even_drive (t-1) (by omega)
    rw [show 2*(t-1)+1=2*t-1 by omega, show t-1-1=t-2 by omega] at d1
    rw [show 2*(t-1)=2*t-2 by omega, show t-1-1=t-2 by omega] at d2
    rw [hn']
    push_cast
    apply (mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide))
    linear_combination (2*(2*(t:ℤ)-5))*h0 + 2*(11-6*(t:ℤ))*h1 +
      (2*(t:ℤ))*(2*(t:ℤ)-5)*d0 - 2*(2*(t:ℤ)-3)*d1 -
      4*(2*(t:ℤ)-3)*(2*(t:ℤ)-4)*d2
  · have hn' : n=2*t+1 := by dsimp [t]; omega
    have d0 := odd_drive t (by omega)
    have d1 := even_drive t (by omega)
    have d2 := odd_drive (t-1) (by omega)
    rw [show 2*(t-1)+1=2*t-1 by omega, show t-1-1=t-2 by omega] at d2
    rw [hn', show 2*t+1-1=2*t by omega, show 2*t+1-2=2*t-1 by omega]
    push_cast
    apply (mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide))
    linear_combination (2*(2*(t:ℤ)-5))*h0 - 8*((t:ℤ)-1)*h1 +
      (2*(t:ℤ)+1)*(2*(t:ℤ)-4)*d0 - 2*(2*(t:ℤ)-2)*d1 -
      4*(2*(t:ℤ)-2)*(2*(t:ℤ)-3)*d2

theorem identity (n : ℕ) (hn : 5 ≤ n) :
    (n:ℤ)*(n+6)*(n-5)*a n - (n+6)*(n^2-3*n-6)*a (n-1) -
      2*(n+6)*(3*n^2-20*n+27)*a (n-2) +
      (n+6)*(3*n^2-19*n+36)*a (n-3) +
      2*(4*n-15)*(n-3)*(n+6)*a (n-4) +
      4*(n-3)*(n-4)*(n+6)*a (n-5) = 0 := by
  by_cases h : n=5
  · subst n
    norm_num [a, sum_range_succ, Nat.choose]
  · have h' := driven_recurrence n (by omega)
    simp only [B, Nat.sub_sub] at h'
    linear_combination ((n:ℤ)+6)*h'

end LTS_A089941

open OMA.S_oeis_a089941 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089941.main := by
  exact LTS_A089941.identity
