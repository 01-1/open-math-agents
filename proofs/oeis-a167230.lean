import OMAStatements.S_oeis_a167230

namespace Sierpinski
open Finset OMA.S_oeis_a167230

private lemma parity (w r c : ℕ) (hr : r<2^w) (hc : c<2^w) :
    S w (bits w r) (bits w c)=((r.choose c % 2 : ℕ):ℝ) := by
  let digit (n i : ℕ) := n/2^i %2
  have bit (n i : ℕ) : digit n i=0 ∨ digit n i=1 := by
    dsimp [digit]; omega
  have H := Choose.choose_modEq_prod_range_choose_nat (p:=2) hr hc
  change r.choose c%2=(∏ i ∈ range w, (digit r i).choose (digit c i))%2 at H
  rw [H,←Fin.prod_univ_eq_prod_range]
  have I (i : Fin w) : (digit r i).choose (digit c i)=
      if bits w c i=true → bits w r i=true then 1 else 0 := by
    simp only [bits,decide_eq_true_eq]
    change (digit r i).choose (digit c i)=(if digit c i=1 → digit r i=1 then 1 else 0)
    rcases bit r i with h|h <;> rcases bit c i with j|j <;> simp [h,j]
  simp_rw [I]
  rw [Fintype.prod_ite_zero]
  simp only [S,contained,Finset.prod_const_one]
  split
  · rename_i hp
    norm_num
    exact if_pos hp
  · rename_i hp
    norm_num
    exact if_neg hp

private def cell (z : ℝ) (r c : Bool) : ℝ :=
  if c=true ∧ r=false then 0 else if r≠c then z else 1

private def K (w : ℕ) (z : ℝ) : Matrix (Bits w) (Bits w) ℝ := fun r c ↦ ∏ i, cell z (r i) (c i)

private lemma entry (w : ℕ) (z : ℝ) (r c : Bits w) :
    K w z r c=if contained r c then z^diff r c else 0 := by
  by_cases h : contained r c
  · rw [if_pos h]
    have B (i : Fin w) : cell z (r i) (c i)=if r i≠c i then z else 1 := by
      have hi := h i
      cases H : r i <;> cases J : c i <;> simp [cell,H,J] at *
    unfold K; simp only [B,Finset.prod_ite,Finset.prod_const,one_pow,mul_one,diff]
  · rw [if_neg h]; unfold contained at h; push Not at h
    obtain ⟨i,H,J⟩ := h
    apply Finset.prod_eq_zero (mem_univ i)
    simp [cell,H,Bool.eq_false_of_not_eq_true J]

private lemma K_zero (w : ℕ) : K w 0=1 := by
  ext r c
  rw [Matrix.one_apply]
  by_cases h : r=c
  · subst c; simp [K,cell]
  · rw [if_neg h]
    have H : ∃ i, r i≠c i := by simpa [funext_iff] using h
    obtain ⟨i,hi⟩ := H
    apply Finset.prod_eq_zero (mem_univ i)
    cases P : r i <;> cases Q : c i <;> simp [cell,P,Q] at *

/-- Callan's product law, checked one binary coordinate at a time. -/
private lemma K_mul (w : ℕ) (u v : ℝ) : K w u * K w v=K w (u+v) := by
  ext r c
  rw [Matrix.mul_apply]
  change (∑ x : Bits w, (∏ i, cell u (r i) (x i)) * ∏ i, cell v (x i) (c i))=_
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : Fin w) (x : Bool) ↦ cell u (r i) x * cell v x (c i))]
  apply Finset.prod_congr rfl
  intro i _
  cases P : r i <;> cases Q : c i <;> simp [cell]; ring

private lemma powers (w n : ℕ) : S w^n=K w n := by
  have h : S w=K w 1 := by ext r c; simp [entry,S]
  induction n with
  | zero => simp [K_zero]
  | succ n ih => rw [pow_succ,ih,h,K_mul,Nat.cast_succ]

private noncomputable def moment (d k : ℕ) : ℝ := (k:ℝ)^d/k.factorial

/-- Dobiński's formula, derived from the usual Bell recurrence. -/
private lemma dobinski (d : ℕ) : HasSum (moment d) (Real.exp 1*d.bell) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      change HasSum (fun k : ℕ ↦ (k:ℝ)^0/k.factorial) _
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
    | succ d =>
      have hj (i : ℕ) (hi : i∈range (d+1)) :
          HasSum (fun n ↦ (d.choose i:ℝ)*moment (d-i) n)
          ((d.choose i:ℝ)*(Real.exp 1*(d-i).bell)) :=
        (ih (d-i) (by omega)).mul_left _
      have hsum := hasSum_sum hj
      have shift (k : ℕ) : moment (d+1) (k+1)=
          ∑ i ∈ range (d+1), (d.choose i:ℝ)*moment (d-i) k := by
        simp only [moment,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
        have kp : (k:ℝ)+1 ≠ 0 := by positivity
        rw [mul_comm ((k:ℝ)+1) (k.factorial:ℝ),mul_div_mul_right _ _ kp]
        rw [add_comm (k:ℝ) 1,add_pow,Finset.sum_div]
        apply sum_congr rfl
        intro i _
        simp; ring
      have total : (∑ i ∈ range (d+1), (d.choose i:ℝ)*(Real.exp 1*(d-i).bell))=
          Real.exp 1*(d+1).bell := by
        rw [Nat.bell_succ,←Nat.range_succ_eq_Iic]
        push_cast; rw [Finset.mul_sum]; apply sum_congr rfl; intro i hi; ring
      rw [total] at hsum
      have H : HasSum (fun k ↦ moment (d+1) (k+1)) (Real.exp 1*(d+1).bell) := by simpa only [shift] using hsum
      simpa [moment] using (hasSum_nat_add_iff (f:=moment (d+1)) 1).mp H

theorem result : OMA.S_oeis_a167230.Statement := by
  refine ⟨parity,?_⟩
  intro w
  let A : Matrix (Bits w) (Bits w) ℝ := fun r c ↦ if contained r c then Real.exp 1*(diff r c).bell else 0
  have E : HasSum (fun n : ℕ ↦ ((n.factorial:ℝ)⁻¹) • (S w)^n) A := by
    apply (Pi.hasSum).2
    intro r
    apply (Pi.hasSum).2
    intro c
    by_cases h : contained r c
    · have D : HasSum (fun k : ℕ ↦ (k:ℝ)^diff r c/k.factorial) _ := dobinski (diff r c)
      simpa [A,powers,entry,h,div_eq_inv_mul,Matrix.smul_apply] using D
    · simp [A,powers,entry,h,Matrix.smul_apply,hasSum_zero]
  have he : NormedSpace.exp (S w)=A := by rw [NormedSpace.exp_eq_tsum ℝ]; exact E.tsum_eq
  intro r c
  rw [he]
  by_cases h : contained r c <;> simp [A,h,Real.exp_neg]

end Sierpinski

theorem OMA.solution : type_of% @OMA.S_oeis_a167230.main := Sierpinski.result
