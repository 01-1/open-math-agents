import OMAStatements.S_mo_429976
import Mathlib
open Filter Topology OMA.S_mo_429976
namespace Slow
noncomputable section
private def b (n : ℕ) : ℝ := if n=0 then 1 else -(n:ℝ)^2/(4*(n:ℝ)^2-1)
private def r (n : ℕ) : ℝ := ((n:ℝ)+1)/(2*n+1)
private abbrev q := cont b 1 1
private abbrev p := cont b 1 (1+b 0)
private lemma step (n : ℕ) : b (n+1) = r n * (r (n+1)-1) := by
  simp [b,r]; field_simp; ring_nf; field_simp; ring
private lemma rp (n : ℕ) : 0 < r n := by unfold r; positivity
private lemma qr (n : ℕ) : q (n+1) = r n * q n := by
  induction n with
  | zero => norm_num [q,cont,r]
  | succ n ih => change q (n+1) + b (n+1)*q n = _; rw [step,ih]; ring
private lemma qp (n : ℕ) : 0 < q n := by
  induction n with
  | zero => norm_num [q,cont]
  | succ n ih => rw [qr]; exact mul_pos (rp _) ih
private def v (n : ℕ) := p n / q n
private lemma pv (n : ℕ) : p n = v n * q n := by simp [v,ne_of_gt (qp _)]
private lemma diff (n : ℕ) : v (n+1) - v n = 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [v,p,q,cont,b]
  | succ n ih =>
    have h : p (n+2) = p (n+1) + b (n+1)*p n := rfl
    rw [pv (n+2), pv (n+1), pv n,qr (n+1),qr n,step] at h
    have h' : r (n+1) * (v (n+2) - v (n+1)) = (1-r (n+1))*(v (n+1)-v n) := by
      apply mul_right_cancel₀ (ne_of_gt (mul_pos (rp n) (qp n)))
      linear_combination h
    rw [ih] at h'
    have he : r (n+1) * (1/(((n+1:ℕ):ℝ)+1)) = (1-r (n+1))*(1/((n:ℝ)+1)) := by
      simp only [r,Nat.cast_succ]; field_simp <;> ring
    exact mul_left_cancel₀ (ne_of_gt (rp _)) (h'.trans he.symm)
end
end Slow
open Slow
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429976.main) := by
  intro H
  have hn : Nice b := by
    refine ⟨fun x => -x/(16*(4-x^2)), ?_, ?_⟩
    · fun_prop (disch := norm_num)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h : -1+(n:ℝ)^2*4 ≠ 0 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
      simp [b,show n ≠ 0 by omega]; field_simp; ring_nf; field_simp [h]; ring
  have hb (n : ℕ) : b n ≠ 0 := by
    cases n with
    | zero => norm_num [b]
    | succ n =>
      simp only [b,Nat.succ_ne_zero,if_false,Nat.cast_succ]
      apply div_ne_zero (neg_ne_zero.mpr (by positivity))
      apply ne_of_gt
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]
  obtain ⟨S,c,hc,hs,-⟩ := H b hn hb (fun n => ne_of_gt (qp n))
  change Tendsto v atTop (𝓝 S) at hs
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hs (1/8) (by norm_num)
  have bound (k : ℕ) (hk : k ≤ N+1) : (k:ℝ)/(2*(N:ℝ)+2) ≤ v (N+k) - v N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := ih (by omega)
      have hd := diff (N+k)
      have hx : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
      have he : 1/(2*(N:ℝ)+2) ≤ 1/((N:ℝ)+k+1) := by gcongr <;> linarith
      simp only [Nat.cast_add] at hd
      rw [Nat.cast_succ,add_div,Nat.add_succ]; linarith
  have hh := bound (N+1) le_rfl
  have eq : ((N+1:ℕ):ℝ)/(2*(N:ℝ)+2) = 1/2 := by push_cast; field_simp
  rw [eq] at hh
  have h1 := hN N le_rfl
  have h2 := hN (N+(N+1)) (by omega)
  rw [Real.dist_eq,abs_lt] at h1 h2
  linarith
