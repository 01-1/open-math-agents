import OMAStatements.S_mo_323612
import Mathlib
open OMA.S_mo_323612
private theorem bound (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (h : Eigen (s:ℂ) z) : 0 ≤ z.re ∧ (0 < s → 0 < z.re) := by
 obtain ⟨a,b,c,d,e,f,hn,hd,he,hf,h1,h2,h3⟩ := h
 have D : d = a-z*a := by linear_combination -hd
 have E : e = -z*b := by linear_combination -he
 have F : f = c-z*c := by linear_combination -hf
 subst d; subst e; subst f
 let N := Complex.normSq a + Complex.normSq b + Complex.normSq c
 let P := Complex.normSq a + Complex.normSq c
 let K := 2*Complex.normSq (a-b) + 2*Complex.normSq (b-c) + s*N
 have n : 0 < N := by
  by_contra! hh
  have ha : Complex.normSq a = 0 := by dsimp [N] at hh; linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b, Complex.normSq_nonneg c]
  have hb : Complex.normSq b = 0 := by dsimp [N] at hh; linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b, Complex.normSq_nonneg c]
  have hc : Complex.normSq c = 0 := by dsimp [N] at hh; linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b, Complex.normSq_nonneg c]
  simp_all
 have p : 0 ≤ P := add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg c)
 have k : 0 ≤ K := by change 0 ≤ 2*_+2*_+s*N; linarith [mul_nonneg hs n.le, Complex.normSq_nonneg (a-b), Complex.normSq_nonneg (b-c)]
 have eqn : z^2*(N:ℂ)-z*(P:ℂ)+(K:ℂ)=0 := by
  dsimp [K,N,P]; push_cast; simp only [Complex.normSq_eq_conj_mul_self, map_sub]; linear_combination (starRingEnd ℂ a)*h1 + (starRingEnd ℂ b)*h2 + (starRingEnd ℂ c)*h3
 have R := congrArg Complex.re eqn
 have I := congrArg Complex.im eqn
 simp [pow_two, Complex.mul_re, Complex.mul_im] at R I
 by_cases hi : z.im = 0
 · rw [hi] at R; simp at R
   have q : 0 ≤ z.re := by by_contra! neg; nlinarith [mul_pos (mul_self_pos.mpr (ne_of_lt neg)) n, mul_nonpos_of_nonpos_of_nonneg neg.le p]
   refine ⟨q, fun pos => lt_of_le_of_ne q ?_⟩
   intro hz; rw [← hz] at R; dsimp [K] at R; nlinarith [mul_pos pos n, Complex.normSq_nonneg (a-b), Complex.normSq_nonneg (b-c)]
 · have fact : z.im * (2*z.re*N-P) = 0 := by linarith only [I]
   have hp := (mul_eq_zero.mp fact).resolve_left hi
   have pp : 0 < P := by
    by_contra! bad
    have ha : Complex.normSq a = 0 := by dsimp [P] at bad; linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg c]
    have hc : Complex.normSq c = 0 := by dsimp [P] at bad; linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg c]
    simp_all
   have q : 0 < z.re := by by_contra! bad; nlinarith [mul_nonpos_of_nonpos_of_nonneg bad n.le]
   exact ⟨q.le, fun _ => q⟩
theorem OMA.solution : type_of% @OMA.S_mo_323612.main := by
 refine ⟨⟨1,1,1,1,0,1,by norm_num⟩, ?_, ?_⟩
 · intro z h; apply (bound 0 (by norm_num) z (by simpa using h)).1
 · intro z h; apply (bound 1 (by norm_num) z (by simpa using h)).2 (by norm_num)
