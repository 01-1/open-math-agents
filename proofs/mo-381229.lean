import OMAStatements.S_mo_381229
import Mathlib

namespace OMA.S_mo_381229
private def p (k : ℕ) : ℕ := 2^k
private theorem pinj : Function.Injective p := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
private noncomputable def vals (a : ℂ) (n : ℕ) : ℂ := by
  classical
  exact if h : ∃ k, p k = n then a ^ h.choose else 0
private theorem atPower (a : ℂ) (k : ℕ) : vals a (p k) = a^k := by
  have h : ∃ j, p j = p k := ⟨k,rfl⟩
  unfold vals
  rw [dif_pos h, pinj h.choose_spec]
private noncomputable def geom (a : ℂ) : ArithmeticFunction ℂ :=
  ⟨vals a, by simp [vals,p]⟩
private theorem twice (a : ℂ) (n : ℕ) : vals a (2*n) = a * vals a n := by
  by_cases h : ∃ k, p k = n
  · obtain ⟨k,rfl⟩ := h
    rw [show 2*p k = p (k+1) by simp [p,pow_succ,Nat.mul_comm], atPower, atPower, pow_succ, mul_comm]
  · have hh : ¬ ∃ k, p k = 2*n := by
      rintro ⟨_|k,hk⟩
      · simp [p] at hk; omega
      · apply h; refine ⟨k,?_⟩
        simp [p,pow_succ] at hk ⊢; omega
    simp [vals,h,hh]
private theorem convolution (a : ℂ) : twoTerm a * geom a = 1 := by
  ext n
  by_cases hz : n = 0
  · subst n; simp
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
  classical
  let s := n.divisorsAntidiagonal
  have key (d : ℕ) (hd : 0 < d) :
      (∑ x ∈ s, if x.1 = d then vals a x.2 else 0) = if d ∣ n then vals a (n/d) else 0 := by
    by_cases h : d ∣ n
    · rw [if_pos h, Finset.sum_eq_single (d,n/d)]
      · simp
      · intro x hx hne
        apply if_neg; intro he; apply hne; apply Prod.ext he
        have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
        rw [he] at hm
        exact Nat.eq_div_of_mul_eq_left hd.ne' (by simpa [Nat.mul_comm] using hm)
      · intro hab; exact (hab (Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' h,hz⟩)).elim
    · rw [if_neg h]; apply Finset.sum_eq_zero; intro x hx
      apply if_neg; rintro he; apply h; exact ⟨x.2, by rw [← he, (Nat.mem_divisorsAntidiagonal.mp hx).1]⟩
  change (∑ x ∈ s, (if x.1 = 1 then 1 else if x.1 = 2 then -a else 0) * vals a x.2) = _
  have split (x : ℕ × ℕ) : (if x.1 = 1 then 1 else if x.1 = 2 then -a else 0) * vals a x.2 = (if x.1 = 1 then vals a x.2 else 0) - a * (if x.1 = 2 then vals a x.2 else 0) := by split_ifs <;> simp_all
  simp_rw [split]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, key 1 (by decide), key 2 (by decide)]
  simp only [one_dvd, if_true, Nat.div_one]
  by_cases h : 2 ∣ n
  · have hn : n ≠ 1 := by rintro rfl; norm_num at h
    rw [if_pos h, if_neg hn, ← Nat.mul_div_cancel' h, twice]; simp
  · rw [if_neg h]; simp only [mul_zero,sub_zero]
    by_cases h1 : n = 1
    · subst n; exact (atPower a 0).trans (by simp)
    · rw [if_neg h1]; unfold vals; apply dif_neg; rintro ⟨_|k,rfl⟩
      · exact h1 rfl
      · exact h ⟨p k, by simp [p,pow_succ,Nat.mul_comm]⟩
private theorem family (a : ℂ) : Summable (fun n => ‖twoTerm a n‖) ∧
      ∃ g : ArithmeticFunction ℂ, twoTerm a * g = 1 ∧
        (Summable (fun n => ‖g n‖) ↔ ‖a‖ < 1) := by
  classical
  constructor
  · apply summable_of_ne_finset_zero (s := {1,2})
    intro n hn; simp at hn; simp [twoTerm, hn.1, hn.2]
  · refine ⟨geom a, convolution a, ?_⟩
    change Summable (fun n => ‖vals a n‖) ↔ _
    rw [← Function.Injective.summable_iff pinj]
    · simp only [Function.comp_def, atPower, norm_pow]; exact summable_geometric_iff_norm_lt_one.trans (by simp)
    · intro n hn; change ¬ ∃ k, p k = n at hn; simp [vals,hn]
end OMA.S_mo_381229

theorem OMA.solution : type_of% @OMA.S_mo_381229.main := by
  refine ⟨?_, OMA.S_mo_381229.family⟩
  obtain ⟨hs,g,hg,hi⟩ := OMA.S_mo_381229.family 1
  exact ⟨_, g, hg, hs, fun h => by simpa using hi.mp h⟩
