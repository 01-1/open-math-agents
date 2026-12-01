import OMAStatements.S_mo_454826
import Mathlib
open OMA.S_mo_454826 Filter Topology
private lemma sqr (x H : ℝ) (hx : 0 < x) : x^(2*H) = x^H*x^H := by rw [two_mul, Real.rpow_add hx]
private lemma far (H t e : ℝ) (ht : 0 < t) (hh : 0 < H) (hH : H < 1) (he : 0 < e) : ∀ᶠ s : ℝ in atTop, base H t s ≤ e*t^H*s^H := by
  have L : Tendsto (fun s : ℝ => t^(2*H)*s^(-H) + 2*t*s^(-(1-H))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := t^(2*H))).mul (tendsto_rpow_neg_atTop hh)).add ((tendsto_const_nhds (x := 2*t)).mul (tendsto_rpow_neg_atTop (by linarith : 0 < 1-H)))
  filter_upwards [L.eventually_lt_const (show 0 < e*t^H by positivity), eventually_gt_atTop t] with s hs hst
  have sp : 0 < s := ht.trans hst
  have a : 0 < 1-t/s := sub_pos.mpr ((div_lt_one sp).mpr hst)
  have b : 1-t/s ≤ 1 := by linarith [div_pos ht sp]
  have q := Real.rpow_le_rpow_of_exponent_ge a b (show 2*H ≤ (2:ℝ) by linarith)
  rw [Real.rpow_two] at q
  have dif : |t-s|^(2*H) = (1-t/s)^(2*H)*s^(2*H) := by rw [← Real.mul_rpow a.le sp.le, abs_of_neg (sub_neg.mpr hst)]; congr 1; field_simp; ring
  have low : (1-2*(t/s))*s^(2*H) ≤ |t-s|^(2*H) := by rw [dif]; apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith [sq_nonneg (t/s)]
  have eqn : s^(-(1-H))*s^H = s^(2*H)/s := by rw [← Real.rpow_add sp, show -(1-H)+H = 2*H-1 by ring, Real.rpow_sub sp, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_right hs.le (show 0 ≤ s^H by positivity)
  rw [add_mul, mul_assoc, mul_assoc (2*t), ← Real.rpow_add sp, neg_add_cancel, Real.rpow_zero, mul_one, eqn] at hmul
  unfold base
  have aux : 2*t*(s^(2*H)/s) = 2*(t/s)*s^(2*H) := by ring
  rw [aux] at hmul
  nlinarith [show 0 ≤ e*t^H*s^H by positivity]
private lemma pts (H e : ℝ) (hh : 0 < H) (hH : H < 1) (he : 0 < e) (n : ℕ) : ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ ∀ i j, i ≠ j → base H (t i) (t j) ≤ e*(t i)^H*(t j)^H := by
  induction n with
  | zero => exact ⟨fun _ => 1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    have A := (Filter.eventually_all.mpr (fun i => far H (t i) e (ht i) hh hH he)).and (eventually_gt_atTop (0:ℝ))
    obtain ⟨s,hs,hp⟩ := A.exists
    refine ⟨Fin.lastCases s t, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simpa using (by first | exact hp | exact ht j)
    · intro i j; refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc, ne_eq, Fin.castSucc_inj] <;> intro hn
      · exact False.elim (hn trivial)
      · simpa [base, abs_sub_comm s (t l), add_comm, mul_right_comm] using hs l
      · exact hs k
      · exact h k l hn

theorem OMA.solution : type_of% @OMA.S_mo_454826.main := by
  intro H D hh hH pd
  by_contra! hd
  let e := -D/2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  have hn' := (div_lt_iff₀ he).mp hn
  have hn0 : (0:ℝ) < n := lt_trans (by positivity : (0:ℝ) < 1/e) hn
  obtain ⟨t,ht,h⟩ := pts H e hh hH he n
  let c := fun i => ((t i)^H)⁻¹
  have P := pd n t c (fun i => (ht i).le)
  have B (i j : Fin n) : c i*c j*cov H D (t i) (t j) ≤ (if i=j then 1 else 0) - e := by
    have pi := Real.rpow_pos_of_pos (ht i) H
    have pj := Real.rpow_pos_of_pos (ht j) H
    rw [show c i*c j*cov H D (t i) (t j) = cov H D (t i) (t j) / ((t i)^H*(t j)^H) by simp [c,div_eq_mul_inv,mul_comm,mul_left_comm], div_le_iff₀ (mul_pos pi pj)]
    unfold cov
    by_cases hij : i=j
    · subst j; rw [if_pos rfl]; simp only [base, sub_self, abs_zero, Real.zero_rpow (show 2*H ≠ 0 by positivity), sub_zero, sqr _ _ (ht i)]; dsimp [e]; nlinarith [mul_neg_of_neg_of_pos hd (mul_pos pi pi)]
    · rw [if_neg hij]; have hij' := h i j hij; dsimp [e] at hij' ⊢; linarith
  have Q := P.trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => B i j)))
  simp [Finset.sum_sub_distrib] at Q
  nlinarith [mul_pos hn0 (sub_pos.mpr hn')]
