import OMAStatements.S_mo_199456
import Mathlib
open OMA.S_mo_199456
private lemma calcD {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) : partials l (fun z => (l.map z).prod) = fun _ => 1 := by
  induction l with
  | nil => simp [partials]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [partials, ← ih hl]
    congr 1
    funext z
    have h (t : ℂ) : l.map (Function.update z i t) = l.map z := by
      apply List.map_congr_left
      intro j hj
      exact Function.update_of_ne (a := j) (a' := i) (fun e : j = i => hi (e ▸ hj)) _ _
    simp only [List.map_cons, List.prod_cons, Function.update_self, h]
    simpa using ((hasDerivAt_id (z i)).mul_const ((l.map z).prod)).deriv
private lemma ana {n : ℕ} (l : List (Fin n)) (z : V n) : AnalyticAt ℂ (fun x : V n => (l.map x).prod) z := by
  induction l with
  | nil => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : V n => (1:ℂ)) z)
  | cons i l ih => exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt z).mul ih
theorem OMA.solution : type_of% @OMA.S_mo_199456.main := by
  intro n hn C hC hall
  classical
  let l := List.finRange n
  have hl : l.Nodup := List.nodup_finRange n
  let f : V n → ℂ := fun z => (l.map z).prod
  have hf : AnalyticOnNhd ℂ f (ball n) := fun z _ => ana l z
  have h := hall f hf l
  have hc (i : Fin n) : l.count i = 1 := List.count_eq_one_of_mem hl (List.mem_finRange i)
  simp [f, calcD l hl, hc, l] at h
  let r := Real.sqrt n
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs : sSup (norm ∘ f '' ball n) ≤ (1/r)^n := by
    apply csSup_le
    · exact ⟨_, 0, by simp [ball], rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    change ∑ i, ‖z i‖ ^ 2 ≤ 1 at hz
    have ham := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin n)) (fun _ => 1) (fun i => ‖z i‖ ^ 2) (by intros; norm_num) (by simp; positivity) (by intros; positivity)
    simp at ham
    have hprod := pow_le_pow_left₀ (by positivity) ham n
    rw [← Real.rpow_mul_natCast (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one] at hprod
    have hsq : r^2 = n := Real.sq_sqrt (by positivity)
    have hb : ((∑ i, ‖z i‖ ^ 2) / n)^n ≤ ((1/r)^n)^2 := by
      rw [pow_right_comm (1/r), div_pow 1 r 2, one_pow, hsq]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz (by positivity)) _
    have he : ‖f z‖ = ∏ i, ‖z i‖ := by simp [f,l,List.prod_ofFn, ← List.ofFn_eq_map, norm_prod]
    change ‖f z‖ ≤ _
    rw [he]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    simpa only [Finset.prod_pow] using hprod.trans hb
  by_contra! hlt
  have hsmall : (C*(1/r))^n < 1 := pow_lt_one₀ (by positivity) (by rw [mul_one_div, div_lt_one hr]; exact hlt) (by omega)
  rw [mul_pow] at hsmall
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left hs (by positivity)))) hsmall
