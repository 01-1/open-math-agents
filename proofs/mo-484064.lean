import OMAStatements.S_mo_484064

namespace OMA.X_mo_484064

private theorem prime_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdiv : q ∣ 2 ^ p - 1) : p ≤ q := by
  let : Fact q.Prime := ⟨hq⟩
  have hcast : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  have hpow : (2 : ZMod q) ^ p = 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have hne : (2 : ZMod q) ≠ 0 := by
    intro h
    simp [h, hp.ne_zero] at hpow
  have hnotone : (2 : ZMod q) ≠ 1 := by
    intro h
    have hone : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero hone
  have horder : orderOf (2 : ZMod q) = p :=
    ((Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (mt orderOf_eq_one_iff.mp hnotone)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hne
  rw [horder] at hdvd
  have hq2 := hq.two_le
  exact (Nat.le_of_dvd (by omega : 0 < q - 1) hdvd).trans (Nat.sub_le _ _)

private theorem pow_le_prod (p : ℕ) (l : List ℕ) (h : ∀ q ∈ l, p ≤ q) :
    p ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h q (by simp)) (ih fun r hr => h r (by simp [hr]))

theorem result (p : ℕ) (hp : p.Prime) :
    ((ArithmeticFunction.cardFactors (2 ^ p - 1) : ℕ) : ℝ) ≤ (p : ℝ) / Real.log p := by
  have hp2 := hp.two_le
  have hpow : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by decide) hp.ne_zero
  let l := (2 ^ p - 1 : ℕ).primeFactorsList
  have hprod : p ^ l.length ≤ 2 ^ p := by
    calc
      _ ≤ l.prod := pow_le_prod p l fun q hq =>
        prime_bound hp (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
      _ = 2 ^ p - 1 := Nat.prod_primeFactorsList (by omega)
      _ ≤ _ := Nat.sub_le _ _
  have hreal : (p : ℝ) ^ l.length ≤ (2 : ℝ) ^ p := by exact_mod_cast hprod
  have hlog := Real.log_le_log (by positivity : 0 < (p : ℝ) ^ l.length) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  rw [ArithmeticFunction.cardFactors_apply]
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast hp.one_lt))).2
  exact hlog.trans (by nlinarith)

end OMA.X_mo_484064

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  exact OMA.X_mo_484064.result
