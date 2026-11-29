import OMAStatements.S_mo_355411

open Finset ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_355411.main := by
  intro M p hp
  set P := OMA.S_mo_355411.primeProduct p
  have hP_def : P = ∏ q ∈ OMA.S_mo_355411.smallerPrimes p, q := rfl
  have hP_ne : P ≠ 0 := by
    rw [hP_def, Finset.prod_ne_zero_iff]
    intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero
  have hcount :
      OMA.S_mo_355411.count M p =
        ((Finset.Icc 1 (M / p)).filter fun y => Nat.Coprime y P).card := by
    rw [OMA.S_mo_355411.count]
    refine Finset.card_bij (fun x _ => x / p) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨hxM, hx0, hpx, hq_ndvd⟩
      have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
      rcases hpx with ⟨y, rfl⟩
      have hy_pos : 0 < y := by
        by_contra hy0
        simp only [not_lt, Nat.le_zero] at hy0
        subst hy0
        simp at hx_pos
      have hdiv : p * y / p = y := Nat.mul_div_cancel_left y hp.pos
      rw [hdiv]
      refine ⟨⟨hy_pos, (Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩, ?_⟩
      · rw [mul_comm]
        exact Nat.lt_succ_iff.mp hxM
      · rw [hP_def, Nat.coprime_prod_right_iff]
        intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hqp_lt : q < p := Finset.mem_range.mp hq'.1
        have hq_prime : q.Prime := hq'.2
        have hq_ndvd_y : ¬ q ∣ y := fun hqy => hq_ndvd q hq (dvd_mul_of_dvd_right hqy p)
        exact (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_y).symm
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter] at hx₁ hx₂
      rcases hx₁.2.2.1 with ⟨y₁, rfl⟩
      rcases hx₂.2.2.1 with ⟨y₂, rfl⟩
      rw [Nat.mul_div_cancel_left y₁ hp.pos, Nat.mul_div_cancel_left y₂ hp.pos] at heq
      rw [heq]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hy ⊢
      rcases hy with ⟨⟨hy1, hyM⟩, hcop⟩
      refine ⟨p * y, ⟨?_, ?_, dvd_mul_right p y, ?_⟩, Nat.mul_div_cancel_left y hp.pos⟩
      · exact Nat.lt_succ_of_le (le_trans (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hyM) le_rfl)
      · exact mul_ne_zero hp.ne_zero (Nat.ne_of_gt hy1)
      · intro q hq hqdvd
        have hq' := Finset.mem_filter.mp hq
        have hqp_lt : q < p := Finset.mem_range.mp hq'.1
        have hq_prime : q.Prime := hq'.2
        have hq_ndvd_p : ¬ q ∣ p := by
          intro hqp
          rcases (Nat.dvd_prime hp).mp hqp with rfl | rfl
          · exact hq_prime.ne_one rfl
          · exact lt_irrefl _ hqp_lt
        have hq_dvd_y : q ∣ y := (hq_prime.dvd_mul.mp hqdvd).resolve_left hq_ndvd_p
        have hq_dvd_P : q ∣ P := Finset.dvd_prod_of_mem _ hq
        have hcop_q : Nat.Coprime y q := hcop.coprime_dvd_right hq_dvd_P
        exact hq_prime.coprime_iff_not_dvd.mp hcop_q.symm hq_dvd_y
  rw [hcount, Finset.card_filter, Nat.cast_sum]
  have hsum1 :
      (∑ y ∈ Finset.Icc 1 (M / p), ((if Nat.Coprime y P then 1 else 0 : ℕ) : ℤ)) =
        ∑ y ∈ Finset.Icc 1 (M / p),
          ∑ d ∈ P.divisors, if d ∣ y then ArithmeticFunction.moebius d else 0 := by
    refine Finset.sum_congr rfl ?_
    intro y hy
    have hy0 : y ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hy).1
    have hg0 : Nat.gcd y P ≠ 0 := Nat.gcd_ne_zero_left hy0
    have h1 :
        ((if Nat.Coprime y P then 1 else 0 : ℕ) : ℤ) =
          (1 : ArithmeticFunction ℤ) (Nat.gcd y P) := by
      dsimp only [Nat.Coprime]
      rw [ArithmeticFunction.one_apply]
      split_ifs <;> simp
    rw [h1, ← ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.coe_mul_zeta_apply]
    have hdiv_eq : (Nat.gcd y P).divisors = P.divisors.filter (fun d => d ∣ y) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, hg0, hP_ne, ne_eq, not_false_eq_true,
        and_true, Nat.dvd_gcd_iff]
      tauto
    rw [hdiv_eq, Finset.sum_filter]
  rw [hsum1, Finset.sum_comm, OMA.S_mo_355411.closedForm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hd_dvd : d ∣ P := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 =>
    hP_ne (zero_dvd_iff.mp (hd0 ▸ hd_dvd))
  have hmul_sum :
      (∑ y ∈ Finset.Icc 1 (M / p), if d ∣ y then ArithmeticFunction.moebius d else 0) =
        ArithmeticFunction.moebius d *
          (((Finset.Icc 1 (M / p)).filter (fun y => d ∣ y)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hmul_sum]
  congr 2
  have hcard :
      ((Finset.Icc 1 (M / p)).filter (fun y => d ∣ y)).card = (M / p) / d := by
    trans (Finset.Icc 1 ((M / p) / d)).card
    · refine Finset.card_bij (fun y _ => y / d) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
        rcases hy with ⟨⟨hy1, hyM⟩, ⟨k, rfl⟩⟩
        have hk0 : k ≠ 0 := by
          intro hk
          subst hk
          simp at hy1
        rw [Nat.mul_div_cancel_left k hd_pos]
        refine ⟨Nat.pos_of_ne_zero hk0, (Nat.le_div_iff_mul_le hd_pos).mpr ?_⟩
        rw [mul_comm]
        exact hyM
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_filter] at hy₁ hy₂
        rcases hy₁.2 with ⟨k₁, rfl⟩
        rcases hy₂.2 with ⟨k₂, rfl⟩
        rw [Nat.mul_div_cancel_left k₁ hd_pos, Nat.mul_div_cancel_left k₂ hd_pos] at heq
        rw [heq]
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
        refine ⟨d * k, ⟨⟨Nat.mul_pos hd_pos hk.1, ?_⟩, dvd_mul_right d k⟩,
          Nat.mul_div_cancel_left k hd_pos⟩
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hk.2
    · simp [Nat.card_Icc]
  rw [hcard, Nat.div_div_eq_div_mul]
