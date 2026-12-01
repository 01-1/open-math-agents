import OMAStatements.S_mo_344252

open OMA.S_mo_344252

private lemma reduce_surjective (m : ℕ+) : Function.Surjective (reduce m) := by
  intro C
  let a₀ : ℤ := (C.1 0 0).val
  let b₀ : ℤ := (C.1 0 1).val
  let c₀ : ℤ := (C.1 1 0).val
  let d₀ : ℤ := (C.1 1 1).val
  have hdetC : C.1 0 0 * C.1 1 1 - C.1 0 1 * C.1 1 0 = 1 := by
    have := C.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hdet0 : ((a₀ * d₀ - b₀ * c₀ : ℤ) : ZMod (m : ℕ)) = 1 := by
    simpa [a₀, b₀, c₀, d₀] using hdetC
  have hcop_cdm : Nat.Coprime (Nat.gcd c₀.natAbs d₀.natAbs) (m : ℕ) := by
    refine Nat.coprime_of_dvd fun p hp hpgcd hpm => ?_
    have hpc : (p : ℤ) ∣ c₀ :=
      Int.natCast_dvd.mpr (dvd_trans hpgcd (Nat.gcd_dvd_left _ _))
    have hpd : (p : ℤ) ∣ d₀ :=
      Int.natCast_dvd.mpr (dvd_trans hpgcd (Nat.gcd_dvd_right _ _))
    have hpmz : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
    have hdiv1 : (p : ℤ) ∣ a₀ * d₀ - b₀ * c₀ - 1 := by
      have : ((a₀ * d₀ - b₀ * c₀ - 1 : ℤ) : ZMod (m : ℕ)) = 0 := by
        rw [Int.cast_sub, Int.cast_one, hdet0, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (a₀ * d₀ - b₀ * c₀ - 1) m).mp this with ⟨t, ht⟩
      exact dvd_trans hpmz ⟨t, ht⟩
    have hdiv_comb : (p : ℤ) ∣ a₀ * d₀ - b₀ * c₀ :=
      dvd_sub (dvd_mul_of_dvd_right hpd a₀) (dvd_mul_of_dvd_right hpc b₀)
    have hp1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hdiv_comb hdiv1
      simpa using this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
  obtain ⟨c₁, d₁, hc₁, hd₁, hcop_cd⟩ :
      ∃ c₁ d₁ : ℤ, ((c₁ : ZMod (m : ℕ)) = C.1 1 0) ∧ ((d₁ : ZMod (m : ℕ)) = C.1 1 1) ∧
        IsCoprime c₁ d₁ := by
    by_cases hd_zero : d₀ = 0
    · refine ⟨c₀, (m : ℤ), by simp [c₀], ?_, ?_⟩
      · have hdz : (C.1 1 1).val = 0 := by
          have : ((C.1 1 1).val : ℤ) = 0 := hd_zero
          omega
        calc
          ((m : ℤ) : ZMod (m : ℕ)) = 0 := by simp
          _ = ((C.1 1 1).val : ZMod (m : ℕ)) := by simp [hdz]
          _ = C.1 1 1 := ZMod.natCast_zmod_val _
      · rw [Int.isCoprime_iff_nat_coprime]
        simpa [hd_zero] using hcop_cdm
    · let P : ℕ := ∏ p ∈ d₀.natAbs.primeFactors.filter (fun p => ¬ p ∣ (m : ℕ) ∧ ¬ p ∣ c₀.natAbs), p
      let c₁ : ℤ := c₀ + (P : ℤ) * (m : ℤ)
      refine ⟨c₁, d₀, ?_, by simp [d₀], ?_⟩
      · simp [c₁, c₀]
      · rw [Int.isCoprime_iff_nat_coprime]
        refine Nat.coprime_of_dvd fun p hp hpc₁ hpd₀ => ?_
        have hpc₁z : (p : ℤ) ∣ c₁ := Int.natCast_dvd.mpr hpc₁
        have hpd₀_mem : p ∈ d₀.natAbs.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hpd₀, Int.natAbs_ne_zero.mpr hd_zero⟩
        by_cases hpm : p ∣ (m : ℕ)
        · have hpmz : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
          have hpc₀z : (p : ℤ) ∣ c₀ := by
            have := dvd_sub hpc₁z (dvd_mul_of_dvd_right hpmz (P : ℤ))
            simpa [c₁] using this
          have hpgcd : p ∣ Nat.gcd c₀.natAbs d₀.natAbs :=
            Nat.dvd_gcd (Int.natCast_dvd.mp hpc₀z) hpd₀
          have hg := Nat.dvd_gcd hpgcd hpm
          rw [hcop_cdm.gcd_eq_one] at hg
          exact hp.not_dvd_one hg
        · by_cases hpc₀ : p ∣ c₀.natAbs
          · have hpc₀z : (p : ℤ) ∣ c₀ := Int.natCast_dvd.mpr hpc₀
            have hpPm : (p : ℤ) ∣ (P : ℤ) * (m : ℤ) := by
              have := dvd_sub hpc₁z hpc₀z
              simpa [c₁] using this
            have hpPm' : p ∣ P * (m : ℕ) := by exact_mod_cast hpPm
            rcases hp.dvd_mul.mp hpPm' with hpP | hpm'
            · have hp_mem : ∃ q ∈ d₀.natAbs.primeFactors.filter
                  (fun p => ¬ p ∣ (m : ℕ) ∧ ¬ p ∣ c₀.natAbs), p ∣ q :=
                Prime.exists_mem_finset_dvd hp.prime hpP
              rcases hp_mem with ⟨q, hq, hpq⟩
              rw [Finset.mem_filter] at hq
              have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq.1).1
              have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
              subst heq
              exact hq.2.2 hpc₀
            · exact hpm hpm'
          · have hp_mem : p ∈ d₀.natAbs.primeFactors.filter
                (fun p => ¬ p ∣ (m : ℕ) ∧ ¬ p ∣ c₀.natAbs) :=
              Finset.mem_filter.mpr ⟨hpd₀_mem, hpm, hpc₀⟩
            have hpP : (p : ℤ) ∣ (P : ℤ) :=
              Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hp_mem)
            have hpc₀z : (p : ℤ) ∣ c₀ := by
              have := dvd_sub hpc₁z (dvd_mul_of_dvd_left hpP (m : ℤ))
              simpa [c₁] using this
            exact hpc₀ (Int.natCast_dvd.mp hpc₀z)
  have hdet1 : ((a₀ * d₁ - b₀ * c₁ : ℤ) : ZMod (m : ℕ)) = 1 := by
    push_cast [hc₁, hd₁]
    simpa [a₀, b₀] using hdetC
  have hdvd : (m : ℤ) ∣ a₀ * d₁ - b₀ * c₁ - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ((a₀ * d₁ - b₀ * c₁ - 1 : ℤ) : ZMod (m : ℕ)) = 0 := by
      rw [Int.cast_sub, Int.cast_one, hdet1, sub_self]
    exact this
  rcases hdvd with ⟨r, hr⟩
  rcases hcop_cd with ⟨v', u, hvu⟩
  let a₁ : ℤ := a₀ - (m : ℤ) * (r * u)
  let b₁ : ℤ := b₀ + (m : ℤ) * (r * v')
  have hdet_mat : a₁ * d₁ - b₁ * c₁ = 1 := by
    have h1 : a₀ * d₁ - b₀ * c₁ = 1 + (m : ℤ) * r := by linarith
    have h2 : u * d₁ + v' * c₁ = 1 := by linarith
    calc
      a₁ * d₁ - b₁ * c₁
        = (a₀ * d₁ - b₀ * c₁) - (m : ℤ) * r * (u * d₁ + v' * c₁) := by
            simp only [a₁, b₁]; ring
      _ = (1 + (m : ℤ) * r) - (m : ℤ) * r * 1 := by rw [h1, h2]
      _ = 1 := by ring
  let A : SL ℤ := ⟨!![a₁, b₁; c₁, d₁], by rw [Matrix.det_fin_two]; exact hdet_mat⟩
  refine ⟨A, ?_⟩
  ext i j
  change ((A.1 i j : ℤ) : ZMod (m : ℕ)) = C.1 i j
  fin_cases i <;> fin_cases j
  · simp [A, a₁, a₀]
  · simp [A, b₁, b₀]
  · simp [A, hc₁]
  · simp [A, hd₁]

theorem OMA.solution : type_of% @OMA.S_mo_344252.main := by
  refine iff_of_true ?_ reduce_surjective
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro B
  rw [mem_closure_iff]
  intro U hU hBU
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rw [isOpen_pi_iff] at hV
  rcases hV B.1 hBU with ⟨S, t, ht, hSV⟩
  let M : ℕ+ := ∏ n ∈ S, n
  obtain ⟨A, hA⟩ := reduce_surjective M (B.1 M)
  refine ⟨embed A, hSV ?_, ⟨A, rfl⟩⟩
  intro n hn
  have hdiv : (n : ℕ) ∣ (M : ℕ) := by
    have : n ∣ M := Finset.dvd_prod_of_mem _ hn
    exact PNat.dvd_iff.mp this
  have hcomp : (embed A).1 n = B.1 n := by
    ext i j
    have h1 := (embed A).2 n M hdiv i j
    have h2 := B.2 n M hdiv i j
    rw [← h1, ← h2]
    congr 1
    exact congrArg (fun X => X.1 i j) hA
  rw [hcomp]
  exact (ht n hn).2
