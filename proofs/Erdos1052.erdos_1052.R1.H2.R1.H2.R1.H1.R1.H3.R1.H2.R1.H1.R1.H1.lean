import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1 (layer)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n x1 _2 S x3 x4 _5 _6 _7 _8 _9 x10 _11 _12 _13 _14 _15 _16 _17 _18 _19 _20 _21 _22 _23 _24 _25 _26 x27 _h1x hc
  exfalso
  have hn0 : n ≠ 0 := x1.2.ne'
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul x1
  have hp19 : Nat.Prime 19 := by norm_num
  have h19mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp19, x10, hn0⟩
  have h19notS : 19 ∉ S := fun h => by
    have hge := (x4 19 h).1
    norm_num at hge
  have h19nsq : ¬ 19 ^ 2 ∣ n := fun hsq => h19notS ((x3 19).mpr ⟨hp19, by decide, hsq⟩)
  have hf19_pos : 0 < n.factorization 19 := hp19.factorization_pos_of_dvd hn0 x10
  have hf19_lt : ¬ 2 ≤ n.factorization 19 := fun h2 =>
    h19nsq ((hp19.pow_dvd_iff_le_factorization hn0).mpr h2)
  have hf19 : n.factorization 19 = 1 := by
    clear * - hf19_pos hf19_lt
    omega
  have hp65 : Nat.Prime 65537 := ((x3 65537).mp x27).1
  have h65n : 65537 ∣ n := dvd_trans (dvd_pow_self 65537 two_ne_zero) ((x3 65537).mp x27).2.2
  have h65mem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp65, h65n, hn0⟩
  have hc2 : n.factorization 65537 % (2 * 2) = 2 := hc
  have h5_65 : 5 ∣ 1 + 65537 ^ n.factorization 65537 := by
    rw [add_comm]
    exact (by norm_num : 5 ∣ 65537 ^ 2 + 1).trans (layer (d := 2) hc2)
  have h5_19 : 5 ∣ 1 + 19 ^ n.factorization 19 := by rw [hf19]; decide
  have hsub : ({19, 65537} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h19mem
    · exact h65mem
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair (by decide : 19 ≠ 65537), hbal] at hpair
  have h25' : 5 * 5 ∣ 2 * n := (Nat.mul_dvd_mul h5_19 h5_65).trans hpair
  have h25 : 25 ∣ n :=
    Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 25 2)
      ((by norm_num : 25 ∣ 5 * 5).trans h25')
  have h5sq : 5 ^ 2 ∣ n := by norm_num; exact h25
  have h5S : 5 ∈ S := (x3 5).mpr ⟨by norm_num, by decide, h5sq⟩
  have h128 := (x4 5 h5S).1
  norm_num at h128
