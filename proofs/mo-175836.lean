import OMAStatements.S_mo_175836

namespace OMA.X_mo_175836

private theorem separation {x r : ℚ} {K : ℕ} (hx : x.den ≤ K) (hr : r.den ≤ K)
    (hne : r ≠ x) : 1 / (K : ℚ) ^ 2 ≤ |r - x| := by
  let d := r - x
  have hden : d.den ≤ K ^ 2 :=
    (Nat.le_of_dvd (Nat.mul_pos r.pos x.pos) (Rat.sub_den_dvd r x)).trans
      (by simpa [pow_two] using Nat.mul_le_mul hr hx)
  have hdenQ : (d.den : ℚ) ≤ (K : ℚ) ^ 2 := by exact_mod_cast hden
  have hp : (0 : ℚ) < d.den := by exact_mod_cast d.pos
  have hnum : d.num ≠ 0 := Rat.num_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hone : 1 ≤ |(d.num : ℚ)| := by
    have hint : (1 : ℤ) ≤ |d.num| := by
      by_cases h : 0 ≤ d.num
      · rw [abs_of_nonneg h]
        omega
      · rw [abs_of_neg (by omega)]
        omega
    exact_mod_cast hint
  change 1 / (K : ℚ) ^ 2 ≤ |d|
  calc
    _ ≤ 1 / (d.den : ℚ) := one_div_le_one_div_of_le hp hdenQ
    _ ≤ |(d.num : ℚ)| / (d.den : ℚ) := div_le_div_of_nonneg_right hone hp.le
    _ = |d| := by
      have heq := congrArg abs d.num_div_den
      rw [abs_div, abs_of_pos hp] at heq
      exact heq

theorem result : type_of% @OMA.S_mo_175836.main := by
  intro n q K m x hq hm _ ⟨N, hNpos, hNK, hN⟩ a ha
  dsimp only
  let Q := (q : ℚ) ^ m
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hKm : 2 * (K : ℚ) ^ 2 < Q := by
    change 2 * (K : ℚ) ^ 2 < (q : ℚ) ^ m
    exact_mod_cast hm
  have hKpos : (0 : ℚ) < K := by exact_mod_cast hNpos.trans_le hNK
  have hxden (i : Fin n) : (x i).den ≤ K := (Nat.le_of_dvd hNpos (hN i)).trans hNK
  refine ⟨?_, ?_⟩
  · intro i
    let b := (a i : ℚ) / Q
    have hfloor : (a i : ℚ) ≤ Q * x i := by
      rw [ha]
      exact Int.floor_le _
    have hfloor' : Q * x i < (a i : ℚ) + 1 := by
      rw [ha]
      exact Int.lt_floor_add_one _
    have hb : b ≤ x i := (div_le_iff₀ hQpos).2 (by simpa only [mul_comm] using hfloor)
    have hb' : x i < b + 1 / Q := by
      dsimp [b]
      rw [← add_div, lt_div_iff₀ hQpos]
      simpa only [mul_comm] using hfloor'
    refine ⟨?_, ?_⟩
    · have hden : (2 : ℚ) * ((x i).den : ℚ) ^ 2 < Q := by
        have hle : ((x i).den : ℚ) ≤ K := by exact_mod_cast hxden i
        have hpos : (0 : ℚ) < (x i).den := by exact_mod_cast (x i).pos
        exact lt_of_le_of_lt (by nlinarith) hKm
      have hclose : |b - x i| < 1 / (2 * ((x i).den : ℚ) ^ 2) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hb)]
        exact (by linarith : -(b - x i) < 1 / Q).trans
          (one_div_lt_one_div_of_lt (by positivity) hden)
      have hreal : |(b : ℝ) - (x i : ℝ)| < 1 / (2 * ((x i).den : ℝ) ^ 2) := by
        have hcast : ((|b - x i| : ℚ) : ℝ) < ((1 / (2 * ((x i).den : ℚ) ^ 2) : ℚ) : ℝ) :=
          Rat.cast_lt.mpr hclose
        simpa using hcast
      obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent hreal
      exact ⟨j, hj.symm⟩
    · intro r hr hrlo hrhi
      change b ≤ r at hrlo
      change r < b + 1 / Q at hrhi
      by_contra hne
      have hlo := separation (hxden i) hr hne
      have hhi : |r - x i| < 1 / Q := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hkq : (K : ℚ) ^ 2 < Q := by nlinarith
      exact (not_lt_of_ge hlo) (hhi.trans (one_div_lt_one_div_of_lt (by positivity) hkq))
  · have hlcm : (Finset.univ.lcm fun i => (x i).den) ∣ N :=
      Finset.lcm_dvd fun i _ => hN i
    exact ⟨Nat.pos_of_dvd_of_pos hlcm hNpos, (Nat.le_of_dvd hNpos hlcm).trans hNK,
      fun i => Finset.dvd_lcm (Finset.mem_univ i),
      fun _ h => Finset.lcm_dvd fun i _ => h i⟩

end OMA.X_mo_175836

theorem OMA.solution : type_of% @OMA.S_mo_175836.main := by
  exact OMA.X_mo_175836.result
