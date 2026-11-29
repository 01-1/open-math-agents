import FormalConjectures.ErdosProblems.«929»

open Filter Erdos929 in
theorem OMA.solution : type_of% @Erdos929.erdos_929.variants.trivial_upper := fun k => by
  classical
  apply S_le
  set d := (k + 1).factorial
  set P := AllHaveSmallPrimeFactor (k + 1) k
  have hd : 0 < d := Nat.factorial_pos _
  have hP (n) : P (d + n) = P n := propext <| forall₂_congr fun i _ => exists_congr fun p =>
    and_congr_right fun hp => and_congr_right fun h => by
      rw [add_assoc, Nat.dvd_add_right (Nat.dvd_factorial hp.pos h)]
  have hc (q r) : Nat.count P (d * q + r) = q * Nat.count P d + Nat.count P r := by
    induction q with
    | zero => simp
    | succ q ih => rw [show d * (q + 1) + r = d + (d * q + r) by ring, Nat.count_add]; simp [hP, ih]; ring
  have h0 : 0 < Nat.count P d := Nat.pos_of_ne_zero <| Nat.count_ne_iff_exists.2 ⟨1 % d,
    Nat.mod_lt _ hd, fun i hi => by
      have := Finset.mem_Icc.1 hi
      rw [Nat.mod_eq_of_lt (Nat.one_lt_factorial.2 (by omega))]
      exact ⟨_, Nat.minFac_prime (by omega), (Nat.minFac_le (by omega)).trans (by omega),
        Nat.minFac_dvd _⟩⟩
  refine ⟨Nat.count P d / d, by positivity, ?_⟩
  have hn (b) : ({n | P n} ∩ Set.Iio b).ncard = Nat.count P b := by
    rw [show {n | P n} ∩ Set.Iio b = ↑((Finset.range b).filter P) by ext; simp [and_comm],
      Set.ncard_coe_finset, Nat.count_eq_card_filter_range]
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, hn, Set.univ_inter]
  refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero_norm' ?_
    (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  filter_upwards [eventually_gt_atTop 0] with b hb
  have h1 := hc (b / d) (b % d)
  rw [Nat.div_add_mod] at h1
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 : (Nat.count P (b % d) : ℝ) ≤ d := by exact_mod_cast (Nat.count_le _).trans (Nat.mod_lt b hd).le
  have h3 : ((b % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt b hd).le
  have h4 : (Nat.count P d : ℝ) ≤ d := by exact_mod_cast Nat.count_le _
  have h5 : (b : ℝ) = d * (b / d : ℕ) + (b % d : ℕ) := by exact_mod_cast (Nat.div_add_mod b d).symm
  have e : (Nat.count P b : ℝ) / b - Nat.count P d / d =
      (Nat.count P (b % d) * d - (b % d : ℕ) * Nat.count P d) / (d * b) := by
    rw [h1]; push_cast; field_simp; rw [h5]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, Set.ncard_Iio_nat, e, abs_div, abs_of_pos
    (mul_pos (by positivity) hb), show (d : ℝ) / b = d * d / (d * b) by field_simp]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (mul_pos (by positivity) hb).le <;>
    nlinarith [(by positivity : (0 : ℝ) ≤ Nat.count P (b % d)),
    (by positivity : (0 : ℝ) ≤ (b % d : ℕ)), (by positivity : (0 : ℝ) ≤ Nat.count P d)]
