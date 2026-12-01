import OMAStatements.S_oeis_a122270
import Mathlib

open OMA.S_oeis_a122270

private lemma p_pow_dvd_pow_sub_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (a b : ℤ)
    (hab : (p : ℤ) ∣ a - b) : (p : ℤ) ^ (k + 1) ∣ a ^ (p ^ k) - b ^ (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simpa using hab
  | succ k ih =>
    set A : ℤ := a ^ (p ^ k)
    set B : ℤ := b ^ (p ^ k)
    have hpowA : a ^ (p ^ (k + 1)) = A ^ p := by rw [pow_succ, pow_mul]
    have hpowB : b ^ (p ^ (k + 1)) = B ^ p := by rw [pow_succ, pow_mul]
    rw [hpowA, hpowB]
    have hAB_p : (p : ℤ) ∣ A - B :=
      dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)) ih
    have hAB_mod : (A : ZMod p) = (B : ZMod p) := by
      have h0 : ((A - B : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hAB_p
      push_cast at h0
      exact sub_eq_zero.mp h0
    have hgeom : (A - B) * ∑ j ∈ Finset.range p, A ^ j * B ^ (p - 1 - j) = A ^ p - B ^ p := by
      rw [mul_comm]
      exact (Commute.all A B).geom_sum₂_mul p
    have hsum_dvd : (p : ℤ) ∣ ∑ j ∈ Finset.range p, A ^ j * B ^ (p - 1 - j) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hterm : ∀ j ∈ Finset.range p,
          (A : ZMod p) ^ j * (B : ZMod p) ^ (p - 1 - j) = (B : ZMod p) ^ (p - 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [hAB_mod, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt hj)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
    rw [← hgeom, pow_succ]
    exact mul_dvd_mul ih hsum_dvd

private lemma pow_sum_dvd {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k) :
    p ^ (k + 1) ∣ ∑ v ∈ Finset.Ico 1 p, v ^ (2 * p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  let N := p ^ (k + 1)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  let S : ZMod N := ∑ v ∈ Finset.Ico 1 p, (v : ZMod N) ^ (2 * p ^ k)
  change S = 0
  have hp_not_dvd_two : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let f : ℕ → ℕ := fun v => (2 * v) % p
  let inv2 : ℕ := (p + 1) / 2
  have hinv2_mul : 2 * inv2 ≡ 1 [MOD p] := by
    have h2 : 2 * inv2 = p + 1 := by
      obtain ⟨t, ht⟩ := hp_odd
      omega
    rw [Nat.ModEq, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmul : (2 : ZMod p) * (inv2 : ZMod p) = 1 := by
    have : ((2 * inv2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hinv2_mul
    simpa [Nat.cast_ofNat] using this
  let g : ℕ → ℕ := fun w => (inv2 * w) % p
  have hf_mem : ∀ v ∈ Finset.Ico 1 p, f v ∈ Finset.Ico 1 p := by
    intro v hv
    rw [Finset.mem_Ico] at hv ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra hlt
    have hzero : (2 * v) % p = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hdvd : p ∣ 2 * v := Nat.dvd_of_mod_eq_zero hzero
    rcases hp.dvd_mul.mp hdvd with h2 | hv_dvd
    · exact hp_not_dvd_two h2
    · exact absurd (Nat.le_of_dvd hv.1 hv_dvd) (by omega)
  have hg_mem : ∀ w ∈ Finset.Ico 1 p, g w ∈ Finset.Ico 1 p := by
    intro w hw
    rw [Finset.mem_Ico] at hw ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra hlt
    have hzero : (inv2 * w) % p = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hmod : (inv2 : ZMod p) * (w : ZMod p) = 0 := by
      have h' : ((inv2 * w : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hzero)
      simpa using h'
    have hw0 : (w : ZMod p) = 0 := by
      calc (w : ZMod p) = 1 * (w : ZMod p) := (one_mul _).symm
        _ = ((2 : ZMod p) * (inv2 : ZMod p)) * (w : ZMod p) := by rw [hmul]
        _ = (2 : ZMod p) * ((inv2 : ZMod p) * (w : ZMod p)) := by ring
        _ = 0 := by rw [hmod, mul_zero]
    rw [ZMod.natCast_eq_zero_iff] at hw0
    exact absurd (Nat.le_of_dvd hw.1 hw0) (by omega)
  have hleft : ∀ v ∈ Finset.Ico 1 p, g (f v) = v := by
    intro v hv
    rw [Finset.mem_Ico] at hv
    have hmod : ((g (f v) : ℕ) : ZMod p) = (v : ZMod p) := by
      calc ((g (f v) : ℕ) : ZMod p)
          = (inv2 : ZMod p) * ((2 * v : ℕ) : ZMod p) := by
              simp [g, f, ZMod.natCast_mod]
        _ = ((2 : ZMod p) * (inv2 : ZMod p)) * (v : ZMod p) := by push_cast; ring
        _ = (v : ZMod p) := by rw [hmul, one_mul]
    rw [ZMod.natCast_eq_natCast_iff] at hmod
    have hgf_lt : g (f v) < p := (Finset.mem_Ico.mp (hg_mem _ (hf_mem v (Finset.mem_Ico.mpr hv)))).2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hgf_lt, Nat.mod_eq_of_lt hv.2] at hmod
  have hright : ∀ w ∈ Finset.Ico 1 p, f (g w) = w := by
    intro w hw
    rw [Finset.mem_Ico] at hw
    have hmod : ((f (g w) : ℕ) : ZMod p) = (w : ZMod p) := by
      calc ((f (g w) : ℕ) : ZMod p)
          = (2 : ZMod p) * ((inv2 * w : ℕ) : ZMod p) := by
              simp [f, g, ZMod.natCast_mod, Nat.cast_ofNat]
        _ = ((2 : ZMod p) * (inv2 : ZMod p)) * (w : ZMod p) := by push_cast; ring
        _ = (w : ZMod p) := by rw [hmul, one_mul]
    rw [ZMod.natCast_eq_natCast_iff] at hmod
    have hfg_lt : f (g w) < p := (Finset.mem_Ico.mp (hf_mem _ (hg_mem w (Finset.mem_Ico.mpr hw)))).2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hfg_lt, Nat.mod_eq_of_lt hw.2] at hmod
  have hS_bij : (∑ v ∈ Finset.Ico 1 p, ((f v : ℕ) : ZMod N) ^ (2 * p ^ k)) = S := by
    refine Finset.sum_bij' (fun v _ => f v) (fun w _ => g w) hf_mem hg_mem hleft hright ?_
    intro _ _; rfl
  have hS_eq : S = (2 : ZMod N) ^ (2 * p ^ k) * S := by
    calc S = ∑ v ∈ Finset.Ico 1 p, ((f v : ℕ) : ZMod N) ^ (2 * p ^ k) := hS_bij.symm
      _ = ∑ v ∈ Finset.Ico 1 p, ((2 * v : ℕ) : ZMod N) ^ (2 * p ^ k) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have hdvd_p : (p : ℤ) ∣ ((f v : ℤ) - (2 * v : ℤ)) := by
            have hdiv : (p : ℤ) * ((2 * v / p : ℕ) : ℤ) + (f v : ℤ) = (2 * v : ℤ) := by
              exact_mod_cast Nat.div_add_mod (2 * v) p
            exact ⟨-((2 * v / p : ℕ) : ℤ), by linarith⟩
          have hdvd_N : (N : ℤ) ∣ (f v : ℤ) ^ (p ^ k) - (2 * v : ℤ) ^ (p ^ k) := by
            simpa [N] using p_pow_dvd_pow_sub_pow hp k (f v) (2 * v) hdvd_p
          have hpow_pk : ((f v : ℕ) : ZMod N) ^ (p ^ k) = ((2 * v : ℕ) : ZMod N) ^ (p ^ k) := by
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_N
            push_cast at h0
            have h1 := sub_eq_zero.mp h0
            simpa using h1
          rw [mul_comm 2 (p ^ k), pow_mul, pow_mul, hpow_pk]
      _ = (2 : ZMod N) ^ (2 * p ^ k) * S := by
          simp_rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← Finset.mul_sum, S]
  have h1_le : 1 ≤ 2 ^ (2 * p ^ k) := Nat.one_le_pow _ _ (by decide)
  have hmul_zero : ((2 ^ (2 * p ^ k) - 1 : ℕ) : ZMod N) * S = 0 := by
    have hcast : ((2 ^ (2 * p ^ k) - 1 : ℕ) : ZMod N) = (2 : ZMod N) ^ (2 * p ^ k) - 1 := by
      rw [Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, sub_mul, one_mul, ← hS_eq, sub_self]
  have h2_pow_mod : ∀ m : ℕ, (2 : ZMod p) ^ (p ^ m) = 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, pow_mul, ihm, ZMod.pow_card]
  have hnot_dvd : ¬ p ∣ (2 ^ (2 * p ^ k) - 1) := by
    intro hdvd
    have h0 : ((2 ^ (2 * p ^ k) - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      mul_comm 2 (p ^ k), pow_mul, h2_pow_mod k] at h0
    norm_num at h0
    have h3_dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd (by decide) h3_dvd) (by omega)
  have hcop : Nat.Coprime (2 ^ (2 * p ^ k) - 1) N :=
    ((hp.coprime_iff_not_dvd.mpr hnot_dvd).symm).pow_right (k + 1)
  let u := ZMod.unitOfCoprime (2 ^ (2 * p ^ k) - 1) hcop
  have hu : (u : ZMod N) * S = 0 := by simpa [u] using hmul_zero
  exact u.isUnit.mul_right_eq_zero.mp hu

private abbrev pInt (p : ℕ) (x : ℚ) [Fact p.Prime] : Prop := Rat.padicValuation p x ≤ 1

private lemma pInt_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pInt p x) (hy : pInt p y) : pInt p (x * y) :=
  ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

private lemma pInt_pow_div {p M N : ℕ} [Fact p.Prime] (hM : M ≠ 0)
    (hv : M.factorization p ≤ N) : pInt p ((p : ℚ) ^ N / M) := by
  set e := M.factorization p
  set M' := M / p ^ e
  have hM'_cop : M'.Coprime p := (Nat.coprime_ordCompl Fact.out hM).symm
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  have hdecomp : p ^ e * M' = M := Nat.ordProj_mul_ordCompl_eq_self M p
  have hM_eq : (M : ℚ) = ↑(p ^ e) * ↑M' := by rw [← hdecomp]; simp
  have hrw : (p : ℚ) ^ N / M = (p : ℚ) ^ (N - e) / M' := by
    rw [hM_eq, Nat.cast_pow, div_mul_eq_div_div]
    congr 1
    rw [div_eq_iff (pow_ne_zero e hp_ne), ← pow_add, Nat.sub_add_cancel hv]
  have hM'_eq : ((p : ℚ) ^ (N - e) / (M' : ℚ)) = Rat.divInt (p ^ (N - e) : ℤ) (M' : ℤ) := by
    norm_cast
    simp
  rw [hrw]
  exact Rat.padicValuation_le_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).1
    (hM'_cop.coprime_dvd_left (by
      rw [hM'_eq]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _))).symm)

private lemma pInt_prime_mul_bernoulli {p m : ℕ} [Fact p.Prime] :
    pInt p ((p : ℚ) * bernoulli (2 * m)) := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  let S := (Finset.range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
  have hbern : (p : ℚ) * bernoulli (2 * m) = (p : ℚ) * (z : ℚ) - ∑ q ∈ S, (p : ℚ) / q := by
    have hz' : bernoulli (2 * m) + ∑ q ∈ S, (1 : ℚ) / q = (z : ℚ) := hz.symm
    calc (p : ℚ) * bernoulli (2 * m)
        = (p : ℚ) * ((z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q) := by
            rw [← hz']
            ring
      _ = (p : ℚ) * (z : ℚ) - ∑ q ∈ S, (p : ℚ) / q := by
          rw [mul_sub, Finset.mul_sum]
          refine congrArg (_ - ·) (Finset.sum_congr rfl fun q _ => by ring)
  rw [hbern]
  apply (Rat.padicValuation p).map_sub_le
  · exact_mod_cast Int.padicValuation_le_one p ((p : ℤ) * z)
  · refine (Rat.padicValuation p).map_sum_le fun q hq => ?_
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2.1
    by_cases hqp : q = p
    · subst hqp
      have hp_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
      rw [div_self hp_ne]
      exact_mod_cast Int.padicValuation_le_one q 1
    · have hfac : q.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          (fun h => hqp ((Nat.Prime.dvd_iff_eq hq_prime (Fact.out : p.Prime).ne_one).mp h))
      simpa using pInt_pow_div (p := p) (M := q) (N := 1) hq_prime.ne_zero (by omega)

private lemma factorization_mul_pow_le {p d : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : 2 ≤ d) :
    ((d + 1) * p ^ (d.factorization p)).factorization p ≤ d - 1 := by
  have hp5 : 5 ≤ p := by
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  have hfive : ∀ x : ℕ, x + 1 ≤ 5 ^ x := by
    intro x
    induction x with
    | zero => decide
    | succ x ih => rw [pow_succ]; omega
  have hfive_pos : ∀ x : ℕ, 1 ≤ x → x + 2 ≤ 5 ^ x := by
    intro x hx
    induction x with
    | zero => omega
    | succ x ih =>
      rcases x with _ | x
      · decide
      · have := ih (by omega)
        rw [pow_succ]; omega
  have ha_le : d.factorization p ≤ d - 1 := by
    by_cases ha : d.factorization p = 0
    · omega
    · have hpow : p ^ (d.factorization p) ≤ d := Nat.ordProj_le p (by omega)
      have h5 : 5 ^ (d.factorization p) ≤ p ^ (d.factorization p) :=
        Nat.pow_le_pow_left hp5 _
      have := hfive (d.factorization p)
      omega
  have hb_le : (d + 1).factorization p ≤ d - 1 := by
    by_cases hb : (d + 1).factorization p = 0
    · omega
    · have hpow : p ^ ((d + 1).factorization p) ≤ d + 1 := Nat.ordProj_le p (by omega)
      have h5 : 5 ^ ((d + 1).factorization p) ≤ p ^ ((d + 1).factorization p) :=
        Nat.pow_le_pow_left hp5 _
      have := hfive_pos ((d + 1).factorization p) (Nat.pos_of_ne_zero hb)
      omega
  have hor : d.factorization p = 0 ∨ (d + 1).factorization p = 0 := by
    by_contra h
    push Not at h
    have hd1 : p ∣ d := Nat.dvd_of_factorization_pos h.1
    have hd2 : p ∣ d + 1 := Nat.dvd_of_factorization_pos h.2
    have h1 : p ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    exact hp.not_dvd_one h1
  rw [Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero), Finsupp.coe_add, Pi.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same]
  omega

private lemma pInt_div_pow_main {p k : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hk : 0 < k) :
    pInt p (bernoulli (2 * p ^ k) / (p : ℚ) ^ k) := by
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set N := 2 * p ^ k
  have h5_le_pk : 5 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp5 k
  have hk5 : 5 ≤ 5 ^ k := Nat.le_self_pow hk.ne' 5
  have hN_ge : 10 ≤ N := by omega
  have hpow_ge : k + 2 ≤ N := by
    have h5k : k + 2 ≤ 2 * 5 ^ k := by
      clear hp hp3 hk hp_ne N hN_ge hp5 h5_le_pk hk5
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    omega
  obtain ⟨S, hS_eq⟩ : ∃ S : ℤ, (∑ v ∈ Finset.Ico 1 p, (v : ℚ) ^ N) = (p : ℚ) ^ (k + 1) * S := by
    obtain ⟨m, hm⟩ := pow_sum_dvd hp hp3 hk
    refine ⟨m, ?_⟩
    exact_mod_cast hm
  have hsum_eq : (∑ v ∈ Finset.range p, (v : ℚ) ^ N) = ∑ v ∈ Finset.Ico 1 p, (v : ℚ) ^ N := by
    rw [Finset.sum_range_eq_add_Ico _ hp.pos, Nat.cast_zero, zero_pow (by omega), zero_add]
  have hfaul := sum_range_pow p N
  rw [hsum_eq, hS_eq, Finset.sum_range_succ, Nat.choose_succ_self_right,
    show N + 1 - N = 1 by omega, pow_one] at hfaul
  have hdecomp : bernoulli N / (p : ℚ) ^ k =
      (S : ℚ) - ∑ i ∈ Finset.range N,
        (bernoulli i * ((N + 1).choose i : ℚ) * (p : ℚ) ^ (N + 1 - i) / ((N : ℚ) + 1)) /
          (p : ℚ) ^ (k + 1) := by
    have hp_pow_ne : (p : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hp_ne
    have hN1_ne : ((N : ℚ) + 1) ≠ 0 := by positivity
    have halg : (p : ℚ) ^ (k + 1) * S =
        (∑ i ∈ Finset.range N, bernoulli i * ↑((N + 1).choose i) * (p : ℚ) ^ (N + 1 - i) / ((N : ℚ) + 1)) +
          (p : ℚ) * bernoulli N := by
      rw [hfaul]
      congr 1
      push_cast
      field_simp [hN1_ne]
    rw [eq_sub_iff_add_eq, add_comm, ← Finset.sum_div]
    have hterm_eq :
        (∑ i ∈ Finset.range N, bernoulli i * ↑((N + 1).choose i) * (p : ℚ) ^ (N + 1 - i) / ((N : ℚ) + 1)) /
          (p : ℚ) ^ (k + 1) + bernoulli N / (p : ℚ) ^ k =
        ((∑ i ∈ Finset.range N, bernoulli i * ↑((N + 1).choose i) * (p : ℚ) ^ (N + 1 - i) / ((N : ℚ) + 1)) +
          (p : ℚ) * bernoulli N) / (p : ℚ) ^ (k + 1) := by
      rw [pow_succ]
      field_simp [hp_ne, pow_ne_zero k hp_ne]
    rw [hterm_eq, ← halg, mul_div_cancel_left₀ _ hp_pow_ne]
  rw [hdecomp]
  apply (Rat.padicValuation p).map_sub_le
  · exact Int.padicValuation_le_one p S
  · refine (Rat.padicValuation p).map_sum_le fun i hi => ?_
    rw [Finset.mem_range] at hi
    rcases i with _ | _ | i
    · simp only [bernoulli_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
      have hterm0 : ((p : ℚ) ^ (N + 1) / ((N : ℚ) + 1)) / (p : ℚ) ^ (k + 1) =
          (p : ℚ) ^ (N - k) / ((N + 1 : ℕ) : ℚ) := by
        push_cast
        rw [div_div, mul_comm ((N : ℚ) + 1), ← div_div]
        congr 1
        rw [div_eq_iff (pow_ne_zero (k + 1) hp_ne), ← pow_add, show N - k + (k + 1) = N + 1 by omega]
      rw [hterm0]
      have hnot : ¬ p ∣ (N + 1) := by
        intro hdvd
        have hpN : p ∣ N := dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') 2
        have h1 : p ∣ 1 := (Nat.dvd_add_right hpN).mp hdvd
        exact hp.not_dvd_one h1
      exact pInt_pow_div (by omega) (by rw [Nat.factorization_eq_zero_of_not_dvd hnot]; omega)
    · rw [zero_add, Nat.choose_one_right, bernoulli_one]
      have hterm1 : ((-1 / 2 : ℚ) * ((N + 1 : ℕ) : ℚ) * (p : ℚ) ^ (N + 1 - 1) / ((N : ℚ) + 1)) /
          (p : ℚ) ^ (k + 1) = - ((p : ℚ) ^ (N - 1 - k) / 2) := by
        have hN1 : ((N : ℚ) + 1) ≠ 0 := by positivity
        have hpow : (p : ℚ) ^ (N + 1 - 1) / (p : ℚ) ^ (k + 1) = (p : ℚ) ^ (N - 1 - k) := by
          rw [div_eq_iff (pow_ne_zero (k + 1) hp_ne), ← pow_add,
            show N - 1 - k + (k + 1) = N + 1 - 1 by omega]
        rw [← hpow]
        push_cast
        field_simp [hN1, pow_ne_zero (k + 1) hp_ne]
      rw [hterm1, Valuation.map_neg]
      have hnot2 : ¬ p ∣ 2 := fun h => absurd (Nat.le_of_dvd (by decide) h) (by omega)
      exact_mod_cast pInt_pow_div (p := p) (M := 2) (N := N - 1 - k) (by decide)
        (by rw [Nat.factorization_eq_zero_of_not_dvd hnot2]; omega)
    · rcases Nat.even_or_odd (i + 2) with ⟨m, hm⟩ | hodd
      · set j := i + 2
        have hj_lt : j < N := hi
        have hj_eq : j = 2 * m := by omega
        set d := N - j
        have hd_ge : 2 ≤ d := by omega
        have hchoose_rw : ((N + 1).choose j : ℚ) / ((N : ℚ) + 1) =
            (N.choose j : ℚ) / ((d : ℚ) + 1) := by
          have hd1 : ((d : ℚ) + 1) ≠ 0 := by positivity
          have hN1 : ((N : ℚ) + 1) ≠ 0 := by positivity
          rw [div_eq_div_iff hN1 hd1]
          have hnat := Nat.choose_mul_succ_eq N j
          have hd_eq : N + 1 - j = d + 1 := by omega
          rw [hd_eq] at hnat
          exact_mod_cast hnat.symm
        set a := d.factorization p
        have hpk_dvd_dC : p ^ k ∣ d * N.choose j := by
          have hsymm : N.choose j = N.choose d := (Nat.choose_symm hj_lt.le).symm
          have hbin : N * (N - 1).choose (d - 1) = N.choose d * d := by
            have := Nat.add_one_mul_choose_eq (N - 1) (d - 1)
            rwa [show N - 1 + 1 = N by omega, show d - 1 + 1 = d by omega] at this
          rw [hsymm, mul_comm d (N.choose d), ← hbin]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) 2) _
        have hpk_dvd_paC : p ^ k ∣ p ^ a * N.choose j := by
          have hd_decomp : p ^ a * (d / p ^ a) = d := Nat.ordProj_mul_ordCompl_eq_self d p
          have hcop : Nat.Coprime (p ^ k) (d / p ^ a) :=
            (Nat.coprime_ordCompl hp (by omega : d ≠ 0)).pow_left k
          have hdvd' : p ^ k ∣ (p ^ a * N.choose j) * (d / p ^ a) := by
            calc p ^ k ∣ d * N.choose j := hpk_dvd_dC
              _ = (p ^ a * (d / p ^ a)) * N.choose j := by rw [hd_decomp]
              _ = (p ^ a * N.choose j) * (d / p ^ a) := by ring
          exact hcop.dvd_of_dvd_mul_right hdvd'
        obtain ⟨q_int, hq_int⟩ := hpk_dvd_paC
        have hterm_eq :
            (bernoulli j * ↑((N + 1).choose j) * (p : ℚ) ^ (N + 1 - j) / ((N : ℚ) + 1)) /
              (p : ℚ) ^ (k + 1) =
            ((p : ℚ) * bernoulli (2 * m)) *
              ((q_int : ℚ) * ((p : ℚ) ^ (d - 1) / (((d + 1) * p ^ a : ℕ) : ℚ))) := by
          have hpow1 : (p : ℚ) ^ (N + 1 - j) = (p : ℚ) * (p : ℚ) * (p : ℚ) ^ (d - 1) := by
            have hexp : N + 1 - j = 1 + 1 + (d - 1) := by omega
            rw [hexp, pow_add, pow_add, pow_one, mul_assoc]
          have hchoose_mul :
              bernoulli j * ↑((N + 1).choose j) * (p : ℚ) ^ (N + 1 - j) / ((N : ℚ) + 1) =
              bernoulli j * (↑((N + 1).choose j) / ((N : ℚ) + 1)) * (p : ℚ) ^ (N + 1 - j) := by ring
          rw [hchoose_mul, hchoose_rw, hpow1]
          have hq_rat : (p : ℚ) ^ a * (N.choose j : ℚ) = (p : ℚ) ^ k * (q_int : ℚ) := by
            exact_mod_cast hq_int
          have hpa_ne : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a hp_ne
          have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
          have hpk_ne : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hp_ne
          push_cast
          calc (bernoulli j * (↑(N.choose j) / (↑d + 1)) * (↑p * ↑p * ↑p ^ (d - 1))) / ↑p ^ (k + 1)
              = (↑p * bernoulli j) *
                  ((↑p ^ a * ↑(N.choose j)) * ↑p ^ (d - 1) / ((↑d + 1) * ↑p ^ a * ↑p ^ k)) := by
                    rw [pow_succ]
                    field_simp [hp_ne, hpa_ne, hd1_ne, hpk_ne]
            _ = (↑p * bernoulli j) * ((↑p ^ k * ↑q_int) * ↑p ^ (d - 1) / ((↑d + 1) * ↑p ^ a * ↑p ^ k)) := by
                    rw [hq_rat]
            _ = (↑p * bernoulli (2 * m)) * (↑q_int * (↑p ^ (d - 1) / ((↑d + 1) * ↑p ^ a))) := by
                    rw [hj_eq]
                    field_simp [hpa_ne, hd1_ne, hpk_ne]
        rw [hterm_eq]
        refine pInt_mul pInt_prime_mul_bernoulli ?_
        refine pInt_mul (Int.padicValuation_le_one p q_int) ?_
        exact pInt_pow_div (mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero))
          (factorization_mul_pow_le hp hp3 hd_ge)
      · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
        simp

theorem OMA.solution : type_of% @OMA.S_oeis_a122270.main := by
  intro p k hreg hp3 hk
  have hp : p.Prime := hreg.1
  have : Fact p.Prime := ⟨hp⟩
  set x := bernoulli (2 * p ^ k)
  set y := x / (p : ℚ) ^ k
  have hy : ¬ p ∣ y.den := Rat.padicValuation_le_one_iff.mp (pInt_div_pow_main hp3 hk)
  have hxy : (x.num : ℤ) * (y.den : ℤ) = (p : ℤ) ^ k * y.num * (x.den : ℤ) := by
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have hrel : x = (p : ℚ) ^ k * y := by
      dsimp [y]
      rw [mul_div_cancel₀ _ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))]
    rw [hx_eq, hy_eq] at hrel
    have hx_den : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy_den : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hq : (x.num : ℚ) * (y.den : ℚ) = (p : ℚ) ^ k * (y.num : ℚ) * (x.den : ℚ) := by
      rw [div_eq_iff hx_den] at hrel
      calc (x.num : ℚ) * (y.den : ℚ)
          = ((p : ℚ) ^ k * ((y.num : ℚ) / (y.den : ℚ)) * (x.den : ℚ)) * (y.den : ℚ) := by rw [hrel]
        _ = (p : ℚ) ^ k * (y.num : ℚ) * (x.den : ℚ) := by field_simp [hy_den]
    exact_mod_cast hq
  have hcop : IsCoprime ((p : ℤ) ^ k) (y.den : ℤ) := by
    have hnat : Nat.Coprime (p ^ k) y.den := (hp.coprime_iff_not_dvd.mpr hy).pow_left k
    exact_mod_cast hnat.isCoprime
  have hdvd : (p : ℤ) ^ k ∣ (x.num : ℤ) * (y.den : ℤ) := ⟨y.num * (x.den : ℤ), by rw [hxy]; ring⟩
  exact hcop.dvd_of_dvd_mul_right hdvd
