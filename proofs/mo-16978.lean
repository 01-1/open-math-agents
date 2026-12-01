import OMAStatements.S_mo_16978
import Mathlib

namespace OMA.P_mo_16978

open scoped BigOperators
open OMA.S_mo_16978

private lemma dvd_pow_sub_pow_step {p s : ℕ} {a b : ℤ} (hs : 1 ≤ s)
    (h : (p : ℤ) ^ s ∣ a - b) : (p : ℤ) ^ (s + 1) ∣ a ^ p - b ^ p := by
  obtain ⟨u, hu⟩ := h
  have ha : a = (p : ℤ) ^ s * u + b := by linarith
  rw [ha, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi => ?_
  rcases i with _ | i
  · simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
    refine ⟨u * b ^ (p - 1), ?_⟩
    rw [pow_succ]
    ring
  · have hle : s + 1 ≤ s * (i + 2) := by nlinarith
    have hdvd : (p : ℤ) ^ (s + 1) ∣ ((p : ℤ) ^ s * u) ^ (i + 2) := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hle) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _

private lemma dvd_pow_prime_pow_sub {p : ℕ} {a b : ℤ} (r : ℕ)
    (h : (p : ℤ) ∣ a - b) : (p : ℤ) ^ (r + 1) ∣ a ^ (p ^ r) - b ^ (p ^ r) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have hexp : p ^ (r + 1) = p ^ r * p := pow_succ p r
    rw [hexp, pow_mul, pow_mul]
    exact dvd_pow_sub_pow_step (Nat.succ_pos r) ih

private lemma prime_dvd_pow_sub_self {p : ℕ} (hp : p.Prime) (x : ℤ) :
    (p : ℤ) ∣ x ^ p - x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

private lemma prime_dvd_pow_prime_pow_sub_self {p : ℕ} (hp : p.Prime) (x : ℤ) (r : ℕ) :
    (p : ℤ) ∣ x ^ (p ^ r) - x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ih ⊢
    push_cast at ih ⊢
    rw [pow_succ, pow_mul, ZMod.pow_card]
    exact ih

private lemma totient_prime_pow_cast {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((p ^ (j + 1)).totient : ℤ) = (p : ℤ) ^ (j + 1) - (p : ℤ) ^ j := by
  rw [Nat.totient_prime_pow hp (Nat.succ_pos j)]
  have hp1 : 1 ≤ p := hp.one_lt.le
  simp only [Nat.succ_sub_one]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one, pow_succ]
  ring

private lemma telescope_prime_pow_sum {p : ℕ} (hp : p.Prime) (y : ℕ → ℤ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * y j ^ (p ^ (k - j))) =
      (p : ℤ) ^ k * y k +
        ∑ j ∈ Finset.range k,
          (p : ℤ) ^ j * (y j ^ (p ^ (k - j)) - y (j + 1) ^ (p ^ (k - 1 - j))) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.totient_one, Nat.cast_one, one_mul, Nat.sub_zero]
  have hterm :
      (∑ j ∈ Finset.range k, ((p ^ (j + 1)).totient : ℤ) * y (j + 1) ^ (p ^ (k - (j + 1)))) =
        (∑ j ∈ Finset.range k, (p : ℤ) ^ (j + 1) * y (j + 1) ^ (p ^ (k - (j + 1)))) -
          ∑ j ∈ Finset.range k, (p : ℤ) ^ j * y (j + 1) ^ (p ^ (k - 1 - j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [totient_prime_pow_cast hp j, sub_mul]
    have hsub : k - (j + 1) = k - 1 - j := by omega
    rw [hsub]
  rw [hterm]
  have hfull :
      (∑ j ∈ Finset.range k, (p : ℤ) ^ (j + 1) * y (j + 1) ^ (p ^ (k - (j + 1)))) +
          y 0 ^ (p ^ k) =
        (∑ j ∈ Finset.range k, (p : ℤ) ^ j * y j ^ (p ^ (k - j))) + (p : ℤ) ^ k * y k := by
    have h1 :
        (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j * y j ^ (p ^ (k - j))) =
          (∑ j ∈ Finset.range k, (p : ℤ) ^ (j + 1) * y (j + 1) ^ (p ^ (k - (j + 1)))) +
            y 0 ^ (p ^ k) := by
      rw [Finset.sum_range_succ']
      simp
    have h2 :
        (∑ j ∈ Finset.range (k + 1), (p : ℤ) ^ j * y j ^ (p ^ (k - j))) =
          (∑ j ∈ Finset.range k, (p : ℤ) ^ j * y j ^ (p ^ (k - j))) + (p : ℤ) ^ k * y k := by
      rw [Finset.sum_range_succ]
      simp
    linarith
  have hsub2 :
      (∑ j ∈ Finset.range k, (p : ℤ) ^ j * (y j ^ (p ^ (k - j)) - y (j + 1) ^ (p ^ (k - 1 - j)))) =
        (∑ j ∈ Finset.range k, (p : ℤ) ^ j * y j ^ (p ^ (k - j))) -
          ∑ j ∈ Finset.range k, (p : ℤ) ^ j * y (j + 1) ^ (p ^ (k - 1 - j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => mul_sub _ _ _
  linarith

private lemma prime_pow_dvd_inner_of_congr {p : ℕ} (hp : p.Prime) (y : ℕ → ℤ) (k : ℕ)
    (h : ∀ j < k, (p : ℤ) ∣ y (j + 1) - y j) :
    (p : ℤ) ^ k ∣ ∑ j ∈ Finset.range (k + 1), ((p ^ j).totient : ℤ) * y j ^ (p ^ (k - j)) := by
  rw [telescope_prime_pow_sum hp y k]
  refine dvd_add (dvd_mul_right _ _) ?_
  refine Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hcong : (p : ℤ) ∣ y j ^ p - y (j + 1) := by
    have h1 := prime_dvd_pow_sub_self hp (y j)
    have h2 := h j hj
    have hsub := dvd_sub h1 h2
    have heq : (y j ^ p - y j) - (y (j + 1) - y j) = y j ^ p - y (j + 1) := by ring
    rwa [heq] at hsub
  have hlte := dvd_pow_prime_pow_sub (k - 1 - j) hcong
  have hexp : k - j = (k - 1 - j) + 1 := by omega
  have hpow : (y j ^ p) ^ (p ^ (k - 1 - j)) = y j ^ (p ^ (k - j)) := by
    rw [← pow_mul, ← pow_succ', ← hexp]
  rw [hpow, ← hexp] at hlte
  have hmul := mul_dvd_mul_left ((p : ℤ) ^ j) hlte
  have hsum_exp : j + (k - j) = k := by omega
  rw [← pow_add, hsum_exp] at hmul
  exact hmul

private lemma burnsideSum_prime_pow_mul (b : ℕ → ℤ) {p k m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hpm : ¬ p ∣ m) :
    (∑ d ∈ (p ^ k * m).divisors, (d.totient : ℤ) * b d ^ (p ^ k * m / d)) =
      ∑ e ∈ m.divisors, (e.totient : ℤ) *
        ∑ j ∈ Finset.range (k + 1),
          ((p ^ j).totient : ℤ) * (b (p ^ j * e) ^ (m / e)) ^ (p ^ (k - j)) := by
  have hne : p ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero k hp.ne_zero) (Nat.ne_of_gt hm)
  have hcop_all : ∀ j e, e ∣ m → Nat.Coprime (p ^ j) e := by
    intro j e he
    have hpe : ¬ p ∣ e := fun h => hpm (dvd_trans h he)
    exact (hp.coprime_iff_not_dvd.mpr hpe).pow_left j
  have hprod :
      (∑ e ∈ m.divisors, (e.totient : ℤ) *
          ∑ j ∈ Finset.range (k + 1),
            ((p ^ j).totient : ℤ) * (b (p ^ j * e) ^ (m / e)) ^ (p ^ (k - j))) =
        ∑ x ∈ m.divisors ×ˢ Finset.range (k + 1),
          ((p ^ x.2 * x.1).totient : ℤ) * b (p ^ x.2 * x.1) ^ (p ^ k * m / (p ^ x.2 * x.1)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.mem_divisors] at he
    rw [Finset.mem_range] at hj
    have hcop := hcop_all j e he.1
    rw [Nat.totient_mul hcop, Nat.cast_mul]
    have hdiv : p ^ k * m / (p ^ j * e) = (m / e) * p ^ (k - j) := by
      have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.1 hm
      have hpe_pos : 0 < p ^ j * e := Nat.mul_pos hpj_pos he_pos
      have hmul_eq : p ^ k * m = (p ^ j * e) * ((m / e) * p ^ (k - j)) := by
        have h1 : p ^ k = p ^ j * p ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
        have h2 : m = e * (m / e) := (Nat.mul_div_cancel' he.1).symm
        calc
          p ^ k * m = (p ^ j * p ^ (k - j)) * (e * (m / e)) := congrArg₂ (· * ·) h1 h2
          _ = (p ^ j * e) * ((m / e) * p ^ (k - j)) := by ring
      rw [hmul_eq, Nat.mul_div_cancel_left _ hpe_pos]
    rw [hdiv, pow_mul]
    ring
  rw [hprod]
  symm
  refine Finset.sum_bij (fun x _ => p ^ x.2 * x.1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_range] at hx
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul (pow_dvd_pow p (Nat.lt_succ_iff.mp hx.2)) hx.1.1, hne⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_range] at hx₁ hx₂
    have hpe1 : ¬ p ∣ x₁.1 := fun h => hpm (dvd_trans h hx₁.1.1)
    have hpe2 : ¬ p ∣ x₂.1 := fun h => hpm (dvd_trans h hx₂.1.1)
    have hj_eq : x₁.2 = x₂.2 := by
      rcases lt_trichotomy x₁.2 x₂.2 with hlt | heq2 | hgt
      · exfalso
        have hsub : p ^ x₂.2 = p ^ x₁.2 * p ^ (x₂.2 - x₁.2) := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hsub, mul_assoc] at heq
        have h1 : x₁.1 = p ^ (x₂.2 - x₁.2) * x₂.1 :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq
        have hpd : p ∣ p ^ (x₂.2 - x₁.2) := dvd_pow_self p (by omega)
        exact hpe1 (h1 ▸ dvd_mul_of_dvd_left hpd _)
      · exact heq2
      · exfalso
        have hsub : p ^ x₁.2 = p ^ x₂.2 * p ^ (x₁.2 - x₂.2) := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le]
        rw [hsub, mul_assoc] at heq
        have h1 : p ^ (x₁.2 - x₂.2) * x₁.1 = x₂.1 :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq
        have hpd : p ∣ p ^ (x₁.2 - x₂.2) := dvd_pow_self p (by omega)
        exact hpe2 (h1 ▸ dvd_mul_of_dvd_left hpd _)
    have he_eq : x₁.1 = x₂.1 := by
      rw [hj_eq] at heq
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq
    exact Prod.ext he_eq hj_eq
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hne)
    set j : ℕ := d.factorization p
    have hpj_dvd_d : p ^ j ∣ d := Nat.ordProj_dvd d p
    set e : ℕ := d / p ^ j
    have hd_eq : p ^ j * e = d := Nat.mul_div_cancel' hpj_dvd_d
    have hpe : ¬ p ∣ e := by
      have : e = ordCompl[p] d := rfl
      exact Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hd_pos)
    have hpj_dvd_pk : p ^ j ∣ p ^ k := by
      have h1 : p ^ j ∣ p ^ k * m := dvd_trans hpj_dvd_d hd.1
      have hcop : Nat.Coprime (p ^ j) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left j
      exact hcop.dvd_of_dvd_mul_right h1
    have hj_le : j ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpj_dvd_pk
    have he_dvd_m : e ∣ m := by
      have h1 : e ∣ p ^ k * m := dvd_trans (hd_eq ▸ dvd_mul_left e (p ^ j)) hd.1
      have hcop : Nat.Coprime e (p ^ k) := (hp.coprime_iff_not_dvd.mpr hpe).symm.pow_right k
      exact hcop.dvd_of_dvd_mul_left h1
    refine ⟨(e, j), ?_, hd_eq⟩
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_range]
    exact ⟨⟨he_dvd_m, Nat.ne_of_gt hm⟩, Nat.lt_succ_of_le hj_le⟩
  · intro x _
    rfl

private lemma int_dvd_of_forall_prime_pow {n : ℕ} {S : ℤ} (hn : 0 < n)
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ n → (p : ℤ) ^ k ∣ S) : (n : ℤ) ∣ S := by
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hgt
    · exact one_dvd S
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt)
      set k : ℕ := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd (Nat.ne_of_gt hn) hpn
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m : ℕ := n / p ^ k
      have hn_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (hn_eq ▸ dvd_mul_left m _) hn
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk_pos)
      have hm_lt : m < n := by
        have : m < p ^ k * m := lt_mul_of_one_lt_left hm_pos hpk_gt1
        omega
      have hS_pk : (p : ℤ) ^ k ∣ S := h p k hp hpk_dvd
      have hS_m : (m : ℤ) ∣ S := ih m hm_lt hm_pos (fun q r hq hqr =>
        h q r hq (dvd_trans hqr (hn_eq ▸ dvd_mul_left m _)))
      have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hn)
      have hcop_nat : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
      have hcop_int : IsCoprime ((p : ℤ) ^ k) (m : ℤ) := by
        have := (Nat.isCoprime_iff_coprime).mpr hcop_nat
        simpa [Nat.cast_pow] using this
      have hmul : (p : ℤ) ^ k * (m : ℤ) ∣ S := hcop_int.mul_dvd hS_pk hS_m
      have hn_cast : (n : ℤ) = (p : ℤ) ^ k * (m : ℤ) := by
        rw [← hn_eq]; push_cast; rfl
      rwa [hn_cast]

private lemma isGhostBurnside_of_prime_congr {b : ℕ → ℤ}
    (hb : ∀ p d : ℕ, p.Prime → 0 < d → (p : ℤ) ∣ b (p * d) - b d) :
    IsGhostBurnside b := by
  intro n hn
  refine int_dvd_of_forall_prime_pow hn fun p k hp hpk => ?_
  set k' : ℕ := n.factorization p
  have hk_le : k ≤ k' := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp hpk
  have hpk'_dvd : p ^ k' ∣ n := Nat.ordProj_dvd n p
  set m : ℕ := n / p ^ k'
  have hn_eq : p ^ k' * m = n := Nat.mul_div_cancel' hpk'_dvd
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (hn_eq ▸ dvd_mul_left m _) hn
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hn)
  refine dvd_trans (pow_dvd_pow (p : ℤ) hk_le) ?_
  rw [← hn_eq, burnsideSum_prime_pow_mul b hp hm_pos hpm]
  refine Finset.dvd_sum fun e he => ?_
  refine dvd_mul_of_dvd_right ?_ _
  rw [Nat.mem_divisors] at he
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.1 hm_pos
  refine prime_pow_dvd_inner_of_congr hp (fun j => b (p ^ j * e) ^ (m / e)) k' fun j _ => ?_
  have hstep : (p : ℤ) ∣ b (p ^ (j + 1) * e) - b (p ^ j * e) := by
    have hmul : p ^ (j + 1) * e = p * (p ^ j * e) := by rw [pow_succ']; ring
    rw [hmul]
    exact hb p (p ^ j * e) hp (Nat.mul_pos (pow_pos hp.pos j) he_pos)
  exact dvd_trans hstep (sub_dvd_pow_sub_pow _ _ _)

private lemma prime_congr_of_isGhostBurnside {b : ℕ → ℤ} (hb : IsGhostBurnside b) :
    ∀ p d : ℕ, p.Prime → 0 < d → (p : ℤ) ∣ b (p * d) - b d := by
  intro p d hp hd
  have hmain : ∀ m : ℕ, 0 < m → ¬ p ∣ m →
      ∀ j : ℕ, (p : ℤ) ∣ b (p ^ (j + 1) * m) - b (p ^ j * m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih_m =>
      intro hm_pos hpm j
      induction j using Nat.strongRecOn with
      | ind j ih_j =>
        have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm_pos
        set t : ℕ := m.totient.factorization p
        have hpt_dvd : p ^ t ∣ m.totient := Nat.ordProj_dvd m.totient p
        set q : ℕ := m.totient / p ^ t
        have htot_eq : p ^ t * q = m.totient := Nat.mul_div_cancel' hpt_dvd
        have hpq : ¬ p ∣ q := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt htot_pos)
        set k : ℕ := j + 1 + t
        have hn_pos : 0 < p ^ k * m := Nat.mul_pos (pow_pos hp.pos k) hm_pos
        have hgb := hb (p ^ k * m) hn_pos
        have hpk_full : (p : ℤ) ^ k ∣
            ∑ e ∈ m.divisors, (e.totient : ℤ) *
              ∑ i ∈ Finset.range (k + 1),
                ((p ^ i).totient : ℤ) * (b (p ^ i * e) ^ (m / e)) ^ (p ^ (k - i)) := by
          rw [← burnsideSum_prime_pow_mul b hp hm_pos hpm]
          exact dvd_trans (by push_cast; exact dvd_mul_right ((p : ℤ) ^ k) (m : ℤ)) hgb
        have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hm_pos⟩
        rw [← Finset.add_sum_erase _ _ hm_mem] at hpk_full
        have hpk_rest : (p : ℤ) ^ k ∣
            ∑ e ∈ m.divisors.erase m, (e.totient : ℤ) *
              ∑ i ∈ Finset.range (k + 1),
                ((p ^ i).totient : ℤ) * (b (p ^ i * e) ^ (m / e)) ^ (p ^ (k - i)) := by
          refine Finset.dvd_sum fun e he => ?_
          rw [Finset.mem_erase, Nat.mem_divisors] at he
          have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.2.1 hm_pos
          have he_lt : e < m := lt_of_le_of_ne (Nat.le_of_dvd hm_pos he.2.1) he.1
          have hpe : ¬ p ∣ e := fun h => hpm (dvd_trans h he.2.1)
          refine dvd_mul_of_dvd_right ?_ _
          refine prime_pow_dvd_inner_of_congr hp (fun i => b (p ^ i * e) ^ (m / e)) k fun i _ => ?_
          exact dvd_trans (ih_m e he_lt he_pos hpe i) (sub_dvd_pow_sub_pow _ _ _)
        have hpk_m : (p : ℤ) ^ k ∣ (m.totient : ℤ) *
            ∑ i ∈ Finset.range (k + 1),
              ((p ^ i).totient : ℤ) * (b (p ^ i * m) ^ (m / m)) ^ (p ^ (k - i)) := by
          have := dvd_sub hpk_full hpk_rest
          simpa using this
        simp only [Nat.div_self hm_pos, pow_one] at hpk_m
        set S : ℤ := ∑ i ∈ Finset.range (k + 1),
          ((p ^ i).totient : ℤ) * b (p ^ i * m) ^ (p ^ (k - i))
        have hpj1_dvd_S : (p : ℤ) ^ (j + 1) ∣ S := by
          have h1 : (p : ℤ) ^ (j + 1) * (p : ℤ) ^ t ∣ ((p : ℤ) ^ t * (q : ℤ)) * S := by
            have hcast : (m.totient : ℤ) = (p : ℤ) ^ t * (q : ℤ) := by
              rw [← htot_eq]; push_cast; rfl
            rw [← hcast, ← pow_add]
            exact hpk_m
          have h2 : (p : ℤ) ^ t * (p : ℤ) ^ (j + 1) ∣ (p : ℤ) ^ t * ((q : ℤ) * S) := by
            simpa [mul_comm, mul_assoc, mul_left_comm] using h1
          have hpt_ne : (p : ℤ) ^ t ≠ 0 := pow_ne_zero t (Nat.cast_ne_zero.mpr hp.ne_zero)
          have h3 : (p : ℤ) ^ (j + 1) ∣ (q : ℤ) * S := (mul_dvd_mul_iff_left hpt_ne).mp h2
          have hcop_nat : Nat.Coprime (p ^ (j + 1)) q :=
            (hp.coprime_iff_not_dvd.mpr hpq).pow_left (j + 1)
          have hcop_int : IsCoprime ((p : ℤ) ^ (j + 1)) (q : ℤ) := by
            have := Nat.isCoprime_iff_coprime.mpr hcop_nat
            simpa [Nat.cast_pow] using this
          exact hcop_int.dvd_of_dvd_mul_left h3
        have hS_eq : S = (p : ℤ) ^ k * b (p ^ k * m) +
            ∑ i ∈ Finset.range k, (p : ℤ) ^ i *
              (b (p ^ i * m) ^ (p ^ (k - i)) - b (p ^ (i + 1) * m) ^ (p ^ (k - 1 - i))) :=
          telescope_prime_pow_sum hp (fun i => b (p ^ i * m)) k
        rw [hS_eq] at hpj1_dvd_S
        have hpj1_tail : (p : ℤ) ^ (j + 1) ∣ (p : ℤ) ^ k * b (p ^ k * m) :=
          dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : j + 1 ≤ k)) _
        have hpj1_sum : (p : ℤ) ^ (j + 1) ∣
            ∑ i ∈ Finset.range k, (p : ℤ) ^ i *
              (b (p ^ i * m) ^ (p ^ (k - i)) - b (p ^ (i + 1) * m) ^ (p ^ (k - 1 - i))) := by
          have := dvd_sub hpj1_dvd_S hpj1_tail
          simpa using this
        have hj_mem : j ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hj_mem] at hpj1_sum
        have hpj1_other : (p : ℤ) ^ (j + 1) ∣
            ∑ i ∈ (Finset.range k).erase j, (p : ℤ) ^ i *
              (b (p ^ i * m) ^ (p ^ (k - i)) - b (p ^ (i + 1) * m) ^ (p ^ (k - 1 - i))) := by
          refine Finset.dvd_sum fun i hi => ?_
          rw [Finset.mem_erase, Finset.mem_range] at hi
          rcases lt_or_gt_of_ne hi.1 with hilt | higt
          · have hcong : (p : ℤ) ∣ b (p ^ i * m) ^ p - b (p ^ (i + 1) * m) := by
              have h1 := prime_dvd_pow_sub_self hp (b (p ^ i * m))
              have h2 := ih_j i hilt
              have hsub := dvd_sub h1 h2
              have heq : (b (p ^ i * m) ^ p - b (p ^ i * m)) -
                  (b (p ^ (i + 1) * m) - b (p ^ i * m)) =
                  b (p ^ i * m) ^ p - b (p ^ (i + 1) * m) := by ring
              rwa [heq] at hsub
            have hlte := dvd_pow_prime_pow_sub (k - 1 - i) hcong
            have hexp : k - i = (k - 1 - i) + 1 := by omega
            have hpow : (b (p ^ i * m) ^ p) ^ (p ^ (k - 1 - i)) =
                b (p ^ i * m) ^ (p ^ (k - i)) := by
              rw [← pow_mul, ← pow_succ', ← hexp]
            rw [hpow, ← hexp] at hlte
            have hmul := mul_dvd_mul_left ((p : ℤ) ^ i) hlte
            have hsum_exp : i + (k - i) = k := by omega
            rw [← pow_add, hsum_exp] at hmul
            exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : j + 1 ≤ k)) hmul
          · exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : j + 1 ≤ i)) _
        have hpj1_j : (p : ℤ) ^ (j + 1) ∣ (p : ℤ) ^ j *
            (b (p ^ j * m) ^ (p ^ (k - j)) - b (p ^ (j + 1) * m) ^ (p ^ (k - 1 - j))) := by
          have := dvd_sub hpj1_sum hpj1_other
          simpa using this
        have hpj_ne : (p : ℤ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hp_diff : (p : ℤ) ∣
            b (p ^ j * m) ^ (p ^ (k - j)) - b (p ^ (j + 1) * m) ^ (p ^ (k - 1 - j)) := by
          rw [pow_succ] at hpj1_j
          exact (mul_dvd_mul_iff_left hpj_ne).mp hpj1_j
        have hf1 := prime_dvd_pow_prime_pow_sub_self hp (b (p ^ j * m)) (k - j)
        have hf2 := prime_dvd_pow_prime_pow_sub_self hp (b (p ^ (j + 1) * m)) (k - 1 - j)
        have hcomb := dvd_sub (dvd_sub hf1 hf2) hp_diff
        have hring : (b (p ^ j * m) ^ (p ^ (k - j)) - b (p ^ j * m)) -
            (b (p ^ (j + 1) * m) ^ (p ^ (k - 1 - j)) - b (p ^ (j + 1) * m)) -
            (b (p ^ j * m) ^ (p ^ (k - j)) - b (p ^ (j + 1) * m) ^ (p ^ (k - 1 - j))) =
            b (p ^ (j + 1) * m) - b (p ^ j * m) := by ring
        rwa [hring] at hcomb
  set j : ℕ := d.factorization p
  have hpj_dvd : p ^ j ∣ d := Nat.ordProj_dvd d p
  set m : ℕ := d / p ^ j
  have hd_eq : p ^ j * m = d := Nat.mul_div_cancel' hpj_dvd
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (hd_eq ▸ dvd_mul_left m _) hd
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hd)
  have hres := hmain m hm_pos hpm j
  have hmul : p ^ (j + 1) * m = p * d := by
    rw [← hd_eq, pow_succ']; ring
  rwa [hmul, hd_eq] at hres

end OMA.P_mo_16978

open OMA.S_mo_16978 OMA.P_mo_16978 in
theorem OMA.solution : type_of% @OMA.S_mo_16978.main := by
  intro b c hb hc
  have hb' := prime_congr_of_isGhostBurnside hb
  have hc' := prime_congr_of_isGhostBurnside hc
  constructor
  · refine isGhostBurnside_of_prime_congr fun p d hp hd => ?_
    simp only [Pi.add_apply]
    have h := dvd_add (hb' p d hp hd) (hc' p d hp hd)
    have heq : (b (p * d) - b d) + (c (p * d) - c d) = (b (p * d) + c (p * d)) - (b d + c d) := by
      ring
    rwa [heq] at h
  · refine isGhostBurnside_of_prime_congr fun p d hp hd => ?_
    simp only [Pi.mul_apply]
    have h1 := dvd_mul_of_dvd_left (hb' p d hp hd) (c (p * d))
    have h2 := dvd_mul_of_dvd_right (hc' p d hp hd) (b d)
    have h := dvd_add h1 h2
    have heq : (b (p * d) - b d) * c (p * d) + b d * (c (p * d) - c d) =
        b (p * d) * c (p * d) - b d * c d := by ring
    rwa [heq] at h
