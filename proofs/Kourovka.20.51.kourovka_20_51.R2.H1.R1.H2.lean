import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1
import Mathlib

/-!
# Step H2 of the Kourovka 20.51 reduction

For `d N : ℕ` with `1 < d`, `1 < N` and `d ∣ r - 1` for every prime `r ∣ N`, there is a
`d`-th root of unity `u` in `ZMod N` such that every `1 - u ^ i` (`0 < i < d`) is a unit.

Strategy: `ZMod N ≃+* ∏ p : N.primeFactors, ZMod (p ^ N.factorization p)` (Chinese remainder),
and in each factor `(ZMod (p ^ k))ˣ` is cyclic of order `p ^ (k-1) * (p - 1)`, which is divisible
by `d`; a generator raised to the power `φ(p^k) / d` has order exactly `d`.
-/

open scoped Nat

namespace OMA.KourovkaH2

/-- In a product monoid an element is a unit iff all of its components are units. -/
private lemma isUnit_pi_iff {ι : Type*} {R : ι → Type*} [∀ i, Monoid (R i)] {f : Π i, R i} :
    IsUnit f ↔ ∀ i, IsUnit (f i) := by
  refine ⟨fun h i => h.map (Pi.evalMonoidHom R i),
    fun h => ⟨⟨f, fun i => ↑(h i).unit⁻¹, ?_, ?_⟩, rfl⟩⟩
  · funext i
    exact IsUnit.mul_val_inv (h i)
  · funext i
    exact IsUnit.val_inv_mul (h i)

/-- For an odd prime `p` and `1 < d` with `d ∣ p - 1`, the ring `ZMod (p ^ k)` contains a
`d`-th root of unity whose `i`-th powers (`0 < i < d`) are all different from `1` in a unit sense. -/
private lemma exists_root_prime_pow {p k d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    (hd : 1 < d) (hdp : d ∣ p - 1) :
    ∃ w : ZMod (p ^ k), w ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - w ^ i) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  haveI hcyc : IsCyclic (ZMod (p ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Nat.card (ZMod (p ^ k))ˣ := ⟨_, rfl⟩
  have hcard : M = p ^ (k - 1) * (p - 1) := by
    rw [hM, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp hk]
  have hMpos : 0 < M := by
    rw [hcard]
    exact Nat.mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)
  have hdM : d ∣ M := by
    rw [hcard]
    exact dvd_mul_of_dvd_right hdp _
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (p ^ k))ˣ)
  have hgM : orderOf g = M := by rw [hg, ← hM]
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = M / d := ⟨_, rfl⟩
  have hepos : 0 < e := by
    rw [he]
    exact Nat.div_pos (Nat.le_of_dvd hMpos hdM) (by omega)
  have hMe : d * e = M := by
    rw [he]
    exact Nat.mul_div_cancel' hdM
  -- the root itself: a generator raised to the power `M / d`
  have hword : orderOf (g ^ e) = d := by
    rw [orderOf_pow' g (by omega), hgM]
    have hgcd : M.gcd e = e := Nat.gcd_eq_right ⟨d, by rw [mul_comm, hMe]⟩
    rw [hgcd, ← hMe]
    exact Nat.mul_div_cancel d hepos
  have hwd : ((g ^ e : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ d = 1 := by
    have h1 : (g ^ e) ^ d = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hword]
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  refine ⟨((g ^ e : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)), hwd, ?_⟩
  intro i hi0 hid
  obtain ⟨y, hy⟩ : ∃ y : ZMod (p ^ k), y = ((g ^ e : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ i :=
    ⟨_, rfl⟩
  have hw' : orderOf ((g ^ e : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = d :=
    (orderOf_injective (Units.coeHom (ZMod (p ^ k))) Units.val_injective (g ^ e)).trans hword
  have hwy : orderOf y ∣ d := by
    have h1 : orderOf y = orderOf ((g ^ e) ^ i) := by
      rw [hy, ← Units.val_pow_eq_pow_val]
      exact orderOf_injective (Units.coeHom (ZMod (p ^ k))) Units.val_injective ((g ^ e) ^ i)
    rw [h1]
    have h2 : orderOf ((g ^ e) ^ i) ∣ orderOf (g ^ e) := orderOf_pow_dvd i
    rwa [hword] at h2
  rw [← hy]
  by_contra hnu
  -- `1 - y` is not a unit, hence `p ∣ (1 - y).val`, hence `y` is `1` modulo `p`
  have hcval : (((1 - y).val : ℕ) : ZMod (p ^ k)) = 1 - y := ZMod.natCast_zmod_val _
  have hncop : ¬ (((1 - y).val : ℕ).Coprime (p ^ k)) := by
    rw [← ZMod.isUnit_iff_coprime, hcval]
    exact hnu
  have hpdvd : p ∣ (1 - y).val := by
    by_contra h
    apply hncop
    rw [Nat.coprime_pow_right_iff hk, Nat.coprime_comm]
    exact (hp.coprime_iff_not_dvd).mpr h
  obtain ⟨t, ht⟩ : ∃ t : ZMod (p ^ k), 1 - y = (p : ZMod (p ^ k)) * t := by
    refine ⟨(((1 - y).val / p : ℕ) : ZMod (p ^ k)), ?_⟩
    conv_lhs => rw [← hcval]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hpdvd]
  -- write `y = 1 + p * a` and use the binomial expansion of a `p`-power
  have hy' : y = 1 + (p : ZMod (p ^ k)) * (-t) := by
    have h1 : 1 - (p : ZMod (p ^ k)) * t = y := by rw [← ht]; ring
    rw [← h1]; ring
  have hpuv : ((p : ℕ) : ZMod (p ^ k)) * (p : ZMod (p ^ k)) * 1 ∣ (p : ZMod (p ^ k)) ^ p := by
    refine ⟨(p : ZMod (p ^ k)) ^ (p - 2), ?_⟩
    rw [mul_one, ← pow_two, ← pow_add, Nat.add_sub_cancel' hp.two_le]
  obtain ⟨zc, hz⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (p : ZMod (p ^ k)))
    (v := 1) hp (one_dvd _) hpuv (-t) (k - 1)
  have hpk : p ^ (k - 1) * p = p ^ k := by
    rw [mul_comm, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hone : (1 + (p : ZMod (p ^ k)) * (-t)) ^ (p ^ (k - 1)) = 1 := by
    rw [hz, show (p : ZMod (p ^ k)) ^ (k - 1) * (p : ZMod (p ^ k)) = 0 from by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ← Nat.cast_pow, ZMod.natCast_self]]
    ring
  have hypow : y ^ (p ^ (k - 1)) = 1 := by rw [hy']; exact hone
  have hydvd : orderOf y ∣ p ^ (k - 1) := orderOf_dvd_iff_pow_eq_one.mpr hypow
  -- `d` is coprime to `p ^ (k-1)` because `d ∣ p - 1`
  have hcop : d.Coprime (p ^ (k - 1)) := by
    have hgcd : Nat.gcd d p = 1 := by
      have h1 : Nat.gcd d p ∣ p - 1 := (Nat.gcd_dvd_left d p).trans hdp
      have h2 : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
      have h3 : Nat.gcd d p ∣ p - (p - 1) := Nat.dvd_sub h2 h1
      exact Nat.dvd_one.mp (by rwa [show p - (p - 1) = 1 by have := hp.two_le; omega] at h3)
    exact (Nat.coprime_iff_gcd_eq_one.mpr hgcd).pow_right (k - 1)
  have hordone : orderOf y = 1 := by
    have h2 : orderOf y ∣ Nat.gcd d (p ^ (k - 1)) := Nat.dvd_gcd hwy hydvd
    rw [hcop.gcd_eq_one] at h2
    exact Nat.dvd_one.mp h2
  have hy1 : y = 1 := orderOf_eq_one_iff.mp hordone
  have hWi : ((g ^ e : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ i = 1 := by
    rw [← hy]; exact hy1
  have hdi : d ∣ i := by
    rw [← hw', orderOf_dvd_iff_pow_eq_one]
    exact hWi
  have := Nat.le_of_dvd hi0 hdi
  omega

end OMA.KourovkaH2

/-- Step H2 of the Kourovka 20.51 reduction: a primitive `d`-th root of unity in `ZMod N`. -/
theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1.H2 := by
  intro d N hd hN hres
  have hN0 : N ≠ 0 := by omega
  haveI : NeZero N := ⟨hN0⟩
  -- every prime divisor of `N` is odd: otherwise `d ∣ 1`
  have hoddp : ∀ p : N.primeFactors, (p : ℕ) ≠ 2 := by
    rintro ⟨p, hpN⟩ hp2
    have hp : p.Prime := (Nat.mem_primeFactors.mp hpN).1
    have hpdvd : p ∣ N := (Nat.mem_primeFactors.mp hpN).2.1
    have h1 : d ∣ p - 1 := hres p hp hpdvd
    have hp2' : p = 2 := by simpa using hp2
    rw [hp2'] at h1
    have h2 : d ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    omega
  -- the construction in each prime-power component
  have key : ∀ p : N.primeFactors, ∃ w : ZMod ((p : ℕ) ^ N.factorization (p : ℕ)),
      w ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - w ^ i) := by
    rintro ⟨p, hpN⟩
    have hp : p.Prime := (Nat.mem_primeFactors.mp hpN).1
    have hpdvd : p ∣ N := (Nat.mem_primeFactors.mp hpN).2.1
    exact OMA.KourovkaH2.exists_root_prime_pow hp (hoddp ⟨p, hpN⟩)
      (Nat.Prime.factorization_pos_of_dvd hp hN0 hpdvd) hd (hres p hp hpdvd)
  choose w hw1 hw2 using key
  -- assemble with the Chinese remainder theorem
  refine ⟨(ZMod.equivPi N hN0).symm (fun p => w p), ?_, ?_⟩
  · apply (ZMod.equivPi N hN0).injective
    rw [map_pow, RingEquiv.apply_symm_apply]
    funext p
    simpa using hw1 p
  · intro i hi0 hid
    have hmap : IsUnit ((ZMod.equivPi N hN0) (1 - (ZMod.equivPi N hN0).symm (fun p => w p) ^ i)) := by
      rw [map_sub, map_one, map_pow, RingEquiv.apply_symm_apply]
      rw [OMA.KourovkaH2.isUnit_pi_iff]
      exact fun p => hw2 p i hi0 hid
    simpa using hmap.map (ZMod.equivPi N hN0).symm
