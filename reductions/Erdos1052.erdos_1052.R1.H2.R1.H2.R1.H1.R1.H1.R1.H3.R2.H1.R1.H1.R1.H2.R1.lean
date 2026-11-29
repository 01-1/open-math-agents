import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H2
-- Credit: @ashish1909
-- Each factor of 65537 in v₂(n) forces a fresh repeated odd prime at least
-- 2097185. Its residue 2 modulo 3 comes from the odd-power quotient after
-- removing its single factor of 65537. The product lower bound forces a
-- further repeated prime outside this set.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 facts)

private theorem quotient_valuation {x p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : p ∣ x+1) (ht : x^65537+1 = (x+1)*t) :
    padicValNat p t = padicValNat p 65537 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpx : ¬p ∣ x := by
    intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hx)
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have he := padicValNat.pow_add_pow (p := p) (x := x) (y := 1)
    (hp.odd_of_ne_two hp2) hx hpx (by decide : Odd 65537)
  rw [one_pow, ht, padicValNat.mul (Nat.succ_ne_zero x) ht0] at he
  exact Nat.add_left_cancel he

/-- Each raising to the 65537th power introduces a new odd prime factor
congruent to 2 modulo 3, as long as the previous block contains 65537. -/
theorem new_prime_of_layer {x : ℕ} (h3 : x % 3 = 1) (hEven : Even x)
    (hF : 65537 ∣ x+1) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ x^65537+1 ∧ ¬q ∣ x+1 := by
  have hpF : Nat.Prime 65537 := by norm_num
  let : Fact (Nat.Prime 65537) := ⟨hpF⟩
  have hodd := Odd.nat_add_dvd_pow_add_pow x 1 (by decide : Odd 65537)
  rw [one_pow] at hodd
  obtain ⟨t, ht⟩ := hodd
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hv := quotient_valuation hpF (by decide) hF ht
  rw [padicValNat_self] at hv
  obtain ⟨w, hw⟩ := dvd_of_one_le_padicValNat hv.ge
  have hwF : ¬65537 ∣ w := by
    intro hd
    have hd2 : 65537^2 ∣ t := by
      rw [hw, pow_two]
      exact Nat.mul_dvd_mul_left _ hd
    have := (padicValNat_dvd_iff_le ht0).mp hd2
    omega
  have hxmod : x^65537 % 3 = 1 := by
    rw [Nat.pow_mod, h3, one_pow]; decide
  have hcalc := congrArg (fun b : ℕ => b % 3) ht
  change (x^65537+1)%3 = ((x+1)*t)%3 at hcalc
  rw [Nat.add_mod (x^65537) 1, hxmod, Nat.mul_mod (x+1) t, Nat.add_mod x 1, h3, hw, Nat.mul_mod 65537 w] at hcalc
  have hw3 : w % 3 = 2 := by
    change 2 = (2 * ((2 * (w % 3)) % 3)) % 3 at hcalc
    clear * - hcalc
    omega
  obtain ⟨q, hq, hd, hq3⟩ := exists_prime_mod3 w hw3
  have hqt : q ∣ t := hw ▸ dvd_mul_of_dvd_right hd 65537
  have hqd : q ∣ x^65537+1 := ht ▸ dvd_mul_of_dvd_right hqt (x+1)
  have hq2 : q ≠ 2 := by
    intro he
    have h2 : 2 ∣ x^65537 + 1 := he ▸ hqd
    have hx2 := (even_iff_two_dvd.mp hEven).trans (dvd_pow_self x (by decide : 65537 ≠ 0))
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_right hx2).mpr h2)
  refine ⟨q, hq, hq3, hqd, fun hqx => ?_⟩
  have hqF : ¬ q ∣ 65537 := fun hf => hwF (((Nat.prime_dvd_prime_iff_eq hq hpF).mp hf) ▸ hd)
  have hval := quotient_valuation hq hq2 hqx ht
  rw [padicValNat.eq_zero_of_not_dvd hqF] at hval
  let : Fact q.Prime := ⟨hq⟩
  have hpos : 1 ≤ padicValNat q t := (padicValNat_dvd_iff_le ht0).mp (by simpa using hqt)
  omega


private theorem large_layer_prime {x q : ℕ} (hq : q.Prime)
    (hd : q ∣ x^65537+1) (hprev : ¬q ∣ x+1) : 65537 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : -(x : ZMod q) ≠ 1 := by
    intro h
    apply hprev
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -h
  have hpow : (-(x : ZMod q)) ^ 65537 = 1 := by
    rw [(show Odd 65537 by decide).neg_pow]
    linear_combination -hz
  have h0 : -(x : ZMod q) ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by decide : 65537 ≠ 0)] at hpow
    exact zero_ne_one hpow
  exact (orderOf_eq_prime hpow hn) ▸ ZMod.orderOf_dvd_card_sub_one h0

/-- The odd-prime support grows by at least one at each Fermat-prime layer. -/
theorem fermat_tower (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k+1 ∧ 65537 ∈ T ∧ ∀ q ∈ T,
      q.Prime ∧ q % 3 = 2 ∧ q ∣ 65536^(65537^k)+1 ∧ (q = 65537 ∨ 65537 ∣ q-1) := by
  induction k with
  | zero =>
    refine ⟨{65537}, by simp, by simp, ?_⟩
    intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    exact ⟨by norm_num, by decide, by decide, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨T, hc, hF, hT⟩ := ih
    let x : ℕ := 65536^(65537^k)
    have hx3 : x % 3 = 1 := by
      dsimp [x]
      rw [Nat.pow_mod, show 65536 % 3 = 1 by decide, one_pow]; decide
    have hxe : Even x := (by decide : Even 65536).pow_of_ne_zero (by positivity)
    obtain ⟨q, hq, hm, hd, hp⟩ := new_prime_of_layer hx3 hxe (hT 65537 hF).2.2.1
    have hfresh : q ∉ T := fun hh => hp (hT q hh).2.2.1
    have hbig : 65536^(65537^(k+1)) = x^65537 := by rw [pow_succ, pow_mul]
    have hdiv : x+1 ∣ x^65537+1 := by
      simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow x 1 (by decide : Odd 65537)
    refine ⟨insert q T, by rw [Finset.card_insert_of_notMem hfresh, hc],
      Finset.mem_insert_of_mem hF, ?_⟩
    intro r hr
    rw [hbig]
    rcases Finset.mem_insert.mp hr with rfl | hrt
    · exact ⟨hq, hm, hd, Or.inr (large_layer_prime hq hd hp)⟩
    · obtain ⟨pr, mr, dr, sr⟩ := hT r hrt
      exact ⟨pr, mr, dr.trans hdiv, sr⟩


/-- The product lower bound forces a further repeated prime outside the tower. -/
private theorem tower_proper {S T : Finset ℕ} (hsub : T ⊆ S) (hF : 65537 ∈ T)
    (hlim : S.card ≤ 20) (hlarge : ∀ q ∈ T, q ≠ 65537 → 2097184 ≤ q)
    (hthick : 2501 / 2500 < ∏ q ∈ S, (1 + 5 / (q : ℚ))) : T.card < S.card := by
  by_contra! h
  have heq := Finset.eq_of_subset_of_card_le hsub h
  subst S
  let R := T.erase 65537
  have hbound : (∏ q ∈ R, (1 + 5 / (q : ℚ))) ≤ (1 + 5 / (2097184 : ℚ)) ^ R.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun q _ => by positivity)
    intro q hq
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
    have hl : (2097184 : ℚ) ≤ q := by exact_mod_cast hlarge q hm hne
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl) _
  have hcard : R.card ≤ 20 := Finset.card_erase_le.trans hlim
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + 5 / (2097184 : ℚ) by norm_num) hcard
  have hprod := Finset.mul_prod_erase T (fun q : ℕ => 1 + 5 / (q : ℚ)) hF
  change (1 + 5 / (65537 : ℚ)) * (∏ q ∈ R, (1 + 5 / (q : ℚ))) = _ at hprod
  rw [← hprod] at hthick
  have hfinal := mul_le_mul_of_nonneg_left (hbound.trans hpow) (show 0 ≤ 1 + 5 / (65537 : ℚ) by norm_num)
  exact (not_lt_of_ge (hfinal.trans (by norm_num))) hthick

/-- The Fermat valuation of the binary exponent leaves at least two places
in the repeated-prime support beyond its numerical value. -/
theorem tower_support {a : ℕ} {S : Finset ℕ} (h32 : a % 32 = 16) (hlim : S.card ≤ 20)
    (hthick : 2501 / 2500 < ∏ q ∈ S, (1 + 5 / (q : ℚ)))
    (force : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ 2^a+1 → q ∈ S)
    (mod32 : ∀ q : ℕ, q.Prime → 2 < q → q ∣ 2^a+1 → 32 ∣ q-1) :
    padicValNat 65537 a + 2 ≤ S.card ∧
      ∃ T : Finset ℕ, T ⊆ S ∧ 65537 ∈ T ∧ T.card = padicValNat 65537 a + 1 ∧
        ∀ q ∈ T, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2^a+1 ∧ (q = 65537 ∨ 2097184 ∣ q-1) := by
  let : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let u := a / 16
  have hau : a = 16 * u := by dsimp [u]; omega
  have hu : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have hval : padicValNat 65537 a = padicValNat 65537 u := by
    rw [hau, padicValNat.mul (by decide) hu.pos.ne', padicValNat.eq_zero_of_not_dvd (by decide : ¬65537 ∣ 16), zero_add]
  obtain ⟨b, hb⟩ := (pow_padicValNat_dvd : 65537 ^ padicValNat 65537 u ∣ u)
  let k := padicValNat 65537 u
  have hbo : Odd b := Nat.Odd.of_mul_right (hb ▸ hu)
  have hblk : 65536^(65537^k)+1 ∣ 2^a+1 := by
    have hg := Odd.nat_add_dvd_pow_add_pow (65536^(65537^k)) 1 hbo
    rw [one_pow] at hg
    rw [hau, hb, pow_mul, pow_mul]
    exact hg
  obtain ⟨T, hc, hFT, hT⟩ := fermat_tower k
  have strong (q : ℕ) (hq : q ∈ T) :
      q.Prime ∧ q % 3 = 2 ∧ q ∣ 2^a+1 ∧ (q = 65537 ∨ 2097184 ∣ q-1) := by
    obtain ⟨hp, hm, hd, hs⟩ := hT q hq
    have hd' := hd.trans hblk
    refine ⟨hp, hm, hd', hs.imp_right fun hf => ?_⟩
    have q2 := hp.two_le
    have qgt : 2 < q := by clear * - hf q2; omega
    exact (by decide : Nat.Coprime 32 65537).mul_dvd_of_dvd_of_dvd (mod32 q hp qgt hd') hf
  have lower (q : ℕ) (hq : q ∈ T) (hne : q ≠ 65537) : 2097184 ≤ q := by
    have hp := (strong q hq).1.two_le
    have hz := (strong q hq).2.2.2.resolve_left hne
    clear * - hp hz
    omega
  have inc : T ⊆ S := by
    intro q hq
    obtain ⟨hp, hm, hd, _⟩ := strong q hq
    have hl : 5 < q := by
      by_cases he : q = 65537
      · omega
      · have := lower q hq he; omega
    exact force q hp (by omega) (by omega) hm hd
  have hlt := tower_proper inc hFT hlim lower hthick
  rw [hval]
  exact ⟨by omega, T, inc, hFT, hc, strong⟩


/-- Binary prime factors that are 2 modulo 3 must repeat, since the simple
prime 5 already uses the full contribution to the simple prime 3. -/
private theorem binary_repeat {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hm : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ 2^(padicValNat 2 n)+1 → q ∈ S := by
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from by clear * - h32; omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS htwo
  obtain ⟨_, seed, unique, _, _, _, _, _⟩ := facts hP hK E
  have out (q : ℕ) (hq : q < 128) : q ∉ S := fun hs => (not_le.mpr hq) (hm q hs)
  have h5mem := (hmem 5).mpr ⟨by norm_num, by decide, h5, out 5 (by decide)⟩
  intro q hp hq2 hq5 hq3 hd
  by_contra hout
  exact hq5 (unique 3 (by norm_num) (by decide) (out 3 (by decide)) q (seed q hp hq2 hout hd)
    5 h5mem (by clear * - hq3; omega) (by decide))

theorem unitary_tower {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hm : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n) (h32 : padicValNat 2 n % 32 = 16)
    (hlim : S.card ≤ 20) (hthick : 2501 / 2500 < ∏ q ∈ S, (1 + 5 / (q : ℚ))) :
    let a := padicValNat 2 n
    padicValNat 65537 a + 2 ≤ S.card ∧
      ∃ T : Finset ℕ, T ⊆ S ∧ 65537 ∈ T ∧ T.card = padicValNat 65537 a + 1 ∧
        ∀ q ∈ T, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2^a+1 ∧ (q = 65537 ∨ 2097184 ∣ q-1) := by
  apply tower_support h32 hlim hthick (binary_repeat h hS hm h5 h32)
  intro q hp hq hd
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.direct_order_dvd
    (k := 4) hp hq (by clear * - h32; omega) hd

private theorem binary_F_valuation {a : ℕ} (h32 : a % 32 = 16) :
    padicValNat 65537 (2^a+1) = padicValNat 65537 a + 1 := by
  let : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let u := a / 16
  have hau : a = 16 * u := by dsimp [u]; omega
  have hodd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have hv := padicValNat.pow_add_pow (p := 65537) (x := 2 ^ 16) (y := 1)
    (by decide) (by decide) (by decide) hodd
  rw [hau, pow_mul, padicValNat.mul (by decide) hodd.pos.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬65537 ∣ 16), zero_add]
  simpa only [one_pow, show 2 ^ 16 + 1 = 65537 by decide, padicValNat_self, Nat.add_comm 1] using hv

-- The two Lucas certificates and the explicit binary divisor are taken from
-- Erdos1052H4Seeds.prime_seed_big in the merged H1.R3.H1.R1.H4.R1 branch.
private theorem prime_seed_aux : Nat.Prime 2044886627599 := by
  apply lucas_primality _ (6 : ZMod 2044886627599)
  · reduce_mod_char
  · intro q hq hd
    have hf : (2044886627599 : ℕ)-1=2*3*211*1103*1464401 := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with (((hd|hd)|hd)|hd)|hd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
      reduce_mod_char
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
      reduce_mod_char
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 211)).mp hd
      reduce_mod_char
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1103)).mp hd
      reduce_mod_char
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1464401)).mp hd
      reduce_mod_char
      decide

private lemma prime_seed_big : Nat.Prime 654471389407226137454356677313 := by
  apply lucas_primality _ (11 : ZMod 654471389407226137454356677313)
  · reduce_mod_char
  · intro q hq hd
    have hf : (654471389407226137454356677313 : ℕ)-1=2^6*3*331*1499*51263*65537*2044886627599 := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul] at hd
    obtain ((((((hd|hd)|hd)|hd)|hd)|hd)|hd) := hd
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 331)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1499)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 51263)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 65537)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq prime_seed_aux).mp hd
      subst q
      reduce_mod_char
      decide

/-- A prime outside every tower layer is forced by 11 dividing its successor. -/
theorem extra_repeated {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hm : ∀ z ∈ S, 128 ≤ z) (h11 : ¬11 ∣ n) (h32 : padicValNat 2 n % 32 = 16)
    (hF : 65537 ∣ padicValNat 2 n) : 654471389407226137454356677313 ∈ S := by
  let P₀ : ℕ := 654471389407226137454356677313
  have hp : P₀.Prime := prime_seed_big
  have hd : P₀ ∣ 2^(padicValNat 2 n)+1 := by
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1.lift_odd_dvd (d := 1048592)
    · clear * - h32 hF
      omega
    · decide +kernel
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from by clear * - h32; omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS htwo
  obtain ⟨forward, seed, _, _, _, _, _, _⟩ := facts hP hK E
  have h11out : 11 ∉ S := fun h => (by decide : ¬128 ≤ 11) (hm 11 h)
  by_contra hout
  have hmemP := seed P₀ hp (by decide) hout hd
  exact h11 ((hmem 11).mp (forward 11 (by decide) (by decide) h11out P₀ hmemP (by decide))).2.2.1

theorem larger_support {a : ℕ} {S T : Finset ℕ} (hs : T ⊆ S) (hF : 65537 ∈ T)
    (hT : ∀ q ∈ T, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2^a+1 ∧ (q = 65537 ∨ 2097184 ∣ q-1))
    (hbig : 654471389407226137454356677313 ∈ S) (hlim : S.card ≤ 20)
    (hthick : 2501 / 2500 < ∏ q ∈ S, (1+5/(q : ℚ))) : T.card + 2 ≤ S.card := by
  let p : ℕ := 654471389407226137454356677313
  have hout : p ∉ T := fun hp => (by decide : ¬p % 3 = 2) (hT p hp).2.1
  have hs' : insert p T ⊆ S := Finset.insert_subset hbig hs
  have hlt := tower_proper hs' (Finset.mem_insert_of_mem hF) hlim (fun q hq hn => by
    rcases Finset.mem_insert.mp hq with rfl | hm
    · decide
    · have hh := (hT q hm).2.2.2.resolve_left hn
      have hb := (hT q hm).1.two_le
      clear * - hh hb
      omega) hthick
  rw [Finset.card_insert_of_notMem hout] at hlt
  omega

/-- Bound the exponent when the binary factor supplies a single copy of 65537. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 32 = 1 →
    32 ∣ orderOf (2 : ZMod r) → ¬ 64 ∣ orderOf (2 : ZMod r) →
    ¬ 3 ∣ orderOf (2 : ZMod r) → ¬ 7 ∣ orderOf (2 : ZMod r) →
    ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
      let e := n.factorization 65537
      Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ a →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ a + 1 →
      a % 32 = 16 → ¬ 3 ∣ a → ¬ 7 ∣ a →
      65537 ∈ S → 16 ∣ e →
      e % 64 ≠ 32 → e % 128 ≠ 64 →
      r ∉ ({19841, 85313, 217409, 233921} : Finset ℕ) →
      (∀ d ∈ [2480, 21328, 54352, 58480], a % (2 * d) ≠ d) → 2 ≤ S.card →
      (a % 37600 = 18800 → 7 ≤ S.card) →
      128 ∣ e → ¬65537 ∣ a → padicValNat 65537 (2^a+1) = 1 → a ≤ A

/-- For a positive Fermat valuation, bound the quotient left after removing
the Fermat power, given the associated set of repeated prime factors. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 32 = 1 →
    32 ∣ orderOf (2 : ZMod r) → ¬ 64 ∣ orderOf (2 : ZMod r) →
    ¬ 3 ∣ orderOf (2 : ZMod r) → ¬ 7 ∣ orderOf (2 : ZMod r) →
    ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
      let e := n.factorization 65537
      Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ a →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ a + 1 →
      a % 32 = 16 → ¬ 3 ∣ a → ¬ 7 ∣ a →
      65537 ∈ S → 16 ∣ e →
      e % 64 ≠ 32 → e % 128 ≠ 64 →
      r ∉ ({19841, 85313, 217409, 233921} : Finset ℕ) →
      (∀ d ∈ [2480, 21328, 54352, 58480], a % (2 * d) ≠ d) → 2 ≤ S.card →
      (a % 37600 = 18800 → 7 ≤ S.card) →
      128 ∣ e → let k := padicValNat 65537 a
      0 < k → k + 3 ≤ S.card →
      (∃ T : Finset ℕ, T ⊆ S ∧ 65537 ∈ T ∧ T.card = k + 1 ∧
        ∀ q ∈ T, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2^a+1 ∧ (q = 65537 ∨ 2097184 ∣ q-1)) →
      a / 65537^k ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro hOne hTwo r hrmax hrmin hrmod hrord hno64 hn3 hn7
  obtain ⟨A, b₁⟩ := hOne r hrmax hrmin hrmod hrord hno64 hn3 hn7
  obtain ⟨B, b₂⟩ := hTwo r hrmax hrmin hrmod hrord hno64 hn3 hn7
  refine ⟨max A (B * 65537^17), ?_⟩
  intro n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h991 h1783 ha80 hthick hcard hrS hseed hmod hna3 hna7 hF hF16 hF32 hF64
        hrout hres htwo hseven h128
  let a := padicValNat 2 n
  let k := padicValNat 65537 a
  let : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have ha0 : a ≠ 0 := by dsimp [a]; clear * - ha80; omega
  by_cases hz : k = 0
  · have hnd : ¬65537 ∣ a := by
      intro hd
      have hh : 1 ≤ k := (padicValNat_dvd_iff_le ha0).mp (by simpa using hd)
      clear * - hh hz
      omega
    have hv : padicValNat 65537 (2^a+1) = 1 := by
      rw [binary_F_valuation hmod]; change k + 1 = 1; rw [hz]
    exact (b₁ n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h991 h1783 ha80 hthick hcard hrS hseed hmod hna3 hna7 hF hF16 hF32 hF64
        hrout hres htwo hseven h128 hnd hv).trans (le_max_left _ _)
  · obtain ⟨hkc, hT⟩ := unitary_tower hn hS (fun z hz => (hSmin z hz).1) h5 hmod hcard hthick
    change k+2 ≤ S.card at hkc
    have h11 : ¬11 ∣ n := by
      intro hd
      have hh := hsmall 11 (by decide) hd (by decide)
      clear * - hh
      omega
    have hFdiv : 65537 ∣ a := dvd_of_one_le_padicValNat (show 1 ≤ k from Nat.pos_of_ne_zero hz)
    have hbig := extra_repeated hn hS (fun z hz => (hSmin z hz).1) h11 hmod hFdiv
    obtain ⟨T, hsT, hFT, hcT, hpT⟩ := hT
    have hstrong := larger_support hsT hFT hpT hbig hcard hthick
    change T.card = k+1 at hcT
    rw [hcT] at hstrong
    have hq := b₂ n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h991 h1783 ha80 hthick hcard hrS hseed hmod hna3 hna7 hF hF16 hF32 hF64
        hrout hres htwo hseven h128 (Nat.pos_of_ne_zero hz) hstrong ⟨T, hsT, hFT, hcT, hpT⟩
    change a / 65537^k ≤ B at hq
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 65537) (show k ≤ 17 by clear * - hstrong hcard; omega)
    have hd : 65537^k ∣ a := pow_padicValNat_dvd
    change a ≤ _
    exact (calc
      a = (a / 65537^k) * 65537^k := (Nat.div_mul_cancel hd).symm
      _ ≤ B * 65537^17 := Nat.mul_le_mul hq hpow).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1
