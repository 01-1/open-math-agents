import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1
import Mathlib.FieldTheory.Finite.Basic

/-!
In the lower direct-seed branch of Erdős 1052, let a be the exponent of
two in n. The cases a = 64u and a = 256u with u odd are impossible.
At index six the two prime factors of the sixth Fermat number repeat.
Admissibility bounds the reciprocal sum of all repeated odd primes,
and a finite order calculation controls the primes below 280000.
At index eight the finite order calculation and forced large factors
give a separate contradiction. Both upper bounds contradict the
necessary rate of more than 176 parts per million in #57115.

The remaining steps concern a = 16u and a = 128u. We use the direct
branch and rate inequality from @rodolfoquint's #57115, the ten-prime
bound based on @drdedge's #43421 and @sanchan's #24494, and the order
argument from #65535. The Lucas certificate for the larger Fermat
factor is due to @adammcarter and is reproduced in #54736.
-/

namespace LowerDirectOrder

theorem neg_one_at_odd_part {p t v b mult : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ht : Odd t) (hv : Odd v) (hmul : p - 1 ∣ b * v * (2*mult))
    (hcop : t.Coprime mult) (hd : p ∣ 2^(b*t)+1) : p ∣ 2^(b*v)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hn : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hn)
    omega
  let x := (2 : ZMod p)^(b*v)
  have hneg : (2 : ZMod p)^(b*t) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : x^t = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hneg, hv.neg_one_pow]
  have hxt : (x^2)^t = 1 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul, hx, neg_one_sq]
  have hxp : (x^2)^mult = 1 := by
    dsimp [x]
    rw [← pow_mul, ← pow_mul]
    obtain ⟨k,hk⟩ := hmul
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxt) (orderOf_dvd_of_pow_eq_one hxp)
  rw [hcop.gcd_eq_one] at ho
  have hx2 : x^2 = 1 := by simpa using (orderOf_dvd_iff_pow_eq_one.mp ho)
  obtain ⟨k,hk⟩ := ht
  rw [hk,pow_succ,pow_mul,hx2,one_pow,one_mul] at hx
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x + 1 = 0
  rw [hx, neg_add_cancel]

end LowerDirectOrder

/- Arithmetic certificates for the exact dyadic-index-eight seed. -/

namespace DirectEight

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem menu_eight {p u : ℕ} (hp : p.Prime) (h2 : 2 < p) (hlt : p < 280000)
    (hu : Odd u) (hd : p ∣ 2^(256*u)+1) :
    p ∈ ({13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,
          119809,151553,187393,228353,242689} : Finset ℕ) := by
  let C : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,
    101377,119809,151553,187393,228353,242689}
  let pass (j : ℕ) : Bool :=
    let q := 512*j+1
    let v := j / j.gcd 1024
    decide (j ≠ 0 → v % 2 = 1 ∧ q-1 ∣ 256*v*2048 ∧ (q ∣ 2^(256*v)+1 → q ∈ C))
  have tab : (List.range 547).all pass = true := by
    dsimp only [pass, C]
    decide +kernel
  have hd' : p ∣ (2^u)^(2^8)+1 := by
    simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have eq : p=512*j+1 := by omega
  have hr := List.all_eq_true.mp tab j (List.mem_range.mpr (by omega))
  simp only [pass, decide_eq_true_eq] at hr
  rw [← eq] at hr
  have nonzero : j ≠ 0 := by intro h; subst j; simp at eq; omega
  obtain ⟨ho,hm,hc⟩ := hr nonzero
  exact hc (LowerDirectOrder.neg_one_at_odd_part (mult:=1024) hp h2 hu ⟨(j / j.gcd 1024)/2, by omega⟩ hm ((Nat.coprime_two_right.mpr hu).pow_right 10) hd)

private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^256)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^256)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(256*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^256)^(u%k))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k, Nat.mod_lt _ hk⟩ hr
  rw [← Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

theorem no_thirteen {S : Finset ℕ} {u : ℕ} (h13 : ¬13 ∣ u)
    (pure : ∀ z∈S, z<280000 → z∣2^(256*u)+1) :
    13313∉S ∧ 39937∉S ∧ 119809∉S := by
  refine ⟨fun h => h13 (period_dvd (p:=13313) (k:=26) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (pure _ h (by decide))), ?_, ?_⟩
  · intro h
    exact h13 (period_dvd (p:=39937) (k:=26) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (pure _ h (by decide)))
  · intro h
    exact h13 (period_dvd (p:=119809) (k:=234) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (pure _ h (by decide)))

private theorem odd_lift {c v : ℕ} (hv : Odd v) : 2^c+1 ∣ 2^(c*v)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^c : ℕ) 1 hv
  simpa only [one_pow, pow_mul] using h

private theorem odd_quot {d u : ℕ} (hu : Odd u) (hd : d ∣ u) :
    ∃ v, u=d*v ∧ Odd v := by
  obtain ⟨v,hv⟩ := hd
  refine ⟨v,hv,?_⟩
  rw [hv] at hu
  exact (Nat.odd_mul.mp hu).2

theorem partner37 {S : Finset ℕ} {u : ℕ} (hu : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^(256*u)+1)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(256*u)+1 → p∈S)
    (h : 37889∈S) : 151553∈S := by
  have h37 : 37 ∣ u := period_dvd (p:=37889) (k:=74) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (pure _ h (by decide))
  obtain ⟨v,hv,hodd⟩ := odd_quot hu h37
  apply rep _ (by norm_num) (by decide) (by decide)
  rw [hv, ← Nat.mul_assoc]
  exact (by decide +kernel : 151553 ∣ (2:ℕ)^(256*37)+1).trans (odd_lift hodd)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem large_rows : (List.range 1954).all (fun j =>
    decide (j = 0 ∨ (¬ 512*j+1 ∣ (2^256+1 : ℕ)) ∧ ¬512*j+1 ∣ ((2^3328+1)/((2^256+1)*13313*39937) : ℕ))) = true := by
  decide +kernel

private theorem large_factor {p : ℕ} (hp : p.Prime) (hd : p ∣ (2^256+1 : ℕ) ∨ p ∣ ((2^3328+1)/((2^256+1)*13313*39937) : ℕ)) :
    1000000 ≤ p := by
  have hwhole : p ∣ (2^13)^(2^8)+1 := by
    rcases hd with ha | hb
    · exact ha.trans (by decide +kernel : (2^256+1 : ℕ) ∣ (2^13)^(2^8)+1)
    · exact hb.trans (by decide +kernel : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ (2^13)^(2^8)+1)
  have h2 : p ≠ 2 := by
    rintro rfl
    exact (by decide +kernel : ¬2 ∣ (2^13)^(2^8)+1) hwhole
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by have := hp.two_le; omega) hwhole
  norm_num at hj
  have eq : p=512*j+1 := by omega
  by_contra! hsmall
  have hrow := List.all_eq_true.mp large_rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hrow
  rcases hrow with hzero | hbad
  · have := hp.two_le
    omega
  · rw [← eq] at hbad
    exact hd.elim hbad.1 hbad.2

theorem large_pair {S : Finset ℕ} {u : ℕ} (hu : Odd u) (h13 : 13 ∣ u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(256*u)+1 → p∈S) :
    ∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ 1000000 ≤ r ∧ 1000000 ≤ s := by
  obtain ⟨r,hpr,hr,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 (2^256+1 : ℕ) (by decide +kernel)
  obtain ⟨s,hps,hs,hs3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) (by decide +kernel)
  have lr := large_factor hpr (.inl hr)
  have ls := large_factor hps (.inr hs)
  have hrS := rep r hpr (by omega) hr3 (hr.trans (odd_lift hu))
  obtain ⟨v,hv,hodd⟩ := odd_quot hu h13
  have hd : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ 2^(256*u)+1 := by
    rw [hv, ← Nat.mul_assoc]
    exact (by decide +kernel : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ (2:ℕ)^(256*13)+1).trans (odd_lift hodd)
  have hsS := rep s hps (by omega) hs3 (hs.trans hd)
  refine ⟨r,hrS,s,hsS,?_,lr,ls⟩
  rintro rfl
  have hg := Nat.dvd_gcd hr hs
  rw [show (2^256+1 : ℕ).gcd ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) = 1 by decide +kernel] at hg
  exact hpr.not_dvd_one hg

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem seed_repeats {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (floor : ∀z∈S,2100≤z) :
    ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^padicValNat 2 n+1 → p∈S := by
  intro p hpr h5p hmod hd
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨_,seed,unique,_⟩ := facts hP hK E
  by_contra hpS
  have hm := seed p hpr (by omega) hpS hd
  have m5 : 5 ∈ P := (hmem _).mpr ⟨by norm_num, by decide, h5, big_notMem floor (by decide)⟩
  have h3 : 3 ∣ p+1 := by omega
  have he := unique 3 (by norm_num) (by decide) (big_notMem floor (by decide))
    p hm 5 m5 h3 (by decide)
  omega

end DirectEight

namespace LowIndexRate

private theorem product_loss (S : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ z ∈ S, 0 ≤ x z) :
    (∏ z ∈ S, (1+x z)) - 1 ≤ (∏ z ∈ S, (1+x z)) * ∑ z ∈ S, x z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₀ : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have h₁ := hx a (Finset.mem_insert_self ..)
    have hp : 0 ≤ ∏ z ∈ s, (1+x z) :=
      Finset.prod_nonneg (fun z hz => by linarith only [h₀ z hz])
    have hs : 0 ≤ ∑ z ∈ s, x z := Finset.sum_nonneg h₀
    have extra := mul_nonneg (mul_nonneg h₁ hp)
      (add_nonneg h₁ hs)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith only [ih h₀, extra]

/-- Linear upper bound on the discounted rate. -/
theorem linear_rate (S : Finset ℕ) (hcard : S.card ≤ 10) (hfloor : ∀ z ∈ S, 7000 ≤ z) :
    let c : ℚ := 4/3*(7866/7862)
    let d := fun z : ℕ => c/z-2/(3*(z:ℚ)-2)
    let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) - (if z%3=2 then d z else 0)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - (∑ z ∈ S.filter (fun z => z%3=2), d z) ≤
      ∑ z ∈ S, w z := by
  intro c d w
  let x := fun z : ℕ => (1:ℚ)/((z:ℚ)-1)
  have floorQ (z : ℕ) (hz : z ∈ S) : (7000:ℚ) ≤ z := by exact_mod_cast hfloor z hz
  have hnon (z : ℕ) (hz : z ∈ S) : 0 ≤ x z :=
    div_nonneg zero_le_one (by linarith only [floorQ z hz])
  have bound (z : ℕ) (hz : z ∈ S) : x z ≤ 1/6999 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [floorQ z hz])
  have hprod : (∏ z ∈ S, (1+x z)) ≤ (501:ℚ)/500 := by
    calc
      _ ≤ ∏ _z ∈ S, (1+(1:ℚ)/6999) :=
        Finset.prod_le_prod (fun z hz => by linarith only [hnon z hz])
          (fun z hz => by linarith only [bound z hz])
      _ = (1+1/6999 : ℚ)^S.card := by simp
      _ ≤ (1+1/6999 : ℚ)^10 := pow_le_pow_right₀ (by norm_num) hcard
      _ ≤ _ := by norm_num
  have eqprod : (∏ z ∈ S, (z:ℚ)/(z-1)) = ∏ z ∈ S, (1+x z) := by
    apply Finset.prod_congr rfl
    intro z hz
    have hn : (z:ℚ)-1 ≠ 0 := by linarith only [floorQ z hz]
    dsimp only [x]
    field_simp
    ring
  have hb := (product_loss S x hnon).trans
    (mul_le_mul_of_nonneg_right hprod (Finset.sum_nonneg hnon))
  rw [eqprod]
  simp only [w, Finset.sum_sub_distrib, Finset.sum_filter]
  apply sub_le_sub_right
  calc
    _ ≤ c*((501/500)*∑ z ∈ S, x z) := mul_le_mul_of_nonneg_left hb (by norm_num [c])
    _ = ∑ z ∈ S, (501/500)*c/((z:ℚ)-1) := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [x]
      ring

/-- Pad the sum to k slots at rate m; only the positive excess on Q is charged. -/
theorem slots (S Q : Finset ℕ) (w : ℕ → ℚ) (m : ℚ) (k : ℕ)
    (hc : S.card ≤ k) (hm : 0 ≤ m) (hout : ∀ z ∈ S, z ∉ Q → w z ≤ m) :
    ∑ z ∈ S, w z ≤ k*m + ∑ z ∈ Q, max (w z-m) 0 := by
  classical
  have h := Finset.sum_le_sum (s:=S) (g:=fun z => m +
    (if z∈Q then max (w z-m) 0 else 0)) (f:=w) (fun z hz => by
      split_ifs with h
      · linarith only [le_max_left (w z-m) (0:ℚ)]
      · linarith only [hout z hz h])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (S.card:ℚ) ≤ k) hm)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => le_max_right _ _)))

theorem tail_weight (z L : ℕ) (hL : 2 ≤ L) (hz : L ≤ z) :
    let c : ℚ := 4/3*(7866/7862)
    (501/500)*c/((z:ℚ)-1) - (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0) ≤
      (501/500)*c/((L:ℚ)-1) := by
  intro c
  have h₁ : (2:ℚ) ≤ L := by exact_mod_cast hL
  have h₂ : (L:ℚ) ≤ z := by exact_mod_cast hz
  have ht : (501/500)*c/((z:ℚ)-1) ≤ (501/500)*c/((L:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by linarith) (by linarith)
  have hd : 2/(3*(z:ℚ)-2) ≤ c/z := by
    calc _ ≤ 1/(z:ℚ) := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
         _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [c]) (by linarith)
  split_ifs <;> linarith

end LowIndexRate
namespace LowIndexRate

theorem reserve (S Q T : Finset ℕ) (w : ℕ → ℚ) (m : ℚ) (k : ℕ)
    (hT : T ⊆ S) (hc : (S \ T).card ≤ k) (hm : 0 ≤ m)
    (cover : ∀ z ∈ S, z < 280000 → z ∉ T → z ∈ Q)
    (tail : ∀ z : ℕ, 280000 ≤ z → w z ≤ m) :
    ∑ z ∈ S, w z ≤ (k*m + ∑ z ∈ Q, max (w z-m) 0) + ∑ z ∈ T, w z := by
  have h := slots (S \ T) Q w m k hc hm (by
    intro z hz hn
    apply tail
    by_contra! hl
    exact hn (cover z (Finset.mem_sdiff.mp hz).1 hl (Finset.mem_sdiff.mp hz).2))
  calc _ = (∑ z ∈ S \ T, w z) + ∑ z ∈ T, w z := (Finset.sum_sdiff hT).symm
       _ ≤ _ := add_le_add h (le_refl _)

end LowIndexRate

namespace LowIndexRate

theorem eight_rate (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈
        ({13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689} : Finset ℕ))
    (cases8 : (13313 ∉ S ∧ 39937 ∉ S ∧ 119809 ∉ S) ∨
      (∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ 1000000 ≤ r ∧ 1000000 ≤ s ∧ (37889 ∈ S → 151553 ∈ S))) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689}
  let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) -
    (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  have low : ∀ z ∈ M, 13313 ≤ z := by dsimp only [M]; decide +kernel
  have floor (z : ℕ) (hz : z ∈ S) : 13313 ≤ z := by
    by_cases hl : z < 280000
    · exact low z (cover z hz hl)
    · exact (by decide : 13313 ≤ 280000).trans (Nat.le_of_not_gt hl)
  apply lt_of_le_of_lt (linear_rate S hc (fun z hz => (by decide : 7000 ≤ 13313).trans (floor z hz)))
  change ∑ z ∈ S, w z < 176/1000000
  have tail (z : ℕ) (hz : 280000 ≤ z) : w z ≤ (501/500)*c/279999 :=
    by simpa only [Nat.cast_ofNat, show (280000:ℚ)-1=279999 by norm_num] using (tail_weight z 280000 (by decide) hz)
  rcases cases8 with ⟨h13,h39,h119⟩ | ⟨r,hr,s,hs,hrs,hrL,hsL,hpartner⟩
  · let Q := ((M.erase 13313).erase 39937).erase 119809
    let m : ℚ := 1/200000
    have h := reserve S Q ∅ w m 10 (Finset.empty_subset _) (by simpa using hc)
      (by norm_num [m]) (by
        intro z hz hl _
        simp only [Q, Finset.mem_erase]
        exact ⟨fun he => h119 (he ▸ hz),fun he => h39 (he ▸ hz),
          fun he => h13 (he ▸ hz),cover z hz hl⟩)
      (fun z hz => (tail z hz).trans (by norm_num [m,c]))
    exact h.trans_lt (by dsimp only [Q,M,m,w,c]; decide +kernel)
  · let big : ℚ := (501/500)*c/999999
    have wr : w r ≤ big := by simpa only [Nat.cast_ofNat, show (1000000:ℚ)-1=999999 by norm_num] using (tail_weight r 1000000 (by decide) hrL)
    have ws : w s ≤ big := by simpa only [Nat.cast_ofNat, show (1000000:ℚ)-1=999999 by norm_num] using (tail_weight s 1000000 (by decide) hsL)
    by_cases h37889 : 37889 ∈ S
    · let Q := M.erase 151553
      let T : Finset ℕ := {r,s,151553}
      let m : ℚ := 1/80000
      have hrn : r ≠ 151553 := by omega
      have hsn : s ≠ 151553 := by omega
      have inc : T ⊆ S := Finset.insert_subset hr (Finset.insert_subset hs
        (Finset.singleton_subset_iff.mpr (hpartner h37889)))
      have tc : T.card = 3 := by simp [T, hrs, hrn, hsn]
      have card : (S \ T).card ≤ 7 := by rw [Finset.card_sdiff_of_subset inc, tc]; omega
      have h := reserve S Q T w m 7 inc card (by norm_num [m]) (by
        intro z hz hl hout
        apply Finset.mem_erase.mpr
        refine ⟨?_,cover z hz hl⟩
        rintro rfl
        exact hout (by simp [T]))
        (fun z hz => (tail z hz).trans (by norm_num [m,c]))
      have cost : ∑ z ∈ T, w z ≤ 2*big + w 151553 := by
        simp only [T, Finset.sum_insert (by simp [hrs,hrn] : r ∉ ({s,151553}:Finset ℕ)),
          Finset.sum_insert (by simpa using hsn : s ∉ ({151553}:Finset ℕ)), Finset.sum_singleton]
        linarith only [wr,ws]
      apply h.trans_lt
      apply lt_of_le_of_lt (add_le_add (le_refl _) cost)
      dsimp only [Q,M,m,w,c,big]; decide +kernel
    · let Q := M.erase 37889
      let T : Finset ℕ := {r,s}
      let m : ℚ := 1/125000
      have inc : T ⊆ S := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hs)
      have tc : T.card = 2 := by simp [T,hrs]
      have card : (S \ T).card ≤ 8 := by rw [Finset.card_sdiff_of_subset inc,tc]; omega
      have h := reserve S Q T w m 8 inc card (by norm_num [m]) (by
        intro z hz hl _
        exact Finset.mem_erase.mpr ⟨fun he => h37889 (he ▸ hz),cover z hz hl⟩)
        (fun z hz => (tail z hz).trans (by norm_num [m,c]))
      have cost : ∑ z ∈ T, w z ≤ 2*big := by
        simp only [T, Finset.sum_insert (by simpa using hrs : r ∉ ({s}:Finset ℕ)), Finset.sum_singleton]
        linarith only [wr,ws]
      apply h.trans_lt
      apply lt_of_le_of_lt (add_le_add (le_refl _) cost)
      dsimp only [Q,M,m,w,c,big]; decide +kernel

end LowIndexRate

namespace LowerDirect

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem least_rate (p q : Prop) [Decidable p] [Decidable q] :
    (176 : ℚ)/1000000 ≤ (if p then (if q then 176 else 361) else if q then 239 else 424)/1000000 := by
  split_ifs <;> norm_num

theorem two_of_floor {S : Finset ℕ} (floor : ∀ z ∈ S, 13313 ≤ z)
    (thick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ))) : 2 ≤ S.card := by
  by_contra! h
  have hb : (∏ z ∈ S, (1+5/(z:ℚ))) ≤ (1+5/13313 : ℚ)^1 := by
    calc _ ≤ ∏ _z ∈ S, (1+5/13313 : ℚ) := by
              apply Finset.prod_le_prod (fun z _ => by positivity)
              intro z hz
              have hh : (13313:ℚ) ≤ z := by exact_mod_cast floor z hz
              have := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5)
                (by norm_num : (0:ℚ)<13313) hh
              linarith only [this]
         _ = (1+5/13313 : ℚ)^S.card := by simp
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge (hb.trans (by norm_num))) thick

theorem impossible_eight {n : ℕ} {S : Finset ℕ} {u : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48 ≤ padicValNat 2 n)
    (thick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hc : S.card ≤ 10) (eqn : padicValNat 2 n = 256*u) (odd : Odd u)
    (pure : ∀z∈S, z<280000 → z∣2^(padicValNat 2 n)+1) : False := by
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1,(adm z hz).1,(adm z hz).2⟩) fat
  have pp : ∀z∈S, z<280000 → z∣2^(256*u)+1 := by simpa only [eqn] using pure
  have hrep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [eqn] at hrep
  let M : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689}
  have cover (z : ℕ) (hz : z∈S) (hl : z<280000) : z∈M :=
    DirectEight.menu_eight ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
      hl odd (pp z hz hl)
  have base : ∀z∈M, 13313 ≤ z := by dsimp only [M]; decide +kernel
  have fl (z : ℕ) (hz : z∈S) : 13313 ≤ z := by
    by_cases hl : z<280000
    · exact base z (cover z hz hl)
    · exact (by decide : 13313≤280000).trans (Nat.le_of_not_gt hl)
  have hi := LowIndexRate.eight_rate S hc cover (by
    by_cases h13 : 13∣u
    · obtain ⟨r,hr,s,hs,ne,hrL,hsL⟩ := DirectEight.large_pair odd h13 hrep
      exact Or.inr ⟨r,hr,s,hs,ne,hrL,hsL, DirectEight.partner37 odd pp hrep⟩
    · exact Or.inl (DirectEight.no_thirteen h13 pp))
  have lo := KernelRestriction.necessary (L:=7000) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    (two_of_floor fl thick) (Or.inr rfl) (fun z hz => (by decide : 7000≤13313).trans (fl z hz))
    (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2)
  exact (not_lt_of_ge hi.le) ((least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

theorem dyadic_cases {a : ℕ} (h16 : 16∣a) (hne : a%64≠32) (h512 : ¬512∣a) :
    (∃ u, a=16*u ∧ Odd u) ∨ (∃ u, a=64*u ∧ Odd u) ∨
      (∃ u, a=128*u ∧ Odd u) ∨ (∃ u, a=256*u ∧ Odd u) := by
  by_cases h32 : 32∣a
  · have h64 : 64∣a := by omega
    by_cases h128 : 128∣a
    · by_cases h256 : 256∣a
      · exact Or.inr (Or.inr (Or.inr ⟨a/256,by omega,a/512,by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a/128,by omega,a/256,by omega⟩))
    · exact Or.inr (Or.inl ⟨a/64,by omega,a/128,by omega⟩)
  · exact Or.inl ⟨a/16,by omega,a/32,by omega⟩

private theorem base_component {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    {q : ℕ} (hp : q.Prime) (hodd : q≠2) (hd : q ∣ 2^(padicValNat 2 n)+1) : q ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun z : ℕ => 1+z^n.factorization z) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at hprod
  exact (hp.dvd_mul.mp (hd.trans hprod)).resolve_left (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))

private theorem seed_multiple {d u q : ℕ} (odd : Odd u) (hd : q∣2^d+1) : q∣2^(d*u)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^d : ℕ) 1 odd
  rw [one_pow, ← pow_mul] at h
  exact hd.trans h

theorem four_restrictions {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2∣n)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(padicValNat 2 n)+1 → p∈S)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (eqn : padicValNat 2 n = 16*u) (odd : Odd u) :
    65537 ∈ S ∧ ¬3∣u ∧ ¬7∣u := by
  have block (p d : ℕ) (hp : p.Prime) (hodd : p≠2) (bad : ¬p∣n)
      (base : p ∣ 2^(16*d)+1) : ¬ d∣u := by
    rintro ⟨v,hv⟩
    have ov : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
    apply bad
    apply base_component hn h2 hp hodd
    rw [eqn,hv,← Nat.mul_assoc]
    exact seed_multiple ov base
  refine ⟨rep 65537 (by norm_num) (by decide) (by decide) (by rw [eqn]; exact seed_multiple odd (by decide : 65537∣2^16+1)),?_,?_⟩
  · refine block 193 3 (by norm_num) (by decide) ?_ (by decide)
    intro h
    exact (by decide : ¬(193=2 ∨ 193=3 ∨ 193=5 ∨ 193=7 ∨ 193=19 ∨ 193=31 ∨ 193=223 ∨ 193=991 ∨ 193=1783)) (small 193 (by norm_num) h (by decide))
  · refine block 449 7 (by norm_num) (by decide) ?_ (by decide)
    intro h
    exact (by decide : ¬(449=2 ∨ 449=3 ∨ 449=5 ∨ 449=7 ∨ 449=19 ∨ 449=31 ∨ 449=223 ∨ 449=991 ∨ 449=1783)) (small 449 (by norm_num) h (by decide))

end LowerDirect

namespace DirectIndexSix

/-- The odd order of 2^64 modulo 137089 excludes it from the binary seed. -/
theorem not_seed_137089 (u : ℕ) : ¬137089 ∣ 2 ^ (64*u) + 1 := by
  intro hd
  have hp : ((2^64 : ℕ)^1071) ≡ 1 [MOD 137089] := by decide +kernel
  have hneg : 137089 ∣ (2^(64*u))^1071 + 1 :=
    hd.trans (by
      have h := Odd.nat_add_dvd_pow_add_pow (2^(64*u)) 1 (by decide : Odd 1071)
      simpa only [one_pow] using h)
  have hreord : (2^(64*u))^1071 = ((2^64)^1071)^u := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_right_comm, Nat.mul_assoc]
  rw [hreord] at hneg
  have himp := ((hp.pow u).add_right 1).dvd_iff (dvd_refl 137089)
  have htwo : 137089 ∣ 2 := by simpa using himp.mp hneg
  exact (by decide : ¬137089 ∣ 2) htwo

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- At index six, the direct-kernel condition forces the smaller F6 factor
to repeat. Its putative simple successor chain would give 5 two sources. -/
theorem forced_274177 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h19 : 19 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (pure : ∀ q ∈ S, q < 280000 → q ∣ 2^padicValNat 2 n + 1)
    (ha : padicValNat 2 n = 64*u) (hu : Odd u) :
    137089 ∉ S ∧ 274177 ∈ S := by
  have h137 : 137089 ∉ S := fun h => not_seed_137089 u (ha ▸ pure _ h (by decide))
  refine ⟨h137, ?_⟩
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS
    (dvd_of_one_le_padicValNat (by omega))
  obtain ⟨child, seed, uniqueParent, _⟩ := facts hP hK E
  have outside (q : ℕ) (hq : q < 128) : q ∉ S := fun h => (not_le.mpr hq) (hmin q h)
  have m19 : 19 ∈ P := (hmem 19).mpr ⟨by decide, by decide, h19, outside 19 (by decide)⟩
  have hd : 274177 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (2^64) 1 hu
    exact (by decide : 274177 ∣ 2^64+1).trans (by simpa only [one_pow] using h)
  by_contra h274
  have p₁ := seed 274177 (by norm_num) (by decide) h274 hd
  have p₂ := child 137089 (by norm_num) (by decide) h137 274177 p₁ (by decide)
  have eq := uniqueParent 5 (by norm_num) (by decide) (outside 5 (by decide))
    137089 p₂ 19 m19 (by decide) (by decide)
  omega

end DirectIndexSix

/- In the direct-seed branch, order and discounted-product bounds restrict the odd cofactor at index seven to four divisibility cases. -/

namespace K7Direct

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rows : (List.range 391).all ((fun b m j : ℕ => let p := 256*j+1; let v := j / j.gcd m; decide (j ≠ 0 → v%2 = 1 ∧ p-1 ∣ b*v*(2*m) ∧ (p ∣ 2^(b*v)+1 → p ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)))) 128 (42^9)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rows3 : (List.range 391).all ((fun b m j : ℕ => let p := 256*j+1; let v := j / j.gcd m; decide (j ≠ 0 → v%2 = 1 ∧ p-1 ∣ b*v*(2*m) ∧ (p ∣ 2^(b*v)+1 → p ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)))) 384 (3570^9)) = true := by decide +kernel

private theorem pool_by_rows {p t j b m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hl : p < 100000)
    (he : p=256*j+1) (ht : Odd t) (hc : t.Coprime m) (hd : p∣2^(b*t)+1)
    (table : (List.range 391).all ((fun b m j : ℕ => let p := 256*j+1; let v := j / j.gcd m; decide (j ≠ 0 → v%2 = 1 ∧ p-1 ∣ b*v*(2*m) ∧ (p ∣ 2^(b*v)+1 → p ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)))) b m)=true) : p∈({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ) := by
  have hrow := List.all_eq_true.mp table j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hrow
  rw [← he] at hrow
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨hv,hm,imp⟩ := hrow hj0
  exact imp (LowerDirectOrder.neg_one_at_odd_part hp hp2 ht ⟨(j/j.gcd m)/2, by omega⟩ hm hc hd)

private theorem kernel_mod {p u : ℕ} (hp : p.Prime) (hp2 : 2<p) (hd : p∣2^(128*u)+1) :
    ∃ j, p=256*j+1 := by
  have hd' : p ∣ (2^u)^(2^7)+1 := by simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  exact ⟨j, by omega⟩

private theorem pool_outside_cases {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hl : p < 100000)
    (hu : Odd u) (h7 : ¬7∣u) (h15 : ¬15∣u) (h9 : ¬9∣u) (h51 : ¬51∣u)
    (hd : p ∣ 2^(128*u)+1) : p ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ) := by
  obtain ⟨j,he⟩ := kernel_mod hp hp2 hd
  by_cases h3 : 3∣u
  · obtain ⟨w,rfl⟩ := h3
    have hwo : Odd w := by exact (Nat.odd_mul.mp hu).2
    have h3w : ¬3∣w := by omega
    have h5w : ¬5∣w := by omega
    have h7w : ¬7∣w := by omega
    have h17w : ¬17∣w := by omega
    have hc3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3w).symm
    have hc5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5w).symm
    have hc7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7w).symm
    have hc17 := ((by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr h17w).symm
    have hc : w.Coprime (3570^9) := by
      apply Nat.Coprime.pow_right
      change w.Coprime (2*3*5*7*17)
      exact (((((Nat.coprime_two_right.mpr hwo).mul_right hc3).mul_right hc5).mul_right hc7).mul_right hc17)
    have hd384 : p ∣ 2^(384*w)+1 := by simpa only [← Nat.mul_assoc] using hd
    exact pool_by_rows hp hp2 hl he hwo hc hd384 rows3
  · have hc : u.Coprime (42^9) := by
      apply Nat.Coprime.pow_right
      change u.Coprime (2 * 3 * 7)
      exact ((Nat.coprime_two_right.mpr hu).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).mul_right
        (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm)
    exact pool_by_rows hp hp2 hl he hu hc hd rows

set_option maxRecDepth 5000 in
private theorem subsets : ∀ R ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ).powerset,
    ((4/3*(7866/7862)) : ℚ)*((∏ z ∈ R, (fun z : ℕ => (z:ℚ)/(z-1)) z) * (fun z : ℕ => (z:ℚ)/(z-1)) 100000^(10-R.card) - 1) -
      (∑ z ∈ R.filter (fun z => z%3=2),(fun z : ℕ => ((4/3*(7866/7862)) : ℚ)/z - 2/(3*(z:ℚ)-2)) z) < 176/1000000 := by decide +kernel

private theorem anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) : (fun z : ℕ => (z:ℚ)/(z-1)) y ≤ (fun z : ℕ => (z:ℚ)/(z-1)) x := by
  have xx : (2:ℚ) ≤ x := by exact_mod_cast hx
  have yy : (x:ℚ) ≤ y := by exact_mod_cast hxy
  apply (div_le_div_iff₀ (by linarith : 0 < (y:ℚ)-1) (by linarith : 0 < (x:ℚ)-1)).mpr
  nlinarith only [yy]

private theorem rate_witness {S : Finset ℕ} (hc : S.card ≤ 10)
    (hmin : ∀ z ∈ S, 2 ≤ z) (hcov : ∀ z ∈ S, z < 100000 → z ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)) :
    ∃ B ⊆ S, (∀ z ∈ B, z%3=2) ∧
      ((4/3*(7866/7862)) : ℚ)*((∏ z ∈ S,(fun z : ℕ => (z:ℚ)/(z-1)) z)-1) - (∑ z ∈ B, (fun z : ℕ => ((4/3*(7866/7862)) : ℚ)/z - 2/(3*(z:ℚ)-2)) z) < 176/1000000 := by
  let R := S ∩ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)
  let B := R.filter fun z => z%3=2
  have hRS : R ⊆ S := Finset.inter_subset_left
  have hRP : R ⊆ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ) := Finset.inter_subset_right
  have hBounds : ∀ z ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ), 19000 ≤ z ∧ z ≤ 100000 := by decide
  have hraw := Erdos1052DirectEnvelope.product_majorant S R (fun z : ℕ => (z:ℚ)/(z-1)) (fun z : ℕ => (z:ℚ)/(z-1)) ((fun z : ℕ => (z:ℚ)/(z-1)) 100000) 10 hc
    ((Finset.card_le_card hRS).trans hc) (by norm_num) (by
      intro p hp
      have h : (2:ℚ) ≤ p := by exact_mod_cast hmin p hp
      exact div_nonneg (by linarith) (by linarith))
    (fun _ _ _ => le_rfl) (by
      intro z hz hzR
      apply anti (by decide : 2 ≤ 100000)
      by_contra! hlt
      exact hzR (Finset.mem_inter.mpr ⟨hz,hcov z hz hlt⟩))
    (fun z hz => anti ((by decide : 2≤19000).trans (hBounds z (hRP hz)).1) (hBounds z (hRP hz)).2)
  have htable := subsets R (Finset.mem_powerset.mpr hRP)
  refine ⟨B, (Finset.filter_subset _ _).trans hRS, fun z hz => (Finset.mem_filter.mp hz).2, ?_⟩
  have hcoef : 0 ≤ ((4/3*(7866/7862)) : ℚ) := by norm_num
  exact lt_of_le_of_lt (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hraw _) hcoef) _)
    htable

set_option maxHeartbeats 1000000 in
theorem forced_k7_cases {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hfat : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hdirect : ∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1)
    (he : padicValNat 2 n = 128*u) (ho : Odd u) : 7∣u ∨ 15∣u ∨ 9∣u ∨ 51∣u := by
  by_cases hu7 : 7∣u
  · exact Or.inl hu7
  by_cases hu15 : 15∣u
  · exact Or.inr (Or.inl hu15)
  by_cases hu9 : 9∣u
  · exact Or.inr (Or.inr (Or.inl hu9))
  by_cases hu51 : 51∣u
  · exact Or.inr (Or.inr (Or.inr hu51))
  exfalso
  have hcov : ∀ z ∈ S, z < 100000 → z ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ) := by
    intro z hz hlt
    have hd := hdirect z hz (hlt.trans (by decide))
    rw [he] at hd
    exact pool_outside_cases ((hS z).mp hz).1 ((by decide : 2 < 128).trans_le (hadm z hz).1)
      hlt ho hu7 hu15 hu9 hu51 hd
  have hmin : ∀ z ∈ S, 19000 ≤ z := by
    have hb : ∀ z ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ), 19000 ≤ z := by decide
    intro z hz
    by_cases hl : z < 100000
    · exact hb z (hcov z hz hl)
    · exact (by decide : 19000 ≤ 100000).trans (Nat.le_of_not_lt hl)
  have h2s := LowerDirect.two_of_floor (fun z hz => (by decide : 13313 ≤ 19000).trans (hmin z hz)) hthick
  have h10 := Erdos1052HighCardinality.thick_card_ten hn hS hadm hfat h3 h5 h7 h19 h31 sm h223 h991 h1783 ha
  obtain ⟨B,hB,hbad,upper⟩ := rate_witness h10 (fun z hz => (by decide : 2 ≤ 19000).trans (hmin z hz)) hcov
  have lo := KernelRestriction.necessary (B:=B) (L:=7000) hn hS hadm hfat h3 h5 h7 h19 h31 sm
    h223 h991 h1783 ha h2s (Or.inr rfl) (fun z hz => (by decide : 7000 ≤ 19000).trans (hmin z hz)) hB hbad
  exact (not_lt_of_ge upper.le) ((LowerDirect.least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

end K7Direct

namespace LowerDirect

/-- The forbidden prime 769 rules out odd cofactors divisible by three at index six. -/
theorem six_not_three {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (eqn : padicValNat 2 n = 64*u) (odd : Odd u) : ¬ 3 ∣ u := by
  rintro ⟨v, hv⟩
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
  have hd : 769 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [eqn, hv, ← Nat.mul_assoc]
    exact seed_multiple ov (by decide : 769 ∣ 2 ^ (64*3) + 1)
  have hn769 := base_component hn h2 (by norm_num : Nat.Prime 769) (by decide) hd
  have h := small 769 (by norm_num) hn769 (by decide)
  omega

end LowerDirect



namespace SixLinear

private theorem sum_lower (S : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ z ∈ S, 0 ≤ x z) :
    1 + ∑ z ∈ S, x z ≤ ∏ z ∈ S, (1 + x z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have hv := hx a (Finset.mem_insert_self ..)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1+x a)*(1+∑ z ∈ s, x z) := by nlinarith only [mul_nonneg hv (Finset.sum_nonneg hs)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (by linarith only [hv])

/-- The admissibility product bounds the reciprocal sum with its actual cardinality. -/
theorem reciprocal_budget {S : Finset ℕ}
    (den : ∀ z ∈ S, S.card+3 ≤ z)
    (fat : ∏ z ∈ S, ((z:ℚ)+1)/((z:ℚ)-2-S.card) ≤ 2101/2097) :
    ((S.card:ℚ)+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097 := by
  let k : ℚ := S.card
  have hk : 0 ≤ k := by positivity
  have sum := sum_lower S (fun z => (k+3) * (1/(z:ℚ))) (fun z _ => by positivity)
  rw [← Finset.mul_sum] at sum
  have prod : (∏ z ∈ S, (1+(k+3)*(1/(z:ℚ)))) ≤ 2101/2097 := by
    refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans fat
    have hzq : k+3 ≤ (z:ℚ) := by dsimp only [k]; exact_mod_cast den z hz
    have hpos : (0:ℚ)<z-2-k := by linarith only [hzq]
    have hfrac := div_le_div_of_nonneg_left (by linarith only [hk] : 0 ≤ k+3) hpos
      (by linarith only [hk] : (z:ℚ)-2-k ≤ z)
    change 1+(k+3)*(1/(z:ℚ)) ≤ (z+1)/(z-2-k)
    calc
      _ = 1+(k+3)/(z:ℚ) := by ring
      _ ≤ 1+(k+3)/((z:ℚ)-2-k) := by linarith only [hfrac]
      _ = _ := by field_simp; ring
  change (k+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097
  linarith only [sum.trans prod]

end SixLinear


namespace SixMenu

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : (List.range 2188).all (fun j : ℕ =>
    let p := 128*j+1
    let m := 78^11
    let v := j / j.gcd m
    decide (j ≠ 0 → v%2 = 1 ∧ p-1 ∣ 64*v*(2*m) ∧ (p ∣ 2^(64*v)+1 → p ∈ ({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,
    107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,
    158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,
    257281,264961,269057,274177,275201,275969} : Finset ℕ)))) = true := by decide +kernel

theorem cover {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hl : p < 280000)
    (ho : Odd u) (h3 : ¬3∣u) (h13 : ¬13∣u) (hd : p ∣ 2^(64*u)+1) : p ∈ ({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,
   107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,
   158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,
   257281,264961,269057,274177,275201,275969} : Finset ℕ) := by
  have hd' : p ∣ (2^u)^(2^6)+1 := by simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have he : p = 128*j+1 := by omega
  have hr := List.all_eq_true.mp rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hr
  rw [← he] at hr
  have hj0 : j ≠ 0 := by omega
  obtain ⟨hv, hm, hmenu⟩ := hr hj0
  have hc : u.Coprime 78 := by
    rw [show 78=2*(3*13) by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨Nat.coprime_two_right.mpr ho, ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm,
      ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr h13).symm⟩
  exact hmenu (LowerDirectOrder.neg_one_at_odd_part hp hp2 ho ⟨(j / j.gcd (78^11))/2, by omega⟩ hm (hc.pow_right 11) hd)

set_option maxRecDepth 4096 in
theorem not_thirteen {u : ℕ} {S : Finset ℕ} (ho : Odd u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p ∣ 2^(64*u)+1 → p∈S)
    (pointwise : ∀ p∈S, 2101*S.card+6299 ≤ 4*p)
    (hb : 274177∈S) (hQ : 67280421310721∈S) : ¬ 13 ∣ u := by
  rintro ⟨v, hv⟩
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ ho)).2
  have seed : 2^832+1 ∣ 2^(64*u)+1 := by
    rw [hv, ← Nat.mul_assoc, show 64*13=832 by decide, pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (2^832 : ℕ) 1 ov
    simpa only [one_pow] using h
  let C : ℕ := (2^832+1)/(2^64+1)/3329
  obtain ⟨r, hprime, hdiv, hmod⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C (by dsimp only [C]; decide +kernel)
  have hr5 : 5 < r := by
    by_contra! h
    have he : r=2 ∨ r=5 := by omega
    rcases he with rfl|rfl
    · exact (by dsimp only [C]; decide +kernel : ¬2∣C) hdiv
    · exact (by dsimp only [C]; decide +kernel : ¬5∣C) hdiv
  have hr := rep r hprime hr5 hmod (hdiv.trans ((by dsimp only [C]; decide +kernel : C ∣ 2^832+1).trans seed))
  have hs := rep 3329 (by norm_num) (by decide) (by decide) ((by decide +kernel : 3329 ∣ 2^832+1).trans seed)
  have h3329 : r ≠ 3329 := by rintro rfl; exact (by dsimp only [C]; decide +kernel : ¬3329∣C) hdiv
  have h274 : r ≠ 274177 := by omega
  have hQn : r ≠ 67280421310721 := by rintro rfl; exact (by dsimp only [C]; decide +kernel : ¬67280421310721∣C) hdiv
  let T : Finset ℕ := {r,3329,274177,67280421310721}
  have hi : T ⊆ S := Finset.insert_subset hr (Finset.insert_subset hs
    (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hQ)))
  have h4 : T.card = 4 := by simp [T, h3329, h274, hQn]
  have hcard := Finset.card_le_card hi
  rw [h4] at hcard
  have h := pointwise 3329 hs
  omega

end SixMenu

/- The larger prime factor of the sixth Fermat number repeats at index six.
The Lucas certificate for its primality is due to adammcarter and is
reproduced in the 64-modulo-128 calculation in PR #54736.
-/

namespace SixWitness

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_Q : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem common {S : Finset ℕ} {u : ℕ} (hu : Odd u)
    (rep : ∀ p : ℕ, p.Prime → 5 < p → p % 3 = 2 → p ∣ 2^(64*u)+1 → p ∈ S) :
    67280421310721 ∈ S := by
  apply rep _ prime_Q (by decide) (by decide)
  have h := Odd.nat_add_dvd_pow_add_pow (2^64 : ℕ) 1 hu
  exact (by decide +kernel : 67280421310721 ∣ (2:ℕ)^64+1).trans
    (by simpa only [one_pow, pow_mul] using h)

end SixWitness

namespace SixRate

/-- Given the two forced Fermat factors, the reciprocal budget penalizes each
menu prime by three fifths of its reciprocal when at least five primes repeat. -/
theorem six_rate (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ ({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ))
    (h274 : 274177 ∈ S) (hQ : 67280421310721 ∈ S)
    (budget : ((S.card:ℚ)+3) * (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/2097) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,257281,264961,269057,274177,275201,275969}
  let w := fun z : ℕ => (501/500)*c/((z:ℚ)-1) -
    (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  let E := fun l m : ℚ => ∑ z ∈ M, max (w z-l*(1/(z:ℚ))-m) 0
  have low : ∀ z ∈ M, 7000 ≤ z := by dsimp only [M]; decide +kernel
  have floor (z : ℕ) (hz : z ∈ S) : 7000 ≤ z := by
    by_cases hl : z < 280000
    · exact low z (cover z hz hl)
    · exact (by decide : 7000 ≤ 280000).trans (Nat.le_of_not_gt hl)
  apply lt_of_le_of_lt (LowIndexRate.linear_rate S hc floor)
  change ∑ z ∈ S, w z < 176/1000000
  have tail (z : ℕ) (hz : 280000 ≤ z) : w z ≤ 5/1000000 :=
    (LowIndexRate.tail_weight z 280000 (by decide) hz).trans (by norm_num)
  let T : Finset ℕ := {274177, 67280421310721}
  have hT : T ⊆ S := Finset.insert_subset h274 (Finset.singleton_subset_iff.mpr hQ)
  have hcard : (S \ T).card = S.card - 2 := by
    rw [Finset.card_sdiff_of_subset hT]; rfl
  have fixed : ∑ z ∈ T, w z ≤ 5/1000000 := by dsimp only [T,w,c]; decide +kernel
  have reciprocal : ∑ z ∈ S, 1/(z:ℚ) ≤ (4/2097)/((S.card:ℚ)+3) :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using budget)
  have bound (l m : ℚ) (hl : 0 ≤ l) (hm : 5/1000000 ≤ m) :
      ∑ z ∈ S, w z ≤ (S.card-2:ℕ)*m + E l m + 5/1000000 + l*((4/2097)/((S.card:ℚ)+3)) := by
    let v := fun z : ℕ => w z-l*(1/(z:ℚ))
    have vw (z : ℕ) : v z ≤ w z := sub_le_self _ (mul_nonneg hl (by positivity))
    have h := LowIndexRate.slots (S \ T) M v m (S.card-2) hcard.le
      ((by norm_num : (0:ℚ) ≤ 5/1000000).trans hm) (by
        intro z hz hM
        apply (vw z).trans
        apply (le_trans · hm)
        apply tail
        by_contra! hlt
        exact hM (cover z (Finset.mem_sdiff.mp hz).1 hlt))
    have sumv : ∑ z ∈ S, v z ≤ (S.card-2:ℕ)*m + E l m + 5/1000000 := by
      rw [← Finset.sum_sdiff hT]
      exact add_le_add h ((Finset.sum_le_sum (fun z _ => vw z)).trans fixed)
    simp only [v, Finset.sum_sub_distrib, ←Finset.mul_sum] at sumv
    linarith only [sumv, mul_le_mul_of_nonneg_left reciprocal hl]
  by_cases hs : S.card ≤ 4
  · have extra : E 0 (50/1000000) ≤ 42/1000000 := by dsimp only [E,M,w,c]; decide +kernel
    have h := bound 0 (50/1000000) (by norm_num) (by norm_num)
    have hsize : ((S.card-2:ℕ):ℚ) ≤ 2 := by exact_mod_cast (show S.card-2 ≤ 2 by omega)
    linarith only [extra,h,hsize]
  · have extra : E (3/5) (7/1000000) ≤ 4/1000000 := by dsimp only [E,M,w,c]; decide +kernel
    have h := bound (3/5) (7/1000000) (by norm_num) (by norm_num)
    have finite : ∀ j : Fin 11, 5 ≤ j.val →
        ((j.val-2:ℕ):ℚ)*(7/1000000) + 4/1000000 + 5/1000000 +
          (3/5)*((4/2097)/((j.val:ℚ)+3)) < 176/1000000 := by decide +kernel
    have hsize := finite ⟨S.card, by omega⟩ (show 5 ≤ S.card by omega)
    dsimp only at hsize
    linarith only [h,extra,hsize]

end SixRate

namespace SixDirect

theorem impossible {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (fat : ∏ z ∈ S, ((z:ℚ)+1)/((z:ℚ)-2-S.card) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48 ≤ padicValNat 2 n) (hc : S.card ≤ 10)
    (pure : ∀ z∈S, z<280000 → z∣2^(padicValNat 2 n)+1)
    (eqn : padicValNat 2 n = 64*u) (odd : Odd u) (h274 : 274177∈S) (h3u : ¬3∣u) : False := by
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z := fun z hz => ⟨((hS z).mp hz).1, adm z hz⟩
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hNS fat
  have hrep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [eqn] at hrep
  have hQ := SixWitness.common odd hrep
  have h13 := SixMenu.not_thirteen odd hrep (KernelRestriction.kernel_min_card hNS fat) h274 hQ
  have cover (z : ℕ) (hz : z∈S) (hl : z<280000) : z∈({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,
   107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,
   158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,
   257281,264961,269057,274177,275201,275969} : Finset ℕ) := by
    apply SixMenu.cover ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz)) hl odd h3u h13
    simpa only [eqn] using pure z hz hl
  have lower (z : ℕ) (hz : z∈S) : 7000 ≤ z := by
    by_cases hl : z<280000
    · exact (show ∀ p ∈ ({7937,11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,
   107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,
   158209,168193,169217,174337,176129,184577,193793,224513,239873,240641,244481,
   257281,264961,269057,274177,275201,275969} : Finset ℕ), 7000 ≤ p by decide +kernel) z (cover z hz hl)
    · exact (by decide : 7000 ≤ 280000).trans (Nat.le_of_not_gt hl)
  have pair : ({274177,67280421310721} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h274 (Finset.singleton_subset_iff.mpr hQ)
  have two : 2 ≤ S.card := (by decide : 2 ≤ ({274177,67280421310721} : Finset ℕ).card).trans
    (Finset.card_le_card pair)
  have upper := SixRate.six_rate S hc cover h274 hQ (SixLinear.reciprocal_budget (fun z hz => (adm z hz).2) fat)
  have lo := KernelRestriction.necessary (L:=7000) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha two (Or.inr rfl) lower
    (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2)
  exact (not_lt_of_ge upper.le) ((LowerDirect.least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

end SixDirect


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 10 → r.val ∈ S →
    r.val < 250100 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ u : ℕ, padicValNat 2 n = 16*u → Odd u →
      (65537 ∈ S ∧ ¬3∣u ∧ ¬7∣u) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 10 → r.val ∈ S →
    r.val < 250100 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ u : ℕ, padicValNat 2 n = 128*u → Odd u →
      (7∣u ∨ 15∣u ∨ 9∣u ∨ 51∣u) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 := by
  intro four seven r
  obtain ⟨A,hA⟩ := four r
  obtain ⟨C,hC⟩ := seven r
  refine ⟨max A C, ?_⟩
  intro n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
    h223 h991 h1783 ha thick _ hr hrlt pure _ h512
  have hc := Erdos1052HighCardinality.thick_card_ten hn hS adm fat h3 h5 h7 h19
    h31 small h223 h991 h1783 ha
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  rcases LowerDirect.dyadic_cases h16 hmod h512 with
    ⟨u,he,ho⟩ | ⟨u,he,ho⟩ | ⟨u,he,ho⟩ | ⟨u,he,ho⟩
  · have fl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun z hz => ⟨((hS z).mp hz).1,(adm z hz).1,(adm z hz).2⟩) fat
    have h := LowerDirect.four_restrictions hn h2 (DirectEight.seed_repeats hn hS h2 h5 fl) small he ho
    exact (hA n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick hc hr hrlt pure u he ho h).trans (le_max_left _ _)
  · have h := DirectIndexSix.forced_274177 hn hS (fun z hz => (adm z hz).1) h19 ha pure he ho
    exact (SixDirect.impossible hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha hc pure he ho h.2 (LowerDirect.six_not_three hn h2 small he ho)).elim
  · have h := K7Direct.forced_k7_cases hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha thick pure he ho
    exact (hC n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick hc hr hrlt pure u he ho h).trans (le_max_right A C)
  · exact (LowerDirect.impossible_eight hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha thick hc he ho pure).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1_H1_R1

