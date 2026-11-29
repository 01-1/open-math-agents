import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1
-- Slices of the case 3^764 (3 the only repeated odd prime), a = v2(n) = 8 mod 16, in which a fixed
-- prime q <= 127 divides a / 8.  Every slice is impossible, so the bound A = 0 works.
--
-- Write n = 2^a * 3^764 * prod P with P the set of simple odd primes.  The balance equation
--   (2^a + 1) (1 + 3^764) prod (p + 1) = 2^(a+1) 3^764 prod p
-- forces every odd prime r <> 3 dividing the left side into P, and no such r can divide two of
-- the factors on the left, or one of them twice.  Base chain: 41 | 1 + 3^764, 7 | 41 + 1,
-- 257 | 2^a + 1, 43 | 257 + 1, 11 | 43 + 1.
-- If q | a / 8 then a is an odd multiple of 8 q, so 2^(8q) + 1 divides 2^a + 1.  For
-- q = 2 this contradicts a = 8 mod 16; for q = 3, 7, 19, 29, 31, 37, 43, 67, 89, 97, 103 the residue
-- hypotheses of the step (kills proved in the merged reductions) already exclude the slice.
-- For the 19 remaining primes a prime factor of 2^(8q) + 1 starts a chain of forced simple primes
-- that ends in a collision (a prime with two sources) or a square:
--   q=5: 4278255361 -> 2139127681 -> 101, 10589741, both with 17 | p+1
--   q=11: 119782433, 43 | p+1 (43 also divides 257+1)      q=13: Phi_208(2) -> three halvings -> 11
--   q=17: 2368179743873, 7 | p+1                           q=23: 43717618369 -> 937 -> 7
--   q=41: 12239719573537 -> 83 -> 7                        q=47: 3308801, 7 | p+1
--   q=53: the 123-digit prime (2^424+1)/(257*1697) -> 1129 -> 5 and 113 -> 19 -> 5
--   q=59: 25342605037666235678081 -> 673 -> 337, 13^2 | 338
--   q=61: the 49-digit prime factor -> (p+1)/6 -> 11       q=71: 14254355329 -> 179, both with 5
--   q=73: 32871186029052837857, 7 | p+1                    q=79: 286297736737 -> 13 -> 7
--   q=83: 3508428556083287152033 -> 12062621 -> 11         q=101: 203617 -> 1669 -> 167 -> 7
--   q=107: 1489441 -> 744721 -> 11                         q=109: 17547835073985096343806660481, 11 | p+1
--   q=113: 65089 and the 53-digit prime factor, both with 5 | p+1
--   q=127: 131101681409, 7 | p+1
-- Primes above 4 * 10^7 are certified by the Lucas test (lucas_primality); the factorizations of
-- p - 1 were found with Pollard rho and, for five numbers, read from factordb.com and re-checked.
-- The certificate pattern follows the merged reduction ...R1.H2.R1 (credit @adammcarter).

namespace S6Slices

open Finset

-- The lemmas from prime_mem_rhs to force_root are copied from the merged reduction
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean
-- (credit @justusklocke-cloud), where they are private and therefore not importable.

theorem prime_mem_rhs {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^(m+1)*3^e*∏ p ∈ P, p) : r ∈ P := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with ht | hp
  · rcases (Nat.Prime.dvd_mul hr).mp ht with ht | ht
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ht))).elim
    · exact (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow ht))).elim
  · obtain ⟨p, hp, hp'⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun p : ℕ => p)).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hp').symm ▸ hp

theorem force_from_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : r ∈ P :=
  prime_mem_rhs hP hr hr2 hr3 (hE ▸ hd)

theorem force_from_two {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^m+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_right _).mul_right _)

theorem force_from_three {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 1+3^e) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_left _).mul_right _)

theorem force_from_child {m e r p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x+1) hp)).mul_left _)

theorem square_in_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hleft : r*r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : False := by
  have hright : r*r ∣ 2^(m+1)*3^e*∏ p ∈ P, p := hE ▸ hleft
  have hrP := force_from_left hP hE hr hr2 hr3 ((dvd_mul_right r r).trans hleft)
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hrP] at hright
  have hcancel : r*r ∣ r * (2^(m+1)*3^e*∏ p ∈ P.erase r, p) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright
  have hErase : r ∈ P.erase r := prime_mem_rhs
    (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hr hr2 hr3
    (Nat.dvd_of_mul_dvd_mul_left hr.pos hcancel)
  exact Finset.notMem_erase r P hErase

theorem square_successor {m e r q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hq : q ∈ P) (hsq : r*r ∣ q+1) : False :=
  square_in_left hP hE hr hr2 hr3
    ((hsq.trans (Finset.dvd_prod_of_mem (fun p => p+1) hq)).mul_left _)

theorem collision {m e r a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hda : r ∣ a+1) (hdb : r ∣ b+1) : False := by
  have hPair : ({a,b} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff, ha, hb]
  have hDiv : (a+1)*(b+1) ∣ ∏ p ∈ P, (p+1) := by
    simpa only [Finset.prod_pair hne] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hPair)
  exact square_in_left hP hE hr hr2 hr3 (((mul_dvd_mul hda hdb).trans hDiv).mul_left _)

theorem dvd_pow_add_one_of_odd_multiple {b d m r : ℕ}
    (hm : m % (2*d) = d) (hr : r ∣ b^d+1) : r ∣ b^m+1 := by
  have hIndex : m = d * (2*(m/(2*d))+1) := by
    have h := Nat.mod_add_div m (2*d)
    rw [hm] at h
    calc
      m = d + (2*d)*(m/(2*d)) := h.symm
      _ = d * (2*(m/(2*d))+1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.add_comm]
  have hOdd : Odd (2*(m/(2*d))+1) := ⟨m/(2*d), rfl⟩
  have hDiv : b^d+1 ∣ b^m+1 := by
    rw [hIndex, pow_mul]
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)
  exact hr.trans hDiv

theorem force_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (he : e % 8 = 4) : 41 ∈ P :=
  force_from_three hP hE (by norm_num) (by decide) (by decide) (by
    rw [Nat.add_comm]
    exact dvd_pow_add_one_of_odd_multiple (d := 4) he ⟨2, rfl⟩)

theorem force_257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hm : m % 16 = 8) : 257 ∈ P :=
  force_from_two hP hE (by norm_num) (by decide) (by decide)
    (dvd_pow_add_one_of_odd_multiple (d := 8) hm ⟨1, rfl⟩)

theorem force_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hm : m % 16 = 8) : 43 ∈ P :=
  force_from_child hP hE (by norm_num) (by decide) (by decide) (force_257 hP hE hm) ⟨6, rfl⟩

theorem force_root {m e D Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2*D) = D) (hQ : Q.Prime) (hQ2 : Q ≠ 2) (hQ3 : Q ≠ 3)
    (hmod : (2 : ZMod Q)^D + 1 = 0) : Q ∈ P := by
  have hd : Q ∣ 2^D+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hmod
  exact force_from_two hP hE hQ hQ2 hQ3 (dvd_pow_add_one_of_odd_multiple hm hd)


theorem prime_4278255361 : Nat.Prime 4278255361 := by
  refine lucas_primality 4278255361 (23 : ZMod 4278255361) ?_ (fun q hq hd => ?_)
  · rw [show 4278255361 - 1 = 4278255360 from by norm_num]
    reduce_mod_char
  · have e : 4278255361 - 1 = [2 ^ 8, 3 ^ 1, 5 ^ 1, 17 ^ 1, 65537 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361 - 1) / 2 = 2139127680 from by norm_num]
      have h2 : (23 : ZMod 4278255361) ^ 2139127680 = ((4278255360 : ℕ) : ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361 - 1) / 3 = 1426085120 from by norm_num]
      have h2 : (23 : ZMod 4278255361) ^ 1426085120 = ((265752886 : ℕ) : ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361 - 1) / 5 = 855651072 from by norm_num]
      have h2 : (23 : ZMod 4278255361) ^ 855651072 = ((65536 : ℕ) : ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361 - 1) / 17 = 251662080 from by norm_num]
      have h2 : (23 : ZMod 4278255361) ^ 251662080 = ((2887654611 : ℕ) : ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4278255361 - 1) / 65537 = 65280 from by norm_num]
      have h2 : (23 : ZMod 4278255361) ^ 65280 = ((1936053211 : ℕ) : ZMod 4278255361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_2139127681 : Nat.Prime 2139127681 := by
  refine lucas_primality 2139127681 (14 : ZMod 2139127681) ?_ (fun q hq hd => ?_)
  · rw [show 2139127681 - 1 = 2139127680 from by norm_num]
    reduce_mod_char
  · have e : 2139127681 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 17 ^ 1, 65537 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681 - 1) / 2 = 1069563840 from by norm_num]
      have h2 : (14 : ZMod 2139127681) ^ 1069563840 = ((2139127680 : ℕ) : ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681 - 1) / 3 = 713042560 from by norm_num]
      have h2 : (14 : ZMod 2139127681) ^ 713042560 = ((1280083319 : ℕ) : ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681 - 1) / 5 = 427825536 from by norm_num]
      have h2 : (14 : ZMod 2139127681) ^ 427825536 = ((1177214020 : ℕ) : ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681 - 1) / 17 = 125831040 from by norm_num]
      have h2 : (14 : ZMod 2139127681) ^ 125831040 = ((1566319278 : ℕ) : ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2139127681 - 1) / 65537 = 32640 from by norm_num]
      have h2 : (14 : ZMod 2139127681) ^ 32640 = ((574960972 : ℕ) : ZMod 2139127681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_119782433 : Nat.Prime 119782433 := by
  refine lucas_primality 119782433 (3 : ZMod 119782433) ?_ (fun q hq hd => ?_)
  · rw [show 119782433 - 1 = 119782432 from by norm_num]
    reduce_mod_char
  · have e : 119782433 - 1 = [2 ^ 5, 7 ^ 1, 11 ^ 1, 173 ^ 1, 281 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (119782433 - 1) / 2 = 59891216 from by norm_num]
      have h2 : (3 : ZMod 119782433) ^ 59891216 = ((119782432 : ℕ) : ZMod 119782433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (119782433 - 1) / 7 = 17111776 from by norm_num]
      have h2 : (3 : ZMod 119782433) ^ 17111776 = ((56875368 : ℕ) : ZMod 119782433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (119782433 - 1) / 11 = 10889312 from by norm_num]
      have h2 : (3 : ZMod 119782433) ^ 10889312 = ((65536 : ℕ) : ZMod 119782433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (119782433 - 1) / 173 = 692384 from by norm_num]
      have h2 : (3 : ZMod 119782433) ^ 692384 = ((80376334 : ℕ) : ZMod 119782433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (119782433 - 1) / 281 = 426272 from by norm_num]
      have h2 : (3 : ZMod 119782433) ^ 426272 = ((62191364 : ℕ) : ZMod 119782433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  refine lucas_primality 78919881726271091143763623681 (47 : ZMod 78919881726271091143763623681) ?_ (fun q hq hd => ?_)
  · rw [show 78919881726271091143763623681 - 1 = 78919881726271091143763623680 from by norm_num]
    reduce_mod_char
  · have e : 78919881726271091143763623681 - 1 = [2 ^ 8, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 2 = 39459940863135545571881811840 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 39459940863135545571881811840 = ((78919881726271091143763623680 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 3 = 26306627242090363714587874560 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 26306627242090363714587874560 = ((8214642464917845850339246354 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 5 = 15783976345254218228752724736 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 15783976345254218228752724736 = ((31854139748206241317368478197 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 7 = 11274268818038727306251946240 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 11274268818038727306251946240 = ((21302793566101981363153694503 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 13 = 6070760132790083934135663360 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 6070760132790083934135663360 = ((78919881726271090044251995905 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 17 = 4642345983898299479044919040 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 4642345983898299479044919040 = ((39535619060177055188489950195 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 97 = 813607028105887537564573440 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 813607028105887537564573440 = ((51697113434694986693332778386 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 193 = 408911304281197363439189760 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 408911304281197363439189760 = ((48743744806705915190953386915 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 241 = 327468388905689174870388480 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 327468388905689174870388480 = ((76946074205182011108173878933 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 673 = 117265797513032824879292160 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 117265797513032824879292160 = ((39595816621489989450750861552 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 65537 = 1204203453412134994640640 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 1204203453412134994640640 = ((62084221376730397287934025095 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (78919881726271091143763623681 - 1) / 22253377 = 3546422717157539331840 from by norm_num]
      have h2 : (47 : ZMod 78919881726271091143763623681) ^ 3546422717157539331840 = ((28547152273361814519905640550 : ℕ) : ZMod 78919881726271091143763623681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  refine lucas_primality 39459940863135545571881811841 (23 : ZMod 39459940863135545571881811841) ?_ (fun q hq hd => ?_)
  · rw [show 39459940863135545571881811841 - 1 = 39459940863135545571881811840 from by norm_num]
    reduce_mod_char
  · have e : 39459940863135545571881811841 - 1 = [2 ^ 7, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 2 = 19729970431567772785940905920 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 19729970431567772785940905920 = ((39459940863135545571881811840 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 3 = 13153313621045181857293937280 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 13153313621045181857293937280 = ((39217345858976652508074178636 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 5 = 7891988172627109114376362368 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 7891988172627109114376362368 = ((20380168119287385906301143989 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 7 = 5637134409019363653125973120 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 5637134409019363653125973120 = ((13380944174232866041095229720 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 13 = 3035380066395041967067831680 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 3035380066395041967067831680 = ((24745956665057359303134273624 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 17 = 2321172991949149739522459520 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 2321172991949149739522459520 = ((9184356594572997438725056611 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 97 = 406803514052943768782286720 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 406803514052943768782286720 = ((4114705258024739740005425002 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 193 = 204455652140598681719594880 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 204455652140598681719594880 = ((15666056825064694354548227679 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 241 = 163734194452844587435194240 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 163734194452844587435194240 = ((14089849546075145621943352980 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 673 = 58632898756516412439646080 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 58632898756516412439646080 = ((8813390274325502539643483010 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 65537 = 602101726706067497320320 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 602101726706067497320320 = ((7728550258037527879866018562 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39459940863135545571881811841 - 1) / 22253377 = 1773211358578769665920 from by norm_num]
      have h2 : (23 : ZMod 39459940863135545571881811841) ^ 1773211358578769665920 = ((2059565084969888498130179539 : ℕ) : ZMod 39459940863135545571881811841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  refine lucas_primality 19729970431567772785940905921 (22 : ZMod 19729970431567772785940905921) ?_ (fun q hq hd => ?_)
  · rw [show 19729970431567772785940905921 - 1 = 19729970431567772785940905920 from by norm_num]
    reduce_mod_char
  · have e : 19729970431567772785940905921 - 1 = [2 ^ 6, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 2 = 9864985215783886392970452960 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 9864985215783886392970452960 = ((19729970431567772785940905920 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 3 = 6576656810522590928646968640 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 6576656810522590928646968640 = ((9622386831297383732792173527 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 5 = 3945994086313554557188181184 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 3945994086313554557188181184 = ((6913475373460510520722007056 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 7 = 2818567204509681826562986560 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 2818567204509681826562986560 = ((14292593964574779767895659196 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 13 = 1517690033197520983533915840 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 1517690033197520983533915840 = ((9431147359863237225918603695 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 17 = 1160586495974574869761229760 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 1160586495974574869761229760 = ((15914327967838321037169770649 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 97 = 203401757026471884391143360 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 203401757026471884391143360 = ((15619466099747315215999803101 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 193 = 102227826070299340859797440 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 102227826070299340859797440 = ((17324429200036549644466141513 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 241 = 81867097226422293717597120 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 81867097226422293717597120 = ((2285300649970218387238211418 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 673 = 29316449378258206219823040 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 29316449378258206219823040 = ((15657842976115509111525984398 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 65537 = 301050863353033748660160 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 301050863353033748660160 = ((18678769332342394453315266862 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19729970431567772785940905921 - 1) / 22253377 = 886605679289384832960 from by norm_num]
      have h2 : (22 : ZMod 19729970431567772785940905921) ^ 886605679289384832960 = ((5159055463131104032371628220 : ℕ) : ZMod 19729970431567772785940905921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  refine lucas_primality 9864985215783886392970452961 (22 : ZMod 9864985215783886392970452961) ?_ (fun q hq hd => ?_)
  · rw [show 9864985215783886392970452961 - 1 = 9864985215783886392970452960 from by norm_num]
    reduce_mod_char
  · have e : 9864985215783886392970452961 - 1 = [2 ^ 5, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 17 ^ 1, 97 ^ 1, 193 ^ 1, 241 ^ 1, 673 ^ 1, 65537 ^ 1, 22253377 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 2 = 4932492607891943196485226480 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 4932492607891943196485226480 = ((9864985215783886392970452960 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 3 = 3288328405261295464323484320 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 3288328405261295464323484320 = ((1370950800923509901867947876 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 5 = 1972997043156777278594090592 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 1972997043156777278594090592 = ((2306205942038158337588354256 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 7 = 1409283602254840913281493280 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 1409283602254840913281493280 = ((6694988963205026561048928318 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 13 = 758845016598760491766957920 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 758845016598760491766957920 = ((189032893469805174127725152 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 17 = 580293247987287434880614880 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 580293247987287434880614880 = ((534236587989126161303339127 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 97 = 101700878513235942195571680 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 101700878513235942195571680 = ((9465594342738468873431350388 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 193 = 51113913035149670429898720 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 51113913035149670429898720 = ((9596057805721895791066337269 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 241 = 40933548613211146858798560 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 40933548613211146858798560 = ((8621503188500762433696094400 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 673 = 14658224689129103109911520 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 14658224689129103109911520 = ((2426402769772901353903747413 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 65537 = 150525431676516874330080 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 150525431676516874330080 = ((9630190872468189644976636103 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9864985215783886392970452961 - 1) / 22253377 = 443302839644692416480 from by norm_num]
      have h2 : (22 : ZMod 9864985215783886392970452961) ^ 443302839644692416480 = ((6963457736354780959136908660 : ℕ) : ZMod 9864985215783886392970452961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_2368179743873 : Nat.Prime 2368179743873 := by
  refine lucas_primality 2368179743873 (3 : ZMod 2368179743873) ?_ (fun q hq hd => ?_)
  · rw [show 2368179743873 - 1 = 2368179743872 from by norm_num]
    reduce_mod_char
  · have e : 2368179743873 - 1 = [2 ^ 7, 17 ^ 1, 61 ^ 1, 2437 ^ 1, 7321 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2368179743873 - 1) / 2 = 1184089871936 from by norm_num]
      have h2 : (3 : ZMod 2368179743873) ^ 1184089871936 = ((2368179743872 : ℕ) : ZMod 2368179743873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2368179743873 - 1) / 17 = 139304690816 from by norm_num]
      have h2 : (3 : ZMod 2368179743873) ^ 139304690816 = ((1193340574061 : ℕ) : ZMod 2368179743873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2368179743873 - 1) / 61 = 38822618752 from by norm_num]
      have h2 : (3 : ZMod 2368179743873) ^ 38822618752 = ((785714625728 : ℕ) : ZMod 2368179743873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2368179743873 - 1) / 2437 = 971760256 from by norm_num]
      have h2 : (3 : ZMod 2368179743873) ^ 971760256 = ((2248662558652 : ℕ) : ZMod 2368179743873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2368179743873 - 1) / 7321 = 323477632 from by norm_num]
      have h2 : (3 : ZMod 2368179743873) ^ 323477632 = ((694132211396 : ℕ) : ZMod 2368179743873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_43717618369 : Nat.Prime 43717618369 := by
  refine lucas_primality 43717618369 (7 : ZMod 43717618369) ?_ (fun q hq hd => ?_)
  · rw [show 43717618369 - 1 = 43717618368 from by norm_num]
    reduce_mod_char
  · have e : 43717618369 - 1 = [2 ^ 6, 3 ^ 2, 23 ^ 1, 3299941 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43717618369 - 1) / 2 = 21858809184 from by norm_num]
      have h2 : (7 : ZMod 43717618369) ^ 21858809184 = ((43717618368 : ℕ) : ZMod 43717618369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43717618369 - 1) / 3 = 14572539456 from by norm_num]
      have h2 : (7 : ZMod 43717618369) ^ 14572539456 = ((4841435582 : ℕ) : ZMod 43717618369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43717618369 - 1) / 23 = 1900766016 from by norm_num]
      have h2 : (7 : ZMod 43717618369) ^ 1900766016 = ((21902536539 : ℕ) : ZMod 43717618369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43717618369 - 1) / 3299941 = 13248 from by norm_num]
      have h2 : (7 : ZMod 43717618369) ^ 13248 = ((21440435857 : ℕ) : ZMod 43717618369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_12239719573537 : Nat.Prime 12239719573537 := by
  refine lucas_primality 12239719573537 (5 : ZMod 12239719573537) ?_ (fun q hq hd => ?_)
  · rw [show 12239719573537 - 1 = 12239719573536 from by norm_num]
    reduce_mod_char
  · have e : 12239719573537 - 1 = [2 ^ 5, 3 ^ 6, 7 ^ 1, 13 ^ 1, 41 ^ 1, 140627 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239719573537 - 1) / 2 = 6119859786768 from by norm_num]
      have h2 : (5 : ZMod 12239719573537) ^ 6119859786768 = ((12239719573536 : ℕ) : ZMod 12239719573537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239719573537 - 1) / 3 = 4079906524512 from by norm_num]
      have h2 : (5 : ZMod 12239719573537) ^ 4079906524512 = ((9858806733279 : ℕ) : ZMod 12239719573537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239719573537 - 1) / 7 = 1748531367648 from by norm_num]
      have h2 : (5 : ZMod 12239719573537) ^ 1748531367648 = ((5872900686124 : ℕ) : ZMod 12239719573537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239719573537 - 1) / 13 = 941516890272 from by norm_num]
      have h2 : (5 : ZMod 12239719573537) ^ 941516890272 = ((8823581046230 : ℕ) : ZMod 12239719573537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239719573537 - 1) / 41 = 298529745696 from by norm_num]
      have h2 : (5 : ZMod 12239719573537) ^ 298529745696 = ((6812326238690 : ℕ) : ZMod 12239719573537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (12239719573537 - 1) / 140627 = 87036768 from by norm_num]
      have h2 : (5 : ZMod 12239719573537) ^ 87036768 = ((4440558378602 : ℕ) : ZMod 12239719573537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_212312431 : Nat.Prime 212312431 := by
  refine lucas_primality 212312431 (3 : ZMod 212312431) ?_ (fun q hq hd => ?_)
  · rw [show 212312431 - 1 = 212312430 from by norm_num]
    reduce_mod_char
  · have e : 212312431 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 11 ^ 1, 214457 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212312431 - 1) / 2 = 106156215 from by norm_num]
      have h2 : (3 : ZMod 212312431) ^ 106156215 = ((212312430 : ℕ) : ZMod 212312431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212312431 - 1) / 3 = 70770810 from by norm_num]
      have h2 : (3 : ZMod 212312431) ^ 70770810 = ((46745482 : ℕ) : ZMod 212312431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212312431 - 1) / 5 = 42462486 from by norm_num]
      have h2 : (3 : ZMod 212312431) ^ 42462486 = ((112203156 : ℕ) : ZMod 212312431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212312431 - 1) / 11 = 19301130 from by norm_num]
      have h2 : (3 : ZMod 212312431) ^ 19301130 = ((190459739 : ℕ) : ZMod 212312431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (212312431 - 1) / 214457 = 990 from by norm_num]
      have h2 : (3 : ZMod 212312431) ^ 990 = ((111031079 : ℕ) : ZMod 212312431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_7070469846317 : Nat.Prime 7070469846317 := by
  refine lucas_primality 7070469846317 (2 : ZMod 7070469846317) ?_ (fun q hq hd => ?_)
  · rw [show 7070469846317 - 1 = 7070469846316 from by norm_num]
    reduce_mod_char
  · have e : 7070469846317 - 1 = [2 ^ 2, 85819 ^ 1, 20597041 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7070469846317 - 1) / 2 = 3535234923158 from by norm_num]
      have h2 : (2 : ZMod 7070469846317) ^ 3535234923158 = ((7070469846316 : ℕ) : ZMod 7070469846317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7070469846317 - 1) / 85819 = 82388164 from by norm_num]
      have h2 : (2 : ZMod 7070469846317) ^ 82388164 = ((2028086298341 : ℕ) : ZMod 7070469846317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7070469846317 - 1) / 20597041 = 343276 from by norm_num]
      have h2 : (2 : ZMod 7070469846317) ^ 343276 = ((1261231781738 : ℕ) : ZMod 7070469846317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_601209015715120237651 : Nat.Prime 601209015715120237651 := by
  refine lucas_primality 601209015715120237651 (3 : ZMod 601209015715120237651) ?_ (fun q hq hd => ?_)
  · rw [show 601209015715120237651 - 1 = 601209015715120237650 from by norm_num]
    reduce_mod_char
  · have e : 601209015715120237651 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 2, 127 ^ 1, 659 ^ 1, 647617 ^ 1, 24649357 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (601209015715120237651 - 1) / 2 = 300604507857560118825 from by norm_num]
      have h2 : (3 : ZMod 601209015715120237651) ^ 300604507857560118825 = ((601209015715120237650 : ℕ) : ZMod 601209015715120237651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (601209015715120237651 - 1) / 3 = 200403005238373412550 from by norm_num]
      have h2 : (3 : ZMod 601209015715120237651) ^ 200403005238373412550 = ((208699362360536816923 : ℕ) : ZMod 601209015715120237651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (601209015715120237651 - 1) / 5 = 120241803143024047530 from by norm_num]
      have h2 : (3 : ZMod 601209015715120237651) ^ 120241803143024047530 = ((183561958410759760693 : ℕ) : ZMod 601209015715120237651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (601209015715120237651 - 1) / 127 = 4733929257599371950 from by norm_num]
      have h2 : (3 : ZMod 601209015715120237651) ^ 4733929257599371950 = ((162595443773878829286 : ℕ) : ZMod 601209015715120237651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (601209015715120237651 - 1) / 659 = 912305031434173350 from by norm_num]
      have h2 : (3 : ZMod 601209015715120237651) ^ 912305031434173350 = ((437114442174256247714 : ℕ) : ZMod 601209015715120237651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (601209015715120237651 - 1) / 647617 = 928340385930450 from by norm_num]
      have h2 : (3 : ZMod 601209015715120237651) ^ 928340385930450 = ((273199277502592778178 : ℕ) : ZMod 601209015715120237651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (601209015715120237651 - 1) / 24649357 = 24390454311450 from by norm_num]
      have h2 : (3 : ZMod 601209015715120237651) ^ 24390454311450 = ((565437235595257785447 : ℕ) : ZMod 601209015715120237651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  refine lucas_primality 4664179543917902803696459 (3 : ZMod 4664179543917902803696459) ?_ (fun q hq hd => ?_)
  · rw [show 4664179543917902803696459 - 1 = 4664179543917902803696458 from by norm_num]
    reduce_mod_char
  · have e : 4664179543917902803696459 - 1 = [2 ^ 1, 3 ^ 2, 431 ^ 1, 601209015715120237651 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4664179543917902803696459 - 1) / 2 = 2332089771958951401848229 from by norm_num]
      have h2 : (3 : ZMod 4664179543917902803696459) ^ 2332089771958951401848229 = ((4664179543917902803696458 : ℕ) : ZMod 4664179543917902803696459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4664179543917902803696459 - 1) / 3 = 1554726514639300934565486 from by norm_num]
      have h2 : (3 : ZMod 4664179543917902803696459) ^ 1554726514639300934565486 = ((4431804530639861743533523 : ℕ) : ZMod 4664179543917902803696459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4664179543917902803696459 - 1) / 431 = 10821762282872164277718 from by norm_num]
      have h2 : (3 : ZMod 4664179543917902803696459) ^ 10821762282872164277718 = ((479195859839325613602789 : ℕ) : ZMod 4664179543917902803696459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_601209015715120237651).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4664179543917902803696459 - 1) / 601209015715120237651 = 7758 from by norm_num]
      have h2 : (3 : ZMod 4664179543917902803696459) ^ 7758 = ((2957475412287259385010462 : ℕ) : ZMod 4664179543917902803696459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_59593691 : Nat.Prime 59593691 := by
  refine lucas_primality 59593691 (2 : ZMod 59593691) ?_ (fun q hq hd => ?_)
  · rw [show 59593691 - 1 = 59593690 from by norm_num]
    reduce_mod_char
  · have e : 59593691 - 1 = [2 ^ 1, 5 ^ 1, 13 ^ 1, 19 ^ 1, 23 ^ 1, 1049 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59593691 - 1) / 2 = 29796845 from by norm_num]
      have h2 : (2 : ZMod 59593691) ^ 29796845 = ((59593690 : ℕ) : ZMod 59593691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59593691 - 1) / 5 = 11918738 from by norm_num]
      have h2 : (2 : ZMod 59593691) ^ 11918738 = ((49171830 : ℕ) : ZMod 59593691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59593691 - 1) / 13 = 4584130 from by norm_num]
      have h2 : (2 : ZMod 59593691) ^ 4584130 = ((25248814 : ℕ) : ZMod 59593691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59593691 - 1) / 19 = 3136510 from by norm_num]
      have h2 : (2 : ZMod 59593691) ^ 3136510 = ((28356725 : ℕ) : ZMod 59593691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59593691 - 1) / 23 = 2591030 from by norm_num]
      have h2 : (2 : ZMod 59593691) ^ 2591030 = ((48240040 : ℕ) : ZMod 59593691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59593691 - 1) / 1049 = 56810 from by norm_num]
      have h2 : (2 : ZMod 59593691) ^ 56810 = ((39607565 : ℕ) : ZMod 59593691) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_4382485688481880477 : Nat.Prime 4382485688481880477 := by
  refine lucas_primality 4382485688481880477 (5 : ZMod 4382485688481880477) ?_ (fun q hq hd => ?_)
  · rw [show 4382485688481880477 - 1 = 4382485688481880476 from by norm_num]
    reduce_mod_char
  · have e : 4382485688481880477 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 3, 47 ^ 1, 97 ^ 1, 3919 ^ 1, 59593691 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4382485688481880477 - 1) / 2 = 2191242844240940238 from by norm_num]
      have h2 : (5 : ZMod 4382485688481880477) ^ 2191242844240940238 = ((4382485688481880476 : ℕ) : ZMod 4382485688481880477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4382485688481880477 - 1) / 3 = 1460828562827293492 from by norm_num]
      have h2 : (5 : ZMod 4382485688481880477) ^ 1460828562827293492 = ((3422165662953305734 : ℕ) : ZMod 4382485688481880477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4382485688481880477 - 1) / 7 = 626069384068840068 from by norm_num]
      have h2 : (5 : ZMod 4382485688481880477) ^ 626069384068840068 = ((4225191973113635244 : ℕ) : ZMod 4382485688481880477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4382485688481880477 - 1) / 47 = 93244376350678308 from by norm_num]
      have h2 : (5 : ZMod 4382485688481880477) ^ 93244376350678308 = ((4336032744025842514 : ℕ) : ZMod 4382485688481880477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4382485688481880477 - 1) / 97 = 45180264829710108 from by norm_num]
      have h2 : (5 : ZMod 4382485688481880477) ^ 45180264829710108 = ((3438854518538773461 : ℕ) : ZMod 4382485688481880477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4382485688481880477 - 1) / 3919 = 1118266314999204 from by norm_num]
      have h2 : (5 : ZMod 4382485688481880477) ^ 1118266314999204 = ((2150075225684356683 : ℕ) : ZMod 4382485688481880477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_59593691).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4382485688481880477 - 1) / 59593691 = 73539423636 from by norm_num]
      have h2 : (5 : ZMod 4382485688481880477) ^ 73539423636 = ((1771808721605507309 : ℕ) : ZMod 4382485688481880477) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  refine lucas_primality 6542463879821190980177083 (2 : ZMod 6542463879821190980177083) ?_ (fun q hq hd => ?_)
  · rw [show 6542463879821190980177083 - 1 = 6542463879821190980177082 from by norm_num]
    reduce_mod_char
  · have e : 6542463879821190980177083 - 1 = [2 ^ 1, 3 ^ 2, 197 ^ 1, 421 ^ 1, 4382485688481880477 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6542463879821190980177083 - 1) / 2 = 3271231939910595490088541 from by norm_num]
      have h2 : (2 : ZMod 6542463879821190980177083) ^ 3271231939910595490088541 = ((6542463879821190980177082 : ℕ) : ZMod 6542463879821190980177083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6542463879821190980177083 - 1) / 3 = 2180821293273730326725694 from by norm_num]
      have h2 : (2 : ZMod 6542463879821190980177083) ^ 2180821293273730326725694 = ((4880448871256950465659084 : ℕ) : ZMod 6542463879821190980177083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6542463879821190980177083 - 1) / 197 = 33210476547315690254706 from by norm_num]
      have h2 : (2 : ZMod 6542463879821190980177083) ^ 33210476547315690254706 = ((302695685126722405725548 : ℕ) : ZMod 6542463879821190980177083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6542463879821190980177083 - 1) / 421 = 15540294251356748171442 from by norm_num]
      have h2 : (2 : ZMod 6542463879821190980177083) ^ 15540294251356748171442 = ((4937820784476567778409414 : ℕ) : ZMod 6542463879821190980177083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_4382485688481880477).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6542463879821190980177083 - 1) / 4382485688481880477 = 1492866 from by norm_num]
      have h2 : (2 : ZMod 6542463879821190980177083) ^ 1492866 = ((1176302796529980036111856 : ℕ) : ZMod 6542463879821190980177083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  refine lucas_primality 143934205356066201563895827 (2 : ZMod 143934205356066201563895827) ?_ (fun q hq hd => ?_)
  · rw [show 143934205356066201563895827 - 1 = 143934205356066201563895826 from by norm_num]
    reduce_mod_char
  · have e : 143934205356066201563895827 - 1 = [2 ^ 1, 11 ^ 1, 6542463879821190980177083 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143934205356066201563895827 - 1) / 2 = 71967102678033100781947913 from by norm_num]
      have h2 : (2 : ZMod 143934205356066201563895827) ^ 71967102678033100781947913 = ((143934205356066201563895826 : ℕ) : ZMod 143934205356066201563895827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143934205356066201563895827 - 1) / 11 = 13084927759642381960354166 from by norm_num]
      have h2 : (2 : ZMod 143934205356066201563895827) ^ 13084927759642381960354166 = ((55979481405648323256157028 : ℕ) : ZMod 143934205356066201563895827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6542463879821190980177083).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143934205356066201563895827 - 1) / 6542463879821190980177083 = 22 from by norm_num]
      have h2 : (2 : ZMod 143934205356066201563895827) ^ 22 = ((4194304 : ℕ) : ZMod 143934205356066201563895827) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_205719441953 : Nat.Prime 205719441953 := by
  refine lucas_primality 205719441953 (3 : ZMod 205719441953) ?_ (fun q hq hd => ?_)
  · rw [show 205719441953 - 1 = 205719441952 from by norm_num]
    reduce_mod_char
  · have e : 205719441953 - 1 = [2 ^ 5, 2711 ^ 1, 2371351 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (205719441953 - 1) / 2 = 102859720976 from by norm_num]
      have h2 : (3 : ZMod 205719441953) ^ 102859720976 = ((205719441952 : ℕ) : ZMod 205719441953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (205719441953 - 1) / 2711 = 75883232 from by norm_num]
      have h2 : (3 : ZMod 205719441953) ^ 75883232 = ((4273560570 : ℕ) : ZMod 205719441953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (205719441953 - 1) / 2371351 = 86752 from by norm_num]
      have h2 : (3 : ZMod 205719441953) ^ 86752 = ((10834566385 : ℕ) : ZMod 205719441953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_195748758767437 : Nat.Prime 195748758767437 := by
  refine lucas_primality 195748758767437 (5 : ZMod 195748758767437) ?_ (fun q hq hd => ?_)
  · rw [show 195748758767437 - 1 = 195748758767436 from by norm_num]
    reduce_mod_char
  · have e : 195748758767437 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 77069 ^ 1, 30237091 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (195748758767437 - 1) / 2 = 97874379383718 from by norm_num]
      have h2 : (5 : ZMod 195748758767437) ^ 97874379383718 = ((195748758767436 : ℕ) : ZMod 195748758767437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (195748758767437 - 1) / 3 = 65249586255812 from by norm_num]
      have h2 : (5 : ZMod 195748758767437) ^ 65249586255812 = ((120526769730724 : ℕ) : ZMod 195748758767437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (195748758767437 - 1) / 7 = 27964108395348 from by norm_num]
      have h2 : (5 : ZMod 195748758767437) ^ 27964108395348 = ((2877082152497 : ℕ) : ZMod 195748758767437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (195748758767437 - 1) / 77069 = 2539915644 from by norm_num]
      have h2 : (5 : ZMod 195748758767437) ^ 2539915644 = ((115110631963050 : ℕ) : ZMod 195748758767437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (195748758767437 - 1) / 30237091 = 6473796 from by norm_num]
      have h2 : (5 : ZMod 195748758767437) ^ 6473796 = ((31559865960517 : ℕ) : ZMod 195748758767437) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  refine lucas_primality 248411481702484405280107514962673 (3 : ZMod 248411481702484405280107514962673) ?_ (fun q hq hd => ?_)
  · rw [show 248411481702484405280107514962673 - 1 = 248411481702484405280107514962672 from by norm_num]
    reduce_mod_char
  · have e : 248411481702484405280107514962673 - 1 = [2 ^ 4, 31 ^ 1, 12437 ^ 1, 205719441953 ^ 1, 195748758767437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (248411481702484405280107514962673 - 1) / 2 = 124205740851242202640053757481336 from by norm_num]
      have h2 : (3 : ZMod 248411481702484405280107514962673) ^ 124205740851242202640053757481336 = ((248411481702484405280107514962672 : ℕ) : ZMod 248411481702484405280107514962673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (248411481702484405280107514962673 - 1) / 31 = 8013273603305948557422823063312 from by norm_num]
      have h2 : (3 : ZMod 248411481702484405280107514962673) ^ 8013273603305948557422823063312 = ((125685004432069299552140209654025 : ℕ) : ZMod 248411481702484405280107514962673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (248411481702484405280107514962673 - 1) / 12437 = 19973585406648259651049892656 from by norm_num]
      have h2 : (3 : ZMod 248411481702484405280107514962673) ^ 19973585406648259651049892656 = ((158881411364395858723403588302510 : ℕ) : ZMod 248411481702484405280107514962673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_205719441953).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (248411481702484405280107514962673 - 1) / 205719441953 = 1207525547144144528624 from by norm_num]
      have h2 : (3 : ZMod 248411481702484405280107514962673) ^ 1207525547144144528624 = ((162039476355389342845931287456077 : ℕ) : ZMod 248411481702484405280107514962673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_195748758767437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (248411481702484405280107514962673 - 1) / 195748758767437 = 1269032218986452656 from by norm_num]
      have h2 : (3 : ZMod 248411481702484405280107514962673) ^ 1269032218986452656 = ((82746826219909353526367536393009 : ℕ) : ZMod 248411481702484405280107514962673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_big53a : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  refine lucas_primality 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ?_ (fun q hq hd => ?_)
  · rw [show 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1 = 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056 from by norm_num]
    reduce_mod_char
  · have e : 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1 = [2 ^ 3, 7 ^ 1, 5527 ^ 1, 7070469846317 ^ 1, 4664179543917902803696459 ^ 1, 143934205356066201563895827 ^ 1, 248411481702484405280107514962673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1) / 2 = 182476402381175394826028194167853042953433268865302902189100199452671750787062946803594476864311071028 from by norm_num]
      have h2 : (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ^ 182476402381175394826028194167853042953433268865302902189100199452671750787062946803594476864311071028 = ((364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1) / 7 = 52136114966050112807436626905100869415266648247229400625457199843620500224875127658169850532660306008 from by norm_num]
      have h2 : (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ^ 52136114966050112807436626905100869415266648247229400625457199843620500224875127658169850532660306008 = ((140977355635381835397746221731343857484087283135211025585397593427251209458595145795894684322793232872 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1) / 5527 = 66030903702252721123947238707383044310994488462204777343622290375491858435702170003109997056019928 from by norm_num]
      have h2 : (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ^ 66030903702252721123947238707383044310994488462204777343622290375491858435702170003109997056019928 = ((156217408828383077101151340471870967962812174570108162280623433553004400374279231289146385738690899516 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_7070469846317).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1) / 7070469846317 = 51616485565305720947113204730506561587179698398146572052573595766761109204518715090402568 from by norm_num]
      have h2 : (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ^ 51616485565305720947113204730506561587179698398146572052573595766761109204518715090402568 = ((228826689415993472713889302496673236495410271526416976457497352801052241061039660833777909411912755892 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_4664179543917902803696459).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1) / 4664179543917902803696459 = 78245873969034875670994189602092672486010103126480843502372536930306091990584 from by norm_num]
      have h2 : (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ^ 78245873969034875670994189602092672486010103126480843502372536930306091990584 = ((261372447142712292854085874862455917140419317201362705079677556281963646470909336259920953729318641857 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_143934205356066201563895827).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1) / 143934205356066201563895827 = 2535552990059076420491866623995338069312226325690807747872610255237022740728 from by norm_num]
      have h2 : (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ^ 2535552990059076420491866623995338069312226325690807747872610255237022740728 = ((327155927419138317860229558102077395597941553601250340724648146989712515951571429828964071957683402549 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_248411481702484405280107514962673).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1) / 248411481702484405280107514962673 = 1469146282052472596606531577127038490077626268778505147100616691415272 from by norm_num]
      have h2 : (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ^ 1469146282052472596606531577127038490077626268778505147100616691415272 = ((347044956744669673303292188724549952206217052067274530112408977000240487567117337354524693731428871039 : ℕ) : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_big53 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  refine lucas_primality 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ?_ (fun q hq hd => ?_)
  · rw [show 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1 = 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272 from by norm_num]
    reduce_mod_char
  · have e : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1 = [2 ^ 5, 53 ^ 1, 281 ^ 1, 2690041 ^ 1, 212312431 ^ 1, 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1) / 2 = 49667602900331934107698320482283547833547332673070506647160293682721692359901428659868525247549670977820481636479035801136 from by norm_num]
      have h2 : (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ^ 49667602900331934107698320482283547833547332673070506647160293682721692359901428659868525247549670977820481636479035801136 = ((99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272 : ℕ) : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1) / 53 = 1874249166050261664441446055935228220133861610304547420647558252178177070184959572070510386699987584068697420244491917024 from by norm_num]
      have h2 : (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ^ 1874249166050261664441446055935228220133861610304547420647558252178177070184959572070510386699987584068697420244491917024 = ((99335205800663868215396640964567095667094665346141013294320585758505340460812581777774958153936739433437969490165236300897 : ℕ) : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1) / 281 = 353506070464995972296785199162160482801048631125056986812528780659940870888978139927889859413164917991604851505188866912 from by norm_num]
      have h2 : (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ^ 353506070464995972296785199162160482801048631125056986812528780659940870888978139927889859413164917991604851505188866912 = ((41024497677428980007346070365059581404608568193818369653702192875299327800524295914584874792549269962158587088232957264000 : ℕ) : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1) / 2690041 = 36927022971272136080972981811268711394025096772183402890260998760035027243005908578990822257021116762027405259978592 from by norm_num]
      have h2 : (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ^ 36927022971272136080972981811268711394025096772183402890260998760035027243005908578990822257021116762027405259978592 = ((47969218666661893197763208890317879191471533406115370866494363609815182422786279022586902745140805255889661244336624126526 : ℕ) : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_212312431).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1) / 212312431 = 467872772841378601215284662086352803652343208043908711564423598755003585823021626650476488091737510912118769310112 from by norm_num]
      have h2 : (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ^ 467872772841378601215284662086352803652343208043908711564423598755003585823021626650476488091737510912118769310112 = ((59568893495052870361560861394391923156745323240376467478463480901176150461956800811044577400637497766380935345066760776405 : ℕ) : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_big53a).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1) / 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 = 272186443026102406496 from by norm_num]
      have h2 : (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ^ 272186443026102406496 = ((73444681143067240831611707941278644735507798919102971178660511561445693866133963477445307299396776026426189301867371100388 : ℕ) : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_231388057 : Nat.Prime 231388057 := by
  refine lucas_primality 231388057 (5 : ZMod 231388057) ?_ (fun q hq hd => ?_)
  · rw [show 231388057 - 1 = 231388056 from by norm_num]
    reduce_mod_char
  · have e : 231388057 - 1 = [2 ^ 3, 3 ^ 3, 1071241 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 2 = 115694028 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 115694028 = ((231388056 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 3 = 77129352 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 77129352 = ((112171281 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (231388057 - 1) / 1071241 = 216 from by norm_num]
      have h2 : (5 : ZMod 231388057) ^ 216 = ((57968207 : ℕ) : ZMod 231388057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  refine lucas_primality 25342605037666235678081 (3 : ZMod 25342605037666235678081) ?_ (fun q hq hd => ?_)
  · rw [show 25342605037666235678081 - 1 = 25342605037666235678080 from by norm_num]
    reduce_mod_char
  · have e : 25342605037666235678081 - 1 = [2 ^ 7, 5 ^ 1, 59 ^ 1, 41771 ^ 1, 69439 ^ 1, 231388057 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 2 = 12671302518833117839040 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 12671302518833117839040 = ((25342605037666235678080 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 5 = 5068521007533247135616 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 5068521007533247135616 = ((12045453840338671229439 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 59 = 429535678604512469120 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 429535678604512469120 = ((25342605036566724050305 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 41771 = 606703335751268480 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 606703335751268480 = ((6111894263212213026581 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 69439 = 364962125573038720 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 364962125573038720 = ((14472089964485463320930 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_231388057).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25342605037666235678081 - 1) / 231388057 = 109524257069440 from by norm_num]
      have h2 : (3 : ZMod 25342605037666235678081) ^ 109524257069440 = ((20984638124727778467482 : ℕ) : ZMod 25342605037666235678081) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_41088989 : Nat.Prime 41088989 := by
  refine lucas_primality 41088989 (2 : ZMod 41088989) ?_ (fun q hq hd => ?_)
  · rw [show 41088989 - 1 = 41088988 from by norm_num]
    reduce_mod_char
  · have e : 41088989 - 1 = [2 ^ 2, 10272247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (41088989 - 1) / 2 = 20544494 from by norm_num]
      have h2 : (2 : ZMod 41088989) ^ 20544494 = ((41088988 : ℕ) : ZMod 41088989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (41088989 - 1) / 10272247 = 4 from by norm_num]
      have h2 : (2 : ZMod 41088989) ^ 4 = ((16 : ℕ) : ZMod 41088989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_23913791599 : Nat.Prime 23913791599 := by
  refine lucas_primality 23913791599 (3 : ZMod 23913791599) ?_ (fun q hq hd => ?_)
  · rw [show 23913791599 - 1 = 23913791598 from by norm_num]
    reduce_mod_char
  · have e : 23913791599 - 1 = [2 ^ 1, 3 ^ 1, 97 ^ 1, 41088989 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23913791599 - 1) / 2 = 11956895799 from by norm_num]
      have h2 : (3 : ZMod 23913791599) ^ 11956895799 = ((23913791598 : ℕ) : ZMod 23913791599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23913791599 - 1) / 3 = 7971263866 from by norm_num]
      have h2 : (3 : ZMod 23913791599) ^ 7971263866 = ((7534489922 : ℕ) : ZMod 23913791599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23913791599 - 1) / 97 = 246533934 from by norm_num]
      have h2 : (3 : ZMod 23913791599) ^ 246533934 = ((6905936498 : ℕ) : ZMod 23913791599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_41088989).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23913791599 - 1) / 41088989 = 582 from by norm_num]
      have h2 : (3 : ZMod 23913791599) ^ 582 = ((2423875703 : ℕ) : ZMod 23913791599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_30003977429 : Nat.Prime 30003977429 := by
  refine lucas_primality 30003977429 (2 : ZMod 30003977429) ?_ (fun q hq hd => ?_)
  · rw [show 30003977429 - 1 = 30003977428 from by norm_num]
    reduce_mod_char
  · have e : 30003977429 - 1 = [2 ^ 2, 107 ^ 1, 1051 ^ 1, 66701 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30003977429 - 1) / 2 = 15001988714 from by norm_num]
      have h2 : (2 : ZMod 30003977429) ^ 15001988714 = ((30003977428 : ℕ) : ZMod 30003977429) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30003977429 - 1) / 107 = 280411004 from by norm_num]
      have h2 : (2 : ZMod 30003977429) ^ 280411004 = ((25371585421 : ℕ) : ZMod 30003977429) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30003977429 - 1) / 1051 = 28548028 from by norm_num]
      have h2 : (2 : ZMod 30003977429) ^ 28548028 = ((1505153919 : ℕ) : ZMod 30003977429) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30003977429 - 1) / 66701 = 449828 from by norm_num]
      have h2 : (2 : ZMod 30003977429) ^ 449828 = ((10441240786 : ℕ) : ZMod 30003977429) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_39654649898881 : Nat.Prime 39654649898881 := by
  refine lucas_primality 39654649898881 (11 : ZMod 39654649898881) ?_ (fun q hq hd => ?_)
  · rw [show 39654649898881 - 1 = 39654649898880 from by norm_num]
    reduce_mod_char
  · have e : 39654649898881 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 17 ^ 1, 103 ^ 1, 11795239 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 2 = 19827324949440 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 19827324949440 = ((39654649898880 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 3 = 13218216632960 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 13218216632960 = ((3203987498103 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 5 = 7930929979776 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 7930929979776 = ((17242888774014 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 17 = 2332626464640 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 2332626464640 = ((33122663870131 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 103 = 384996600960 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 384996600960 = ((10413302103367 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 11795239 = 3361920 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 3361920 = ((10062692313671 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  refine lucas_primality 406910649418155548474076559 (3 : ZMod 406910649418155548474076559) ?_ (fun q hq hd => ?_)
  · rw [show 406910649418155548474076559 - 1 = 406910649418155548474076558 from by norm_num]
    reduce_mod_char
  · have e : 406910649418155548474076559 - 1 = [2 ^ 1, 3 ^ 2, 19 ^ 1, 30003977429 ^ 1, 39654649898881 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 2 = 203455324709077774237038279 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 203455324709077774237038279 = ((406910649418155548474076558 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 3 = 135636883139385182824692186 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 135636883139385182824692186 = ((373224210996521114412544510 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 19 = 21416349969376607814425082 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 21416349969376607814425082 = ((79923301857745904566979260 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_30003977429).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 30003977429 = 13561890265417302 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 13561890265417302 = ((153253655268770349690508152 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_39654649898881).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 39654649898881 = 10261360280718 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 10261360280718 = ((231594671585532463727952408 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  refine lucas_primality 1035817877926014488587133818491976759389034764353 (3 : ZMod 1035817877926014488587133818491976759389034764353) ?_ (fun q hq hd => ?_)
  · rw [show 1035817877926014488587133818491976759389034764353 - 1 = 1035817877926014488587133818491976759389034764352 from by norm_num]
    reduce_mod_char
  · have e : 1035817877926014488587133818491976759389034764353 - 1 = [2 ^ 6, 23 ^ 1, 29 ^ 1, 61 ^ 1, 40879 ^ 1, 23913791599 ^ 1, 406910649418155548474076559 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 2 = 517908938963007244293566909245988379694517382176 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 517908938963007244293566909245988379694517382176 = ((1035817877926014488587133818491976759389034764352 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 23 = 45035559909826716895092774717042467799523250624 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 45035559909826716895092774717042467799523250624 = ((532418040580480529627140381156817492440592802428 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 29 = 35717857859517740985763235120412991703070164288 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 35717857859517740985763235120412991703070164288 = ((805467152843935175360603942703039789107978338642 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 61 = 16980620949606794894871046204786504252279258432 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 16980620949606794894871046204786504252279258432 = ((927120828761776938383474758303029888210101607078 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 40879 = 25338630541990129127110100992978711793073088 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 25338630541990129127110100992978711793073088 = ((599328393087324891183605870052822243747740391379 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_23913791599).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 23913791599 = 43314665248204686781469589509739072448 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 43314665248204686781469589509739072448 = ((830585006701992133187521285071347477752447876274 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_406910649418155548474076559).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 406910649418155548474076559 = 2545565910863079867328 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 2545565910863079867328 = ((658985238008029023440986352329456901594638057862 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_29039512946627 : Nat.Prime 29039512946627 := by
  refine lucas_primality 29039512946627 (2 : ZMod 29039512946627) ?_ (fun q hq hd => ?_)
  · rw [show 29039512946627 - 1 = 29039512946626 from by norm_num]
    reduce_mod_char
  · have e : 29039512946627 - 1 = [2 ^ 1, 7 ^ 1, 13 ^ 2, 7043 ^ 1, 1742677 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 2 = 14519756473313 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 14519756473313 = ((29039512946626 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 7 = 4148501849518 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 4148501849518 = ((9821549084690 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 13 = 2233808688202 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 2233808688202 = ((28481508141706 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 7043 = 4123173782 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 4123173782 = ((17773452077308 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 1742677 = 16663738 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 16663738 = ((27207431591355 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_132025508897 : Nat.Prime 132025508897 := by
  refine lucas_primality 132025508897 (3 : ZMod 132025508897) ?_ (fun q hq hd => ?_)
  · rw [show 132025508897 - 1 = 132025508896 from by norm_num]
    reduce_mod_char
  · have e : 132025508897 - 1 = [2 ^ 5, 43 ^ 1, 1187 ^ 1, 80833 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (132025508897 - 1) / 2 = 66012754448 from by norm_num]
      have h2 : (3 : ZMod 132025508897) ^ 66012754448 = ((132025508896 : ℕ) : ZMod 132025508897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (132025508897 - 1) / 43 = 3070360672 from by norm_num]
      have h2 : (3 : ZMod 132025508897) ^ 3070360672 = ((63945542772 : ℕ) : ZMod 132025508897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (132025508897 - 1) / 1187 = 111226208 from by norm_num]
      have h2 : (3 : ZMod 132025508897) ^ 111226208 = ((13123573493 : ℕ) : ZMod 132025508897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (132025508897 - 1) / 80833 = 1633312 from by norm_num]
      have h2 : (3 : ZMod 132025508897) ^ 1633312 = ((117755555055 : ℕ) : ZMod 132025508897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  refine lucas_primality 34905874893880942231853 (2 : ZMod 34905874893880942231853) ?_ (fun q hq hd => ?_)
  · rw [show 34905874893880942231853 - 1 = 34905874893880942231852 from by norm_num]
    reduce_mod_char
  · have e : 34905874893880942231853 - 1 = [2 ^ 2, 11 ^ 1, 13 ^ 1, 20327 ^ 1, 22739 ^ 1, 132025508897 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 2 = 17452937446940471115926 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 17452937446940471115926 = ((34905874893880942231852 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 11 = 3173261353989176566532 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 3173261353989176566532 = ((373234738294953777633 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 13 = 2685067299529303248604 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 2685067299529303248604 = ((31446733516879407488352 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 20327 = 1717217242774681076 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 1717217242774681076 = ((27151190871886312105948 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 22739 = 1535066401067810468 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 1535066401067810468 = ((8990698010033963719522 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_132025508897).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 132025508897 = 264387353516 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 264387353516 = ((31345408099790062276724 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  refine lucas_primality 981624360245576690649742817048370330199387 (2 : ZMod 981624360245576690649742817048370330199387) ?_ (fun q hq hd => ?_)
  · rw [show 981624360245576690649742817048370330199387 - 1 = 981624360245576690649742817048370330199386 from by norm_num]
    reduce_mod_char
  · have e : 981624360245576690649742817048370330199387 - 1 = [2 ^ 1, 3 ^ 1, 103 ^ 1, 1567 ^ 1, 29039512946627 ^ 1, 34905874893880942231853 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 2 = 490812180122788345324871408524185165099693 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 490812180122788345324871408524185165099693 = ((981624360245576690649742817048370330199386 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 3 = 327208120081858896883247605682790110066462 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 327208120081858896883247605682790110066462 = ((534735071742894434574018786612322003604016 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 103 = 9530333594617249423783910845129809031062 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 9530333594617249423783910845129809031062 = ((669661159638804836479140852330997275642577 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 1567 = 626435456442614352680116666910255475558 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 626435456442614352680116666910255475558 = ((697879158699522726043707773905096312454976 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_29039512946627).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 29039512946627 = 33803058682483667742979836318 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 33803058682483667742979836318 = ((529078581745026988051256425689419722429903 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_34905874893880942231853).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 34905874893880942231853 = 28122038574591266562 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 28122038574591266562 = ((200999575589203485466143358777468394722570 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  refine lucas_primality 151170151477818810360060393825449030850705599 (11 : ZMod 151170151477818810360060393825449030850705599) ?_ (fun q hq hd => ?_)
  · rw [show 151170151477818810360060393825449030850705599 - 1 = 151170151477818810360060393825449030850705598 from by norm_num]
    reduce_mod_char
  · have e : 151170151477818810360060393825449030850705599 - 1 = [2 ^ 1, 7 ^ 1, 11 ^ 1, 981624360245576690649742817048370330199387 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151170151477818810360060393825449030850705599 - 1) / 2 = 75585075738909405180030196912724515425352799 from by norm_num]
      have h2 : (11 : ZMod 151170151477818810360060393825449030850705599) ^ 75585075738909405180030196912724515425352799 = ((151170151477818810360060393825449030850705598 : ℕ) : ZMod 151170151477818810360060393825449030850705599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151170151477818810360060393825449030850705599 - 1) / 7 = 21595735925402687194294341975064147264386514 from by norm_num]
      have h2 : (11 : ZMod 151170151477818810360060393825449030850705599) ^ 21595735925402687194294341975064147264386514 = ((71919068442981945001304191533577721199981652 : ℕ) : ZMod 151170151477818810360060393825449030850705599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151170151477818810360060393825449030850705599 - 1) / 11 = 13742741043438073669096399438677184622791418 from by norm_num]
      have h2 : (11 : ZMod 151170151477818810360060393825449030850705599) ^ 13742741043438073669096399438677184622791418 = ((54900456502842492096255667981047833312017729 : ℕ) : ZMod 151170151477818810360060393825449030850705599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_981624360245576690649742817048370330199387).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151170151477818810360060393825449030850705599 - 1) / 981624360245576690649742817048370330199387 = 154 from by norm_num]
      have h2 : (11 : ZMod 151170151477818810360060393825449030850705599) ^ 154 = ((25236506869975981863497784963887124780123806 : ℕ) : ZMod 151170151477818810360060393825449030850705599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  refine lucas_primality 172636312987669081431188969748662793231505794059 (2 : ZMod 172636312987669081431188969748662793231505794059) ?_ (fun q hq hd => ?_)
  · rw [show 172636312987669081431188969748662793231505794059 - 1 = 172636312987669081431188969748662793231505794058 from by norm_num]
    reduce_mod_char
  · have e : 172636312987669081431188969748662793231505794059 - 1 = [2 ^ 1, 571 ^ 1, 151170151477818810360060393825449030850705599 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172636312987669081431188969748662793231505794059 - 1) / 2 = 86318156493834540715594484874331396615752897029 from by norm_num]
      have h2 : (2 : ZMod 172636312987669081431188969748662793231505794059) ^ 86318156493834540715594484874331396615752897029 = ((172636312987669081431188969748662793231505794058 : ℕ) : ZMod 172636312987669081431188969748662793231505794059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172636312987669081431188969748662793231505794059 - 1) / 571 = 302340302955637620720120787650898061701411198 from by norm_num]
      have h2 : (2 : ZMod 172636312987669081431188969748662793231505794059) ^ 302340302955637620720120787650898061701411198 = ((72324866848345640127849888076157957867248791683 : ℕ) : ZMod 172636312987669081431188969748662793231505794059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_151170151477818810360060393825449030850705599).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172636312987669081431188969748662793231505794059 - 1) / 151170151477818810360060393825449030850705599 = 1142 from by norm_num]
      have h2 : (2 : ZMod 172636312987669081431188969748662793231505794059) ^ 1142 = ((112590168711800986191129986599862106206614035115 : ℕ) : ZMod 172636312987669081431188969748662793231505794059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_14254355329 : Nat.Prime 14254355329 := by
  refine lucas_primality 14254355329 (13 : ZMod 14254355329) ?_ (fun q hq hd => ?_)
  · rw [show 14254355329 - 1 = 14254355328 from by norm_num]
    reduce_mod_char
  · have e : 14254355329 - 1 = [2 ^ 7, 3 ^ 1, 71 ^ 1, 522827 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14254355329 - 1) / 2 = 7127177664 from by norm_num]
      have h2 : (13 : ZMod 14254355329) ^ 7127177664 = ((14254355328 : ℕ) : ZMod 14254355329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14254355329 - 1) / 3 = 4751451776 from by norm_num]
      have h2 : (13 : ZMod 14254355329) ^ 4751451776 = ((6219795169 : ℕ) : ZMod 14254355329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14254355329 - 1) / 71 = 200765568 from by norm_num]
      have h2 : (13 : ZMod 14254355329) ^ 200765568 = ((12313507476 : ℕ) : ZMod 14254355329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14254355329 - 1) / 522827 = 27264 from by norm_num]
      have h2 : (13 : ZMod 14254355329) ^ 27264 = ((835828774 : ℕ) : ZMod 14254355329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_32871186029052837857 : Nat.Prime 32871186029052837857 := by
  refine lucas_primality 32871186029052837857 (3 : ZMod 32871186029052837857) ?_ (fun q hq hd => ?_)
  · rw [show 32871186029052837857 - 1 = 32871186029052837856 from by norm_num]
    reduce_mod_char
  · have e : 32871186029052837857 - 1 = [2 ^ 5, 13 ^ 1, 73 ^ 1, 163 ^ 1, 209333 ^ 1, 31722973 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 2 = 16435593014526418928 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 16435593014526418928 = ((32871186029052837856 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 13 = 2528552771465602912 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 2528552771465602912 = ((10844240172637385508 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 73 = 450290219576066272 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 450290219576066272 = ((24124097947292484988 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 163 = 201663717969649312 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 201663717969649312 = ((1767697993014478811 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 209333 = 157028208782432 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 157028208782432 = ((28348540624187498680 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 31722973 = 1036195000672 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 1036195000672 = ((25445273139286390166 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_286297736737 : Nat.Prime 286297736737 := by
  refine lucas_primality 286297736737 (7 : ZMod 286297736737) ?_ (fun q hq hd => ?_)
  · rw [show 286297736737 - 1 = 286297736736 from by norm_num]
    reduce_mod_char
  · have e : 286297736737 - 1 = [2 ^ 5, 3 ^ 1, 11 ^ 1, 79 ^ 2, 43441 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 2 = 143148868368 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 143148868368 = ((286297736736 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 3 = 95432578912 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 95432578912 = ((178026525535 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 11 = 26027066976 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 26027066976 = ((122434056610 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 79 = 3624021984 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 3624021984 = ((217095428881 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 43441 = 6590496 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 6590496 = ((180568610765 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  refine lucas_primality 3508428556083287152033 (5 : ZMod 3508428556083287152033) ?_ (fun q hq hd => ?_)
  · rw [show 3508428556083287152033 - 1 = 3508428556083287152032 from by norm_num]
    reduce_mod_char
  · have e : 3508428556083287152033 - 1 = [2 ^ 5, 3 ^ 1, 71 ^ 1, 83 ^ 1, 151 ^ 1, 2607359 ^ 1, 15751691 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3508428556083287152033 - 1) / 2 = 1754214278041643576016 from by norm_num]
      have h2 : (5 : ZMod 3508428556083287152033) ^ 1754214278041643576016 = ((3508428556083287152032 : ℕ) : ZMod 3508428556083287152033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3508428556083287152033 - 1) / 3 = 1169476185361095717344 from by norm_num]
      have h2 : (5 : ZMod 3508428556083287152033) ^ 1169476185361095717344 = ((803855179214205678374 : ℕ) : ZMod 3508428556083287152033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3508428556083287152033 - 1) / 71 = 49414486705398410592 from by norm_num]
      have h2 : (5 : ZMod 3508428556083287152033) ^ 49414486705398410592 = ((1397128456765026615991 : ℕ) : ZMod 3508428556083287152033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3508428556083287152033 - 1) / 83 = 42270223567268519904 from by norm_num]
      have h2 : (5 : ZMod 3508428556083287152033) ^ 42270223567268519904 = ((1112292351639404050809 : ℕ) : ZMod 3508428556083287152033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3508428556083287152033 - 1) / 151 = 23234626199227067232 from by norm_num]
      have h2 : (5 : ZMod 3508428556083287152033) ^ 23234626199227067232 = ((1088692448692479591914 : ℕ) : ZMod 3508428556083287152033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3508428556083287152033 - 1) / 2607359 = 1345587069553248 from by norm_num]
      have h2 : (5 : ZMod 3508428556083287152033) ^ 1345587069553248 = ((1226379721035605012678 : ℕ) : ZMod 3508428556083287152033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3508428556083287152033 - 1) / 15751691 = 222733454845152 from by norm_num]
      have h2 : (5 : ZMod 3508428556083287152033) ^ 222733454845152 = ((1588448535949389350184 : ℕ) : ZMod 3508428556083287152033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_33137243899 : Nat.Prime 33137243899 := by
  refine lucas_primality 33137243899 (2 : ZMod 33137243899) ?_ (fun q hq hd => ?_)
  · rw [show 33137243899 - 1 = 33137243898 from by norm_num]
    reduce_mod_char
  · have e : 33137243899 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 113 ^ 1, 4443181 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 2 = 16568621949 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 16568621949 = ((33137243898 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 3 = 11045747966 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 11045747966 = ((18422866444 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 11 = 3012476718 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 3012476718 = ((26089263315 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 113 = 293249946 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 293249946 = ((9402151728 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 4443181 = 7458 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 7458 = ((2940881471 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  refine lucas_primality 17547835073985096343806660481 (11 : ZMod 17547835073985096343806660481) ?_ (fun q hq hd => ?_)
  · rw [show 17547835073985096343806660481 - 1 = 17547835073985096343806660480 from by norm_num]
    reduce_mod_char
  · have e : 17547835073985096343806660481 - 1 = [2 ^ 7, 3 ^ 2, 5 ^ 1, 109 ^ 1, 881 ^ 1, 2687 ^ 1, 356299 ^ 1, 33137243899 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 2 = 8773917536992548171903330240 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 8773917536992548171903330240 = ((17547835073985096343806660480 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 3 = 5849278357995032114602220160 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 5849278357995032114602220160 = ((12844867780222037206157219952 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 5 = 3509567014797019268761332096 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 3509567014797019268761332096 = ((7604339284110852898290395306 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 109 = 160989312605367856365198720 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 160989312605367856365198720 = ((17547835073913038749768732545 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 881 = 19918087484659587223390080 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 19918087484659587223390080 = ((7076876944390057871797569075 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 2687 = 6530642007437698676519040 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 6530642007437698676519040 = ((5199683774697941326256538767 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 356299 = 49250306832141253115520 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 49250306832141253115520 = ((15633297874758345545609956107 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_33137243899).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 33137243899 = 529550228361467520 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 529550228361467520 = ((1987871765185186896019255433 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_939322073 : Nat.Prime 939322073 := by
  refine lucas_primality 939322073 (3 : ZMod 939322073) ?_ (fun q hq hd => ?_)
  · rw [show 939322073 - 1 = 939322072 from by norm_num]
    reduce_mod_char
  · have e : 939322073 - 1 = [2 ^ 3, 13 ^ 1, 31 ^ 1, 47 ^ 1, 6199 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (939322073 - 1) / 2 = 469661036 from by norm_num]
      have h2 : (3 : ZMod 939322073) ^ 469661036 = ((939322072 : ℕ) : ZMod 939322073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (939322073 - 1) / 13 = 72255544 from by norm_num]
      have h2 : (3 : ZMod 939322073) ^ 72255544 = ((788968313 : ℕ) : ZMod 939322073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (939322073 - 1) / 31 = 30300712 from by norm_num]
      have h2 : (3 : ZMod 939322073) ^ 30300712 = ((248398974 : ℕ) : ZMod 939322073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (939322073 - 1) / 47 = 19985576 from by norm_num]
      have h2 : (3 : ZMod 939322073) ^ 19985576 = ((547133769 : ℕ) : ZMod 939322073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (939322073 - 1) / 6199 = 151528 from by norm_num]
      have h2 : (3 : ZMod 939322073) ^ 151528 = ((337400200 : ℕ) : ZMod 939322073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_2466626023 : Nat.Prime 2466626023 := by
  refine lucas_primality 2466626023 (5 : ZMod 2466626023) ?_ (fun q hq hd => ?_)
  · rw [show 2466626023 - 1 = 2466626022 from by norm_num]
    reduce_mod_char
  · have e : 2466626023 - 1 = [2 ^ 1, 3 ^ 2, 7 ^ 1, 19576397 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2466626023 - 1) / 2 = 1233313011 from by norm_num]
      have h2 : (5 : ZMod 2466626023) ^ 1233313011 = ((2466626022 : ℕ) : ZMod 2466626023) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2466626023 - 1) / 3 = 822208674 from by norm_num]
      have h2 : (5 : ZMod 2466626023) ^ 822208674 = ((2202296969 : ℕ) : ZMod 2466626023) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2466626023 - 1) / 7 = 352375146 from by norm_num]
      have h2 : (5 : ZMod 2466626023) ^ 352375146 = ((2414004568 : ℕ) : ZMod 2466626023) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2466626023 - 1) / 19576397 = 126 from by norm_num]
      have h2 : (5 : ZMod 2466626023) ^ 126 = ((176458937 : ℕ) : ZMod 2466626023) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_84610146641921449 : Nat.Prime 84610146641921449 := by
  refine lucas_primality 84610146641921449 (14 : ZMod 84610146641921449) ?_ (fun q hq hd => ?_)
  · rw [show 84610146641921449 - 1 = 84610146641921448 from by norm_num]
    reduce_mod_char
  · have e : 84610146641921449 - 1 = [2 ^ 3, 3 ^ 1, 1429249 ^ 1, 2466626023 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (84610146641921449 - 1) / 2 = 42305073320960724 from by norm_num]
      have h2 : (14 : ZMod 84610146641921449) ^ 42305073320960724 = ((84610146641921448 : ℕ) : ZMod 84610146641921449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (84610146641921449 - 1) / 3 = 28203382213973816 from by norm_num]
      have h2 : (14 : ZMod 84610146641921449) ^ 28203382213973816 = ((22064079393981808 : ℕ) : ZMod 84610146641921449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (84610146641921449 - 1) / 1429249 = 59199024552 from by norm_num]
      have h2 : (14 : ZMod 84610146641921449) ^ 59199024552 = ((13641884936954848 : ℕ) : ZMod 84610146641921449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2466626023).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (84610146641921449 - 1) / 2466626023 = 34301976 from by norm_num]
      have h2 : (14 : ZMod 84610146641921449) ^ 34301976 = ((74719707683001508 : ℕ) : ZMod 84610146641921449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_284152397 : Nat.Prime 284152397 := by
  refine lucas_primality 284152397 (2 : ZMod 284152397) ?_ (fun q hq hd => ?_)
  · rw [show 284152397 - 1 = 284152396 from by norm_num]
    reduce_mod_char
  · have e : 284152397 - 1 = [2 ^ 2, 11 ^ 1, 23 ^ 1, 61 ^ 1, 4603 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (284152397 - 1) / 2 = 142076198 from by norm_num]
      have h2 : (2 : ZMod 284152397) ^ 142076198 = ((284152396 : ℕ) : ZMod 284152397) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (284152397 - 1) / 11 = 25832036 from by norm_num]
      have h2 : (2 : ZMod 284152397) ^ 25832036 = ((16882648 : ℕ) : ZMod 284152397) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (284152397 - 1) / 23 = 12354452 from by norm_num]
      have h2 : (2 : ZMod 284152397) ^ 12354452 = ((254034255 : ℕ) : ZMod 284152397) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (284152397 - 1) / 61 = 4658236 from by norm_num]
      have h2 : (2 : ZMod 284152397) ^ 4658236 = ((229533790 : ℕ) : ZMod 284152397) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (284152397 - 1) / 4603 = 61732 from by norm_num]
      have h2 : (2 : ZMod 284152397) ^ 61732 = ((193554329 : ℕ) : ZMod 284152397) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_7898868331807 : Nat.Prime 7898868331807 := by
  refine lucas_primality 7898868331807 (3 : ZMod 7898868331807) ?_ (fun q hq hd => ?_)
  · rw [show 7898868331807 - 1 = 7898868331806 from by norm_num]
    reduce_mod_char
  · have e : 7898868331807 - 1 = [2 ^ 1, 3 ^ 1, 41 ^ 1, 113 ^ 1, 284152397 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7898868331807 - 1) / 2 = 3949434165903 from by norm_num]
      have h2 : (3 : ZMod 7898868331807) ^ 3949434165903 = ((7898868331806 : ℕ) : ZMod 7898868331807) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7898868331807 - 1) / 3 = 2632956110602 from by norm_num]
      have h2 : (3 : ZMod 7898868331807) ^ 2632956110602 = ((6980499165513 : ℕ) : ZMod 7898868331807) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7898868331807 - 1) / 41 = 192655325166 from by norm_num]
      have h2 : (3 : ZMod 7898868331807) ^ 192655325166 = ((5522702945804 : ℕ) : ZMod 7898868331807) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7898868331807 - 1) / 113 = 69901489662 from by norm_num]
      have h2 : (3 : ZMod 7898868331807) ^ 69901489662 = ((4146700210166 : ℕ) : ZMod 7898868331807) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_284152397).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7898868331807 - 1) / 284152397 = 27798 from by norm_num]
      have h2 : (3 : ZMod 7898868331807) ^ 27798 = ((92670344028 : ℕ) : ZMod 7898868331807) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_46713622955046652949 : Nat.Prime 46713622955046652949 := by
  refine lucas_primality 46713622955046652949 (2 : ZMod 46713622955046652949) ?_ (fun q hq hd => ?_)
  · rw [show 46713622955046652949 - 1 = 46713622955046652948 from by norm_num]
    reduce_mod_char
  · have e : 46713622955046652949 - 1 = [2 ^ 2, 7 ^ 1, 211213 ^ 1, 7898868331807 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46713622955046652949 - 1) / 2 = 23356811477523326474 from by norm_num]
      have h2 : (2 : ZMod 46713622955046652949) ^ 23356811477523326474 = ((46713622955046652948 : ℕ) : ZMod 46713622955046652949) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46713622955046652949 - 1) / 7 = 6673374707863807564 from by norm_num]
      have h2 : (2 : ZMod 46713622955046652949) ^ 6673374707863807564 = ((16594655574771944787 : ℕ) : ZMod 46713622955046652949) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46713622955046652949 - 1) / 211213 = 221168313290596 from by norm_num]
      have h2 : (2 : ZMod 46713622955046652949) ^ 221168313290596 = ((23711257157529294641 : ℕ) : ZMod 46713622955046652949) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_7898868331807).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46713622955046652949 - 1) / 7898868331807 = 5913964 from by norm_num]
      have h2 : (2 : ZMod 46713622955046652949) ^ 5913964 = ((24169292539599361806 : ℕ) : ZMod 46713622955046652949) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_10149175069282879921381147267876162392883116313876609 : Nat.Prime 10149175069282879921381147267876162392883116313876609 := by
  refine lucas_primality 10149175069282879921381147267876162392883116313876609 (17 : ZMod 10149175069282879921381147267876162392883116313876609) ?_ (fun q hq hd => ?_)
  · rw [show 10149175069282879921381147267876162392883116313876609 - 1 = 10149175069282879921381147267876162392883116313876608 from by norm_num]
    reduce_mod_char
  · have e : 10149175069282879921381147267876162392883116313876609 - 1 = [2 ^ 7, 3 ^ 3, 7 ^ 1, 113 ^ 1, 939322073 ^ 1, 84610146641921449 ^ 1, 46713622955046652949 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10149175069282879921381147267876162392883116313876609 - 1) / 2 = 5074587534641439960690573633938081196441558156938304 from by norm_num]
      have h2 : (17 : ZMod 10149175069282879921381147267876162392883116313876609) ^ 5074587534641439960690573633938081196441558156938304 = ((10149175069282879921381147267876162392883116313876608 : ℕ) : ZMod 10149175069282879921381147267876162392883116313876609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10149175069282879921381147267876162392883116313876609 - 1) / 3 = 3383058356427626640460382422625387464294372104625536 from by norm_num]
      have h2 : (17 : ZMod 10149175069282879921381147267876162392883116313876609) ^ 3383058356427626640460382422625387464294372104625536 = ((1632336094870125034235060553456347316300273906928111 : ℕ) : ZMod 10149175069282879921381147267876162392883116313876609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10149175069282879921381147267876162392883116313876609 - 1) / 7 = 1449882152754697131625878181125166056126159473410944 from by norm_num]
      have h2 : (17 : ZMod 10149175069282879921381147267876162392883116313876609) ^ 1449882152754697131625878181125166056126159473410944 = ((8433968720724227140367674083063627348576860085770355 : ℕ) : ZMod 10149175069282879921381147267876162392883116313876609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10149175069282879921381147267876162392883116313876609 - 1) / 113 = 89815708577724601074169444848461614096310763839616 from by norm_num]
      have h2 : (17 : ZMod 10149175069282879921381147267876162392883116313876609) ^ 89815708577724601074169444848461614096310763839616 = ((4746273291915382818567497657147409319547293344056940 : ℕ) : ZMod 10149175069282879921381147267876162392883116313876609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_939322073).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10149175069282879921381147267876162392883116313876609 - 1) / 939322073 = 10804787155558389525230657778736306128391296 from by norm_num]
      have h2 : (17 : ZMod 10149175069282879921381147267876162392883116313876609) ^ 10804787155558389525230657778736306128391296 = ((3047513520264492651217717574467040445372038088348610 : ℕ) : ZMod 10149175069282879921381147267876162392883116313876609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_84610146641921449).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10149175069282879921381147267876162392883116313876609 - 1) / 84610146641921449 = 119952221714438076347011540181361792 from by norm_num]
      have h2 : (17 : ZMod 10149175069282879921381147267876162392883116313876609) ^ 119952221714438076347011540181361792 = ((4329989465469753432460698825803160684258442192207272 : ℕ) : ZMod 10149175069282879921381147267876162392883116313876609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_46713622955046652949).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10149175069282879921381147267876162392883116313876609 - 1) / 46713622955046652949 = 217263710824776123994394821809792 from by norm_num]
      have h2 : (17 : ZMod 10149175069282879921381147267876162392883116313876609) ^ 217263710824776123994394821809792 = ((9591994084753482858496177339165748404203993010089388 : ℕ) : ZMod 10149175069282879921381147267876162392883116313876609) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

theorem prime_131101681409 : Nat.Prime 131101681409 := by
  refine lucas_primality 131101681409 (3 : ZMod 131101681409) ?_ (fun q hq hd => ?_)
  · rw [show 131101681409 - 1 = 131101681408 from by norm_num]
    reduce_mod_char
  · have e : 131101681409 - 1 = [2 ^ 8, 127 ^ 1, 4032409 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131101681409 - 1) / 2 = 65550840704 from by norm_num]
      have h2 : (3 : ZMod 131101681409) ^ 65550840704 = ((131101681408 : ℕ) : ZMod 131101681409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131101681409 - 1) / 127 = 1032296704 from by norm_num]
      have h2 : (3 : ZMod 131101681409) ^ 1032296704 = ((26867175662 : ℕ) : ZMod 131101681409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (131101681409 - 1) / 4032409 = 32512 from by norm_num]
      have h2 : (3 : ZMod 131101681409) ^ 32512 = ((17739623400 : ℕ) : ZMod 131101681409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by norm_num)

set_option maxRecDepth 8192 in
theorem kill_5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*40) = 40) : False := by
  have h4278255361 : 4278255361 ∈ P := force_root hP hE hD prime_4278255361 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h2139127681 : 2139127681 ∈ P := force_from_child hP hE prime_2139127681 (by norm_num) (by norm_num)
    h4278255361 ⟨2, by norm_num⟩
  have h101 : 101 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h2139127681 ⟨21179482, by norm_num⟩
  have h10589741 : 10589741 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h2139127681 ⟨202, by norm_num⟩
  exact collision hP hE (r := 17) (by norm_num) (by norm_num) (by norm_num)
    h101 h10589741 (by norm_num) ⟨6, by norm_num⟩ ⟨622926, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_11 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*88) = 88) : False := by
  have h257 : 257 ∈ P := force_257 hP hE hm
  have h119782433 : 119782433 ∈ P := force_root hP hE hD prime_119782433 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  exact collision hP hE (r := 43) (by norm_num) (by norm_num) (by norm_num)
    h119782433 h257 (by norm_num) ⟨2785638, by norm_num⟩ ⟨6, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*104) = 104) : False := by
  have h43 : 43 ∈ P := force_43 hP hE hm
  have h78919881726271091143763623681 : 78919881726271091143763623681 ∈ P := force_root hP hE hD prime_78919881726271091143763623681 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h39459940863135545571881811841 : 39459940863135545571881811841 ∈ P := force_from_child hP hE prime_39459940863135545571881811841 (by norm_num) (by norm_num)
    h78919881726271091143763623681 ⟨2, by norm_num⟩
  have h19729970431567772785940905921 : 19729970431567772785940905921 ∈ P := force_from_child hP hE prime_19729970431567772785940905921 (by norm_num) (by norm_num)
    h39459940863135545571881811841 ⟨2, by norm_num⟩
  have h9864985215783886392970452961 : 9864985215783886392970452961 ∈ P := force_from_child hP hE prime_9864985215783886392970452961 (by norm_num) (by norm_num)
    h19729970431567772785940905921 ⟨2, by norm_num⟩
  exact collision hP hE (r := 11) (by norm_num) (by norm_num) (by norm_num)
    h9864985215783886392970452961 h43 (by norm_num) ⟨896816837798535126633677542, by norm_num⟩ ⟨4, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*136) = 136) : False := by
  have h41 : 41 ∈ P := force_41 hP hE he
  have h2368179743873 : 2368179743873 ∈ P := force_root hP hE hD prime_2368179743873 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by norm_num) (by norm_num)
    h2368179743873 h41 (by norm_num) ⟨338311391982, by norm_num⟩ ⟨6, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_23 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*184) = 184) : False := by
  have h41 : 41 ∈ P := force_41 hP hE he
  have h43717618369 : 43717618369 ∈ P := force_root hP hE hD prime_43717618369 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h937 : 937 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h43717618369 ⟨46657010, by norm_num⟩
  exact collision hP hE (r := 7) (by norm_num) (by norm_num) (by norm_num)
    h937 h41 (by norm_num) ⟨134, by norm_num⟩ ⟨6, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*328) = 328) : False := by
  have h41 : 41 ∈ P := force_41 hP hE he
  have h12239719573537 : 12239719573537 ∈ P := force_root hP hE hD prime_12239719573537 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h83 : 83 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h12239719573537 ⟨147466500886, by norm_num⟩
  exact collision hP hE (r := 7) (by norm_num) (by norm_num) (by norm_num)
    h83 h41 (by norm_num) ⟨12, by norm_num⟩ ⟨6, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_47 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*376) = 376) : False := by
  have h41 : 41 ∈ P := force_41 hP hE he
  have h3308801 : 3308801 ∈ P := force_root hP hE hD (by norm_num) (by norm_num) (by norm_num)
    (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by norm_num) (by norm_num)
    h3308801 h41 (by norm_num) ⟨472686, by norm_num⟩ ⟨6, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_53 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*424) = 424) : False := by
  have hbig53 : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∈ P := force_root hP hE hD prime_big53 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h1129 : 1129 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    hbig53 ⟨87985124712722646780687901651520899616558605266732518418353044610667302674758952453265766603276653636528754006163039506, by norm_num⟩
  have h113 : 113 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h1129 ⟨10, by norm_num⟩
  have h19 : 19 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h113 ⟨6, by norm_num⟩
  exact collision hP hE (r := 5) (by norm_num) (by norm_num) (by norm_num)
    h1129 h19 (by norm_num) ⟨226, by norm_num⟩ ⟨4, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_59 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*472) = 472) : False := by
  have h25342605037666235678081 : 25342605037666235678081 ∈ P := force_root hP hE hD prime_25342605037666235678081 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h673 : 673 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h25342605037666235678081 ⟨37656173904407482434, by norm_num⟩
  have h337 : 337 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h673 ⟨2, by norm_num⟩
  exact square_successor hP hE (r := 13) (by norm_num) (by norm_num) (by norm_num)
    h337 ⟨2, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_61 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*488) = 488) : False := by
  have h43 : 43 ∈ P := force_43 hP hE hm
  have h1035817877926014488587133818491976759389034764353 : 1035817877926014488587133818491976759389034764353 ∈ P := force_root hP hE hD prime_1035817877926014488587133818491976759389034764353 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h172636312987669081431188969748662793231505794059 : 172636312987669081431188969748662793231505794059 ∈ P := force_from_child hP hE prime_172636312987669081431188969748662793231505794059 (by norm_num) (by norm_num)
    h1035817877926014488587133818491976759389034764353 ⟨6, by norm_num⟩
  exact collision hP hE (r := 11) (by norm_num) (by norm_num) (by norm_num)
    h172636312987669081431188969748662793231505794059 h43 (by norm_num) ⟨15694210271606280130108088158969344839227799460, by norm_num⟩ ⟨4, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_71 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*568) = 568) : False := by
  have h14254355329 : 14254355329 ∈ P := force_root hP hE hD prime_14254355329 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h179 : 179 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h14254355329 ⟨79633270, by norm_num⟩
  exact collision hP hE (r := 5) (by norm_num) (by norm_num) (by norm_num)
    h14254355329 h179 (by norm_num) ⟨2850871066, by norm_num⟩ ⟨36, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_73 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*584) = 584) : False := by
  have h41 : 41 ∈ P := force_41 hP hE he
  have h32871186029052837857 : 32871186029052837857 ∈ P := force_root hP hE hD prime_32871186029052837857 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by norm_num) (by norm_num)
    h32871186029052837857 h41 (by norm_num) ⟨4695883718436119694, by norm_num⟩ ⟨6, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_79 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*632) = 632) : False := by
  have h41 : 41 ∈ P := force_41 hP hE he
  have h286297736737 : 286297736737 ∈ P := force_root hP hE hD prime_286297736737 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h13 : 13 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h286297736737 ⟨22022902826, by norm_num⟩
  exact collision hP hE (r := 7) (by norm_num) (by norm_num) (by norm_num)
    h13 h41 (by norm_num) ⟨2, by norm_num⟩ ⟨6, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_83 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*664) = 664) : False := by
  have h43 : 43 ∈ P := force_43 hP hE hm
  have h3508428556083287152033 : 3508428556083287152033 ∈ P := force_root hP hE hD prime_3508428556083287152033 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h12062621 : 12062621 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h3508428556083287152033 ⟨290851263260554, by norm_num⟩
  exact collision hP hE (r := 11) (by norm_num) (by norm_num) (by norm_num)
    h12062621 h43 (by norm_num) ⟨1096602, by norm_num⟩ ⟨4, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_101 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*808) = 808) : False := by
  have h41 : 41 ∈ P := force_41 hP hE he
  have h203617 : 203617 ∈ P := force_root hP hE hD (by norm_num) (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h1669 : 1669 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h203617 ⟨122, by norm_num⟩
  have h167 : 167 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h1669 ⟨10, by norm_num⟩
  exact collision hP hE (r := 7) (by norm_num) (by norm_num) (by norm_num)
    h167 h41 (by norm_num) ⟨24, by norm_num⟩ ⟨6, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_107 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*856) = 856) : False := by
  have h43 : 43 ∈ P := force_43 hP hE hm
  have h1489441 : 1489441 ∈ P := force_root hP hE hD (by norm_num) (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h744721 : 744721 ∈ P := force_from_child hP hE (by norm_num) (by norm_num) (by norm_num)
    h1489441 ⟨2, by norm_num⟩
  exact collision hP hE (r := 11) (by norm_num) (by norm_num) (by norm_num)
    h744721 h43 (by norm_num) ⟨67702, by norm_num⟩ ⟨4, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_109 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*872) = 872) : False := by
  have h43 : 43 ∈ P := force_43 hP hE hm
  have h17547835073985096343806660481 : 17547835073985096343806660481 ∈ P := force_root hP hE hD prime_17547835073985096343806660481 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  exact collision hP hE (r := 11) (by norm_num) (by norm_num) (by norm_num)
    h17547835073985096343806660481 h43 (by norm_num) ⟨1595257733998645122164241862, by norm_num⟩ ⟨4, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_113 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*904) = 904) : False := by
  have h65089 : 65089 ∈ P := force_root hP hE hD (by norm_num) (by norm_num) (by norm_num)
    (by reduce_mod_char)
  have h10149175069282879921381147267876162392883116313876609 : 10149175069282879921381147267876162392883116313876609 ∈ P := force_root hP hE hD prime_10149175069282879921381147267876162392883116313876609 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  exact collision hP hE (r := 5) (by norm_num) (by norm_num) (by norm_num)
    h65089 h10149175069282879921381147267876162392883116313876609 (by norm_num) ⟨13018, by norm_num⟩ ⟨2029835013856575984276229453575232478576623262775322, by norm_num⟩

set_option maxRecDepth 8192 in
theorem kill_127 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8) (hD : m % (2*1016) = 1016) : False := by
  have h41 : 41 ∈ P := force_41 hP hE he
  have h131101681409 : 131101681409 ∈ P := force_root hP hE hD prime_131101681409 (by norm_num) (by norm_num)
    (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by norm_num) (by norm_num)
    h131101681409 h41 (by norm_num) ⟨18728811630, by norm_num⟩ ⟨6, by norm_num⟩

end S6Slices

namespace S6Slices

theorem small_primes {q : ℕ} (hq : q.Prime) (h : q ≤ 127) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 ∨ q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 ∨ q = 83 ∨ q = 89 ∨ q = 97 ∨ q = 101 ∨ q = 103 ∨ q = 107 ∨ q = 109 ∨ q = 113 ∨ q = 127 := by
  interval_cases q <;> first | (norm_num at hq; done) | norm_num

-- If a = 8 mod 16 and q divides a / 8 then a is an odd multiple of 8 q.
theorem odd_multiple {a q : ℕ} (hq0 : 0 < q) (ha : a % 16 = 8) (hq : q ∣ a / 8) :
    a % (2 * (8 * q)) = 8 * q := by
  obtain ⟨k, hk⟩ := hq
  have h1 : a = 8 * (q * k) := by omega
  have hk2 : k % 2 = 1 := by
    by_contra hcon
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have h2 : a = 16 * (q * j) := by rw [h1, hj]; ring
    omega
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have h3 : a = 8 * q + 2 * (8 * q) * j := by rw [h1, hj]; ring
  rw [h3, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

end S6Slices

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro q hq hq127
  refine ⟨0, ?_⟩
  intro n hn hs he ha _ha72 hOld hNew hqd
  exfalso
  have hmul := S6Slices.odd_multiple hq.pos ha hqd
  obtain ⟨P, hP0, hE⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.balance_764 hn hs he
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (hP0 p hp).1
  have he8 : 764 % 8 = 4 := by decide
  rcases S6Slices.small_primes hq hq127 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · clear hE
    omega
  · exact hOld 24 (by simp) hmul
  · exact S6Slices.kill_5 hP hE he8 ha hmul
  · exact hOld 56 (by simp) hmul
  · exact S6Slices.kill_11 hP hE he8 ha hmul
  · exact S6Slices.kill_13 hP hE he8 ha hmul
  · exact S6Slices.kill_17 hP hE he8 ha hmul
  · exact hOld 152 (by simp) hmul
  · exact S6Slices.kill_23 hP hE he8 ha hmul
  · exact hNew 232 (by simp) hmul
  · exact hNew 248 (by simp) hmul
  · exact hNew 296 (by simp) hmul
  · exact S6Slices.kill_41 hP hE he8 ha hmul
  · exact hNew 344 (by simp) hmul
  · exact S6Slices.kill_47 hP hE he8 ha hmul
  · exact S6Slices.kill_53 hP hE he8 ha hmul
  · exact S6Slices.kill_59 hP hE he8 ha hmul
  · exact S6Slices.kill_61 hP hE he8 ha hmul
  · exact hNew 536 (by simp) hmul
  · exact S6Slices.kill_71 hP hE he8 ha hmul
  · exact S6Slices.kill_73 hP hE he8 ha hmul
  · exact S6Slices.kill_79 hP hE he8 ha hmul
  · exact S6Slices.kill_83 hP hE he8 ha hmul
  · exact hNew 712 (by simp) hmul
  · exact hNew 776 (by simp) hmul
  · exact S6Slices.kill_101 hP hE he8 ha hmul
  · exact hNew 824 (by simp) hmul
  · exact S6Slices.kill_107 hP hE he8 ha hmul
  · exact S6Slices.kill_109 hP hE he8 ha hmul
  · exact S6Slices.kill_113 hP hE he8 ha hmul
  · exact S6Slices.kill_127 hP hE he8 ha hmul
