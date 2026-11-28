import OMAReductions.R_oeis_a263979_R2
import Mathlib

namespace PrimeSquareIntervals

def squarePow {m : ℕ} (a : ZMod m) : ℕ → ℕ → ZMod m
  | 0, _ => 1
  | fuel+1, n =>
    let b := squarePow a fuel (n/2)
    if n % 2 = 0 then b*b else b*b*a

theorem squarePow_eq {m : ℕ} (a : ZMod m) (fuel n : ℕ) (hn : n < 2^fuel) :
    squarePow a fuel n = a^n := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 0 := by simpa using Nat.lt_one_iff.mp (by simpa using hn)
    simp [squarePow, h]
  | succ fuel ih =>
    have hd : n/2 < 2^fuel := by
      rw [pow_succ] at hn
      omega
    simp only [squarePow, ih (n/2) hd]
    split_ifs with he
    · rw [← pow_add]
      congr 1
      omega
    · rw [← pow_add, ← pow_succ]
      congr 1
      omega

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_41 : Nat.Prime 41 := by norm_num

private theorem prime_113 : Nat.Prime 113 := by norm_num

private theorem prime_421 : Nat.Prime 421 := by norm_num

private theorem prime_1409 : Nat.Prime 1409 := by norm_num

private theorem prime_5101 : Nat.Prime 5101 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_101 : Nat.Prime 101 := by norm_num

private theorem prime_20201 : Nat.Prime 20201 := by
  apply lucas_primality 20201 (6 : ZMod 20201)
  · rw [← squarePow_eq (6 : ZMod 20201) 34 (20201 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 20201 - 1 = 2 * (2 * (2 * (5 * (5 * (101))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_101] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (6 : ZMod 20201) 34 _ (by decide)] <;> decide +kernel

private theorem prime_199 : Nat.Prime 199 := by norm_num

private theorem prime_79601 : Nat.Prime 79601 := by
  apply lucas_primality 79601 (3 : ZMod 79601)
  · rw [← squarePow_eq (3 : ZMod 79601) 34 (79601 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 79601 - 1 = 2 * (2 * (2 * (2 * (5 * (5 * (199)))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_199] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (3 : ZMod 79601) 34 _ (by decide)] <;> decide +kernel

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_79 : Nat.Prime 79 := by norm_num

private theorem prime_312841 : Nat.Prime 312841 := by
  apply lucas_primality 312841 (29 : ZMod 312841)
  · rw [← squarePow_eq (29 : ZMod 312841) 34 (312841 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 312841 - 1 = 2 * (2 * (2 * (3 * (3 * (5 * (11 * (79))))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_79] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (29 : ZMod 312841) 34 _ (by decide)] <;> decide +kernel

private theorem prime_2657 : Nat.Prime 2657 := by norm_num

private theorem prime_1243477 : Nat.Prime 1243477 := by
  apply lucas_primality 1243477 (2 : ZMod 1243477)
  · rw [← squarePow_eq (2 : ZMod 1243477) 34 (1243477 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 1243477 - 1 = 2 * (2 * (3 * (3 * (13 * (2657))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_2657] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (2 : ZMod 1243477) 34 _ (by decide)] <;> decide +kernel

private theorem prime_131 : Nat.Prime 131 := by norm_num

private theorem prime_4945513 : Nat.Prime 4945513 := by
  apply lucas_primality 4945513 (23 : ZMod 4945513)
  · rw [← squarePow_eq (23 : ZMod 4945513) 34 (4945513 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 4945513 - 1 = 2 * (2 * (2 * (3 * (11 * (11 * (13 * (131))))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_131] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (23 : ZMod 4945513) 34 _ (by decide)] <;> decide +kernel

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_353 : Nat.Prime 353 := by norm_num

private theorem prime_607 : Nat.Prime 607 := by norm_num

private theorem prime_19712933 : Nat.Prime 19712933 := by
  apply lucas_primality 19712933 (2 : ZMod 19712933)
  · rw [← squarePow_eq (2 : ZMod 19712933) 34 (19712933 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 19712933 - 1 = 2 * (2 * (23 * (353 * (607)))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_23, Nat.prime_dvd_prime_iff_eq hq prime_353, Nat.prime_dvd_prime_iff_eq hq prime_607] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (2 : ZMod 19712933) 34 _ (by decide)] <;> decide +kernel

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_6269 : Nat.Prime 6269 := by norm_num

private theorem prime_78613261 : Nat.Prime 78613261 := by
  apply lucas_primality 78613261 (6 : ZMod 78613261)
  · rw [← squarePow_eq (6 : ZMod 78613261) 34 (78613261 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 78613261 - 1 = 2 * (2 * (3 * (5 * (11 * (19 * (6269)))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_6269] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (6 : ZMod 78613261) 34 _ (by decide)] <;> decide +kernel

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_1567 : Nat.Prime 1567 := by norm_num

private theorem prime_78581917 : Nat.Prime 78581917 := by
  apply lucas_primality 78581917 (2 : ZMod 78581917)
  · rw [← squarePow_eq (2 : ZMod 78581917) 34 (78581917 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 78581917 - 1 = 2 * (2 * (3 * (3 * (7 * (199 * (1567)))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_199, Nat.prime_dvd_prime_iff_eq hq prime_1567] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (2 : ZMod 78581917) 34 _ (by decide)] <;> decide +kernel

private theorem prime_314327669 : Nat.Prime 314327669 := by
  apply lucas_primality 314327669 (2 : ZMod 314327669)
  · rw [← squarePow_eq (2 : ZMod 314327669) 34 (314327669 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 314327669 - 1 = 2 * (2 * (78581917)) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_78581917] at hd
    rcases hd with rfl | rfl | rfl <;>
      rw [← squarePow_eq (2 : ZMod 314327669) 34 _ (by decide)] <;> decide +kernel

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem prime_53 : Nat.Prime 53 := by norm_num

private theorem prime_109 : Nat.Prime 109 := by norm_num

private theorem prime_1256959661 : Nat.Prime 1256959661 := by
  apply lucas_primality 1256959661 (3 : ZMod 1256959661)
  · rw [← squarePow_eq (3 : ZMod 1256959661) 34 (1256959661 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 1256959661 - 1 = 2 * (2 * (5 * (11 * (23 * (43 * (53 * (109))))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_23, Nat.prime_dvd_prime_iff_eq hq prime_43, Nat.prime_dvd_prime_iff_eq hq prime_53, Nat.prime_dvd_prime_iff_eq hq prime_109] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (3 : ZMod 1256959661) 34 _ (by decide)] <;> decide +kernel

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_271 : Nat.Prime 271 := by norm_num

private theorem prime_2089 : Nat.Prime 2089 := by norm_num

private theorem prime_5027136721 : Nat.Prime 5027136721 := by
  apply lucas_primality 5027136721 (11 : ZMod 5027136721)
  · rw [← squarePow_eq (11 : ZMod 5027136721) 34 (5027136721 - 1) (by decide)]
    decide +kernel
  · intro q hq hd
    rw [show 5027136721 - 1 = 2 * (2 * (2 * (2 * (3 * (5 * (37 * (271 * (2089)))))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_37, Nat.prime_dvd_prime_iff_eq hq prime_271, Nat.prime_dvd_prime_iff_eq hq prime_2089] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← squarePow_eq (11 : ZMod 5027136721) 34 _ (by decide)] <;> decide +kernel

theorem cover (lo n a b : ℕ) (hl : lo ≤ n) (ha : n < a) (hb : n < b)
    (hp : Nat.Prime (a^2+b^2)) (hbound : a^2+b^2 ≤ 2*(2*lo+1)^2) :
    ∃ a b : ℕ, n < a ∧ n < b ∧ Nat.Prime (a^2+b^2) ∧ a^2+b^2 ≤ 2*(2*n+1)^2 := by
  have hm : 2*lo+1 ≤ 2*n+1 := by omega
  exact ⟨a, b, ha, hb, hp, hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))⟩

end PrimeSquareIntervals

theorem OMA.solution : OMA.R_oeis_a263979_R2.H1 := by
  open PrimeSquareIntervals in
  intro n hn
  by_cases h0 : n < 1
  · exact cover 0 n 1 1 (by omega) (by omega) (by omega) Nat.prime_two (by decide)
  by_cases h1 : n < 2
  · exact cover 1 n 2 3 (by omega) (by omega) (by omega) prime_13 (by decide)
  by_cases h2 : n < 4
  · exact cover 2 n 4 5 (by omega) (by omega) (by omega) prime_41 (by decide)
  by_cases h3 : n < 7
  · exact cover 4 n 7 8 (by omega) (by omega) (by omega) prime_113 (by decide)
  by_cases h4 : n < 14
  · exact cover 7 n 14 15 (by omega) (by omega) (by omega) prime_421 (by decide)
  by_cases h5 : n < 25
  · exact cover 14 n 25 28 (by omega) (by omega) (by omega) prime_1409 (by decide)
  by_cases h6 : n < 50
  · exact cover 25 n 50 51 (by omega) (by omega) (by omega) prime_5101 (by decide)
  by_cases h7 : n < 100
  · exact cover 50 n 100 101 (by omega) (by omega) (by omega) prime_20201 (by decide)
  by_cases h8 : n < 199
  · exact cover 100 n 199 200 (by omega) (by omega) (by omega) prime_79601 (by decide)
  by_cases h9 : n < 395
  · exact cover 199 n 395 396 (by omega) (by omega) (by omega) prime_312841 (by decide)
  by_cases h10 : n < 786
  · exact cover 395 n 786 791 (by omega) (by omega) (by omega) prime_1243477 (by decide)
  by_cases h11 : n < 1572
  · exact cover 786 n 1572 1573 (by omega) (by omega) (by omega) prime_4945513 (by decide)
  by_cases h12 : n < 3137
  · exact cover 1572 n 3137 3142 (by omega) (by omega) (by omega) prime_19712933 (by decide)
  by_cases h13 : n < 6269
  · exact cover 3137 n 6269 6270 (by omega) (by omega) (by omega) prime_78613261 (by decide)
  by_cases h14 : n < 12535
  · exact cover 6269 n 12535 12538 (by omega) (by omega) (by omega) prime_314327669 (by decide)
  by_cases h15 : n < 25069
  · exact cover 12535 n 25069 25070 (by omega) (by omega) (by omega) prime_1256959661 (by decide)
  exact cover 25069 n 50135 50136 (by omega) (by omega) (by omega) prime_5027136721 (by decide)