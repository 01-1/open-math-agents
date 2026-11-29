import OMAReductions.R_oeis_a121571_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!

The infinite assertion reduces to three finite claims with explicit endpoints.
First, a consecutive interval of length 827^4 can be represented using primes
at most 823. For primes above 823 a chain of 225 Lucas certificates supplies
enough earlier fourth powers to double or overlap that interval. Above 2^65
an elementary dyadic bound for primes gives the same extension indefinitely.

Two disjoint finite checks reach down to the last proposed exception. In eight
residue classes there is a choice between cardinalities k and k+65, because
3^4-2^4=65 and the same exchange works after adding 5^4. Describing those
cases in the quotient by 240 gives four shorter windows. Outside the windows
the last finite check concerns only primes at most 827.

Original conjecture: https://oeis.org/A121571.
-/

namespace OMA.R_oeis_a121571_R1_H2_R1

open Finset
open OMA.S_oeis_a121571 (Rep)

private theorem join_early {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime ∧ 7 ≤ p)
    {e : ℕ} (he : e=16 ∨ e=81 ∨ e=641 ∨ e=706) : Rep ((∑ p ∈ S,p^4)+e) := by
  obtain ⟨T,ht,wt⟩ : ∃ T ⊆ ({2,3,5} : Finset ℕ), (∑ p ∈ T,p^4)=e := by
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨{2},by decide,by decide⟩
    · exact ⟨{3},by decide,by decide⟩
    · exact ⟨{2,5},by decide,by decide⟩
    · exact ⟨{3,5},by decide,by decide⟩
  have small : ({2,3,5} : Finset ℕ) ⊆ (5 : ℕ).primesLE := by decide
  have separate : Disjoint S T := Finset.disjoint_left.mpr fun p hp hp' => by
    have h := (pr p hp).2
    have h' := Nat.le_of_mem_primesLE (small (ht hp'))
    omega
  refine ⟨S ∪ T, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (pr p h).1
    · exact Nat.prime_of_mem_primesLE (small (ht h))
  · rw [Finset.sum_union separate,wt]

private theorem bounded_window (windows : ∀ k q : ℕ, 5 ≤ k → k ≤ 8 → (if k ≤ 6 then 1417710522 else 1417710521) ≤ q →
    q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
    ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=k ∨ s.card=k+65) ∧
       (∑ p ∈ s,p^4)=240*q+s.card) (m : ℕ) (hit : ∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
      (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e) : Rep m := by
  obtain ⟨k,q,e,lo,hi,choice,ql,qh,rfl⟩ := hit
  obtain ⟨S,pr,card,eq⟩ := windows k q lo hi ql qh
  rcases card with card | card
  · have h := join_early pr (e := e) (by omega)
    rwa [eq,card] at h
  · have h := join_early pr (e := e-65) (by omega)
    rw [eq,card] at h
    have switch : 240*q+(k+65)+(e-65)=240*q+k+e := by omega
    rwa [switch] at h


private theorem fourth_lcm_bound {n : ℕ} (hn : n ≠ 0) :
    Nat.lcmUpto n ≤ n ^ n.primesLE.card := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  calc
    ∏ p ∈ n.primesLE, p ^ p.log n ≤ ∏ _p ∈ n.primesLE, n :=
      Finset.prod_le_prod' (fun p _ => Nat.pow_log_le_self p hn)
    _ = _ := by simp

private theorem fourth_dyadic_prime_count (k : ℕ) :
    2 ^ k ≤ (k + 1) * ((2 ^ k : ℕ).primesLE.card + 1) := by
  have hpos : 0 < 2 ^ k := pow_pos (by decide) _
  have hn : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hlcm := fourth_lcm_bound (n := 2^k) (by positivity)
  have h : 2 ^ (2 ^ k) ≤ (2 : ℕ) ^ ((k+1) + k * (2^k : ℕ).primesLE.card) := calc
    2 ^ (2 ^ k) ≤ (2 ^ k + 1) * Nat.lcmUpto (2 ^ k) := Chebyshev.two_pow_le_mul_lcmUpto _
    _ ≤ 2 ^ (k+1) * (2 ^ k) ^ (2 ^ k : ℕ).primesLE.card := Nat.mul_le_mul hn hlcm
    _ = _ := by rw [pow_add (2 : ℕ) (k+1) (k * (2^k : ℕ).primesLE.card), pow_mul]
  have hz := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  nlinarith

private theorem fourth_many_big_primes {t n : ℕ} (hc : 2*t ≤ n.primesLE.card) :
    t ≤ (n.primesLE.filter (fun p => t ≤ p)).card := by
  have hsub : (n.primesLE.filter (fun p => p < t)) ⊆ Finset.range t := by
    intro p hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  have hsmall : (n.primesLE.filter (fun p => p < t)).card ≤ t := by
    simpa using Finset.card_le_card hsub
  have hpartition := Finset.card_filter_add_card_filter_not (s := n.primesLE) (fun p => t ≤ p)
  simp only [not_le] at hpartition
  omega

private theorem fourth_exponent_margin (l : ℕ) (hl : 13 ≤ l) :
    64 * (5*l + 1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

private theorem fourth_dyadic_mass {p : ℕ} (hp : 2^65 < p) :
    ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ 4096 < q ∧ q < p) ∧
      p^4 ≤ ∑ q ∈ T, q^4 := by
  let k := Nat.log 2 (p-1)
  let l := k / 5
  have hk : 65 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hl : 13 ≤ l := by dsimp [l]; omega
  have hlk : 5*l ≤ k := by dsimp [l]; omega
  have hku : k+1 ≤ 5*l+5 := by dsimp [l]; omega
  have hsmall : 2^(5*l) ≤ p-1 :=
    (Nat.pow_le_pow_right (by decide) hlk).trans (Nat.pow_log_le_self _ (by omega))
  have hpmax : p ≤ 2^(5*l+5) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p-1)
    change p-1 < 2^(k+1) at ht
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hku
    omega
  let t := 2^(4*l+4)
  have ht : 4096 < t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ 4*l+4 by omega)
    change 4096 < 2^(4*l+4)
    omega
  have cnt := fourth_dyadic_prime_count (5*l)
  have hg := fourth_exponent_margin l hl
  have hh : (5*l+1)*(2*t+1) ≤ 2^(5*l) := by
    have hi : 1 ≤ (2 : ℕ)^(4*l) := Nat.one_le_pow _ _ (by decide)
    have hi' : 2 * t + 1 ≤ 64 * 2^(4*l) := by
      dsimp [t]; rw [pow_add]; norm_num; omega
    calc
      _ ≤ (5*l+1) * (64 * 2^(4*l)) := Nat.mul_le_mul_left _ hi'
      _ = (64*(5*l+1))*2^(4*l) := by ring
      _ ≤ 2^l * 2^(4*l) := Nat.mul_le_mul_right _ hg
      _ = 2^(5*l) := by rw [← pow_add]; congr 1; omega
  have hCard : 2*t ≤ (2^(5*l) : ℕ).primesLE.card := by
    have hcomp := hh.trans cnt
    exact Nat.le_of_succ_le_succ ((Nat.le_of_mul_le_mul_left hcomp (by omega)))
  let T := (2^(5*l) : ℕ).primesLE.filter fun p => t ≤ p
  have hmany : t ≤ T.card := fourth_many_big_primes hCard
  refine ⟨T, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqmem, hqt⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primesLE hqmem, ht.trans_le hqt,
      by have := Nat.le_of_mem_primesLE hqmem; omega⟩
  · calc
      p^4 ≤ (2^(5*l+5))^4 := Nat.pow_le_pow_left hpmax _
      _ = t^5 := by dsimp [t]; rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ = t * t^4 := by ring
      _ ≤ T.card * t^4 := Nat.mul_le_mul_right _ hmany
      _ = ∑ _q ∈ T, t^4 := by simp
      _ ≤ ∑ q ∈ T, q^4 := Finset.sum_le_sum fun q hq =>
        Nat.pow_le_pow_left (Finset.mem_filter.mp hq).2 _

private theorem fourth_fast_pow {M : Type*} [Monoid M] (a : M) (k : ℕ) :
    npowBinRec k a = a^k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem fourth_test_prime (p a b c : ℕ)
    (cert : p - 1 = 2^b*c ∧ c ≠ 0 ∧
      npowBinRec (p-1) (a : ZMod p) = 1 ∧
      npowBinRec ((p-1)/2) (a : ZMod p) ≠ 1 ∧
      ∀ q ∈ c.primeFactors, npowBinRec ((p-1)/q) (a : ZMod p) ≠ 1) : p.Prime := by
  obtain ⟨hf, hc, ha, ht, H⟩ := cert
  apply lucas_primality p (a : ZMod p) (by simpa only [fourth_fast_pow] using ha)
  intro q hq hdiv
  rw [hf] at hdiv
  rcases hq.dvd_mul.mp hdiv with two | odd
  · have h2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow two)
    subst q
    simpa only [fourth_fast_pow] using ht
  · simpa only [fourth_fast_pow] using H q (Nat.mem_primeFactors.mpr ⟨hq,odd,hc⟩)


private theorem fourth_finite_budget (L : List ℕ) (t c w : ℕ)
    (pr : ∀ q ∈ L, q.Prime)
    (chain : (L.foldr (fun q f (c w : ℕ) => (decide (c < q) && decide (q^4 ≤ w)) && f q (w+q^4))
      (fun _ w => decide (t^4 ≤ w))) c w = true) :
    ∀ p, c < p → p ≤ t → p^4 ≤ w + ∑ q ∈ ((p-1).primesLE \ c.primesLE), q^4 := by
  induction L generalizing c w with
  | nil =>
    intro p _ hpt
    exact le_trans ((Nat.pow_le_pow_left hpt 4).trans (of_decide_eq_true chain)) (Nat.le_add_right _ _)
  | cons q tail ih =>
    change (decide (c < q) && decide (q^4 ≤ w) && _) = true at chain
    simp only [Bool.and_eq_true, decide_eq_true_eq] at chain
    obtain ⟨⟨hcq, hwq⟩, htail⟩ := chain
    intro p hp hpt
    by_cases hpq : p ≤ q
    · exact ((Nat.pow_le_pow_left hpq 4).trans hwq).trans (Nat.le_add_right _ _)
    have hqp : q < p := by omega
    have hind :=  ih q (w+q^4) (fun r hr => pr r (List.mem_cons_of_mem q hr)) htail p hqp hpt
    let U := (p-1).primesLE \ q.primesLE
    have hqU : q ∉ U := by
      intro member
      exact (Finset.mem_sdiff.mp member).2 (Nat.mem_primesLE.mpr ⟨le_rfl, pr q (by simp)⟩)
    have sub : insert q U ⊆ (p-1).primesLE \ c.primesLE := by
      intro r hr
      rcases Finset.mem_insert.mp hr with eq | hu
      · subst r
        apply Finset.mem_sdiff.mpr
        exact ⟨Nat.mem_primesLE.mpr ⟨by omega, pr q (by simp)⟩,
          fun hc => (Nat.le_of_mem_primesLE hc).not_gt hcq⟩
      · rw [Finset.mem_sdiff] at hu ⊢
        exact ⟨hu.1, fun h => hu.2 (Nat.primesLE_mono hcq.le h)⟩
    have mass := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => r^4) sub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hqU] at mass
    change p^4 ≤ w + q^4 + ∑ r ∈ U, r^4 at hind
    omega

private theorem fourth_extend_block (P : Finset ℕ) (q a b : ℕ) (fresh : q ∉ P)
    (fits : a + q^4 ≤ b+1)
    (old : ∀ m, a ≤ m → m ≤ b → ∃ s ⊆ P, m = ∑ p ∈ s, p^4) :
    ∀ m, a ≤ m → m ≤ b+q^4 → ∃ s ⊆ insert q P, m = ∑ p ∈ s, p^4 := by
  intro m hlo hhi
  by_cases hm : m ≤ b
  · obtain ⟨s,hs,eq⟩ := old m hlo hm
    exact ⟨s, hs.trans (Finset.subset_insert _ _), eq⟩
  · obtain ⟨s,hs,eq⟩ := old (m-q^4) (by omega) (by omega)
    have hq : q ∉ s := fun h => fresh (hs h)
    exact ⟨insert q s, Finset.insert_subset_insert q hs, by rw [Finset.sum_insert hq, ← eq]; omega⟩

private theorem fourth_unbounded_coverage (c a b : ℕ) (hab : a ≤ b)
    (base : ∀ m, a ≤ m → m ≤ b → ∃ s ⊆ c.primesLE, m = ∑ p ∈ s, p^4)
    (budget : ∀ q, c < q → q.Prime →
      a + q^4 ≤ b+1 + ∑ p ∈ ((q-1).primesLE \ c.primesLE), p^4) :
    ∀ m, a ≤ m → ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4 := by
  have finite : ∀ n, c ≤ n → ∀ m, a ≤ m →
      m ≤ b + ∑ p ∈ (n.primesLE \ c.primesLE), p^4 →
      ∃ s ⊆ n.primesLE, m = ∑ p ∈ s, p^4 := by
    intro n hcn
    induction n, hcn using Nat.le_induction with
    | base => simpa using base
    | succ n hn ih =>
      by_cases hq : (n+1).Prime
      · have qold : n+1 ∉ n.primesLE := Nat.notMem_primesLE _
        have qc : n+1 ∉ c.primesLE := fun h => (Nat.le_of_mem_primesLE h).not_gt (by omega)
        have fits := budget (n+1) (by omega) hq
        simp only [Nat.add_sub_cancel] at fits
        have hext := fourth_extend_block n.primesLE (n+1) a
          (b + ∑ p ∈ (n.primesLE \ c.primesLE), p^4) qold (by omega) ih
        rw [Nat.primesLE_succ, if_pos hq]
        have hdiff : insert (n+1) n.primesLE \ c.primesLE =
            insert (n+1) (n.primesLE \ c.primesLE) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
        rw [hdiff, Finset.sum_insert (fun h => qold (Finset.mem_sdiff.mp h).1)]
        simpa only [add_assoc, add_left_comm, add_comm] using hext
      · simpa only [Nat.primesLE_succ, if_neg hq] using ih
  intro m ham
  obtain ⟨p,hpl,hprime⟩ := Nat.exists_infinite_primes (max (c+1) m)
  have cp : c < p := by omega
  have mp : m ≤ p := by omega
  have mem : p ∈ p.primesLE \ c.primesLE := Finset.mem_sdiff.mpr
    ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hprime⟩, fun h => (Nat.le_of_mem_primesLE h).not_gt cp⟩
  have hmass := Finset.single_le_sum (f := fun p : ℕ => p^4) (fun r _ => Nat.zero_le _) mem
  have pm : p ≤ p^4 := Nat.le_self_pow (by decide) _
  obtain ⟨s,hs,eq⟩ := finite p cp.le m ham (by omega)
  exact ⟨s, fun q hq => Nat.prime_of_mem_primesLE (hs hq), eq⟩


private theorem fourth_certified_rows (xs : List (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ x ∈ xs, let p := x.1; let a := x.2.1; let b := x.2.2.1; let c := x.2.2.2
      p - 1 = 2^b*c ∧ c ≠ 0 ∧
      npowBinRec (p-1) (a : ZMod p) = 1 ∧
      npowBinRec ((p-1)/2) (a : ZMod p) ≠ 1 ∧
      ∀ q ∈ c.primeFactors, npowBinRec ((p-1)/q) (a : ZMod p) ≠ 1) :
    ∀ p ∈ xs.map Prod.fst, p.Prime := by
  intro p hp
  obtain ⟨⟨q,g,b,c⟩,hrow,rfl⟩ := List.mem_map.mp hp
  exact fourth_test_prime q g b c (h _ hrow)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem fourth_concrete_budget :
    ∀ p, 823 < p → p ≤ 2^65 →
      p^4 ≤ 467758877041 + ∑ q ∈ ((p-1).primesLE \ (823 : ℕ).primesLE), q^4 := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (827,2,1,413),
    (983,5,1,491),
    (1163,5,1,581),
    (1381,2,2,345),
    (1637,2,2,409),
    (1951,3,1,975),
    (2311,3,1,1155),
    (2753,3,6,43),
    (3271,3,1,1635),
    (3889,11,4,243),
    (4621,2,2,1155),
    (5483,2,1,2741),
    (6529,7,7,51),
    (7759,3,1,3879),
    (9221,2,2,2305),
    (10957,5,2,2739),
    (13037,2,2,3259),
    (15497,3,3,1937),
    (18433,5,11,9),
    (21881,3,3,2735),
    (26041,13,3,3255),
    (30937,15,3,3867),
    (36721,37,4,2295),
    (43649,3,7,341),
    (51713,3,9,101),
    (61553,3,4,3847),
    (73121,3,5,2285),
    (86753,3,5,2711),
    (102913,5,9,201),
    (122561,3,6,1915),
    (145601,23,6,2275),
    (173249,3,6,2707),
    (205633,5,6,3213),
    (244481,3,8,955),
    (288257,3,9,563),
    (344321,3,8,1345),
    (409217,3,7,3197),
    (484609,19,8,1893),
    (577537,5,12,141),
    (686593,5,9,1341),
    (814337,3,8,3181),
    (967937,3,8,3781),
    (1146881,3,15,35),
    (1366529,3,9,2669),
    (1623553,10,9,3171),
    (1923073,5,11,939),
    (2288641,14,10,2235),
    (2721793,5,11,1329),
    (3237889,13,11,1581),
    (3850241,3,14,235),
    (4550657,3,12,1111),
    (5425153,5,11,2649),
    (6402049,7,12,1563),
    (7643137,5,13,933),
    (9080833,7,12,2217),
    (10780673,3,15,329),
    (12820481,3,13,1565),
    (15228929,3,13,1859),
    (18063361,11,13,2205),
    (21495809,3,19,41),
    (25550849,3,13,3119),
    (30375937,10,15,927),
    (35946497,3,15,1097),
    (42811393,5,14,2613),
    (50839553,5,14,3103),
    (60506113,5,14,3693),
    (71729153,3,15,2189),
    (85426177,5,15,2607),
    (101253121,11,16,1545),
    (120586241,6,20,115),
    (142344193,7,18,543),
    (169869313,5,21,81),
    (201916417,5,16,3081),
    (239861761,11,18,915),
    (284950529,3,18,1087),
    (337248257,3,17,2573),
    (401473537,5,17,3063),
    (475267073,3,18,1813),
    (564658177,5,19,1077),
    (666894337,5,22,159),
    (795082753,5,18,3033),
    (946339841,3,19,1805),
    (1122500609,3,19,2141),
    (1336410113,3,19,2549),
    (1583874049,17,19,3021),
    (1874329601,3,19,3575),
    (2233466881,11,21,1065),
    (2656043009,3,20,2533),
    (3140485121,3,20,2995),
    (3738173441,6,20,3565),
    (4410310657,10,21,2103),
    (5251268609,3,24,313),
    (6247415809,7,21,2979),
    (7430209537,10,21,3543),
    (8837398529,3,22,2107),
    (10485760001,3,24,625),
    (12457082881,7,23,1485),
    (14822670337,10,23,1767),
    (17356029953,3,23,2069),
    (20602421249,3,26,307),
    (24536678401,17,23,2925),
    (29158801409,3,25,869),
    (34527510529,13,25,1029),
    (41137733633,3,26,613),
    (48687480833,3,25,1451),
    (57898172417,3,24,3451),
    (68400709633,5,24,4077),
    (81637933057,5,25,2433),
    (96905199617,5,28,361),
    (114756157441,11,27,855),
    (136197439489,7,25,4059),
    (161732362241,3,27,1205),
    (192535330817,3,26,2869),
    (228975443969,3,28,853),
    (272260661249,3,26,4057),
    (320914587649,7,27,2391),
    (382386307073,6,27,2849),
    (454998097921,7,28,1695),
    (538347307009,13,27,4011),
    (641829175297,5,28,2391),
    (761014517761,23,28,2835),
    (906238099457,3,32,211),
    (1076963049473,3,30,1003),
    (1279900254209,3,33,149),
    (1518270939137,3,31,707),
    (1805496877057,7,29,3363),
    (2131914391553,3,29,3971),
    (2515777093633,5,30,2343),
    (3006477107201,12,34,175),
    (3570191564801,6,30,3325),
    (4246648913921,3,30,3955),
    (5022964252673,3,31,2339),
    (5937792286721,3,31,2765),
    (7080253587457,11,31,3297),
    (8426725834753,5,33,981),
    (9985798963201,7,32,2325),
    (11832634900481,3,32,2755),
    (14100377632769,3,32,3283),
    (16612933500929,3,34,967),
    (19756849561601,3,35,575),
    (23527830847489,7,33,2739),
    (27874337751041,6,33,3245),
    (33114197852161,7,33,3855),
    (39290360823809,3,34,2287),
    (46540265619457,20,34,2709),
    (55061480734721,3,34,3205),
    (65008624992257,3,37,473),
    (75969381531649,13,35,2211),
    (90881507983361,3,35,2645),
    (108198816120833,3,35,3149),
    (128711579926529,3,36,1873),
    (152625957830657,3,36,2221),
    (181488138059777,3,36,2641),
    (215504279044097,3,42,49),
    (256529806655489,3,36,3733),
    (302228258684929,7,37,2199),
    (359402863329281,3,37,2615),
    (423861732507649,13,39,771),
    (506325104590849,13,39,921),
    (600333348765697,17,41,273),
    (712758412705793,3,38,2593),
    (847173709201409,3,39,1541),
    (986261930115073,5,40,897),
    (1178676464975873,3,44,67),
    (1358446616117249,6,39,2471),
    (1636073302130689,17,44,93),
    (1947235092791297,3,40,1771),
    (2303476860190721,6,40,2095),
    (2728987860140033,3,41,1241),
    (3250156371705857,3,42,739),
    (3860385325121537,3,40,3511),
    (4480509883187201,3,40,4075),
    (5354621627269121,3,41,2435),
    (6377167441100801,3,43,725),
    (7505266371198977,3,41,3413),
    (8958820743118849,19,42,2037),
    (10652068649893889,3,43,1211),
    (12591607161290753,5,42,2863),
    (15006134695886849,3,44,853),
    (17710933300215809,3,42,4027),
    (20846740462632961,11,44,1185),
    (24954515904004097,3,43,2837),
    (29238213205819393,5,45,831),
    (35017246321410049,13,43,3981),
    (41130530971844609,3,45,1169),
    (48923869389520897,5,44,2781),
    (58159767062839297,5,45,1653),
    (68838223991799809,3,44,3913),
    (80431474595069953,5,46,1143),
    (96053335802511361,11,46,1365),
    (114384393660792833,3,45,3251),
    (135600570030358529,3,46,1927),
    (159033361841520641,3,48,565),
    (189784503047159809,7,46,2697),
    (223631868996616193,3,47,1589),
    (267260490386767873,10,47,1899),
    (316518611311132673,3,47,2249),
    (374924668978593793,7,50,333),
    (446700788039811073,5,48,1587),
    (529313693704388609,3,47,3761),
    (626844773134630913,3,48,2227),
    (744782788376395777,5,49,1323),
    (882705526964617217,5,54,49),
    (1052153462944432129,11,49,1869),
    (1246371196874784769,7,50,1107),
    (1458603329314619393,3,49,2591),
    (1749648455233437697,5,51,777),
    (2076722378171219969,3,49,3689),
    (2465720795985346561,19,51,1095),
    (2867667062728163329,11,50,2547),
    (3445253714938429441,13,52,765),
    (4097149761000308737,5,50,3639),
    (4854880398305394689,3,53,539),
    (5606981536076267521,13,52,1245),
    (6606780653352517633,10,52,1467),
    (7908320945662590977,3,54,439),
    (9380998023812743169,3,52,2083),
    (11177934275133571073,3,53,1241),
    (13177532509686071297,3,53,1463),
    (15717562699523031041,3,53,1745),
    (18698945652842299393,5,55,519),
    (21941537384549056513,5,55,609),
    (26120877838748876801,3,55,725),
    (30768592654195228673,3,56,427),
    (36749372959343247361,26,57,255)]
  have primes : ∀ q ∈ rows.map Prod.fst, q.Prime :=
    fourth_certified_rows rows (by dsimp only [rows]; decide +kernel)
  apply fourth_finite_budget (rows.map Prod.fst) (2^65) 823 467758877041 primes
  dsimp only [rows]
  decide +kernel


/-- A consecutive interval made only from primes up to 823. -/
def H1 : Prop := ∀ m : ℕ, 467910329514 ≤ m → m ≤ 935669206554 →
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4

/-- Below the consecutive interval, all cases outside the four quotient windows. -/
def H2 : Prop := ∀ m : ℕ, 340250525752 < m → m < 467910329514 →
    (¬ (∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
      (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e)) →
    ∃ s ⊆ (827 : ℕ).primesLE, m=∑ p ∈ s,p^4

/-- Each quotient in a window has a representation with either k or k+65
primes at least seven. The two possible cardinalities allow a 2-for-3 exchange. -/
def H3 : Prop := ∀ k q : ℕ, 5 ≤ k → k ≤ 8 → (if k ≤ 6 then 1417710522 else 1417710521) ≤ q →
    q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
    ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=k ∨ s.card=k+65) ∧
       (∑ p ∈ s,p^4)=240*q+s.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1.H2 := by
  intro core other windows m above
  by_cases early : m < 467910329514
  · by_cases hit : ∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
        (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e
    · exact bounded_window windows m hit
    · obtain ⟨s,hs,eq⟩ := other m above early hit
      exact ⟨s,fun p hp => Nat.prime_of_mem_primesLE (hs hp),eq⟩
  · apply fourth_unbounded_coverage 823 467910329514 935669206554 (by decide) core _ m (by omega)
    intro q hq _
    by_cases small : q ≤ 2^65
    · have h := fourth_concrete_budget q hq small
      omega
    · obtain ⟨T,hT,hw⟩ := fourth_dyadic_mass (p := q) (by omega)
      have sub : T ⊆ (q-1).primesLE \ (823 : ℕ).primesLE := by
        intro p hp
        obtain ⟨pr,hlo,hhi⟩ := hT p hp
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
          fun h => by have ht := Nat.le_of_mem_primesLE h; omega⟩
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => p^4) sub
        (fun _ _ _ => Nat.zero_le _)
      omega

end OMA.R_oeis_a121571_R1_H2_R1

namespace OMA.FourthBoundary

open Finset

abbrev w (p : ℕ) := p ^ 4 / 240

def Hits (P : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, w p) = q

/-- A row stores the attainable sums from `origin` onwards, one bit per quotient. -/
structure Row where
  origin : ℕ
  bits : ℕ
deriving Repr

def mask (len : ℕ) : ℕ := (1 <<< len) - 1

private theorem bit_mask (len i : ℕ) : (mask len).testBit i = decide (i < len) := by
  simpa [mask, Nat.shiftLeft_eq] using (Nat.testBit_two_pow_sub_one len i)

def cut (v len : ℕ) : ℕ := v &&& mask len

private theorem bit_cut {v len i : ℕ} (h : (cut v len).testBit i = true) :
    v.testBit i = true ∧ i < len := by
  simpa [cut, Nat.testBit_and, bit_mask] using h

/-- Align a row shifted by an additional weight with a new finite output window. -/
def align (src : Row) (delta dst len : ℕ) : ℕ :=
  let a := src.origin + delta
  if dst ≤ a then
    let d := a - dst
    if len ≤ d then 0
    else (cut src.bits (len-d)) <<< d
  else cut (src.bits >>> (dst-a)) len

theorem bit_align {r : Row} {delta dst len i : ℕ}
    (h : (align r delta dst len).testBit i = true) :
    ∃ j, r.bits.testBit j = true ∧ dst+i = r.origin+delta+j := by
  unfold align at h
  dsimp only at h
  split at h
  next H =>
    split at h
    · simp at h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle := of_decide_eq_true h.1
      exact ⟨_,(bit_cut h.2).1,by omega⟩
  next H =>
    obtain ⟨hb,_⟩ := bit_cut h
    rw [Nat.testBit_shiftRight] at hb
    exact ⟨_,hb,by omega⟩

def Good (P : Finset ℕ) (k : ℕ) (r : Row) : Prop :=
  ∀ i, r.bits.testBit i = true → Hits P k (r.origin+i)

private theorem hits_weaken {P Q : Finset ℕ} {k q : ℕ} (h : Hits P k q) (sub : P ⊆ Q) :
    Hits Q k q := by
  obtain ⟨s,hs,hk,hq⟩ := h
  exact ⟨s,hs.trans sub,hk,hq⟩

private theorem hits_add {P : Finset ℕ} {k q p : ℕ} (h : Hits P k q) (fresh : p ∉ P) :
    Hits (insert p P) (k+1) (w p+q) := by
  obtain ⟨s,hs,hk,hq⟩ := h
  have hn : p ∉ s := fun hp => fresh (hs hp)
  refine ⟨insert p s,insert_subset_insert p hs,?_,?_⟩
  · rw [card_insert_of_notMem hn,hk]
  · rw [sum_insert hn,hq]

def zeroRow : Row := ⟨0,0⟩
def unitRow : Row := ⟨0,1⟩

private theorem good_zero (P : Finset ℕ) (k : ℕ) (o : ℕ) : Good P k ⟨o,0⟩ := by
  intro i h
  simp at h

private theorem good_unit : Good ∅ 0 unitRow := by
  intro i h
  have hi : i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
  subst i
  exact ⟨∅,by simp,by simp,by simp [unitRow]⟩

def merge (p k o len : ℕ) (old : ℕ → Row) : Row :=
  if len = 0 then ⟨o,0⟩ else
  ⟨o,align (old k) 0 o len |||
    (match k with | 0 => 0 | j+1 => align (old j) (w p) o len)⟩

private theorem good_merge (p k o len : ℕ) {P : Finset ℕ} (fresh : p ∉ P)
    (old : ℕ → Row) (good : ∀ j, Good P j (old j)) : Good (insert p P) k (merge p k o len old) := by
  by_cases z : len=0
  · simpa [merge,z] using good_zero (insert p P) k o
  intro i hi
  simp only [merge,z,if_false,Nat.testBit_or,Bool.or_eq_true] at hi
  simp only [merge,z,if_false]
  rcases hi with h|h
  · obtain ⟨j,hj,eq⟩:=bit_align h
    simp only [Nat.add_zero] at eq
    rw [eq]
    exact hits_weaken (good k j hj) (subset_insert p P)
  · cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨j,hj,eq⟩:=bit_align h
      have hx:=hits_add (good k j hj) fresh
      rw [eq]
      convert hx using 1 <;> omega

/-- Each prime is new at its step. Empty windows skip states outside the prescribed band. -/
def table (window : ℕ → ℕ → ℕ × ℕ) : List ℕ → ℕ → Row
  | [], k => if k=0 then unitRow else zeroRow
  | p::ps, k => let bounds:=window (ps.length+1) k
                merge p k bounds.1 bounds.2 (table window ps)

theorem good_table (window : ℕ → ℕ → ℕ × ℕ) (ps : List ℕ) (nodup : ps.Nodup) :
    ∀ k, Good ps.toFinset k (table window ps k) := by
  induction ps with
  | nil =>
    intro k
    by_cases h:k=0
    · simpa [table,h] using good_unit
    · simpa [table,h,zeroRow] using good_zero ∅ k 0
  | cons p l ih =>
    obtain ⟨fresh,no⟩:=List.nodup_cons.mp nodup
    intro k
    let bd:=window (l.length+1) k
    simpa only [table,List.toFinset_cons] using
      good_merge p k bd.1 bd.2 (P:=l.toFinset) (by simpa) (table window l) (ih no)

theorem full_row {P k r} (good : Good P k r) {len : ℕ} (eq : r.bits = mask len)
    {q : ℕ} (lo : r.origin ≤ q) (hi : q < r.origin+len) : Hits P k q := by
  have hbit : r.bits.testBit (q-r.origin) = true := by rw [eq,bit_mask]; simp; omega
  simpa only [Nat.add_sub_of_le lo] using good _ hbit

end OMA.FourthBoundary

namespace OMA.FourthBoundary

def QRep (k q : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p) ∧ s.card=k ∧ (∑ p ∈ s, w p) = q

theorem hits_to_QRep {ps : List ℕ} {k q : ℕ}
    (pr : ∀ p ∈ ps, p.Prime ∧ 7≤p) (h : Hits ps.toFinset k q) : QRep k q := by
  obtain ⟨s,hs,hk,hq⟩:=h
  exact ⟨s,fun p hp => pr p (List.mem_toFinset.mp (hs hp)),hk,hq⟩

private theorem prime11 : Nat.Prime 11 ∧ 7 ≤ 11 := by norm_num
private theorem prime13 : Nat.Prime 13 ∧ 7 ≤ 13 := by norm_num
private theorem prime17 : Nat.Prime 17 ∧ 7 ≤ 17 := by norm_num
private theorem prime23 : Nat.Prime 23 ∧ 7 ≤ 23 := by norm_num
private theorem prime29 : Nat.Prime 29 ∧ 7 ≤ 29 := by norm_num
private theorem prime31 : Nat.Prime 31 ∧ 7 ≤ 31 := by norm_num
private theorem prime41 : Nat.Prime 41 ∧ 7 ≤ 41 := by norm_num
private theorem prime43 : Nat.Prime 43 ∧ 7 ≤ 43 := by norm_num
private theorem prime53 : Nat.Prime 53 ∧ 7 ≤ 53 := by norm_num
private theorem prime59 : Nat.Prime 59 ∧ 7 ≤ 59 := by norm_num
private theorem prime61 : Nat.Prime 61 ∧ 7 ≤ 61 := by norm_num
private theorem prime67 : Nat.Prime 67 ∧ 7 ≤ 67 := by norm_num
private theorem prime71 : Nat.Prime 71 ∧ 7 ≤ 71 := by norm_num
private theorem prime73 : Nat.Prime 73 ∧ 7 ≤ 73 := by norm_num
private theorem prime79 : Nat.Prime 79 ∧ 7 ≤ 79 := by norm_num
private theorem prime83 : Nat.Prime 83 ∧ 7 ≤ 83 := by norm_num
private theorem prime89 : Nat.Prime 89 ∧ 7 ≤ 89 := by norm_num
private theorem prime97 : Nat.Prime 97 ∧ 7 ≤ 97 := by norm_num
private theorem prime101 : Nat.Prime 101 ∧ 7 ≤ 101 := by norm_num
private theorem prime103 : Nat.Prime 103 ∧ 7 ≤ 103 := by norm_num
private theorem prime107 : Nat.Prime 107 ∧ 7 ≤ 107 := by norm_num
private theorem prime113 : Nat.Prime 113 ∧ 7 ≤ 113 := by norm_num
private theorem prime127 : Nat.Prime 127 ∧ 7 ≤ 127 := by norm_num
private theorem prime131 : Nat.Prime 131 ∧ 7 ≤ 131 := by norm_num
private theorem prime137 : Nat.Prime 137 ∧ 7 ≤ 137 := by norm_num
private theorem prime139 : Nat.Prime 139 ∧ 7 ≤ 139 := by norm_num
private theorem prime149 : Nat.Prime 149 ∧ 7 ≤ 149 := by norm_num
private theorem prime151 : Nat.Prime 151 ∧ 7 ≤ 151 := by norm_num
private theorem prime167 : Nat.Prime 167 ∧ 7 ≤ 167 := by norm_num
private theorem prime179 : Nat.Prime 179 ∧ 7 ≤ 179 := by norm_num
private theorem prime181 : Nat.Prime 181 ∧ 7 ≤ 181 := by norm_num
private theorem prime191 : Nat.Prime 191 ∧ 7 ≤ 191 := by norm_num
private theorem prime193 : Nat.Prime 193 ∧ 7 ≤ 193 := by norm_num
private theorem prime197 : Nat.Prime 197 ∧ 7 ≤ 197 := by norm_num
private theorem prime199 : Nat.Prime 199 ∧ 7 ≤ 199 := by norm_num
private theorem prime211 : Nat.Prime 211 ∧ 7 ≤ 211 := by norm_num
private theorem prime223 : Nat.Prime 223 ∧ 7 ≤ 223 := by norm_num
private theorem prime229 : Nat.Prime 229 ∧ 7 ≤ 229 := by norm_num
private theorem prime233 : Nat.Prime 233 ∧ 7 ≤ 233 := by norm_num
private theorem prime239 : Nat.Prime 239 ∧ 7 ≤ 239 := by norm_num
private theorem prime241 : Nat.Prime 241 ∧ 7 ≤ 241 := by norm_num
private theorem prime251 : Nat.Prime 251 ∧ 7 ≤ 251 := by norm_num
private theorem prime257 : Nat.Prime 257 ∧ 7 ≤ 257 := by norm_num
private theorem prime269 : Nat.Prime 269 ∧ 7 ≤ 269 := by norm_num
private theorem prime277 : Nat.Prime 277 ∧ 7 ≤ 277 := by norm_num
private theorem prime283 : Nat.Prime 283 ∧ 7 ≤ 283 := by norm_num
private theorem prime293 : Nat.Prime 293 ∧ 7 ≤ 293 := by norm_num
private theorem prime307 : Nat.Prime 307 ∧ 7 ≤ 307 := by norm_num
private theorem prime317 : Nat.Prime 317 ∧ 7 ≤ 317 := by norm_num
private theorem prime331 : Nat.Prime 331 ∧ 7 ≤ 331 := by norm_num
private theorem prime347 : Nat.Prime 347 ∧ 7 ≤ 347 := by norm_num
private theorem prime349 : Nat.Prime 349 ∧ 7 ≤ 349 := by norm_num
private theorem prime353 : Nat.Prime 353 ∧ 7 ≤ 353 := by norm_num
private theorem prime359 : Nat.Prime 359 ∧ 7 ≤ 359 := by norm_num
private theorem prime367 : Nat.Prime 367 ∧ 7 ≤ 367 := by norm_num
private theorem prime383 : Nat.Prime 383 ∧ 7 ≤ 383 := by norm_num
private theorem prime389 : Nat.Prime 389 ∧ 7 ≤ 389 := by norm_num
private theorem prime397 : Nat.Prime 397 ∧ 7 ≤ 397 := by norm_num
private theorem prime401 : Nat.Prime 401 ∧ 7 ≤ 401 := by norm_num
private theorem prime419 : Nat.Prime 419 ∧ 7 ≤ 419 := by norm_num
private theorem prime431 : Nat.Prime 431 ∧ 7 ≤ 431 := by norm_num
private theorem prime433 : Nat.Prime 433 ∧ 7 ≤ 433 := by norm_num
private theorem prime439 : Nat.Prime 439 ∧ 7 ≤ 439 := by norm_num
private theorem prime457 : Nat.Prime 457 ∧ 7 ≤ 457 := by norm_num
private theorem prime467 : Nat.Prime 467 ∧ 7 ≤ 467 := by norm_num
private theorem prime479 : Nat.Prime 479 ∧ 7 ≤ 479 := by norm_num
private theorem prime503 : Nat.Prime 503 ∧ 7 ≤ 503 := by norm_num
private theorem prime509 : Nat.Prime 509 ∧ 7 ≤ 509 := by norm_num
private theorem prime521 : Nat.Prime 521 ∧ 7 ≤ 521 := by norm_num
private theorem prime523 : Nat.Prime 523 ∧ 7 ≤ 523 := by norm_num
private theorem prime541 : Nat.Prime 541 ∧ 7 ≤ 541 := by norm_num
private theorem prime557 : Nat.Prime 557 ∧ 7 ≤ 557 := by norm_num
private theorem prime569 : Nat.Prime 569 ∧ 7 ≤ 569 := by norm_num
private theorem prime577 : Nat.Prime 577 ∧ 7 ≤ 577 := by norm_num
private theorem prime593 : Nat.Prime 593 ∧ 7 ≤ 593 := by norm_num
private theorem prime613 : Nat.Prime 613 ∧ 7 ≤ 613 := by norm_num
private theorem prime617 : Nat.Prime 617 ∧ 7 ≤ 617 := by norm_num
private theorem prime631 : Nat.Prime 631 ∧ 7 ≤ 631 := by norm_num
private theorem prime641 : Nat.Prime 641 ∧ 7 ≤ 641 := by norm_num
private theorem prime653 : Nat.Prime 653 ∧ 7 ≤ 653 := by norm_num
private theorem prime659 : Nat.Prime 659 ∧ 7 ≤ 659 := by norm_num
private theorem prime661 : Nat.Prime 661 ∧ 7 ≤ 661 := by norm_num
private theorem prime673 : Nat.Prime 673 ∧ 7 ≤ 673 := by norm_num
private theorem prime677 : Nat.Prime 677 ∧ 7 ≤ 677 := by norm_num
private theorem prime683 : Nat.Prime 683 ∧ 7 ≤ 683 := by norm_num
private theorem prime691 : Nat.Prime 691 ∧ 7 ≤ 691 := by norm_num
private theorem prime701 : Nat.Prime 701 ∧ 7 ≤ 701 := by norm_num
private theorem prime719 : Nat.Prime 719 ∧ 7 ≤ 719 := by norm_num
private theorem prime727 : Nat.Prime 727 ∧ 7 ≤ 727 := by norm_num
private theorem prime733 : Nat.Prime 733 ∧ 7 ≤ 733 := by norm_num
private theorem prime751 : Nat.Prime 751 ∧ 7 ≤ 751 := by norm_num
private theorem prime761 : Nat.Prime 761 ∧ 7 ≤ 761 := by norm_num

private theorem six0 : QRep 6 1417716233 := by
  refine ⟨([17,193,389,439,521,673] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime17
    · exact prime193
    · exact prime389
    · exact prime439
    · exact prime521
    · exact prime673
  · decide +kernel
  · decide +kernel

private theorem six1 : QRep 6 1417730870 := by
  refine ⟨([11,79,139,149,251,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime79
    · exact prime139
    · exact prime149
    · exact prime251
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six2 : QRep 6 1417876485 := by
  refine ⟨([11,251,353,359,397,727] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime251
    · exact prime353
    · exact prime359
    · exact prime397
    · exact prime727
  · decide +kernel
  · decide +kernel

private theorem six3 : QRep 6 1417952935 := by
  refine ⟨([71,107,331,347,541,691] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime71
    · exact prime107
    · exact prime331
    · exact prime347
    · exact prime541
    · exact prime691
  · decide +kernel
  · decide +kernel

private theorem six4 : QRep 6 1417973420 := by
  refine ⟨([59,67,241,431,433,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime59
    · exact prime67
    · exact prime241
    · exact prime431
    · exact prime433
    · exact prime719
  · decide +kernel
  · decide +kernel

private theorem six5 : QRep 6 1418000592 := by
  refine ⟨([41,89,103,193,241,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime41
    · exact prime89
    · exact prime103
    · exact prime193
    · exact prime241
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six6 : QRep 6 1418166954 := by
  refine ⟨([61,137,149,239,367,751] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime61
    · exact prime137
    · exact prime149
    · exact prime239
    · exact prime367
    · exact prime751
  · decide +kernel
  · decide +kernel

private theorem six7 : QRep 6 1418269328 := by
  refine ⟨([67,239,293,503,523,661] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime67
    · exact prime239
    · exact prime293
    · exact prime503
    · exact prime523
    · exact prime661
  · decide +kernel
  · decide +kernel

private theorem six8 : QRep 6 1418350371 := by
  refine ⟨([43,211,277,317,569,683] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime43
    · exact prime211
    · exact prime277
    · exact prime317
    · exact prime569
    · exact prime683
  · decide +kernel
  · decide +kernel

private theorem six9 : QRep 6 1418621466 := by
  refine ⟨([167,181,233,241,457,733] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime167
    · exact prime181
    · exact prime233
    · exact prime241
    · exact prime457
    · exact prime733
  · decide +kernel
  · decide +kernel

private theorem six10 : QRep 6 1418799575 := by
  refine ⟨([103,149,197,283,479,727] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime103
    · exact prime149
    · exact prime197
    · exact prime283
    · exact prime479
    · exact prime727
  · decide +kernel
  · decide +kernel

private theorem six11 : QRep 6 1418851221 := by
  refine ⟨([71,101,127,151,383,751] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime71
    · exact prime101
    · exact prime127
    · exact prime151
    · exact prime383
    · exact prime751
  · decide +kernel
  · decide +kernel

private theorem six12 : QRep 6 1419141632 := by
  refine ⟨([41,79,251,439,577,659] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime41
    · exact prime79
    · exact prime251
    · exact prime439
    · exact prime577
    · exact prime659
  · decide +kernel
  · decide +kernel

private theorem six13 : QRep 6 1419672100 := by
  refine ⟨([71,73,89,257,467,733] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime71
    · exact prime73
    · exact prime89
    · exact prime257
    · exact prime467
    · exact prime733
  · decide +kernel
  · decide +kernel

private theorem six14 : QRep 6 1419857723 := by
  refine ⟨([41,167,179,269,593,677] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime41
    · exact prime167
    · exact prime179
    · exact prime269
    · exact prime593
    · exact prime677
  · decide +kernel
  · decide +kernel

private theorem six15 : QRep 6 1420047596 := by
  refine ⟨([97,113,139,257,617,661] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime97
    · exact prime113
    · exact prime139
    · exact prime257
    · exact prime617
    · exact prime661
  · decide +kernel
  · decide +kernel

private theorem six16 : QRep 6 1420156906 := by
  refine ⟨([67,73,113,211,239,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime67
    · exact prime73
    · exact prime113
    · exact prime211
    · exact prime239
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six17 : QRep 6 1420220956 := by
  refine ⟨([53,89,107,131,631,653] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime53
    · exact prime89
    · exact prime107
    · exact prime131
    · exact prime631
    · exact prime653
  · decide +kernel
  · decide +kernel

private theorem six18 : QRep 6 1420518667 := by
  refine ⟨([31,89,257,269,503,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime31
    · exact prime89
    · exact prime257
    · exact prime269
    · exact prime503
    · exact prime719
  · decide +kernel
  · decide +kernel

private theorem six19 : QRep 6 1420681520 := by
  refine ⟨([13,89,113,193,251,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime13
    · exact prime89
    · exact prime113
    · exact prime193
    · exact prime251
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six20 : QRep 6 1421126705 := by
  refine ⟨([53,67,191,211,557,701] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime53
    · exact prime67
    · exact prime191
    · exact prime211
    · exact prime557
    · exact prime701
  · decide +kernel
  · decide +kernel

private theorem six21 : QRep 6 1421529367 := by
  refine ⟨([23,59,73,107,389,751] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime23
    · exact prime59
    · exact prime73
    · exact prime107
    · exact prime389
    · exact prime751
  · decide +kernel
  · decide +kernel

private theorem six22 : QRep 6 1421693009 := by
  refine ⟨([59,199,229,439,613,631] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime59
    · exact prime199
    · exact prime229
    · exact prime439
    · exact prime613
    · exact prime631
  · decide +kernel
  · decide +kernel

private theorem six23 : QRep 6 1421719149 := by
  refine ⟨([29,67,167,401,593,661] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime29
    · exact prime67
    · exact prime167
    · exact prime401
    · exact prime593
    · exact prime661
  · decide +kernel
  · decide +kernel

private theorem six24 : QRep 6 1422349107 := by
  refine ⟨([11,17,43,317,503,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime43
    · exact prime317
    · exact prime503
    · exact prime719
  · decide +kernel
  · decide +kernel

private theorem six25 : QRep 6 1422743263 := by
  refine ⟨([83,257,307,521,541,641] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime83
    · exact prime257
    · exact prime307
    · exact prime521
    · exact prime541
    · exact prime641
  · decide +kernel
  · decide +kernel

private theorem six26 : QRep 6 1426401544 := by
  refine ⟨([43,71,197,223,233,761] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime43
    · exact prime71
    · exact prime197
    · exact prime223
    · exact prime233
    · exact prime761
  · decide +kernel
  · decide +kernel

private theorem six27 : QRep 6 1427887554 := by
  refine ⟨([29,233,317,349,467,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime29
    · exact prime233
    · exact prime317
    · exact prime349
    · exact prime467
    · exact prime719
  · decide +kernel
  · decide +kernel

private theorem six28 : QRep 6 1429393023 := by
  refine ⟨([101,367,419,509,541,613] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime101
    · exact prime367
    · exact prime419
    · exact prime509
    · exact prime541
    · exact prime613
  · decide +kernel
  · decide +kernel

def sixQs : List ℕ := [1417716233,1417730870,1417876485,1417952935,1417973420,1418000592,1418166954,1418269328,1418350371,1418621466,1418799575,1418851221,1419141632,1419672100,1419857723,1420047596,1420156906,1420220956,1420518667,1420681520,1421126705,1421529367,1421693009,1421719149,1422349107,1422743263,1426401544,1427887554,1429393023]
theorem six_exceptions (q : ℕ) (h : q ∈ sixQs) : QRep 6 q := by
  simp only [sixQs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact six0
  · exact six1
  · exact six2
  · exact six3
  · exact six4
  · exact six5
  · exact six6
  · exact six7
  · exact six8
  · exact six9
  · exact six10
  · exact six11
  · exact six12
  · exact six13
  · exact six14
  · exact six15
  · exact six16
  · exact six17
  · exact six18
  · exact six19
  · exact six20
  · exact six21
  · exact six22
  · exact six23
  · exact six24
  · exact six25
  · exact six26
  · exact six27
  · exact six28
end OMA.FourthBoundary

namespace OMA.FourthBoundary
def listedBits (o : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs => (if o ≤ q then 1 <<< (q-o) else 0) ||| listedBits o qs

theorem listedBits_mem {o i : ℕ} (qs : List ℕ) (bit : (listedBits o qs).testBit i = true) :
    o+i ∈ qs := by
  induction qs with
  | nil => simp [listedBits] at bit
  | cons q l ih =>
    rw [listedBits,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with here|there
    · split at here
      next h =>
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at here
        have t := of_decide_eq_true here.1
        have u := Nat.testBit_one_eq_true_iff_self_eq_zero.mp here.2
        exact List.mem_cons.mpr (Or.inl (by omega))
      next _ => simp at here
    · exact List.mem_cons_of_mem q (ih there)

def boundsAt (data : Array (ℕ × Array (ℕ × ℕ))) (n k : ℕ) : ℕ × ℕ :=
  let d := data[n]?.getD (0,#[])
  if k < d.1 then (0,0) else d.2[k-d.1]?.getD (0,0)

end OMA.FourthBoundary

namespace OMA.FourthBoundary
set_option maxRecDepth 4096 in
def supply : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]
set_option maxRecDepth 4096 in
private def primeFlag (p : ℕ) : Bool :=
  decide (7≤p ∧ p<841) &&
    (List.range 29).all fun d => decide (d<2 ∨ p<d*d ∨ p%d≠0)

set_option maxRecDepth 4096 in
private theorem primeFlag_sound {p : ℕ} (ok : primeFlag p = true) : p.Prime ∧ 7≤p := by
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨bounds',checks⟩ := ok
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩,bounds'.1⟩
  intro d two limit dvd
  have square : d*d ≤ p := Nat.le_sqrt.mp limit
  have small : d<29 := by
    by_contra! h
    have hi : 29*29 ≤ d*d := Nat.mul_le_mul h h
    omega
  have row : d<2 ∨ p<d*d ∨ p%d≠0 :=
    of_decide_eq_true (List.all_eq_true.mp checks d (List.mem_range.mpr small))
  rcases row with low | high | rest
  · omega
  · omega
  · exact rest (Nat.mod_eq_zero_of_dvd dvd)

set_option maxRecDepth 4096 in
private def sp0 : List ℕ := [7,11,13,17,19,23]
set_option maxRecDepth 4096 in
private theorem sc0 : sp0.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp1 : List ℕ := [29,31,37,41,43,47]
set_option maxRecDepth 4096 in
private theorem sc1 : sp1.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp2 : List ℕ := [53,59,61,67,71,73]
set_option maxRecDepth 4096 in
private theorem sc2 : sp2.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp3 : List ℕ := [79,83,89,97,101,103]
set_option maxRecDepth 4096 in
private theorem sc3 : sp3.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp4 : List ℕ := [107,109,113,127,131,137]
set_option maxRecDepth 4096 in
private theorem sc4 : sp4.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp5 : List ℕ := [139,149,151,157,163,167]
set_option maxRecDepth 4096 in
private theorem sc5 : sp5.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp6 : List ℕ := [173,179,181,191,193,197]
set_option maxRecDepth 4096 in
private theorem sc6 : sp6.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp7 : List ℕ := [199,211,223,227,229,233]
set_option maxRecDepth 4096 in
private theorem sc7 : sp7.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp8 : List ℕ := [239,241,251,257,263,269]
set_option maxRecDepth 4096 in
private theorem sc8 : sp8.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp9 : List ℕ := [271,277,281,283,293,307]
set_option maxRecDepth 4096 in
private theorem sc9 : sp9.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp10 : List ℕ := [311,313,317,331,337,347]
set_option maxRecDepth 4096 in
private theorem sc10 : sp10.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp11 : List ℕ := [349,353,359,367,373,379]
set_option maxRecDepth 4096 in
private theorem sc11 : sp11.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp12 : List ℕ := [383,389,397,401,409,419]
set_option maxRecDepth 4096 in
private theorem sc12 : sp12.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp13 : List ℕ := [421,431,433,439,443,449]
set_option maxRecDepth 4096 in
private theorem sc13 : sp13.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp14 : List ℕ := [457,461,463,467,479,487]
set_option maxRecDepth 4096 in
private theorem sc14 : sp14.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp15 : List ℕ := [491,499,503,509,521,523]
set_option maxRecDepth 4096 in
private theorem sc15 : sp15.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp16 : List ℕ := [541,547,557,563,569,571]
set_option maxRecDepth 4096 in
private theorem sc16 : sp16.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp17 : List ℕ := [577,587,593,599,601,607]
set_option maxRecDepth 4096 in
private theorem sc17 : sp17.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp18 : List ℕ := [613,617,619,631,641,643]
set_option maxRecDepth 4096 in
private theorem sc18 : sp18.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp19 : List ℕ := [647,653,659,661,673,677]
set_option maxRecDepth 4096 in
private theorem sc19 : sp19.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp20 : List ℕ := [683,691,701,709,719,727]
set_option maxRecDepth 4096 in
private theorem sc20 : sp20.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp21 : List ℕ := [733,739,743,751,757,761]
set_option maxRecDepth 4096 in
private theorem sc21 : sp21.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp22 : List ℕ := [769,773,787,797,809,811]
set_option maxRecDepth 4096 in
private theorem sc22 : sp22.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private def sp23 : List ℕ := [821,823,827]
set_option maxRecDepth 4096 in
private theorem sc23 : sp23.all primeFlag = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem supply_ok : supply.all primeFlag = true := by
  change (sp0 ++ sp1 ++ sp2 ++ sp3 ++ sp4 ++ sp5 ++ sp6 ++ sp7 ++ sp8 ++ sp9 ++ sp10 ++ sp11 ++ sp12 ++ sp13 ++ sp14 ++ sp15 ++ sp16 ++ sp17 ++ sp18 ++ sp19 ++ sp20 ++ sp21 ++ sp22 ++ sp23).all primeFlag = true
  simp only [List.all_append,sc0,sc1,sc2,sc3,sc4,sc5,sc6,sc7,sc8,sc9,sc10,sc11,sc12,sc13,sc14,sc15,sc16,sc17,sc18,sc19,sc20,sc21,sc22,sc23,Bool.true_and]
set_option maxRecDepth 4096 in
theorem supply_prime {p : ℕ} (h : p∈supply) : p.Prime ∧ 7≤p := primeFlag_sound (List.all_eq_true.mp supply_ok p h)
set_option maxRecDepth 4096 in
theorem supply_nodup : supply.Nodup := by decide +kernel

set_option maxRecDepth 4096 in
def primePool (n : ℕ) : List ℕ := (supply.take n).reverse

set_option maxRecDepth 4096 in
theorem primePool_prime (n : ℕ) : ∀ p ∈ primePool n, p.Prime ∧ 7≤p := by
  intro p hp
  apply supply_prime
  exact List.mem_of_mem_take (List.mem_reverse.mp hp)

set_option maxRecDepth 4096 in
theorem primePool_nodup (n : ℕ) : (primePool n).Nodup := by
  change (supply.take n).reverse.Nodup
  exact List.nodup_reverse.mpr (supply_nodup.take)
end OMA.FourthBoundary

namespace OMA.FourthBoundary

/-- Every variable prime avoids the finite set used for the later translation. -/
def AvoidRep (reserved : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p∈s,p.Prime ∧ 7≤p) ∧ s.card=k ∧ (∑ p∈s,w p)=q ∧ Disjoint s reserved

theorem forget_avoid {R k q} (h : AvoidRep R k q) : QRep k q := by
  obtain ⟨s,hp,hc,hw,_⟩:=h
  exact ⟨s,hp,hc,hw⟩

theorem add_reserved {R k q : _} (h : AvoidRep R k q) {t : Finset ℕ} (sub : t ⊆ R)
    (pr : ∀ p∈t,p.Prime ∧ 7≤p) : QRep (k+t.card) (q+∑ p∈t,w p) := by
  obtain ⟨s,hp,hc,hw,ds⟩:=h
  have disj : Disjoint s t := ds.mono_right sub
  refine ⟨s∪t,?_,?_,?_⟩
  · intro p h
    rcases Finset.mem_union.mp h with hs|ht
    · exact hp p hs
    · exact pr p ht
  · rw [Finset.card_union_of_disjoint disj,hc]
  · rw [Finset.sum_union disj,hw]

theorem add_one_reserved {R k q p} (h : AvoidRep R k q) (mem : p∈R)
    (prime : p.Prime ∧ 7≤p) : QRep (k+1) (q+w p) := by
  have res:=add_reserved h (t:={p}) (Finset.singleton_subset_iff.mpr mem)
    (fun a ha => (Finset.mem_singleton.mp ha) ▸ prime)
  simpa only [Finset.card_singleton,Finset.sum_singleton] using res

end OMA.FourthBoundary

namespace OMA.FourthBoundary.ReservedHigh69
open OMA.FourthBoundary

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
def reserve : Finset ℕ := ([7,373,439,487,523] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
def Seed := ∀ q : ℕ,1364353303≤q → q≤1445007302 → AvoidRep reserve 69 q
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p7 : Nat.Prime 7 ∧ 7≤7 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p373 : Nat.Prime 373 ∧ 7≤373 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p439 : Nat.Prime 439 ∧ 7≤439 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p487 : Nat.Prime 487 ∧ 7≤487 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem p523 : Nat.Prime 523 ∧ 7≤523 := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set70_0 : Finset ℕ := ([7] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick70_0 (seed : Seed) {q : ℕ} (h : 1364353313≤q ∧ q≤1445007312) : QRep 70 q := by
  have good:=seed (q-10) (by omega) (by omega)
  have sub : set70_0 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set70_0,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set70_0,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact p7
  have got:=add_reserved good sub pr
  have card : set70_0.card=1 := by decide +kernel
  have price : (∑ p∈set70_0,w p)=10 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set70_1 : Finset ℕ := ([373] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick70_1 (seed : Seed) {q : ℕ} (h : 1445006964≤q ∧ q≤1525660963) : QRep 70 q := by
  have good:=seed (q-80653661) (by omega) (by omega)
  have sub : set70_1 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set70_1,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set70_1,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact p373
  have got:=add_reserved good sub pr
  have card : set70_1.card=1 := by decide +kernel
  have price : (∑ p∈set70_1,w p)=80653661 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set70_2 : Finset ℕ := ([439] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick70_2 (seed : Seed) {q : ℕ} (h : 1519109069≤q ∧ q≤1599763068) : QRep 70 q := by
  have good:=seed (q-154755766) (by omega) (by omega)
  have sub : set70_2 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set70_2,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set70_2,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact p439
  have got:=add_reserved good sub pr
  have card : set70_2.card=1 := by decide +kernel
  have price : (∑ p∈set70_2,w p)=154755766 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coverage70 (seed : Seed) (q : ℕ) (lo : 1417710522≤q) (hi : q≤1528486176) : QRep 70 q := by
  have ranges : (1364353313≤q ∧ q≤1445007312) ∨ (1445006964≤q ∧ q≤1525660963) ∨ (1519109069≤q ∧ q≤1599763068) := by omega
  rcases ranges with h0|h1|h2
  · exact pick70_0 seed h0
  · exact pick70_1 seed h1
  · exact pick70_2 seed h2
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set71_0 : Finset ℕ := ([7,373] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick71_0 (seed : Seed) {q : ℕ} (h : 1445006974≤q ∧ q≤1525660973) : QRep 71 q := by
  have good:=seed (q-80653671) (by omega) (by omega)
  have sub : set71_0 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set71_0,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set71_0,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact p7
    · exact p373
  have got:=add_reserved good sub pr
  have card : set71_0.card=2 := by decide +kernel
  have price : (∑ p∈set71_0,w p)=80653671 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set71_1 : Finset ℕ := ([7,439] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick71_1 (seed : Seed) {q : ℕ} (h : 1519109079≤q ∧ q≤1599763078) : QRep 71 q := by
  have good:=seed (q-154755776) (by omega) (by omega)
  have sub : set71_1 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set71_1,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set71_1,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact p7
    · exact p439
  have got:=add_reserved good sub pr
  have card : set71_1.card=2 := by decide +kernel
  have price : (∑ p∈set71_1,w p)=154755776 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set71_2 : Finset ℕ := ([373,439] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick71_2 (seed : Seed) {q : ℕ} (h : 1599762730≤q ∧ q≤1680416729) : QRep 71 q := by
  have good:=seed (q-235409427) (by omega) (by omega)
  have sub : set71_2 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set71_2,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set71_2,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact p373
    · exact p439
  have got:=add_reserved good sub pr
  have card : set71_2.card=2 := by decide +kernel
  have price : (∑ p∈set71_2,w p)=235409427 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coverage71 (seed : Seed) (q : ℕ) (lo : 1445006974≤q) (hi : q≤1659379393) : QRep 71 q := by
  have ranges : (1445006974≤q ∧ q≤1525660973) ∨ (1519109079≤q ∧ q≤1599763078) ∨ (1599762730≤q ∧ q≤1680416729) := by omega
  rcases ranges with h0|h1|h2
  · exact pick71_0 seed h0
  · exact pick71_1 seed h1
  · exact pick71_2 seed h2
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set72_0 : Finset ℕ := ([7,373,439] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick72_0 (seed : Seed) {q : ℕ} (h : 1599762740≤q ∧ q≤1680416739) : QRep 72 q := by
  have good:=seed (q-235409437) (by omega) (by omega)
  have sub : set72_0 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set72_0,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set72_0,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact p7
    · exact p373
    · exact p439
  have got:=add_reserved good sub pr
  have card : set72_0.card=3 := by decide +kernel
  have price : (∑ p∈set72_0,w p)=235409437 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set72_1 : Finset ℕ := ([7,373,487] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick72_1 (seed : Seed) {q : ℕ} (h : 1679378368≤q ∧ q≤1760032367) : QRep 72 q := by
  have good:=seed (q-315025065) (by omega) (by omega)
  have sub : set72_1 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set72_1,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set72_1,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact p7
    · exact p373
    · exact p487
  have got:=add_reserved good sub pr
  have card : set72_1.card=3 := by decide +kernel
  have price : (∑ p∈set72_1,w p)=315025065 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def set72_2 : Finset ℕ := ([7,373,523] : List ℕ).toFinset
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem pick72_2 (seed : Seed) {q : ℕ} (h : 1756749115≤q ∧ q≤1837403114) : QRep 72 q := by
  have good:=seed (q-392395812) (by omega) (by omega)
  have sub : set72_2 ⊆ reserve := by decide +kernel
  have pr : ∀ p∈set72_2,p.Prime ∧ 7≤p := by
    intro p hp
    simp only [set72_2,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact p7
    · exact p373
    · exact p523
  have got:=add_reserved good sub pr
  have card : set72_2.card=3 := by decide +kernel
  have price : (∑ p∈set72_2,w p)=392395812 := by decide +kernel
  rw [card,price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem coverage72 (seed : Seed) (q : ℕ) (lo : 1599762740≤q) (hi : q≤1803159181) : QRep 72 q := by
  have ranges : (1599762740≤q ∧ q≤1680416739) ∨ (1679378368≤q ∧ q≤1760032367) ∨ (1756749115≤q ∧ q≤1837403114) := by omega
  rcases ranges with h0|h1|h2
  · exact pick72_0 seed h0
  · exact pick72_1 seed h1
  · exact pick72_2 seed h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem original71 (seed : Seed)
    (edge : ∀ q : ℕ,1417710522≤q → q<1445006974 → QRep 6 q ∨ QRep 71 q)
    (q : ℕ) (lo : 1417710522≤q) (hi : q≤1659379393) : QRep 6 q ∨ QRep 71 q := by
  by_cases h:q<1445006974
  · exact edge q lo h
  · exact Or.inr (coverage71 seed q (by omega) hi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem original7 (seed : Seed)
    (edge : ∀ q : ℕ,1417710521≤q → q<1599762740 → QRep 7 q ∨ QRep 72 q)
    (q : ℕ) (lo : 1417710521≤q) (hi : q≤1803159181) : QRep 7 q ∨ QRep 72 q := by
  by_cases h:q<1599762740
  · exact edge q lo h
  · exact Or.inr (coverage72 seed q (by omega) hi)
end OMA.FourthBoundary.ReservedHigh69

namespace OMA.FourthBoundary.ReservedLow8
open OMA.FourthBoundary
set_option maxHeartbeats 0 in
def reserve : Finset ℕ := ([7,367,439,487,523,547,571,593,613] : List ℕ).toFinset
set_option maxHeartbeats 0 in
private theorem p7 : Nat.Prime 7 ∧ 7≤7 := by norm_num
set_option maxHeartbeats 0 in
private theorem p13 : Nat.Prime 13 ∧ 7≤13 := by norm_num
set_option maxHeartbeats 0 in
private theorem p19 : Nat.Prime 19 ∧ 7≤19 := by norm_num
set_option maxHeartbeats 0 in
private theorem p41 : Nat.Prime 41 ∧ 7≤41 := by norm_num
set_option maxHeartbeats 0 in
private theorem p47 : Nat.Prime 47 ∧ 7≤47 := by norm_num
set_option maxHeartbeats 0 in
private theorem p59 : Nat.Prime 59 ∧ 7≤59 := by norm_num
set_option maxHeartbeats 0 in
private theorem p61 : Nat.Prime 61 ∧ 7≤61 := by norm_num
set_option maxHeartbeats 0 in
private theorem p83 : Nat.Prime 83 ∧ 7≤83 := by norm_num
set_option maxHeartbeats 0 in
private theorem p109 : Nat.Prime 109 ∧ 7≤109 := by norm_num
set_option maxHeartbeats 0 in
private theorem p137 : Nat.Prime 137 ∧ 7≤137 := by norm_num
set_option maxHeartbeats 0 in
private theorem p163 : Nat.Prime 163 ∧ 7≤163 := by norm_num
set_option maxHeartbeats 0 in
private theorem p167 : Nat.Prime 167 ∧ 7≤167 := by norm_num
set_option maxHeartbeats 0 in
private theorem p181 : Nat.Prime 181 ∧ 7≤181 := by norm_num
set_option maxHeartbeats 0 in
private theorem p193 : Nat.Prime 193 ∧ 7≤193 := by norm_num
set_option maxHeartbeats 0 in
private theorem p223 : Nat.Prime 223 ∧ 7≤223 := by norm_num
set_option maxHeartbeats 0 in
private theorem p229 : Nat.Prime 229 ∧ 7≤229 := by norm_num
set_option maxHeartbeats 0 in
private theorem p251 : Nat.Prime 251 ∧ 7≤251 := by norm_num
set_option maxHeartbeats 0 in
private theorem p257 : Nat.Prime 257 ∧ 7≤257 := by norm_num
set_option maxHeartbeats 0 in
private theorem p263 : Nat.Prime 263 ∧ 7≤263 := by norm_num
set_option maxHeartbeats 0 in
private theorem p269 : Nat.Prime 269 ∧ 7≤269 := by norm_num
set_option maxHeartbeats 0 in
private theorem p277 : Nat.Prime 277 ∧ 7≤277 := by norm_num
set_option maxHeartbeats 0 in
private theorem p367 : Nat.Prime 367 ∧ 7≤367 := by norm_num
set_option maxHeartbeats 0 in
private theorem p433 : Nat.Prime 433 ∧ 7≤433 := by norm_num
set_option maxHeartbeats 0 in
private theorem p439 : Nat.Prime 439 ∧ 7≤439 := by norm_num
set_option maxHeartbeats 0 in
private theorem p487 : Nat.Prime 487 ∧ 7≤487 := by norm_num
set_option maxHeartbeats 0 in
private theorem p491 : Nat.Prime 491 ∧ 7≤491 := by norm_num
set_option maxHeartbeats 0 in
private theorem p503 : Nat.Prime 503 ∧ 7≤503 := by norm_num
set_option maxHeartbeats 0 in
private theorem p523 : Nat.Prime 523 ∧ 7≤523 := by norm_num
set_option maxHeartbeats 0 in
private theorem p547 : Nat.Prime 547 ∧ 7≤547 := by norm_num
set_option maxHeartbeats 0 in
private theorem p571 : Nat.Prime 571 ∧ 7≤571 := by norm_num
set_option maxHeartbeats 0 in
private theorem p587 : Nat.Prime 587 ∧ 7≤587 := by norm_num
set_option maxHeartbeats 0 in
private theorem p593 : Nat.Prime 593 ∧ 7≤593 := by norm_num
set_option maxHeartbeats 0 in
private theorem p613 : Nat.Prime 613 ∧ 7≤613 := by norm_num
set_option maxHeartbeats 0 in
private theorem p653 : Nat.Prime 653 ∧ 7≤653 := by norm_num
set_option maxHeartbeats 0 in
private theorem p673 : Nat.Prime 673 ∧ 7≤673 := by norm_num
set_option maxHeartbeats 0 in
private theorem p691 : Nat.Prime 691 ∧ 7≤691 := by norm_num
set_option maxHeartbeats 0 in
private theorem p719 : Nat.Prime 719 ∧ 7≤719 := by norm_num
set_option maxHeartbeats 0 in
private theorem p757 : Nat.Prime 757 ∧ 7≤757 := by norm_num
set_option maxHeartbeats 0 in
private theorem e1423712405 : QRep 8 1423712405 := by
  refine ⟨([13,47,83,167,257,269,503,719] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p13
    · exact p47
    · exact p83
    · exact p167
    · exact p257
    · exact p269
    · exact p503
    · exact p719
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
private theorem e1499300423 : QRep 8 1499300423 := by
  refine ⟨([47,109,181,229,257,263,587,691] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p47
    · exact p109
    · exact p181
    · exact p229
    · exact p257
    · exact p263
    · exact p587
    · exact p691
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
private theorem e1578468161 : QRep 8 1578468161 := by
  refine ⟨([61,167,193,251,257,263,433,757] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p61
    · exact p167
    · exact p193
    · exact p251
    · exact p257
    · exact p263
    · exact p433
    · exact p757
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
private theorem e1658083789 : QRep 8 1658083789 := by
  refine ⟨([19,41,59,163,257,277,653,673] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p19
    · exact p41
    · exact p59
    · exact p163
    · exact p257
    · exact p277
    · exact p653
    · exact p673
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
private theorem e1735454536 : QRep 8 1735454536 := by
  refine ⟨([137,163,223,251,257,367,491,757] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p137
    · exact p163
    · exact p223
    · exact p251
    · exact p257
    · exact p367
    · exact p491
    · exact p757
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
def Seed := ∀ q : ℕ,1417710511≤q → q≤1497710510 → q≠1423712395 → AvoidRep reserve 7 q
set_option maxHeartbeats 0 in
private theorem add7 (h : Seed) {q : ℕ} (rng : 1417710521≤q ∧ q≤1497710520 ∧ q≠1423712405) : QRep 8 q := by
  have raw:=h (q-10) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=7) (by decide +kernel) p7
  have price : w 7 = 10 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add367 (h : Seed) {q : ℕ} (rng : 1493298539≤q ∧ q≤1573298538 ∧ q≠1499300423) : QRep 8 q := by
  have raw:=h (q-75588028) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=367) (by decide +kernel) p367
  have price : w 367 = 75588028 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add439 (h : Seed) {q : ℕ} (rng : 1572466277≤q ∧ q≤1652466276 ∧ q≠1578468161) : QRep 8 q := by
  have raw:=h (q-154755766) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=439) (by decide +kernel) p439
  have price : w 439 = 154755766 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add487 (h : Seed) {q : ℕ} (rng : 1652081905≤q ∧ q≤1732081904 ∧ q≠1658083789) : QRep 8 q := by
  have raw:=h (q-234371394) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=487) (by decide +kernel) p487
  have price : w 487 = 234371394 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add523 (h : Seed) {q : ℕ} (rng : 1729452652≤q ∧ q≤1809452651 ∧ q≠1735454536) : QRep 8 q := by
  have raw:=h (q-311742141) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=523) (by decide +kernel) p523
  have price : w 523 = 311742141 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add547 (h : Seed) {q : ℕ} (rng : 1790735618≤q ∧ q≤1870735617 ∧ q≠1796737502) : QRep 8 q := by
  have raw:=h (q-373025107) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=547) (by decide +kernel) p547
  have price : w 547 = 373025107 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add571 (h : Seed) {q : ℕ} (rng : 1860638568≤q ∧ q≤1940638567 ∧ q≠1866640452) : QRep 8 q := by
  have raw:=h (q-442928057) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=571) (by decide +kernel) p571
  have price : w 571 = 442928057 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
private theorem add593 (h : Seed) {q : ℕ} (rng : 1932948091≤q ∧ q≤2012948090 ∧ q≠1938949975) : QRep 8 q := by
  have raw:=h (q-515237580) (by omega) (by omega) (by omega)
  have got:=add_one_reserved raw (p:=593) (by decide +kernel) p593
  have price : w 593 = 515237580 := by decide +kernel
  rw [price,Nat.sub_add_cancel (by omega)] at got
  exact got
set_option maxHeartbeats 0 in
theorem original8 (h : Seed) (q : ℕ) (lo : 1417710521≤q) (hi : q≤1949626369) : QRep 8 q := by
  by_cases z1423712405 : q=1423712405
  · exact z1423712405 ▸ e1423712405
  by_cases z1499300423 : q=1499300423
  · exact z1499300423 ▸ e1499300423
  by_cases z1578468161 : q=1578468161
  · exact z1578468161 ▸ e1578468161
  by_cases z1658083789 : q=1658083789
  · exact z1658083789 ▸ e1658083789
  by_cases z1735454536 : q=1735454536
  · exact z1735454536 ▸ e1735454536
  have ranges : (1417710521≤q ∧ q≤1497710520 ∧ q≠1423712405) ∨ (1493298539≤q ∧ q≤1573298538 ∧ q≠1499300423) ∨ (1572466277≤q ∧ q≤1652466276 ∧ q≠1578468161) ∨ (1652081905≤q ∧ q≤1732081904 ∧ q≠1658083789) ∨ (1729452652≤q ∧ q≤1809452651 ∧ q≠1735454536) ∨ (1790735618≤q ∧ q≤1870735617 ∧ q≠1796737502) ∨ (1860638568≤q ∧ q≤1940638567 ∧ q≠1866640452) ∨ (1932948091≤q ∧ q≤2012948090 ∧ q≠1938949975) := by omega
  rcases ranges with h7|h367|h439|h487|h523|h547|h571|h593
  · exact add7 h h7
  · exact add367 h h367
  · exact add439 h h439
  · exact add487 h h487
  · exact add523 h h523
  · exact add547 h h547
  · exact add571 h h571
  · exact add593 h h593
end OMA.FourthBoundary.ReservedLow8

namespace OMA.FourthBoundary.ExtendedSeven
open OMA.FourthBoundary
private theorem p7 : Nat.Prime 7 ∧ 7≤7 := by norm_num
private theorem p13 : Nat.Prime 13 ∧ 7≤13 := by norm_num
private theorem p23 : Nat.Prime 23 ∧ 7≤23 := by norm_num
private theorem p113 : Nat.Prime 113 ∧ 7≤113 := by norm_num
private theorem p131 : Nat.Prime 131 ∧ 7≤131 := by norm_num
private theorem p149 : Nat.Prime 149 ∧ 7≤149 := by norm_num
private theorem p181 : Nat.Prime 181 ∧ 7≤181 := by norm_num
private theorem p239 : Nat.Prime 239 ∧ 7≤239 := by norm_num
private theorem p241 : Nat.Prime 241 ∧ 7≤241 := by norm_num
private theorem p251 : Nat.Prime 251 ∧ 7≤251 := by norm_num
private theorem p313 : Nat.Prime 313 ∧ 7≤313 := by norm_num
private theorem p337 : Nat.Prime 337 ∧ 7≤337 := by norm_num
private theorem p367 : Nat.Prime 367 ∧ 7≤367 := by norm_num
private theorem p373 : Nat.Prime 373 ∧ 7≤373 := by norm_num
private theorem p409 : Nat.Prime 409 ∧ 7≤409 := by norm_num
private theorem p439 : Nat.Prime 439 ∧ 7≤439 := by norm_num
private theorem p463 : Nat.Prime 463 ∧ 7≤463 := by norm_num
private theorem p503 : Nat.Prime 503 ∧ 7≤503 := by norm_num
private theorem p571 : Nat.Prime 571 ∧ 7≤571 := by norm_num
private theorem p599 : Nat.Prime 599 ∧ 7≤599 := by norm_num
private theorem p619 : Nat.Prime 619 ∧ 7≤619 := by norm_num
private theorem p659 : Nat.Prime 659 ∧ 7≤659 := by norm_num
private theorem p691 : Nat.Prime 691 ∧ 7≤691 := by norm_num
private theorem p727 : Nat.Prime 727 ∧ 7≤727 := by norm_num
theorem e1575795404 : QRep 7 1575795404 := by
  refine ⟨([23,239,313,337,367,571,691] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p23
    · exact p239
    · exact p313
    · exact p337
    · exact p367
    · exact p571
    · exact p691
  · decide +kernel
  · decide +kernel
theorem e1598052756 : QRep 7 1598052756 := by
  refine ⟨([7,241,251,337,463,599,659] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p7
    · exact p241
    · exact p251
    · exact p337
    · exact p463
    · exact p599
    · exact p659
  · decide +kernel
  · decide +kernel
theorem e1514149001 : QRep 7 1514149001 := by
  refine ⟨([13,131,149,367,409,439,727] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p13
    · exact p131
    · exact p149
    · exact p367
    · exact p409
    · exact p439
    · exact p727
  · decide +kernel
  · decide +kernel
theorem e1423712395 : QRep 7 1423712395 := by
  refine ⟨([113,181,251,373,503,571,619] : List ℕ).toFinset,?_,?_,?_⟩
  · intro p h
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p113
    · exact p181
    · exact p251
    · exact p373
    · exact p503
    · exact p571
    · exact p619
  · decide +kernel
  · decide +kernel
def exceptions : List ℕ := [1423712395,1514149001,1575795404,1598052756]
theorem with_holes (seed : ∀ q : ℕ,1417710511≤q → q≤1599762739 → q∉exceptions → AvoidRep ReservedLow8.reserve 7 q) (q : ℕ) (lo : 1417710521≤q) (hi : q≤1599762739) : QRep 7 q := by
  by_cases mem : q∈exceptions
  · simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact e1423712395
    · exact e1514149001
    · exact e1575795404
    · exact e1598052756
  · exact forget_avoid (seed q (by omega) hi mem)
end OMA.FourthBoundary.ExtendedSeven

namespace OMA.FourthBoundary

/-- The four original boundary ranges follow from the two restricted seeds and their two shorter edges. -/
theorem four_edge_criterion (seed69 : ReservedHigh69.Seed) (seed8 : ReservedLow8.Seed)
    (edge71 : ∀ q : ℕ,1417710522≤q → q<1445006974 → QRep 6 q ∨ QRep 71 q)
    (edge7 : ∀ q : ℕ,1417710521≤q → q<1599762740 → QRep 7 q) :
    ∀ k q : ℕ,5≤k → k≤8 → (if k≤6 then 1417710522 else 1417710521)≤q →
      q≤(if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
      QRep k q ∨ QRep (k+65) q := by
  intro k q low high hq hq'
  have casesk : k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases casesk with rfl|rfl|rfl|rfl
  · right;exact ReservedHigh69.coverage70 seed69 q hq hq'
  · exact ReservedHigh69.original71 seed69 edge71 q hq hq'
  · exact ReservedHigh69.original7 seed69 (fun q l h=>Or.inl (edge7 q l h)) q hq hq'
  · left;exact ReservedLow8.original8 seed8 q hq hq'

end OMA.FourthBoundary

namespace OMA.FourthBoundary
def Fixed (P : Finset ℕ) (K c b : ℕ) : Prop :=
   ∃ t ⊆ P, t.card+c=K ∧ ∑ p ∈ t,w p = b

end OMA.FourthBoundary

namespace OMA.FourthBoundary

/-- Each pair shifts an authenticated core row with a disjoint fixed tail. -/
def flatBits (core : ℕ → Row) (o len : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,b)::ls => align (core j) b o len ||| flatBits core o len ls

theorem flatBits_sound {P T : Finset ℕ} {K : ℕ} (sep : Disjoint P T)
    (pr₁ : ∀ p∈P,p.Prime ∧ 7≤p) (pr₂ : ∀ p∈T,p.Prime ∧ 7≤p)
    (core : ℕ → Row) (card : ℕ → ℕ) (good : ∀ j, Good P (card j) (core j))
    (o len : ℕ) (parts : List (ℕ × ℕ))
    (fixed : ∀ x∈parts, Fixed T K (card x.1) x.2) {i : ℕ}
    (bit : (flatBits core o len parts).testBit i = true) : QRep K (o+i) := by
  induction parts with
  | nil => simp [flatBits] at bit
  | cons x l ih =>
    obtain ⟨j,b⟩:=x
    rw [flatBits,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with hit|other
    · obtain ⟨u,hu,eq⟩:=bit_align hit
      obtain ⟨s,hs,cs,ws⟩:=good j u hu
      obtain ⟨t,ht,ct,wt⟩:=fixed (j,b) (by simp)
      change t.card + card j = K at ct
      change ∑ p ∈ t,w p = b at wt
      have disj : Disjoint s t := sep.mono hs ht
      refine ⟨s∪t,?_,?_,?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with h|h
        · exact pr₁ p (hs h)
        · exact pr₂ p (ht h)
      · rw [Finset.card_union_of_disjoint disj,cs];omega
      · rw [Finset.sum_union disj,ws,wt,eq];omega
    · exact ih (fun x h => fixed x (List.mem_cons_of_mem _ h)) other

theorem split_prime_pool (n : ℕ) : Disjoint (primePool n).toFinset (supply.drop n).toFinset := by
  have hn : (supply.take n ++ supply.drop n).Nodup := by rw [List.take_append_drop];exact supply_nodup
  apply Finset.disjoint_left.mpr
  intro p h k
  exact (List.nodup_append.mp hn).2.2 p (List.mem_reverse.mp (List.mem_toFinset.mp h)) p (List.mem_toFinset.mp k) rfl

end OMA.FourthBoundary

namespace OMA.FourthBoundary.CompactWindows

def chooseRows {α : Type} (values : Array α) (first bits : ℕ) : Array α := Id.run do
  let mut out := #[]
  for i in [:bits.log2+1] do
    if bits.testBit i then
      if let some x := values[first+i]? then out := out.push x
  return out

def sliceRows {α : Type} (xs : Array α) (step i : ℕ) : List α :=
  (xs.extract (step*i) (step*(i+1))).toList

def proposed {α : Type} (run : List α → ℕ) (xs : Array α) (step count : ℕ) : Array ℕ :=
  (Array.range count).map fun i => run (sliceRows xs step i)

def validChunk {α : Type} (auth : List α → Bool) (run : List α → ℕ)
    (xs : Array α) (words : Array ℕ) (step i : ℕ) : Bool :=
  let data := sliceRows xs step i
  auth data && decide ((words[i]?.getD 0) = run data)

def unionWords (a : Array ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (a[n]?.getD 0) ||| unionWords a n

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary.CompactWindows

structure WindowWord (Q : ℕ → Prop) (o : ℕ) where
  word : ℕ
  sound : ∀ i, word.testBit i = true → Q (o+i)

def windowWord {α : Type} {Q : ℕ → Prop} {o : ℕ} (auth : List α → Bool)
    (run : List α → ℕ) (sound : ∀ g, auth g = true → ∀ i, (run g).testBit i = true → Q (o+i))
    (xs : List α) (v : ℕ) (proof : (auth xs && decide (v=run xs)) = true) : WindowWord Q o := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at proof
  refine ⟨v,?_⟩
  rw [proof.2]
  exact sound xs proof.1

def joined {Q : ℕ → Prop} {o : ℕ} : List (WindowWord Q o) → ℕ
  | [] => 0
  | x::xs => x.word ||| joined xs

theorem joined_sound {Q : ℕ → Prop} {o : ℕ} (xs : List (WindowWord Q o)) (i : ℕ)
    (h : (joined xs).testBit i = true) : Q (o+i) := by
  induction xs with
  | nil => simp [joined] at h
  | cons x xs ih =>
    simp only [joined,Nat.testBit_lor,Bool.or_eq_true] at h
    exact h.elim (x.sound i) ih

theorem finish_words {Q : ℕ → Prop} {o width : ℕ} (xs : List (WindowWord Q o))
    (h : joined xs = mask width) (q : ℕ) (qlo : o≤q) (qhi : q<o+width) : Q q := by
  have hit : (joined xs).testBit (q-o)=true := by
    rw [h]
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
    omega
  simpa only [Nat.add_sub_of_le qlo] using joined_sound xs (q-o) hit

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary.CompactWindows

def packTest {α : Type} (auth : List α → Bool) (run : List α → ℕ) (values : Array α)
    (words : Array ℕ) (step groups : ℕ) : Bool :=
  (List.range groups).all (validChunk auth run values words step)

def packWord {α : Type} {Q : ℕ → Prop} {o : ℕ} (auth : List α → Bool) (run : List α → ℕ)
    (sound : ∀ xs, auth xs=true → ∀ i, (run xs).testBit i=true → Q (o+i))
    (step groups : ℕ) (values : Array α) (words : Array ℕ)
    (ok : packTest auth run values words step groups=true) : WindowWord Q o := by
  refine ⟨unionWords words groups,?_⟩
  intro i bit
  have sub (n : ℕ) (le : n≤groups) (hit : (unionWords words n).testBit i=true) : Q (o+i) := by
    induction n with
    | zero => simp [unionWords] at hit
    | succ n ih =>
      simp only [unionWords,Nat.testBit_lor,Bool.or_eq_true] at hit
      rcases hit with here|earlier
      · have verified:=List.all_eq_true.mp ok n (List.mem_range.mpr (by omega))
        simp only [validChunk,Bool.and_eq_true,decide_eq_true_eq] at verified
        rw [verified.2] at here
        exact sound _ verified.1 i here
      · exact ih (by omega) earlier
  exact sub groups (le_refl _) bit

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary.CompactWindows

/-- Each byte contributes seven base-two digits. Its high bit indicates continuation. -/
def readSymbols (chunks : Array ℕ) : Array ℕ := Id.run do
  let mut ans := #[]
  for chunk in chunks do
    let mut left := chunk
    let mut addend := 0
    let mut shift := 0
    for _ in [:(chunk.log2 / 8 + 1)] do
      let byte := left % 256
      left := left / 256
      addend := addend + ((byte % 128) <<< shift)
      if byte < 128 then
        ans := ans.push addend
        addend := 0
        shift := 0
      else
        shift := shift + 7
  return ans

def expandKeys (increments stream : Array ℕ) : Array ℕ := Id.run do
  let mut prior := 0
  let mut masks := #[]
  for i in readSymbols stream do
    prior := prior + increments[i-1]?.getD 0
    masks := masks.push prior
  return masks

def chooseIndices {α : Type} (values : Array α) (stream : Array ℕ) : Array α := Id.run do
  let mut cursor := 0
  let mut selected := #[]
  for gap in readSymbols stream do
    cursor := cursor + gap
    if let some x := values[cursor-1]? then selected := selected.push x
  return selected

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary

/-- Filter the fixed, authenticated prime supply before forming a variable core. -/
def available (R : Finset ℕ) := supply.filter (fun p => decide (p∉R))
def earlyPool (R : Finset ℕ) (n : ℕ) := ((available R).take n).reverse

theorem available_nodup (R : Finset ℕ) : (available R).Nodup := supply_nodup.filter _
theorem early_nodup (R : Finset ℕ) (n : ℕ) : (earlyPool R n).Nodup :=
  List.nodup_reverse.mpr ((available_nodup R).take)

theorem early_disjoint (R : Finset ℕ) (n : ℕ) :
    Disjoint (earlyPool R n).toFinset ((available R).drop n).toFinset := by
  have hn : ((available R).take n ++ (available R).drop n).Nodup := by
    rw [List.take_append_drop];exact available_nodup R
  apply Finset.disjoint_left.mpr
  intro p h k
  exact (List.nodup_append.mp hn).2.2 p (List.mem_reverse.mp (List.mem_toFinset.mp h)) p (List.mem_toFinset.mp k) rfl

structure WordProof (P : ℕ → Prop) where
  bits : ℕ
  sound : ∀ i, bits.testBit i = true → P i

def wordUnion {P : ℕ → Prop} : List (WordProof P) → ℕ
  | [] => 0
  | a::ls => a.bits ||| wordUnion ls

theorem wordUnion_sound {P : ℕ → Prop} (ls : List (WordProof P)) {i : ℕ}
    (h : (wordUnion ls).testBit i=true) : P i := by
  induction ls with
  | nil => simp [wordUnion] at h
  | cons a l ih =>
    rw [wordUnion,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (a.sound i) ih

end OMA.FourthBoundary

namespace OMA.FourthBoundary

theorem word_skip {P : ℕ → Prop} {lo len q : ℕ} (data : List (WordProof P)) (holes : List ℕ)
    (check : wordUnion data ||| cut (listedBits lo holes) len = mask len)
    (lower : lo≤q) (upper : q<lo+len) (ok : q∉holes) : P (q-lo) := by
  have atq : (mask len).testBit (q-lo) = true := by
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one];omega
  rw [←check,Nat.testBit_or,Bool.or_eq_true] at atq
  rcases atq with h|h
  · exact wordUnion_sound data h
  · rw [cut,Nat.testBit_and,Bool.and_eq_true] at h
    have listed:=listedBits_mem holes h.1
    rw [Nat.add_sub_of_le lower] at listed
    exact (ok listed).elim

end OMA.FourthBoundary

namespace OMA.FourthBoundary

/-- A bit per eligible prime lets short tails certify pool membership in one test per chosen prime. -/
def primeBits : List ℕ → ℕ
  | [] => 0
  | p::ps => (1 <<< p) ||| primeBits ps

theorem primeBits_mem (ps : List ℕ) (p : ℕ) (h : (primeBits ps).testBit p=true) : p∈ps := by
  induction ps with
  | nil => simp [primeBits] at h
  | cons x l ih =>
    rw [primeBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|b
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at a
      have rel:=of_decide_eq_true a.1
      have zero:=Nat.testBit_one_eq_true_iff_self_eq_zero.mp a.2
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih b)

def smallSum : List ℕ → ℕ
  | [] => 0
  | p::ps => w p+smallSum ps

private theorem smallSum_ok {ps : List ℕ} (nd : ps.Nodup) : (∑ p∈ps.toFinset,w p)=smallSum ps := by
  induction ps with
  | nil => simp [smallSum]
  | cons p l ih =>
    obtain ⟨fresh,no⟩:=List.nodup_cons.mp nd
    have h : p∉l.toFinset:=fun hp=>fresh (List.mem_toFinset.mp hp)
    rw [List.toFinset_cons,Finset.sum_insert h,ih no,smallSum]

abbrev ShortRec := ℕ × ℕ × List ℕ

def shortCheck (allowed : ℕ) (card : ℕ → ℕ) (K : ℕ) (r : ShortRec) : Bool :=
  decide r.2.2.Nodup && r.2.2.all (fun p => allowed.testBit p) &&
  decide (r.2.2.length+card r.1=K) && decide (smallSum r.2.2=r.2.1)

private theorem shortFixed {ps : List ℕ} {allowed : ℕ} (bound : allowed=primeBits ps) (card : ℕ → ℕ)
    (K : ℕ) (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true) :
    ∀ e∈data.map (fun x => (x.1,x.2.1)),Fixed ps.toFinset K (card e.1) e.2 := by
  intro e he
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
  have valid:=List.all_eq_true.mp auth x hx
  simp only [shortCheck,Bool.and_eq_true,decide_eq_true_eq] at valid
  rcases valid with ⟨⟨⟨nd,members⟩,count⟩,cost⟩
  refine ⟨x.2.2.toFinset,?_,?_,?_⟩
  · intro p hp
    have bit:=List.all_eq_true.mp members p (List.mem_toFinset.mp hp)
    rw [bound] at bit
    exact List.mem_toFinset.mpr (primeBits_mem ps p bit)
  · simpa only [List.toFinset_card_of_nodup nd] using count
  · exact (smallSum_ok nd).trans cost

def shortPlain {N K} (allowed : ℕ) (bound : allowed=primeBits (supply.drop N))
    (core : ℕ → Row) (card : ℕ → ℕ) (good : ∀ j,Good (primePool N).toFinset (card j) (core j))
    (o len : ℕ) (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true)
    (bits : ℕ) (eq : bits=flatBits core o len (data.map (fun x => (x.1,x.2.1)))) :
    WordProof (fun i => QRep K (o+i)) := by
  refine ⟨bits,?_⟩
  intro i h
  rw [eq] at h
  exact flatBits_sound (split_prime_pool N) (fun p hp => primePool_prime _ p (List.mem_toFinset.mp hp))
    (fun _ hp => supply_prime (List.mem_of_mem_drop (List.mem_toFinset.mp hp))) core card good o len _
    (shortFixed bound card K data auth) h

private theorem avoidCombine {R n K} (core : ℕ → Row) (card : ℕ → ℕ)
    (good : ∀ j,Good (earlyPool R n).toFinset (card j) (core j)) (o len : ℕ) (parts : List (ℕ × ℕ))
    (fixed : ∀ e∈parts,Fixed ((available R).drop n).toFinset K (card e.1) e.2) {i : ℕ}
    (h : (flatBits core o len parts).testBit i=true) : AvoidRep R K (o+i) := by
  induction parts with
  | nil => simp [flatBits] at h
  | cons x xs ih =>
    obtain ⟨j,b⟩:=x
    rw [flatBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|later
    · obtain ⟨u,bit,eq⟩:=bit_align hit
      obtain ⟨s,hs,cs,ws⟩:=good j u bit
      obtain ⟨t,ht,ct,wt⟩:=fixed (j,b) (by simp)
      change t.card+card j=K at ct
      change ∑ p∈t,w p = b at wt
      have ds : Disjoint s t := (early_disjoint R n).mono hs ht
      have inside : ∀ p∈s∪t,p∈available R := by
        intro p hp
        rcases Finset.mem_union.mp hp with first|last
        · exact List.mem_of_mem_take (List.mem_reverse.mp (List.mem_toFinset.mp (hs first)))
        · exact List.mem_of_mem_drop (List.mem_toFinset.mp (ht last))
      refine ⟨s∪t,?_,?_,?_,?_⟩
      · exact fun p hp => supply_prime (List.mem_filter.mp (inside p hp)).1
      · rw [Finset.card_union_of_disjoint ds,cs];omega
      · rw [Finset.sum_union ds,ws,wt,eq];omega
      · apply Finset.disjoint_left.mpr
        intro p hp hr
        exact (of_decide_eq_true (List.mem_filter.mp (inside p hp)).2) hr
    · exact ih (fun x hx=>fixed x (List.mem_cons_of_mem _ hx)) later

def shortAvoid {N K} (R : Finset ℕ) (allowed : ℕ) (bound : allowed=primeBits ((available R).drop N))
    (core : ℕ → Row) (card : ℕ → ℕ) (good : ∀ j,Good (earlyPool R N).toFinset (card j) (core j))
    (o len : ℕ) (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true)
    (bits : ℕ) (eq : bits=flatBits core o len (data.map (fun x => (x.1,x.2.1)))) :
    WordProof (fun i => AvoidRep R K (o+i)) := by
  refine ⟨bits,?_⟩
  intro i h
  rw [eq] at h
  exact avoidCombine core card good o len _ (shortFixed bound card K data auth) h

theorem word_six {lo len : ℕ} (data : List (WordProof (fun i=>QRep 71 (lo+i))))
    (check : wordUnion data ||| cut (listedBits lo sixQs) len = mask len)
    {q : ℕ} (lower : lo≤q) (upper : q<lo+len) : QRep 6 q ∨ QRep 71 q := by
  have atq : (mask len).testBit (q-lo) = true := by
    simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one];omega
  rw [←check,Nat.testBit_or,Bool.or_eq_true] at atq
  rcases atq with h|h
  · right;simpa only [Nat.add_sub_of_le lower] using wordUnion_sound data h
  · left
    rw [cut,Nat.testBit_and,Bool.and_eq_true] at h
    apply six_exceptions
    simpa only [Nat.add_sub_of_le lower] using listedBits_mem sixQs h.1

theorem verifiedShortSubset {ps : List ℕ} {allowed : ℕ} (bound : allowed=primeBits ps) (card : ℕ → ℕ)
    (K : ℕ) (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true) :
    ∀ e∈data.map (fun x => (x.1,x.2.1)),Fixed ps.toFinset K (card e.1) e.2 :=
  shortFixed bound card K data auth

end OMA.FourthBoundary

namespace OMA.FourthBoundary.CompactWindows

/-- Expand one set of upper-prime indices into its selected primes. -/
def selectedPrimes (tail : Array ℕ) (bits : ℕ) : List ℕ :=
  (chooseRows tail 0 bits).toList

/-- Reconstruct the core tiles touched by a block from a selected tail alone.
Any generated record remains subject to the window's independent mathematical checks. -/
def tiledShortRows (pool : List ℕ) (n k origin width tileWidth stride : ℕ)
    (complementCard : Bool) (masks : Array ℕ) : Array ShortRec := Id.run do
  let mut sums : Array ℕ := #[0]
  let mut total := 0
  for p in pool.take n do
    total := total + w p
    sums := sums.push total
  let tail := (pool.drop n).toArray
  let mut output := #[]
  for m in masks do
    let selected := selectedPrimes tail m
    let offset := smallSum selected
    let baseCard := k-selected.length
    let kind := if complementCard then n-baseCard else baseCard
    let first := sums[baseCard]?.getD 0
    let reach := total-(sums[n-baseCard]?.getD 0)-first
    if first+offset < origin+width then
      let low := (origin-(first+offset))/tileWidth
      let high := min (reach/tileWidth) ((origin+width-1-(first+offset))/tileWidth)
      for j in [low:high+1] do
        output := output.push (kind*stride+j,offset,selected)
  return output

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary.CompactWindows

def shortRun (core : ℕ → Row) (o width : ℕ) (xs : List ShortRec) : ℕ :=
  flatBits core o width (xs.map fun r => (r.1,r.2.1))

theorem shortAvoid_sound {N K} (R : Finset ℕ) (allowed : ℕ)
    (valid : allowed=primeBits ((available R).drop N)) (core : ℕ → Row) (card : ℕ → ℕ)
    (good : ∀ j, Good (earlyPool R N).toFinset (card j) (core j))
    (o width : ℕ) (xs : List ShortRec) (auth : xs.all (shortCheck allowed card K)=true)
    (i : ℕ) (hit : (shortRun core o width xs).testBit i=true) : AvoidRep R K (o+i) :=
  (shortAvoid R allowed valid core card good o width xs auth _ rfl).sound i hit

theorem shortPlain_sound {N K} (allowed : ℕ)
    (valid : allowed=primeBits (supply.drop N)) (core : ℕ → Row) (card : ℕ → ℕ)
    (good : ∀ j, Good (primePool N).toFinset (card j) (core j))
    (o width : ℕ) (xs : List ShortRec) (auth : xs.all (shortCheck allowed card K)=true)
    (i : ℕ) (hit : (shortRun core o width xs).testBit i=true) : QRep K (o+i) :=
  (shortPlain allowed valid core card good o width xs auth _ rfl).sound i hit

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary

def reversePairs (C total : ℕ) (parts : List (ℕ × ℕ)) :=
  parts.map (fun r => (r.1,C-(total+r.2)))

private theorem reverse_hits {R n K total C top len} (size : (earlyPool R n).toFinset.card=n)
    (totalEq : (∑ p∈(earlyPool R n).toFinset,w p)=total) (within : top≤C)
    (core : ℕ → Row) (card : ℕ → ℕ) (small : ∀ j,card j≤n)
    (good : ∀ j,Good (earlyPool R n).toFinset (n-card j) (core j))
    (parts : List (ℕ × ℕ))
    (fixed : ∀ e∈parts, Fixed ((available R).drop n).toFinset K (card e.1) e.2)
    (pay : ∀ e∈parts,total+e.2≤C) {i : ℕ}
    (bit : (flatBits core (C-top) len (reversePairs C total parts)).testBit i=true) :
    AvoidRep R K (top-i) := by
  induction parts with
  | nil => simp [reversePairs,flatBits] at bit
  | cons x xs ih =>
    obtain ⟨j,b⟩:=x
    change (align (core j) (C-(total+b)) (C-top) len |||
      flatBits core (C-top) len (reversePairs C total xs)).testBit i=true at bit
    rw [Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with here|rest
    · obtain ⟨u,hu,eq⟩:=bit_align here
      obtain ⟨s,hs,cs,ws⟩:=good j u hu
      obtain ⟨t,ht,ct,wt⟩:=fixed (j,b) (by simp)
      change t.card+card j=K at ct
      change ∑ p∈t,w p=b at wt
      have bound:total+b≤C:=pay (j,b) (by simp)
      let rem:=(earlyPool R n).toFinset\s
      have sub:rem ⊆ (earlyPool R n).toFinset:=Finset.sdiff_subset
      have ds : Disjoint rem t := (early_disjoint R n).mono sub ht
      have cs' : rem.card=card j := by
        change ((earlyPool R n).toFinset\s).card=card j
        rw [Finset.card_sdiff_of_subset hs,size,cs];have :=small j;omega
      have ws' := Finset.sum_sdiff (f:=w) hs
      change (∑ p∈rem,w p)+(∑ p∈s,w p)=(∑ p∈(earlyPool R n).toFinset,w p) at ws'
      rw [ws,totalEq] at ws'
      have inside : ∀ p∈rem∪t,p∈available R := by
        intro p hp
        rcases Finset.mem_union.mp hp with l|r
        · exact List.mem_of_mem_take (List.mem_reverse.mp (List.mem_toFinset.mp (sub l)))
        · exact List.mem_of_mem_drop (List.mem_toFinset.mp (ht r))
      refine ⟨rem∪t,?_,?_,?_,?_⟩
      · exact fun p hp=>supply_prime (List.mem_filter.mp (inside p hp)).1
      · rw [Finset.card_union_of_disjoint ds,cs'];omega
      · rw [Finset.sum_union ds,wt];omega
      · apply Finset.disjoint_left.mpr
        intro p hp hr
        exact (of_decide_eq_true (List.mem_filter.mp (inside p hp)).2) hr
    · exact ih (fun e h=>fixed e (List.mem_cons_of_mem _ h)) (fun e h=>pay e (List.mem_cons_of_mem _ h)) rest

def reverseBatch {R n K total C top len} (size : (earlyPool R n).toFinset.card=n)
    (totalEq : (∑ p∈(earlyPool R n).toFinset,w p)=total) (within : top≤C)
    (allowed : ℕ) (bound : allowed=primeBits ((available R).drop n))
    (core : ℕ → Row) (card : ℕ → ℕ) (small : ∀ j,card j≤n)
    (good : ∀ j,Good (earlyPool R n).toFinset (n-card j) (core j))
    (data : List ShortRec) (auth : data.all (shortCheck allowed card K)=true)
    (capacity : data.all (fun r=>decide (total+r.2.1≤C))=true)
    (bits : ℕ) (eq : bits=flatBits core (C-top) len (reversePairs C total (data.map (fun x=>(x.1,x.2.1))))) :
    WordProof (fun i=>AvoidRep R K (top-i)) := by
  refine ⟨bits,?_⟩
  intro i h
  rw [eq] at h
  apply reverse_hits size totalEq within core card small good _ (verifiedShortSubset bound card K data auth) _ h
  intro _ he
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp he
  exact of_decide_eq_true (List.all_eq_true.mp capacity r hr)

end OMA.FourthBoundary

namespace OMA.FourthBoundary.CompactWindows

def mirroredShortRows (pool : List ℕ) (n k origin width tileWidth stride : ℕ)
    (masks : Array ℕ) : Array ShortRec := Id.run do
  let mut sums : Array ℕ := #[0]
  let mut total := 0
  for p in pool.take n do
    total := total+w p
    sums := sums.push total
  let tail := (pool.drop n).toArray
  let mut records := #[]
  for m in masks do
    let ps := selectedPrimes tail m
    let offset := smallSum ps
    let used := k-ps.length
    let reflected := n-used
    let base := sums[reflected]?.getD 0
    let highest := total-(sums[used]?.getD 0)-base
    let lower := (total+offset-(origin+width-1)-base)/tileWidth
    let upper := min (highest/tileWidth) ((total+offset-origin-base)/tileWidth)
    for i in [lower:upper+1] do
      records := records.push (used*stride+i,offset,ps)
  return records

def entries {Q : ℕ→Prop} {o : ℕ} (xs : List (WindowWord Q o)) : List (WordProof (fun i=>Q (o+i))) :=
  xs.map fun v => ⟨v.word,v.sound⟩

theorem entries_eq {Q : ℕ→Prop} {o : ℕ} (xs : List (WindowWord Q o)) :
    wordUnion (entries xs) = joined xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun n => x.word ||| n) ih

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary

/-- A new prime can be skipped or taken exactly once. The two input rows may have unrelated starting indices. -/
def twoRows (p o len : ℕ) (skip take : Row) : Row :=
  ⟨o,align skip 0 o len ||| align take (w p) o len⟩

theorem always_zero (P : Finset ℕ) (k : ℕ) : Good P k zeroRow := by
  intro i h;simp [zeroRow] at h

theorem twoRows_good {P : Finset ℕ} {k p : ℕ} (fresh : p∉P) {skip take : Row}
    (sg : Good P (k+1) skip) (tg : Good P k take) (o len : ℕ) :
    Good (insert p P) (k+1) (twoRows p o len skip take) := by
  intro i hi
  change (align skip 0 o len ||| align take (w p) o len).testBit i=true at hi
  change Hits (insert p P) (k+1) (o+i)
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  rcases hi with h|h
  · obtain ⟨u,hb,eq⟩:=bit_align h
    obtain ⟨s,hs,cs,ws⟩:=sg u hb
    exact ⟨s,hs.trans (Finset.subset_insert p P),cs,by simpa only [Nat.add_zero] using ws.trans (by omega)⟩
  · obtain ⟨u,hb,eq⟩:=bit_align h
    obtain ⟨s,hs,cs,ws⟩:=tg u hb
    have new : p∉s:=fun h => fresh (hs h)
    exact ⟨insert p s,Finset.insert_subset_insert p hs,by simp [Finset.card_insert_of_notMem new,cs],
      by rw [Finset.sum_insert new,ws,eq];omega⟩

/-- The reflected value is a proposed literal and this theorem transports its independently checked equality. -/
theorem pack_good {P k} {raw : Row} {v : ℕ} (pr : Good P k raw) (h : raw.bits=v) :
    Good P k ⟨raw.origin,v⟩ := by
  intro i bit
  apply pr i
  rwa [h]

end OMA.FourthBoundary

namespace OMA.FourthBoundary

structure CertifiedRow (P : Finset ℕ) (k : ℕ) where
  row : Row
  good : Good P k row

def makeSlice {P k} (row : Row) (good : Good P k row) (offset width v : ℕ)
    (checked : v = cut (row.bits >>> offset) width) : CertifiedRow P k := by
  refine ⟨⟨row.origin+offset,v⟩,?_⟩
  intro i h
  change v.testBit i=true at h
  rw [checked,cut,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h
  simpa only [Nat.add_assoc] using good (offset+i) h.1

def getSlice {P k} (a : Array (CertifiedRow P k)) (i : ℕ) : Row :=
  match a[i]? with
  | some v => v.row
  | none => zeroRow

theorem getSlice_good {P k} (a : Array (CertifiedRow P k)) (i : ℕ) : Good P k (getSlice a i) := by
  unfold getSlice
  split
  next z _ => exact z.good
  next => exact always_zero P k

end OMA.FourthBoundary

namespace OMA.FourthBoundary.StagePool
open OMA.FourthBoundary

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step_general (R : Finset ℕ) (n p : ℕ) (atp : (available R)[n]?=some p) :
    (earlyPool R (n+1)).toFinset=insert p (earlyPool R n).toFinset := by
  simp [earlyPool,List.take_add_one,atp,List.reverse_append]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fresh_general (R : Finset ℕ) (n p : ℕ) (atp : (available R)[n]?=some p) :
    p ∉ (earlyPool R n).toFinset := by
  have hn : ((available R).take (n+1)).Nodup := (available_nodup R).take
  rw [List.take_add_one,atp] at hn
  change ((available R).take n ++ [p]).Nodup at hn
  intro hp
  exact (List.nodup_append.mp hn).2.2 p (List.mem_reverse.mp (List.mem_toFinset.mp hp)) p (by simp) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def numbers : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,379,383,389,397,401,409,419,421,431,433,443,449,457,461,463,467,479,491,499,503,509,521,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem same : available ReservedHigh69.reserve = numbers := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at35 : (available ReservedHigh69.reserve)[34]? = some 167 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step35 : (earlyPool ReservedHigh69.reserve 35).toFinset=insert 167 (earlyPool ReservedHigh69.reserve 34).toFinset := step_general _ 34 _ at35
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh35 : 167∉(earlyPool ReservedHigh69.reserve 34).toFinset := fresh_general _ 34 _ at35
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at36 : (available ReservedHigh69.reserve)[35]? = some 173 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step36 : (earlyPool ReservedHigh69.reserve 36).toFinset=insert 173 (earlyPool ReservedHigh69.reserve 35).toFinset := step_general _ 35 _ at36
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh36 : 173∉(earlyPool ReservedHigh69.reserve 35).toFinset := fresh_general _ 35 _ at36
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at37 : (available ReservedHigh69.reserve)[36]? = some 179 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step37 : (earlyPool ReservedHigh69.reserve 37).toFinset=insert 179 (earlyPool ReservedHigh69.reserve 36).toFinset := step_general _ 36 _ at37
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh37 : 179∉(earlyPool ReservedHigh69.reserve 36).toFinset := fresh_general _ 36 _ at37
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at38 : (available ReservedHigh69.reserve)[37]? = some 181 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step38 : (earlyPool ReservedHigh69.reserve 38).toFinset=insert 181 (earlyPool ReservedHigh69.reserve 37).toFinset := step_general _ 37 _ at38
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh38 : 181∉(earlyPool ReservedHigh69.reserve 37).toFinset := fresh_general _ 37 _ at38
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at39 : (available ReservedHigh69.reserve)[38]? = some 191 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step39 : (earlyPool ReservedHigh69.reserve 39).toFinset=insert 191 (earlyPool ReservedHigh69.reserve 38).toFinset := step_general _ 38 _ at39
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh39 : 191∉(earlyPool ReservedHigh69.reserve 38).toFinset := fresh_general _ 38 _ at39
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at40 : (available ReservedHigh69.reserve)[39]? = some 193 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step40 : (earlyPool ReservedHigh69.reserve 40).toFinset=insert 193 (earlyPool ReservedHigh69.reserve 39).toFinset := step_general _ 39 _ at40
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh40 : 193∉(earlyPool ReservedHigh69.reserve 39).toFinset := fresh_general _ 39 _ at40
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at41 : (available ReservedHigh69.reserve)[40]? = some 197 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step41 : (earlyPool ReservedHigh69.reserve 41).toFinset=insert 197 (earlyPool ReservedHigh69.reserve 40).toFinset := step_general _ 40 _ at41
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh41 : 197∉(earlyPool ReservedHigh69.reserve 40).toFinset := fresh_general _ 40 _ at41
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at42 : (available ReservedHigh69.reserve)[41]? = some 199 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step42 : (earlyPool ReservedHigh69.reserve 42).toFinset=insert 199 (earlyPool ReservedHigh69.reserve 41).toFinset := step_general _ 41 _ at42
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh42 : 199∉(earlyPool ReservedHigh69.reserve 41).toFinset := fresh_general _ 41 _ at42
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at43 : (available ReservedHigh69.reserve)[42]? = some 211 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step43 : (earlyPool ReservedHigh69.reserve 43).toFinset=insert 211 (earlyPool ReservedHigh69.reserve 42).toFinset := step_general _ 42 _ at43
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh43 : 211∉(earlyPool ReservedHigh69.reserve 42).toFinset := fresh_general _ 42 _ at43
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at44 : (available ReservedHigh69.reserve)[43]? = some 223 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step44 : (earlyPool ReservedHigh69.reserve 44).toFinset=insert 223 (earlyPool ReservedHigh69.reserve 43).toFinset := step_general _ 43 _ at44
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh44 : 223∉(earlyPool ReservedHigh69.reserve 43).toFinset := fresh_general _ 43 _ at44
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at45 : (available ReservedHigh69.reserve)[44]? = some 227 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step45 : (earlyPool ReservedHigh69.reserve 45).toFinset=insert 227 (earlyPool ReservedHigh69.reserve 44).toFinset := step_general _ 44 _ at45
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh45 : 227∉(earlyPool ReservedHigh69.reserve 44).toFinset := fresh_general _ 44 _ at45
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at46 : (available ReservedHigh69.reserve)[45]? = some 229 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step46 : (earlyPool ReservedHigh69.reserve 46).toFinset=insert 229 (earlyPool ReservedHigh69.reserve 45).toFinset := step_general _ 45 _ at46
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh46 : 229∉(earlyPool ReservedHigh69.reserve 45).toFinset := fresh_general _ 45 _ at46
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at47 : (available ReservedHigh69.reserve)[46]? = some 233 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step47 : (earlyPool ReservedHigh69.reserve 47).toFinset=insert 233 (earlyPool ReservedHigh69.reserve 46).toFinset := step_general _ 46 _ at47
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh47 : 233∉(earlyPool ReservedHigh69.reserve 46).toFinset := fresh_general _ 46 _ at47
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at48 : (available ReservedHigh69.reserve)[47]? = some 239 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step48 : (earlyPool ReservedHigh69.reserve 48).toFinset=insert 239 (earlyPool ReservedHigh69.reserve 47).toFinset := step_general _ 47 _ at48
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh48 : 239∉(earlyPool ReservedHigh69.reserve 47).toFinset := fresh_general _ 47 _ at48
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at49 : (available ReservedHigh69.reserve)[48]? = some 241 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step49 : (earlyPool ReservedHigh69.reserve 49).toFinset=insert 241 (earlyPool ReservedHigh69.reserve 48).toFinset := step_general _ 48 _ at49
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh49 : 241∉(earlyPool ReservedHigh69.reserve 48).toFinset := fresh_general _ 48 _ at49
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at50 : (available ReservedHigh69.reserve)[49]? = some 251 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step50 : (earlyPool ReservedHigh69.reserve 50).toFinset=insert 251 (earlyPool ReservedHigh69.reserve 49).toFinset := step_general _ 49 _ at50
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh50 : 251∉(earlyPool ReservedHigh69.reserve 49).toFinset := fresh_general _ 49 _ at50
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at51 : (available ReservedHigh69.reserve)[50]? = some 257 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step51 : (earlyPool ReservedHigh69.reserve 51).toFinset=insert 257 (earlyPool ReservedHigh69.reserve 50).toFinset := step_general _ 50 _ at51
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh51 : 257∉(earlyPool ReservedHigh69.reserve 50).toFinset := fresh_general _ 50 _ at51
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at52 : (available ReservedHigh69.reserve)[51]? = some 263 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step52 : (earlyPool ReservedHigh69.reserve 52).toFinset=insert 263 (earlyPool ReservedHigh69.reserve 51).toFinset := step_general _ 51 _ at52
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh52 : 263∉(earlyPool ReservedHigh69.reserve 51).toFinset := fresh_general _ 51 _ at52
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at53 : (available ReservedHigh69.reserve)[52]? = some 269 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step53 : (earlyPool ReservedHigh69.reserve 53).toFinset=insert 269 (earlyPool ReservedHigh69.reserve 52).toFinset := step_general _ 52 _ at53
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh53 : 269∉(earlyPool ReservedHigh69.reserve 52).toFinset := fresh_general _ 52 _ at53
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at54 : (available ReservedHigh69.reserve)[53]? = some 271 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step54 : (earlyPool ReservedHigh69.reserve 54).toFinset=insert 271 (earlyPool ReservedHigh69.reserve 53).toFinset := step_general _ 53 _ at54
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh54 : 271∉(earlyPool ReservedHigh69.reserve 53).toFinset := fresh_general _ 53 _ at54
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at55 : (available ReservedHigh69.reserve)[54]? = some 277 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step55 : (earlyPool ReservedHigh69.reserve 55).toFinset=insert 277 (earlyPool ReservedHigh69.reserve 54).toFinset := step_general _ 54 _ at55
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh55 : 277∉(earlyPool ReservedHigh69.reserve 54).toFinset := fresh_general _ 54 _ at55
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at56 : (available ReservedHigh69.reserve)[55]? = some 281 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step56 : (earlyPool ReservedHigh69.reserve 56).toFinset=insert 281 (earlyPool ReservedHigh69.reserve 55).toFinset := step_general _ 55 _ at56
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh56 : 281∉(earlyPool ReservedHigh69.reserve 55).toFinset := fresh_general _ 55 _ at56
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at57 : (available ReservedHigh69.reserve)[56]? = some 283 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step57 : (earlyPool ReservedHigh69.reserve 57).toFinset=insert 283 (earlyPool ReservedHigh69.reserve 56).toFinset := step_general _ 56 _ at57
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh57 : 283∉(earlyPool ReservedHigh69.reserve 56).toFinset := fresh_general _ 56 _ at57
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at58 : (available ReservedHigh69.reserve)[57]? = some 293 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step58 : (earlyPool ReservedHigh69.reserve 58).toFinset=insert 293 (earlyPool ReservedHigh69.reserve 57).toFinset := step_general _ 57 _ at58
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh58 : 293∉(earlyPool ReservedHigh69.reserve 57).toFinset := fresh_general _ 57 _ at58
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at59 : (available ReservedHigh69.reserve)[58]? = some 307 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step59 : (earlyPool ReservedHigh69.reserve 59).toFinset=insert 307 (earlyPool ReservedHigh69.reserve 58).toFinset := step_general _ 58 _ at59
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh59 : 307∉(earlyPool ReservedHigh69.reserve 58).toFinset := fresh_general _ 58 _ at59
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at60 : (available ReservedHigh69.reserve)[59]? = some 311 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step60 : (earlyPool ReservedHigh69.reserve 60).toFinset=insert 311 (earlyPool ReservedHigh69.reserve 59).toFinset := step_general _ 59 _ at60
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh60 : 311∉(earlyPool ReservedHigh69.reserve 59).toFinset := fresh_general _ 59 _ at60
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at61 : (available ReservedHigh69.reserve)[60]? = some 313 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step61 : (earlyPool ReservedHigh69.reserve 61).toFinset=insert 313 (earlyPool ReservedHigh69.reserve 60).toFinset := step_general _ 60 _ at61
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh61 : 313∉(earlyPool ReservedHigh69.reserve 60).toFinset := fresh_general _ 60 _ at61
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at62 : (available ReservedHigh69.reserve)[61]? = some 317 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step62 : (earlyPool ReservedHigh69.reserve 62).toFinset=insert 317 (earlyPool ReservedHigh69.reserve 61).toFinset := step_general _ 61 _ at62
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh62 : 317∉(earlyPool ReservedHigh69.reserve 61).toFinset := fresh_general _ 61 _ at62
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at63 : (available ReservedHigh69.reserve)[62]? = some 331 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step63 : (earlyPool ReservedHigh69.reserve 63).toFinset=insert 331 (earlyPool ReservedHigh69.reserve 62).toFinset := step_general _ 62 _ at63
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh63 : 331∉(earlyPool ReservedHigh69.reserve 62).toFinset := fresh_general _ 62 _ at63
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at64 : (available ReservedHigh69.reserve)[63]? = some 337 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step64 : (earlyPool ReservedHigh69.reserve 64).toFinset=insert 337 (earlyPool ReservedHigh69.reserve 63).toFinset := step_general _ 63 _ at64
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh64 : 337∉(earlyPool ReservedHigh69.reserve 63).toFinset := fresh_general _ 63 _ at64
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at65 : (available ReservedHigh69.reserve)[64]? = some 347 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step65 : (earlyPool ReservedHigh69.reserve 65).toFinset=insert 347 (earlyPool ReservedHigh69.reserve 64).toFinset := step_general _ 64 _ at65
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh65 : 347∉(earlyPool ReservedHigh69.reserve 64).toFinset := fresh_general _ 64 _ at65
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at66 : (available ReservedHigh69.reserve)[65]? = some 349 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step66 : (earlyPool ReservedHigh69.reserve 66).toFinset=insert 349 (earlyPool ReservedHigh69.reserve 65).toFinset := step_general _ 65 _ at66
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh66 : 349∉(earlyPool ReservedHigh69.reserve 65).toFinset := fresh_general _ 65 _ at66
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at67 : (available ReservedHigh69.reserve)[66]? = some 353 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step67 : (earlyPool ReservedHigh69.reserve 67).toFinset=insert 353 (earlyPool ReservedHigh69.reserve 66).toFinset := step_general _ 66 _ at67
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh67 : 353∉(earlyPool ReservedHigh69.reserve 66).toFinset := fresh_general _ 66 _ at67
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at68 : (available ReservedHigh69.reserve)[67]? = some 359 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step68 : (earlyPool ReservedHigh69.reserve 68).toFinset=insert 359 (earlyPool ReservedHigh69.reserve 67).toFinset := step_general _ 67 _ at68
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh68 : 359∉(earlyPool ReservedHigh69.reserve 67).toFinset := fresh_general _ 67 _ at68
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at69 : (available ReservedHigh69.reserve)[68]? = some 367 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step69 : (earlyPool ReservedHigh69.reserve 69).toFinset=insert 367 (earlyPool ReservedHigh69.reserve 68).toFinset := step_general _ 68 _ at69
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh69 : 367∉(earlyPool ReservedHigh69.reserve 68).toFinset := fresh_general _ 68 _ at69
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem at70 : (available ReservedHigh69.reserve)[69]? = some 379 := by rw [same];decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem step70 : (earlyPool ReservedHigh69.reserve 70).toFinset=insert 379 (earlyPool ReservedHigh69.reserve 69).toFinset := step_general _ 69 _ at70
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fresh70 : 379∉(earlyPool ReservedHigh69.reserve 69).toFinset := fresh_general _ 69 _ at70
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem plain70 : (primePool 70).toFinset = insert 7 (earlyPool ReservedHigh69.reserve 69).toFinset := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem plainFresh : 7 ∉ (earlyPool ReservedHigh69.reserve 69).toFinset := by decide +kernel
end OMA.FourthBoundary.StagePool

namespace OMA.FourthBoundary.CoreHighReserve34
open OMA.FourthBoundary
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
abbrev reserve := ReservedHigh69.reserve
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def data : Array (ℕ × Array (ℕ × ℕ)) := #[
(0,#[(0,1)]),
(0,#[(0,1),(61,1)]),
(0,#[(0,1),(61,59),(180,1)]),
(0,#[(0,1),(61,288),(180,288),(528,1)]),
(0,#[(0,1),(61,483),(180,712),(528,483),(1071,1)]),
(0,#[(0,1),(61,1106),(180,1530),(528,1530),(1071,1106),(2237,1)]),
(0,#[(0,1),(61,2887),(180,3934),(528,4129),(1071,3934),(2237,2887),(5184,1)]),
(1,#[(61,3788),(180,6616),(528,7434),(1071,7434),(2237,6616),(5184,3788),(9032,1)]),
(2,#[(180,11478),(528,14077),(1071,14700),(2237,14077),(5184,11478),(9032,7749),(16841,1)]),
(3,#[(528,22904),(1071,25308),(2237,25308),(5184,22904),(9032,19404),(16841,11714),(28615,1)]),
(4,#[(1071,36606),(2237,38387),(5184,36606),(9032,33301),(16841,25840),(28615,14185),(42860,1)]),
(5,#[(2237,55772),(5184,55772),(9032,53090),(16841,45824),(28615,34398),(42860,20272),(63192,1)]),
(6,#[(5184,85702),(9032,84801),(16841,78158),(28615,66927),(42860,53030),(63192,32817),(96069,1)]),
(7,#[(9032,132343),(16841,127481),(28615,116873),(42860,103171),(63192,83187),(96069,50429),(146558,1)]),
(8,#[(16841,182225),(28615,173398),(42860,160319),(63192,140530),(96069,108001),(146558,57631),(204249,1)]),
(9,#[(28615,254414),(42860,243116),(63192,223950),(96069,191616),(146558,141475),(204249,83903),(288212,1)]),
(10,#[(42860,346051),(63192,328666),(96069,296955),(146558,247009),(204249,189666),(288212,105822),(394094,1)]),
(11,#[(63192,444045),(96069,414115),(146558,364792),(204249,307644),(288212,224029),(394094,118266),(512420,1)]),
(12,#[(96069,573460),(146558,525918),(204249,469393),(288212,385973),(394094,280439),(512420,162232),(674712,1)]),
(13,#[(146558,720714),(204249,665970),(288212,583173),(394094,477834),(512420,359856),(674712,197683),(872455,1)]),
(14,#[(204249,924449),(288212,843433),(394094,738717),(512420,620934),(674712,458990),(872455,261366),(1133881,1)]),
(15,#[(288212,1209358),(394094,1106423),(512420,989263),(674712,827514),(872455,630119),(1133881,368812),(1502753,1)]),
(16,#[(394094,1537061),(512420,1421682),(674712,1260556),(872455,1063356),(1133881,802278),(1502753,433525),(1936338,1)]),
(17,#[(512420,1887697),(674712,1728352),(872455,1531775),(1133881,1270892),(1502753,902368),(1936338,468902),(2405300,1)]),
(18,#[(674712,2271570),(872455,2076774),(1133881,1816514),(1502753,1448185),(1936338,1014948),(2405300,546105),(2951465,1)]),
(19,#[(872455,2661986),(1133881,2403507),(1502753,2035801),(1936338,1602759),(2405300,1134145),(2951465,588099),(3539624,1)]),
(20,#[(1133881,3079924),(1502753,2713999),(1936338,2281580),(2405300,1813161),(2951465,1267344),(3539624,679304),(4218988,1)]),
(21,#[(1502753,3794988),(1936338,3364350),(2405300,2896554),(2951465,2350932),(3539624,1763121),(4218988,1083876),(5302924,1)]),
(22,#[(1936338,4588486),(2405300,4122471),(2951465,3577472),(3539624,2989856),(4218988,2310840),(5302924,1227023),(6530007,1)]),
(23,#[(2405300,5587338),(2951465,5044120),(3539624,4457127),(4218988,3778306),(5302924,2694718),(6530007,1467754),(7997821,1)]),
(24,#[(2951465,6596594),(3539624,6011382),(4218988,5333184),(5302924,4249791),(6530007,3023056),(7997821,1555361),(9553242,1)]),
(25,#[(3539624,8062120),(4218988,7385703),(5302924,6302933),(6530007,5076393),(7997821,3608927),(9553242,2053625),(11606927,1)]),
(26,#[(4218988,9548946),(5302924,8467957),(6530007,7242040),(7997821,5774769),(9553242,4219696),(11606927,2166130),(13773117,1)]),
(27,#[(5302924,10996565),(6530007,9772429),(7997821,8305781),(9553242,6750903),(11606927,4697566),(13773117,2531495),(16304672,1)]),
(28,#[(6530007,12710781),(7997821,11245914),(9553242,9691659),(11606927,7638517),(13773117,5472675),(16304672,2941239),(19245971,1)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem rowExt {a b : Row} (o : a.origin=b.origin) (v : a.bits=b.bits) : a=b := by cases a;cases b;simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def fabricate : ℕ × Array Row :=
  ((available reserve).take 34).foldl (fun st p =>
    let n:=st.1+1
    let old:=st.2
    let cells:=(List.range (n+1)).map (fun k =>
      let bd:=boundsAt data n k
      merge p k bd.1 bd.2 (fun j => old[j]?.getD zeroRow))
    (n,cells.toArray)) (0,#[unitRow])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def raw0 : Row := table (boundsAt data) (earlyPool reserve 34) 34
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def candidate0 : ℕ := eval% ((fabricate.2[34]?).getD zeroRow).bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem check0 : raw0.bits=candidate0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def packed0 : Row := ⟨19245971,candidate0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem good0 : Good (earlyPool reserve 34).toFinset 34 packed0 := by
  have h : Good (earlyPool reserve 34).toFinset 34 raw0 := good_table _ _ (early_nodup reserve 34) 34
  have same : packed0=raw0 := by
    apply rowExt
    · decide +kernel
    · exact check0.symm
  rwa [same]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def raw1 : Row := table (boundsAt data) (earlyPool reserve 34) 33
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def candidate1 : ℕ := eval% ((fabricate.2[33]?).getD zeroRow).bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem check1 : raw1.bits=candidate1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def packed1 : Row := ⟨16304672,candidate1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem good1 : Good (earlyPool reserve 34).toFinset 33 packed1 := by
  have h : Good (earlyPool reserve 34).toFinset 33 raw1 := good_table _ _ (early_nodup reserve 34) 33
  have same : packed1=raw1 := by
    apply rowExt
    · decide +kernel
    · exact check1.symm
  rwa [same]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def raw2 : Row := table (boundsAt data) (earlyPool reserve 34) 32
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def candidate2 : ℕ := eval% ((fabricate.2[32]?).getD zeroRow).bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem check2 : raw2.bits=candidate2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def packed2 : Row := ⟨13773117,candidate2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem good2 : Good (earlyPool reserve 34).toFinset 32 packed2 := by
  have h : Good (earlyPool reserve 34).toFinset 32 raw2 := good_table _ _ (early_nodup reserve 34) 32
  have same : packed2=raw2 := by
    apply rowExt
    · decide +kernel
    · exact check2.symm
  rwa [same]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def raw3 : Row := table (boundsAt data) (earlyPool reserve 34) 31
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def candidate3 : ℕ := eval% ((fabricate.2[31]?).getD zeroRow).bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem check3 : raw3.bits=candidate3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def packed3 : Row := ⟨11606927,candidate3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem good3 : Good (earlyPool reserve 34).toFinset 31 packed3 := by
  have h : Good (earlyPool reserve 34).toFinset 31 raw3 := good_table _ _ (early_nodup reserve 34) 31
  have same : packed3=raw3 := by
    apply rowExt
    · decide +kernel
    · exact check3.symm
  rwa [same]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def raw4 : Row := table (boundsAt data) (earlyPool reserve 34) 30
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def candidate4 : ℕ := eval% ((fabricate.2[30]?).getD zeroRow).bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem check4 : raw4.bits=candidate4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def packed4 : Row := ⟨9553242,candidate4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem good4 : Good (earlyPool reserve 34).toFinset 30 packed4 := by
  have h : Good (earlyPool reserve 34).toFinset 30 raw4 := good_table _ _ (early_nodup reserve 34) 30
  have same : packed4=raw4 := by
    apply rowExt
    · decide +kernel
    · exact check4.symm
  rwa [same]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def raw5 : Row := table (boundsAt data) (earlyPool reserve 34) 29
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def candidate5 : ℕ := eval% ((fabricate.2[29]?).getD zeroRow).bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem check5 : raw5.bits=candidate5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def packed5 : Row := ⟨7997821,candidate5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem good5 : Good (earlyPool reserve 34).toFinset 29 packed5 := by
  have h : Good (earlyPool reserve 34).toFinset 29 raw5 := good_table _ _ (early_nodup reserve 34) 29
  have same : packed5=raw5 := by
    apply rowExt
    · decide +kernel
    · exact check5.symm
  rwa [same]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def raw6 : Row := table (boundsAt data) (earlyPool reserve 34) 28
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def candidate6 : ℕ := eval% ((fabricate.2[28]?).getD zeroRow).bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem check6 : raw6.bits=candidate6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def packed6 : Row := ⟨6530007,candidate6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem good6 : Good (earlyPool reserve 34).toFinset 28 packed6 := by
  have h : Good (earlyPool reserve 34).toFinset 28 raw6 := good_table _ _ (early_nodup reserve 34) 28
  have same : packed6=raw6 := by
    apply rowExt
    · decide +kernel
    · exact check6.symm
  rwa [same]
end OMA.FourthBoundary.CoreHighReserve34

namespace OMA.FourthBoundary.CompactWindows

def emptyCell (P : Finset ℕ) (k : ℕ) : CertifiedRow P k := ⟨zeroRow,always_zero P k⟩

def stepCell {P T : Finset ℕ} {p k : ℕ} (pool : T=insert p P) (fresh : p∉P) (o len : ℕ)
    (skip : CertifiedRow P (k+1)) (take : CertifiedRow P k) : CertifiedRow T (k+1) :=
  ⟨twoRows p o len skip.row take.row, by rw [pool];exact twoRows_good fresh skip.good take.good o len⟩

def freezeCell {P k} (a : CertifiedRow P k) (v : ℕ) (eq : a.row.bits=v) : CertifiedRow P k :=
  ⟨⟨a.row.origin,v⟩,pack_good a.good eq⟩

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary.H3S34
def c0 : CertifiedRow (earlyPool ReservedHigh69.reserve 34).toFinset 34 := ⟨CoreHighReserve34.packed0,CoreHighReserve34.good0⟩
def c1 : CertifiedRow (earlyPool ReservedHigh69.reserve 34).toFinset 33 := ⟨CoreHighReserve34.packed1,CoreHighReserve34.good1⟩
def c2 : CertifiedRow (earlyPool ReservedHigh69.reserve 34).toFinset 32 := ⟨CoreHighReserve34.packed2,CoreHighReserve34.good2⟩
def c3 : CertifiedRow (earlyPool ReservedHigh69.reserve 34).toFinset 31 := ⟨CoreHighReserve34.packed3,CoreHighReserve34.good3⟩
def c4 : CertifiedRow (earlyPool ReservedHigh69.reserve 34).toFinset 30 := ⟨CoreHighReserve34.packed4,CoreHighReserve34.good4⟩
def c5 : CertifiedRow (earlyPool ReservedHigh69.reserve 34).toFinset 29 := ⟨CoreHighReserve34.packed5,CoreHighReserve34.good5⟩
def c6 : CertifiedRow (earlyPool ReservedHigh69.reserve 34).toFinset 28 := ⟨CoreHighReserve34.packed6,CoreHighReserve34.good6⟩
end OMA.FourthBoundary.H3S34

namespace OMA.FourthBoundary.H3S35
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step35 StagePool.fresh35
def c0 := liftCell 22486789 1 (emptyCell _ _) H3S34.c0
def c1 := liftCell 19245971 3240758 H3S34.c0 H3S34.c1
def c2 := liftCell 16304672 6181938 H3S34.c1 H3S34.c2
def c3 := liftCell 13773117 8713145 H3S34.c2 H3S34.c3
def c4 := liftCell 11606927 10878792 H3S34.c3 H3S34.c4
def c5 := liftCell 9553242 12931311 H3S34.c4 H3S34.c5
def c6 := liftCell 7997821 14483785 H3S34.c5 H3S34.c6
end OMA.FourthBoundary.H3S35

namespace OMA.FourthBoundary.H3S36
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step36 StagePool.fresh36
def c0 := liftCell 26219060 1 (emptyCell _ _) H3S35.c0
def c1 := liftCell 22486789 3732211 H3S35.c0 H3S35.c1
def c2 := liftCell 19245971 6972910 H3S35.c1 H3S35.c2
def c3 := liftCell 16304672 9913861 H3S35.c2 H3S35.c3
def c4 := liftCell 13773117 12444873 H3S35.c3 H3S35.c4
def c5 := liftCell 11606927 14609897 H3S35.c4 H3S35.c5
def c6 := liftCell 9553242 16660635 H3S35.c5 H3S35.c6
end OMA.FourthBoundary.H3S36

namespace OMA.FourthBoundary.H3S37
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step37 StagePool.fresh37
def c0 := liftCell 30496667 1 (emptyCell _ _) H3S36.c0
def c1 := liftCell 26219060 4277547 H3S36.c0 H3S36.c1
def c2 := liftCell 22486789 8009699 H3S36.c1 H3S36.c2
def c3 := liftCell 19245971 11250169 H3S36.c2 H3S36.c3
def c4 := liftCell 16304672 14190925 H3S36.c3 H3S36.c4
def c5 := liftCell 13773117 16721314 H3S36.c4 H3S36.c5
def c6 := liftCell 11606927 18884557 H3S36.c5 H3S36.c6
end OMA.FourthBoundary.H3S37

namespace OMA.FourthBoundary.H3S38
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step38 StagePool.fresh38
private def r0 := liftCell 34968680 1 (emptyCell _ _) H3S37.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 30496667 4471953 H3S37.c0 H3S37.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 26219060 8749441 H3S37.c1 H3S37.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 22486789 12481364 H3S37.c2 H3S37.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 19245971 15721639 H3S37.c3 H3S37.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 16304672 18661772 H3S37.c4 H3S37.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 13773117 21190380 H3S37.c5 H3S37.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S38

namespace OMA.FourthBoundary.H3S39
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step39 StagePool.fresh39
def c0 := liftCell 40513944 1 (emptyCell _ _) H3S38.c0
def c1 := liftCell 34968680 5545204 H3S38.c0 H3S38.c1
def c2 := liftCell 30496667 10017098 H3S38.c1 H3S38.c2
def c3 := liftCell 26219060 14294357 H3S38.c2 H3S38.c3
def c4 := liftCell 22486789 18026085 H3S38.c3 H3S38.c4
def c5 := liftCell 19245971 21265737 H3S38.c4 H3S38.c5
def c6 := liftCell 16304672 24204089 H3S38.c5 H3S38.c6
end OMA.FourthBoundary.H3S39

namespace OMA.FourthBoundary.H3S40
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step40 StagePool.fresh40
def c0 := liftCell 46295144 1 (emptyCell _ _) H3S39.c0
def c1 := liftCell 40513944 5781140 H3S39.c0 H3S39.c1
def c2 := liftCell 34968680 11326285 H3S39.c1 H3S39.c2
def c3 := liftCell 30496667 15797950 H3S39.c2 H3S39.c3
def c4 := liftCell 26219060 20075014 H3S39.c3 H3S39.c4
def c5 := liftCell 22486789 23806119 H3S39.c4 H3S39.c5
def c6 := liftCell 19245971 27043990 H3S39.c5 H3S39.c6
end OMA.FourthBoundary.H3S40

namespace OMA.FourthBoundary.H3S41
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step41 StagePool.fresh41
def c0 := liftCell 52570721 1 (emptyCell _ _) H3S40.c0
def c1 := liftCell 46295144 6275517 H3S40.c0 H3S40.c1
def c2 := liftCell 40513944 12056598 H3S40.c1 H3S40.c2
def c3 := liftCell 34968680 17601514 H3S40.c2 H3S40.c3
def c4 := liftCell 30496667 22072984 H3S40.c3 H3S40.c4
def c5 := liftCell 26219060 26349425 H3S40.c4 H3S40.c5
def c6 := liftCell 22486789 30078749 H3S40.c5 H3S40.c6
end OMA.FourthBoundary.H3S41

namespace OMA.FourthBoundary.H3S42
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step42 StagePool.fresh42
private def r0 := liftCell 59105051 1 (emptyCell _ _) H3S41.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 52570721 6534270 H3S41.c0 H3S41.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 46295144 12809728 H3S41.c1 H3S41.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 40513944 18590580 H3S41.c2 H3S41.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 34968680 24135301 H3S41.c3 H3S41.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 30496667 28606148 H3S41.c4 H3S41.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 26219060 32880808 H3S41.c5 H3S41.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S42

namespace OMA.FourthBoundary.H3S43
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step43 StagePool.fresh43
def c0 := liftCell 67363882 1 (emptyCell _ _) H3S42.c0
def c1 := liftCell 59105051 8258771 H3S42.c0 H3S42.c1
def c2 := liftCell 52570721 14792982 H3S42.c1 H3S42.c2
def c3 := liftCell 46295144 21068211 H3S42.c2 H3S42.c3
def c4 := liftCell 40513944 26848868 H3S42.c3 H3S42.c4
def c5 := liftCell 34968680 32392966 H3S42.c4 H3S42.c5
def c6 := liftCell 30496667 36862032 H3S42.c5 H3S42.c6
end OMA.FourthBoundary.H3S43

namespace OMA.FourthBoundary.H3S44
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step44 StagePool.fresh44
def c0 := liftCell 77667938 1 (emptyCell _ _) H3S43.c0
def c1 := liftCell 67363882 10303996 H3S43.c0 H3S43.c1
def c2 := liftCell 59105051 18562708 H3S43.c1 H3S43.c2
def c3 := liftCell 52570721 25096690 H3S43.c2 H3S43.c3
def c4 := liftCell 46295144 31371724 H3S43.c3 H3S43.c4
def c5 := liftCell 40513944 37151758 H3S43.c4 H3S43.c5
def c6 := liftCell 34968680 42694075 H3S43.c5 H3S43.c6
end OMA.FourthBoundary.H3S44

namespace OMA.FourthBoundary.H3S45
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step45 StagePool.fresh45
def c0 := liftCell 88731429 1 (emptyCell _ _) H3S44.c0
def c1 := liftCell 77667938 11063431 H3S44.c0 H3S44.c1
def c2 := liftCell 67363882 21367368 H3S44.c1 H3S44.c2
def c3 := liftCell 59105051 29625851 H3S44.c2 H3S44.c3
def c4 := liftCell 52570721 36159638 H3S44.c3 H3S44.c4
def c5 := liftCell 46295144 42434049 H3S44.c4 H3S44.c5
def c6 := liftCell 40513944 48212302 H3S44.c5 H3S44.c6
end OMA.FourthBoundary.H3S45

namespace OMA.FourthBoundary.H3S46
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step46 StagePool.fresh46
private def r0 := liftCell 100190006 1 (emptyCell _ _) H3S45.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 88731429 11458517 H3S45.c0 H3S45.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 77667938 22521889 H3S45.c1 H3S45.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 67363882 32825597 H3S45.c2 H3S45.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 59105051 41083885 H3S45.c3 H3S45.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 52570721 47617049 H3S45.c4 H3S45.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 46295144 53889679 H3S45.c5 H3S45.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S46

namespace OMA.FourthBoundary.H3S47
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step47 StagePool.fresh47
def c0 := liftCell 112470404 1 (emptyCell _ _) H3S46.c0
def c1 := liftCell 100190006 12280338 H3S46.c0 H3S46.c1
def c2 := liftCell 88731429 23738796 H3S46.c1 H3S46.c2
def c3 := liftCell 77667938 34801939 H3S46.c2 H3S46.c3
def c4 := liftCell 67363882 45105452 H3S46.c3 H3S46.c4
def c5 := liftCell 59105051 53363117 H3S46.c4 H3S46.c5
def c6 := liftCell 52570721 59894500 H3S46.c5 H3S46.c6
end OMA.FourthBoundary.H3S47

namespace OMA.FourthBoundary.H3S48
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step48 StagePool.fresh48
private def r0 := liftCell 126065440 1 (emptyCell _ _) H3S47.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 112470404 13594976 H3S47.c0 H3S47.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 100190006 25875255 H3S47.c1 H3S47.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 88731429 37333484 H3S47.c2 H3S47.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 77667938 48396432 H3S47.c3 H3S47.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 67363882 58699322 H3S47.c4 H3S47.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 59105051 66955206 H3S47.c5 H3S47.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S48

namespace OMA.FourthBoundary.H3S49
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step49 StagePool.fresh49
def c0 := liftCell 140121284 1 (emptyCell _ _) H3S48.c0
def c1 := liftCell 126065440 14055784 H3S48.c0 H3S48.c1
def c2 := liftCell 112470404 27650701 H3S48.c1 H3S48.c2
def c3 := liftCell 100190006 39930751 H3S48.c2 H3S48.c3
def c4 := liftCell 88731429 51388785 H3S48.c3 H3S48.c4
def c5 := liftCell 77667938 62451110 H3S48.c4 H3S48.c5
def c6 := liftCell 67363882 72752219 H3S48.c5 H3S48.c6
end OMA.FourthBoundary.H3S49

namespace OMA.FourthBoundary.H3S50
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step50 StagePool.fresh50
private def r0 := liftCell 156659309 1 (emptyCell _ _) H3S49.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 140121284 16537965 H3S49.c0 H3S49.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 126065440 30593690 H3S49.c1 H3S49.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 112470404 44188378 H3S49.c2 H3S49.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 100190006 56468233 H3S49.c3 H3S49.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 88731429 67925644 H3S49.c4 H3S49.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 77667938 78986188 H3S49.c5 H3S49.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S50

namespace OMA.FourthBoundary.H3S51
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step51 StagePool.fresh51
def c0 := liftCell 174836269 1 (emptyCell _ _) H3S50.c0
def c1 := liftCell 156659309 18176900 H3S50.c0 H3S50.c1
def c2 := liftCell 140121284 34714806 H3S50.c1 H3S50.c2
def c3 := liftCell 126065440 48770302 H3S50.c2 H3S50.c3
def c4 := liftCell 112470404 62364795 H3S50.c3 H3S50.c4
def c5 := liftCell 100190006 74644027 H3S50.c4 H3S50.c5
def c6 := liftCell 88731429 86099657 H3S50.c5 H3S50.c6
end OMA.FourthBoundary.H3S51

namespace OMA.FourthBoundary.H3S52
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step52 StagePool.fresh52
private def r0 := liftCell 194771063 1 (emptyCell _ _) H3S51.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 174836269 19934734 H3S51.c0 H3S51.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 156659309 38111575 H3S51.c1 H3S51.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 140121284 54649252 H3S51.c2 H3S51.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 126065440 68704553 H3S51.c3 H3S51.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 112470404 82298423 H3S51.c4 H3S51.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 100190006 94575874 H3S51.c5 H3S51.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S52

namespace OMA.FourthBoundary.H3S53
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step53 StagePool.fresh53
def c0 := liftCell 216588206 1 (emptyCell _ _) H3S52.c0
def c1 := liftCell 194771063 21817083 H3S52.c0 H3S52.c1
def c2 := liftCell 174836269 41751758 H3S52.c1 H3S52.c2
def c3 := liftCell 156659309 59928370 H3S52.c2 H3S52.c3
def c4 := liftCell 140121284 76465852 H3S52.c3 H3S52.c4
def c5 := liftCell 126065440 90520530 H3S52.c4 H3S52.c5
def c6 := liftCell 112470404 104112619 H3S52.c5 H3S52.c6
end OMA.FourthBoundary.H3S53

namespace OMA.FourthBoundary.H3S54
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step54 StagePool.fresh54
private def r0 := liftCell 239061458 1 (emptyCell _ _) H3S53.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 216588206 22473192 H3S53.c0 H3S53.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 194771063 44290216 H3S53.c1 H3S53.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 174836269 64224662 H3S53.c2 H3S53.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 156659309 82401079 H3S53.c3 H3S53.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 140121284 98937938 H3S53.c4 H3S53.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 126065440 112990835 H3S53.c5 H3S53.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S54

namespace OMA.FourthBoundary.H3S55
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step55 StagePool.fresh55
def c0 := liftCell 263592039 1 (emptyCell _ _) H3S54.c0
def c1 := liftCell 239061458 24530521 H3S54.c0 H3S54.c1
def c2 := liftCell 216588206 47003654 H3S54.c1 H3S54.c2
def c3 := liftCell 194771063 68820449 H3S54.c2 H3S54.c3
def c4 := liftCell 174836269 88754700 H3S54.c3 H3S54.c4
def c5 := liftCell 156659309 106930494 H3S54.c4 H3S54.c5
def c6 := liftCell 140121284 123465572 H3S54.c5 H3S54.c6
end OMA.FourthBoundary.H3S55

namespace OMA.FourthBoundary.H3S56
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step56 StagePool.fresh56
private def r0 := liftCell 289570537 1 (emptyCell _ _) H3S55.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 263592039 25978438 H3S55.c0 H3S55.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 239061458 50508900 H3S55.c1 H3S55.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 216588206 72981804 H3S55.c2 H3S55.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 194771063 94798404 H3S55.c3 H3S55.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 174836269 114732032 H3S55.c4 H3S55.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 156659309 132906045 H3S55.c5 H3S55.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S56

namespace OMA.FourthBoundary.H3S57
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step57 StagePool.fresh57
def c0 := liftCell 316296570 1 (emptyCell _ _) H3S56.c0
def c1 := liftCell 289570537 26725973 H3S56.c0 H3S56.c1
def c2 := liftCell 263592039 52704352 H3S56.c1 H3S56.c2
def c3 := liftCell 239061458 77234585 H3S56.c2 H3S56.c3
def c4 := liftCell 216588206 99707294 H3S56.c3 H3S56.c4
def c5 := liftCell 194771063 121523271 H3S56.c4 H3S56.c5
def c6 := liftCell 174836269 141455118 H3S56.c5 H3S56.c6
end OMA.FourthBoundary.H3S57

namespace OMA.FourthBoundary.H3S58
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step58 StagePool.fresh58
private def r0 := liftCell 347005115 1 (emptyCell _ _) H3S57.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 316296570 30708485 H3S57.c0 H3S57.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 289570537 57434399 H3S57.c1 H3S57.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 263592039 83412549 H3S57.c2 H3S57.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 239061458 107942587 H3S57.c3 H3S57.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 216588206 130414673 H3S57.c4 H3S57.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 194771063 152228869 H3S57.c5 H3S57.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S58

namespace OMA.FourthBoundary.H3S59
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step59 StagePool.fresh59
def c0 := liftCell 384017090 1 (emptyCell _ _) H3S58.c0
def c1 := liftCell 347005115 37011915 H3S58.c0 H3S58.c1
def c2 := liftCell 316296570 67720341 H3S58.c1 H3S58.c2
def c3 := liftCell 289570537 94446026 H3S58.c2 H3S58.c3
def c4 := liftCell 263592039 120423981 H3S58.c3 H3S58.c4
def c5 := liftCell 239061458 144953396 H3S58.c4 H3S58.c5
def c6 := liftCell 216588206 167423701 H3S58.c5 H3S58.c6
end OMA.FourthBoundary.H3S59

namespace OMA.FourthBoundary.H3S60
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step60 StagePool.fresh60
private def r0 := liftCell 422996056 1 (emptyCell _ _) H3S59.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 384017090 38978906 H3S59.c0 H3S59.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 347005115 75990762 H3S59.c1 H3S59.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 316296570 106698959 H3S59.c2 H3S59.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 289570537 133424449 H3S59.c3 H3S59.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 263592039 159401781 H3S59.c4 H3S59.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 239061458 183929415 H3S59.c5 H3S59.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S60

namespace OMA.FourthBoundary.H3S61
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step61 StagePool.fresh61
def c0 := liftCell 462987410 1 (emptyCell _ _) H3S60.c0
def c1 := liftCell 422996056 39991294 H3S60.c0 H3S60.c1
def c2 := liftCell 384017090 78970141 H3S60.c1 H3S60.c2
def c3 := liftCell 347005115 115981768 H3S60.c2 H3S60.c3
def c4 := liftCell 316296570 146689770 H3S60.c3 H3S60.c4
def c5 := liftCell 289570537 173414637 H3S60.c4 H3S60.c5
def c6 := liftCell 263592039 199390188 H3S60.c5 H3S60.c6
end OMA.FourthBoundary.H3S61

namespace OMA.FourthBoundary.H3S62
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step62 StagePool.fresh62
private def r0 := liftCell 505062573 1 (emptyCell _ _) H3S61.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 462987410 42075103 H3S61.c0 H3S61.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 422996056 82066338 H3S61.c1 H3S61.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 384017090 121044956 H3S61.c2 H3S61.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 347005115 158056388 H3S61.c3 H3S61.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 316296570 188763767 H3S61.c4 H3S61.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 289570537 215486853 H3S61.c5 H3S61.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S62

namespace OMA.FourthBoundary.H3S63
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step63 StagePool.fresh63
def c0 := liftCell 555077626 1 (emptyCell _ _) H3S62.c0
def c1 := liftCell 505062573 50014993 H3S62.c0 H3S62.c1
def c2 := liftCell 462987410 92090037 H3S62.c1 H3S62.c2
def c3 := liftCell 422996056 132081043 H3S62.c2 H3S62.c3
def c4 := liftCell 384017090 171059466 H3S62.c3 H3S62.c4
def c5 := liftCell 347005115 208070275 H3S62.c4 H3S62.c5
def c6 := liftCell 316296570 238775873 H3S62.c5 H3S62.c6
end OMA.FourthBoundary.H3S63

namespace OMA.FourthBoundary.H3S64
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step64 StagePool.fresh64
private def r0 := liftCell 608818950 1 (emptyCell _ _) H3S63.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 555077626 53741264 H3S63.c0 H3S63.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 505062573 103756198 H3S63.c1 H3S63.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 462987410 145831013 H3S63.c2 H3S63.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 422996056 185821824 H3S63.c3 H3S63.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 384017090 224799624 H3S63.c4 H3S63.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 347005115 261808652 H3S63.c5 H3S63.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S64

namespace OMA.FourthBoundary.H3S65
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step65 StagePool.fresh65
def c0 := liftCell 669228647 1 (emptyCell _ _) H3S64.c0
def c1 := liftCell 608818950 60409637 H3S64.c0 H3S64.c1
def c2 := liftCell 555077626 114150842 H3S64.c1 H3S64.c2
def c3 := liftCell 505062573 164165547 H3S64.c2 H3S64.c3
def c4 := liftCell 462987410 206240167 H3S64.c3 H3S64.c4
def c5 := liftCell 422996056 246230355 H3S64.c4 H3S64.c5
def c6 := liftCell 384017090 285206374 H3S64.c5 H3S64.c6
end OMA.FourthBoundary.H3S65

namespace OMA.FourthBoundary.H3S66
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step66 StagePool.fresh66
private def r0 := liftCell 731043162 1 (emptyCell _ _) H3S65.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 669228647 61814455 H3S65.c0 H3S65.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 608818950 122224033 H3S65.c1 H3S65.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 555077626 175965009 H3S65.c2 H3S65.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 505062573 225979519 H3S65.c3 H3S65.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 462987410 268053516 H3S65.c4 H3S65.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 422996056 308041923 H3S65.c5 H3S65.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S66

namespace OMA.FourthBoundary.H3S67
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step67 StagePool.fresh67
def c0 := liftCell 795740674 1 (emptyCell _ _) H3S66.c0
def c1 := liftCell 731043162 64697452 H3S66.c0 H3S66.c1
def c2 := liftCell 669228647 126511848 H3S66.c1 H3S66.c2
def c3 := liftCell 608818950 186921197 H3S66.c2 H3S66.c3
def c4 := liftCell 555077626 240661978 H3S66.c3 H3S66.c4
def c5 := liftCell 505062573 290675865 H3S66.c4 H3S66.c5
def c6 := liftCell 462987410 332748081 H3S66.c5 H3S66.c6
end OMA.FourthBoundary.H3S67

namespace OMA.FourthBoundary.H3S68
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step68 StagePool.fresh68
private def r0 := liftCell 864950308 1 (emptyCell _ _) H3S67.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 795740674 69209574 H3S67.c0 H3S67.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 731043162 133906967 H3S67.c1 H3S67.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 669228647 195721134 H3S67.c2 H3S67.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 608818950 256130288 H3S67.c3 H3S67.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 555077626 309870446 H3S67.c4 H3S67.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 505062573 359882552 H3S67.c5 H3S67.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S68

namespace OMA.FourthBoundary.H3S69
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step69 StagePool.fresh69
private def r0 := liftCell 940538336 1 (emptyCell _ _) H3S68.c0
private def v0 := eval% r0.row.bits
def c0 := freezeCell r0 v0 (by decide +kernel)
private def r1 := liftCell 864950308 75587968 H3S68.c0 H3S68.c1
private def v1 := eval% r1.row.bits
def c1 := freezeCell r1 v1 (by decide +kernel)
private def r2 := liftCell 795740674 144797483 H3S68.c1 H3S68.c2
private def v2 := eval% r2.row.bits
def c2 := freezeCell r2 v2 (by decide +kernel)
private def r3 := liftCell 731043162 209494647 H3S68.c2 H3S68.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 669228647 271308619 H3S68.c3 H3S68.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 608818950 331717150 H3S68.c4 H3S68.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 555077626 385455527 H3S68.c5 H3S68.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S69

namespace OMA.FourthBoundary.H3S70
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.step70 StagePool.fresh70
private def r4 := liftCell 731043162 295463841 H3S69.c3 H3S69.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 669228647 357277190 H3S69.c4 H3S69.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 608818950 417683940 H3S69.c5 H3S69.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3S70

namespace OMA.FourthBoundary.H3CoreRestr70
abbrev packed4 := H3S70.c4.row
abbrev good4 := H3S70.c4.good
abbrev packed5 := H3S70.c5.row
abbrev good5 := H3S70.c5.good
abbrev packed6 := H3S70.c6.row
abbrev good6 := H3S70.c6.good
end OMA.FourthBoundary.H3CoreRestr70

namespace OMA.FourthBoundary.CompactWindows

def splitBits (r : Row) (width first count : ℕ) : Array ℕ :=
  (Array.range count).map fun j => cut (r.bits >>> ((first+j)*width)) width

def testSlices (r : Row) (width first : ℕ) (vs : Array ℕ) : Bool :=
  (List.range vs.size).all fun j => decide ((vs[j]?.getD 0)=cut (r.bits >>> ((first+j)*width)) width)

def certifiedSlices {P k} (r : Row) (good : Good P k r) (width first : ℕ) (vs : Array ℕ)
    (checked : testSlices r width first vs=true) : Array (CertifiedRow P k) :=
  Array.ofFn fun (i:Fin vs.size) => makeSlice r good ((first+i.val)*width) width (vs[i.val]?.getD 0)
    (of_decide_eq_true (List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt)))

end OMA.FourthBoundary.CompactWindows

namespace OMA.FourthBoundary.H3TileR69T4
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CoreRestr70.packed4
private abbrev ok := H3CoreRestr70.good4
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 8)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
private def v64 := eval% (splitBits source 4194304 64 7)
private def p64 := certifiedSlices source ok 4194304 64 v64 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56 ++ p64
end OMA.FourthBoundary.H3TileR69T4

namespace OMA.FourthBoundary.H3TileR69T5
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CoreRestr70.packed5
private abbrev ok := H3CoreRestr70.good5
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 8)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
private def v64 := eval% (splitBits source 4194304 64 8)
private def p64 := certifiedSlices source ok 4194304 64 v64 (by decide +kernel)
private def v72 := eval% (splitBits source 4194304 72 8)
private def p72 := certifiedSlices source ok 4194304 72 v72 (by decide +kernel)
private def v80 := eval% (splitBits source 4194304 80 6)
private def p80 := certifiedSlices source ok 4194304 80 v80 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56 ++ p64 ++ p72 ++ p80
end OMA.FourthBoundary.H3TileR69T5

namespace OMA.FourthBoundary.H3TileR69T6
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CoreRestr70.packed6
private abbrev ok := H3CoreRestr70.good6
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 8)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
private def v64 := eval% (splitBits source 4194304 64 8)
private def p64 := certifiedSlices source ok 4194304 64 v64 (by decide +kernel)
private def v72 := eval% (splitBits source 4194304 72 8)
private def p72 := certifiedSlices source ok 4194304 72 v72 (by decide +kernel)
private def v80 := eval% (splitBits source 4194304 80 8)
private def p80 := certifiedSlices source ok 4194304 80 v80 (by decide +kernel)
private def v88 := eval% (splitBits source 4194304 88 8)
private def p88 := certifiedSlices source ok 4194304 88 v88 (by decide +kernel)
private def v96 := eval% (splitBits source 4194304 96 4)
private def p96 := certifiedSlices source ok 4194304 96 v96 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56 ++ p64 ++ p72 ++ p80 ++ p88 ++ p96
end OMA.FourthBoundary.H3TileR69T6

namespace OMA.FourthBoundary.H3TilesR69
abbrev tiles4 := H3TileR69T4.tiles
abbrev tiles5 := H3TileR69T5.tiles
abbrev tiles6 := H3TileR69T6.tiles
end OMA.FourthBoundary.H3TilesR69

namespace OMA.FourthBoundary.H3R69
open OMA.FourthBoundary.CompactWindows
abbrev reserve := ReservedHigh69.reserve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def keys : Array ℕ := eval% (expandKeys #[1,2,4,3,5,7,9,6,8,11,13,15,10,22,25,12,16,30,20,17,24,23,61,14,68,193,37,31,42,67,34,32,107,28,64,319,29,179,49,35,186,225,1018,98,41,125,444,248,778,2046,27,43,38,80,368,46,1024,6088,53,45,39,504,7168,8192,56,124,1794,6144,24696,8061,57351] #[0x4010101010102010102020401010101010201010203010102030701010101010201010203010102030901010203090c,0x6020101020101010101040101010101020101020501010101010201010101020201010203010d020101020101010101,0x10101010201010203010102030c03020101030201010201010101010502010102010101010104010101010102010102,0x40101010101050201010201010101010401010101010201010206020101020101010101040101010101020101020501,0x10504040102010d06010302010102010101010105020101020101010101040101010101020101020a03020101030201,0x10101020101020602010102010101010104010101010102010101010501010101010201010203010102031b01070302,0x10802010102010202040101010101020101020a03020101030201010201010101010103020101020101010101040101,0x6030102011107040102060203010101020401010101010202021c100302010502010102010101020b02080201010204,0x101040102020201010206020101020101010501010101010202020501010101010201010203010102031e13121d0e01,0x40102010402021f16050115020204020205020101020101010501020101020202140802010401020602010102010101,0x1020302020301010203242315220a0501020c0b020e0105010421080b02010120110503050a08090103020703010202,0x21705160601010507020302030314020304040407010401020204010201010201010206020101020401030102020207,0x20d0302020402010304010501020301060204042b0d2a29280127090202260209062501020701030205010202020101,0x10203010603323130082f0f0b0e0201042e0317082d030102010502032c0218020808030f1802030402040102010402,0x373607350b0a051a34061019120b04040301330106060206030102020401020303060202020102050101010101020305,0x742410f0c1305040704403f3e1a3d0e0203193c09043b01020501080a0705040302060102010401040301043a393804,0x474645444301])
def eligible : ℕ := 964902017423320794332076272681499482831093400280662907340652603309254761399622257826501868253112600482506166224759314874295769907677971124373947428794658707800510108620504709796302618492250258163663456104981490777944154261917615546983808741119361024
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem bound : eligible=primeBits ((available reserve).drop 70) := by decide +kernel
def card (j:ℕ) := 70-j/256
def core (j : ℕ) : Row := match j/256 with
  | 4 => getSlice H3TilesR69.tiles4 (j%256)
  | 5 => getSlice H3TilesR69.tiles5 (j%256)
  | 6 => getSlice H3TilesR69.tiles6 (j%256)
  | _ => zeroRow
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem good (j:ℕ) : Good (earlyPool reserve 70).toFinset (card j) (core j) := by
  by_cases h4 : j/256=4
  · simpa only [core,card,h4] using (getSlice_good H3TilesR69.tiles4 (j%256))
  by_cases h5 : j/256=5
  · simpa only [core,card,h5] using (getSlice_good H3TilesR69.tiles5 (j%256))
  by_cases h6 : j/256=6
  · simpa only [core,card,h6] using (getSlice_good H3TilesR69.tiles6 (j%256))
  intro i h
  unfold core at h
  split at h <;> simp_all [zeroRow]
def auth (xs:List ShortRec) := xs.all (shortCheck eligible card 69)
abbrev run (o width:ℕ) := shortRun core o width
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound (o width:ℕ) (xs:List ShortRec) (ok:auth xs=true) (i:ℕ) (hit:(run o width xs).testBit i=true) : AvoidRep reserve 69 (o+i) :=
  shortAvoid_sound reserve eligible bound core card good o width xs ok i hit
end OMA.FourthBoundary.H3R69

namespace OMA.FourthBoundary.PKVerified69Part0
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1364353303 4194304 4194304 256 true (chooseRows H3R69.keys 0 0x198579300865b88010b19a082ebe48c40018b959b17a60114dd2268816b0ed7fe8e1012004bf204087d00aa7a27ff7ffe00c0b4ae0010040c7b069fffdffb7fffffff007087f7fff8cbff7fffffffffffc2fffffffffffffff7fffffffffffffff))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1364353303 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1364353303) H3R69.auth run (H3R69.sound 1364353303 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1364353303≤q) (high:q<1368547607) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part0

namespace OMA.FourthBoundary.PKVerified69Part1
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1368547607 4194304 4194304 256 true (chooseRows H3R69.keys 0 0x80200c0331000001014001342100304347c4c3c8060004015c0205c14f362008400480151215d5a015cd719ecca7a0004015a8528334fcf086edfdefafffcffff00620023fbf88fffffffffffffffc2efbfffffffffffdfdffffefffffffff))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1368547607 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1368547607) H3R69.auth run (H3R69.sound 1368547607 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1368547607≤q) (high:q<1372741911) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part1

namespace OMA.FourthBoundary.PKVerified69Part2
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1372741911 4194304 4194304 256 true (chooseRows H3R69.keys 0 0x220082a040486051620081015036100309100100c74008008008000040004d72000220c8304020110800265d0c9a5d37c0482026a40010a074901046f369ed36cf93f012031ba9fcf03ffffdf7befffffd6feffffffffffffd7dfffeefffffffff))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1372741911 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1372741911) H3R69.auth run (H3R69.sound 1372741911 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1372741911≤q) (high:q<1376936215) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part2

namespace OMA.FourthBoundary.PKVerified69Part3
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1376936215 4194304 4194304 256 true (chooseRows H3R69.keys 0 0x8403c0c52412010607200025000800840d1045440004100408000492117200000200403400911901661d15ba4d220000829490201031b6820a06d148bd34869b324280a12aac212df769bdaed1a5fc66a7edbefffffffd7dffffefffffffff))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1376936215 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1376936215) H3R69.auth run (H3R69.sound 1376936215 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1376936215≤q) (high:q<1381130519) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part3

namespace OMA.FourthBoundary.PKVerified69Part4
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1381130519 4194304 4194304 256 true (chooseRows H3R69.keys 0 0x208000200520000000158212f4000040100508cf4000820a00941040841df2000080003b34080a1108569d24ba4d220019008080080408b4803486d34865348691000404a329a608a9db6b75a691ae561da729e5fe9bceb57ddeff6fffffffff))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1381130519 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1381130519) H3R69.auth run (H3R69.sound 1381130519 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1381130519≤q) (high:q<1385324823) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part4

namespace OMA.FourthBoundary.PKVerified69Part5
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1385324823 4194304 4194304 256 true (chooseRows H3R69.keys 0 0x45a0000030520208400e2000030846082124128cf4090281a009944e8805df200140802047400027905969d19ba4d2210b822948000180ab482128ed148ed348691000a1db169a40be9da691da691a442dda769e4769a5e9175faebcd3aff5fbd))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1385324823 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1385324823) H3R69.auth run (H3R69.sound 1385324823 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1385324823≤q) (high:q<1389519127) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part5

namespace OMA.FourthBoundary.PKVerified69Part6
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1389519127 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x360848910600240142405a00082210069167a080801d140404ee4426d901000008103a201c1c90134e8add26910094084a4082024cda479b4569a4369a03488413065294d22cb4e9348ed348d220eed3b4d23b4d234c22ed34c6910d6b9))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1389519127 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1389519127) H3R69.auth run (H3R69.sound 1389519127 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1389519127≤q) (high:q<1393713431) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part6

namespace OMA.FourthBoundary.PKVerified69Part7
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1393713431 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x1400200000000100000000002080002705020010020002990a004902c80a02808480020a825d26910605084a4022225002409b4769a4669a434882a1241394d225b4ed348ed348d2206ed3b4d23b4d234820ed3486911d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1393713431 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1393713431) H3R69.auth run (H3R69.sound 1393713431 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1393713431≤q) (high:q<1397907735) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part7

namespace OMA.FourthBoundary.PKVerified69Part8
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1397907735 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x800000000000000000200000000000400000002010080020000100004000089020045201103000358454010045a40084369a4729a43488000060094d21974ed348ed348d2216ed3b4d23b4d234820ed3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1397907735 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1397907735) H3R69.auth run (H3R69.sound 1397907735 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def batches := [b0,b1,b2,b3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1397907735≤q) (high:q<1402102039) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part8

namespace OMA.FourthBoundary.PKVerified69Part9
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1402102039 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x400004010000804400000000000200000001900080464924261a434884a52a1034d20474ad348ed348d2200ed1b4d23b4d234820ed3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1402102039 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1402102039) H3R69.auth run (H3R69.sound 1402102039 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def batches := [b0,b1,b2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1402102039≤q) (high:q<1406296343) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part9

namespace OMA.FourthBoundary.PKVerified69Part10
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1406296343 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x40000200000000000000000000000000000000110000200020240080400800d1044214d21854ed348ed348d2206ed1b4d23b4d234820ed3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1406296343 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1406296343) H3R69.auth run (H3R69.sound 1406296343 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def batches := [b0,b1,b2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1406296343≤q) (high:q<1410490647) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part10

namespace OMA.FourthBoundary.PKVerified69Part11
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1410490647 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x800000000000000000000000000000090010800000001400000040110520024652480d348d220c49294d23b4d234820ed3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1410490647 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1410490647) H3R69.auth run (H3R69.sound 1410490647 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def batches := [b0,b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1410490647≤q) (high:q<1414684951) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part11

namespace OMA.FourthBoundary.PKVerified69Part12
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1414684951 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x80000000400000008010100804a134825148d22006d0b4d23b4d234820ed3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1414684951 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1414684951) H3R69.auth run (H3R69.sound 1414684951 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def batches := [b0,b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1414684951≤q) (high:q<1418879255) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part12

namespace OMA.FourthBoundary.PKVerified69Part13
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1418879255 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x4c000040100821148d2206201b4c2194d234820ed3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1418879255 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1418879255) H3R69.auth run (H3R69.sound 1418879255 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def batches := [b0,b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1418879255≤q) (high:q<1423073559) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part13

namespace OMA.FourthBoundary.PKVerified69Part14
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1423073559 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x4001400010852210812b4d23b4d234800ed3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1423073559 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1423073559) H3R69.auth run (H3R69.sound 1423073559 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def batches := [b0,b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1423073559≤q) (high:q<1427267863) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part14

namespace OMA.FourthBoundary.PKVerified69Part15
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1427267863 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x1489220249014d23b4d234820ed3486910d001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1427267863 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1427267863) H3R69.auth run (H3R69.sound 1427267863 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def batches := [b0,b1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1427267863≤q) (high:q<1431462167) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part15

namespace OMA.FourthBoundary.PKVerified69Part16
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1431462167 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x1000220800014d2094d2348202d3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1431462167 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1431462167) H3R69.auth run (H3R69.sound 1431462167 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def batches := [b0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1431462167≤q) (high:q<1435656471) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part16

namespace OMA.FourthBoundary.PKVerified69Part17
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1435656471 4194304 4194304 256 true (chooseRows H3R69.keys 10 0x200000018a6904a691a410769a43488691))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1435656471 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1435656471) H3R69.auth run (H3R69.sound 1435656471 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def batches := [b0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1435656471≤q) (high:q<1439850775) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part17

namespace OMA.FourthBoundary.PKVerified69Part18
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1439850775 4194304 4194304 256 true (chooseRows H3R69.keys 5 0x90d2394d2348206d3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1439850775 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1439850775) H3R69.auth run (H3R69.sound 1439850775 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def batches := [b0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1439850775≤q) (high:q<1444045079) : AvoidRep H3R69.reserve 69 q := finish_words (width:=4194304) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part18

namespace OMA.FourthBoundary.PKVerified69Part19
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows (available H3R69.reserve) 70 69 1444045079 962224 4194304 256 true (chooseRows H3R69.keys 5 0x40002452348202d3486910d221))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3R69.run 1444045079 962224
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(AvoidRep H3R69.reserve 69)) (o:=1444045079) H3R69.auth run (H3R69.sound 1444045079 962224) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def batches := [b0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1444045079≤q) (high:q<1445007303) : AvoidRep H3R69.reserve 69 q := finish_words (width:=962224) batches (by decide +kernel) q low high
end OMA.FourthBoundary.PKVerified69Part19

namespace OMA.FourthBoundary.PKComplete69
open OMA.FourthBoundary
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem seed : ReservedHigh69.Seed := by
  intro q lo hi
  by_cases h0:q<1368547607
  · exact PKVerified69Part0.actual q (by omega) h0
  by_cases h1:q<1372741911
  · exact PKVerified69Part1.actual q (by omega) h1
  by_cases h2:q<1376936215
  · exact PKVerified69Part2.actual q (by omega) h2
  by_cases h3:q<1381130519
  · exact PKVerified69Part3.actual q (by omega) h3
  by_cases h4:q<1385324823
  · exact PKVerified69Part4.actual q (by omega) h4
  by_cases h5:q<1389519127
  · exact PKVerified69Part5.actual q (by omega) h5
  by_cases h6:q<1393713431
  · exact PKVerified69Part6.actual q (by omega) h6
  by_cases h7:q<1397907735
  · exact PKVerified69Part7.actual q (by omega) h7
  by_cases h8:q<1402102039
  · exact PKVerified69Part8.actual q (by omega) h8
  by_cases h9:q<1406296343
  · exact PKVerified69Part9.actual q (by omega) h9
  by_cases h10:q<1410490647
  · exact PKVerified69Part10.actual q (by omega) h10
  by_cases h11:q<1414684951
  · exact PKVerified69Part11.actual q (by omega) h11
  by_cases h12:q<1418879255
  · exact PKVerified69Part12.actual q (by omega) h12
  by_cases h13:q<1423073559
  · exact PKVerified69Part13.actual q (by omega) h13
  by_cases h14:q<1427267863
  · exact PKVerified69Part14.actual q (by omega) h14
  by_cases h15:q<1431462167
  · exact PKVerified69Part15.actual q (by omega) h15
  by_cases h16:q<1435656471
  · exact PKVerified69Part16.actual q (by omega) h16
  by_cases h17:q<1439850775
  · exact PKVerified69Part17.actual q (by omega) h17
  by_cases h18:q<1444045079
  · exact PKVerified69Part18.actual q (by omega) h18
  exact PKVerified69Part19.actual q (by omega) (by omega)
end OMA.FourthBoundary.PKComplete69

namespace OMA.FourthBoundary.H3Plain70
open OMA.FourthBoundary.CompactWindows
private abbrev liftCell {k:ℕ} := stepCell (k:=k) StagePool.plain70 StagePool.plainFresh
private def r3 := liftCell 731043172 209494985 H3S69.c2 H3S69.c3
private def v3 := eval% r3.row.bits
def c3 := freezeCell r3 v3 (by decide +kernel)
private def r4 := liftCell 669228657 271309152 H3S69.c3 H3S69.c4
private def v4 := eval% r4.row.bits
def c4 := freezeCell r4 v4 (by decide +kernel)
private def r5 := liftCell 608818960 331718306 H3S69.c4 H3S69.c5
private def v5 := eval% r5.row.bits
def c5 := freezeCell r5 v5 (by decide +kernel)
private def r6 := liftCell 555077636 385458464 H3S69.c5 H3S69.c6
private def v6 := eval% r6.row.bits
def c6 := freezeCell r6 v6 (by decide +kernel)
end OMA.FourthBoundary.H3Plain70

namespace OMA.FourthBoundary.H3CorePlain70
abbrev packed3 := H3Plain70.c3.row
abbrev good3 := H3Plain70.c3.good
abbrev packed4 := H3Plain70.c4.row
abbrev good4 := H3Plain70.c4.good
abbrev packed5 := H3Plain70.c5.row
abbrev good5 := H3Plain70.c5.good
abbrev packed6 := H3Plain70.c6.row
abbrev good6 := H3Plain70.c6.good
end OMA.FourthBoundary.H3CorePlain70

namespace OMA.FourthBoundary.H3TileP71T3
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CorePlain70.packed3
private abbrev ok := H3CorePlain70.good3
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 2)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48
end OMA.FourthBoundary.H3TileP71T3

namespace OMA.FourthBoundary.H3TileP71T4
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CorePlain70.packed4
private abbrev ok := H3CorePlain70.good4
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 8)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
private def v64 := eval% (splitBits source 4194304 64 1)
private def p64 := certifiedSlices source ok 4194304 64 v64 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56 ++ p64
end OMA.FourthBoundary.H3TileP71T4

namespace OMA.FourthBoundary.H3TileP71T5
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CorePlain70.packed5
private abbrev ok := H3CorePlain70.good5
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 8)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
private def v64 := eval% (splitBits source 4194304 64 8)
private def p64 := certifiedSlices source ok 4194304 64 v64 (by decide +kernel)
private def v72 := eval% (splitBits source 4194304 72 8)
private def p72 := certifiedSlices source ok 4194304 72 v72 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56 ++ p64 ++ p72
end OMA.FourthBoundary.H3TileP71T5

namespace OMA.FourthBoundary.H3TileP71T6
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CorePlain70.packed6
private abbrev ok := H3CorePlain70.good6
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 8)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
private def v64 := eval% (splitBits source 4194304 64 8)
private def p64 := certifiedSlices source ok 4194304 64 v64 (by decide +kernel)
private def v72 := eval% (splitBits source 4194304 72 8)
private def p72 := certifiedSlices source ok 4194304 72 v72 (by decide +kernel)
private def v80 := eval% (splitBits source 4194304 80 8)
private def p80 := certifiedSlices source ok 4194304 80 v80 (by decide +kernel)
private def v88 := eval% (splitBits source 4194304 88 4)
private def p88 := certifiedSlices source ok 4194304 88 v88 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56 ++ p64 ++ p72 ++ p80 ++ p88
end OMA.FourthBoundary.H3TileP71T6

namespace OMA.FourthBoundary.H3TilesP71
abbrev tiles3 := H3TileP71T3.tiles
abbrev tiles4 := H3TileP71T4.tiles
abbrev tiles5 := H3TileP71T5.tiles
abbrev tiles6 := H3TileP71T6.tiles
end OMA.FourthBoundary.H3TilesP71

namespace OMA.FourthBoundary.H3P71
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def keys : Array ℕ := eval% (expandKeys #[1,2,4,3,8,6,5,7,9,16,12,10,14,11,18,13,26,24,15,17,19,31,20,28,27,23,21,34,35,62,32,50,44,30,25,29,60,96,43,22,37,56,105,94,64,2026,55,38,110,77,123,54,119,453,86,95,183,445,33,449,961,219,39,719,116,678,956,225,3540,42,128,227,93,130,500,49,97,228,1534,53,180,1756,78,8074,173,211,80,195,514,185,265,484,1032,122,3914,199,1783,6154,16314,68,46,202,52,740,187,1788,4024,229,8200,48900,45,36,464,190,772,188,256,1547,1984,2088,122836,61,1466,12280,245784,141,191,523769,79,877,63,1047513,6291438] #[0x10203050101010101010201010203010102030501010203050a0101010101010201010203010102030501010218011e,0x10102030501010203051401010101010101010101010101020101010101010201010203010101010101020101020301,0x10101010101010101020101010101010201010203010101010101020101020301010203050101010101010201010203,0x10207010101010101010101010101010201010101010102010102030101010101010201010203010102030901010101,0x51502010104010101010102010101010101010101010101010401010101010101010101010101020101010101010201,0x20101010101010201010203010101010101020101020301010203050101010101010201010203010102030501010203,0x10101010101010201010101010102010102030101010101010201010203010102030901010101010101010101010101,0x20201010101030101010101010101010101030102010101010101010101020101010101010201010207010101010101,0x102010102070101010101010101010101010102010101010101020101020301010101010102010106010102030e0401,0x1010101020101020e040101010101020101010101010101010201010401010101010101010101010101020101010101,0x52701010a01010302010201010101010c04010101010102020201010101010101010107020101010101010101010401,0x20101010101010201010203010101010101020101020301010203050101010101010201010203010102030501010203,0x10101010101010201010101010102010102030101010101010201010203010102030901010101010101010101010101,0x40102010104010101010201010101010104010101010101010101010102020101010101010201010207010101010101,0x10101010201010207010101010101010101010102020101010101010201040301010101010102010102030101020313,0x1020101020101020101010101010201040c070101010402020102010102010301010101010101010101010101020101,0x20301010101010102010102030101020316030e08010701010104010202070501010101020202010102010202030102,0x10101040101010101010701010102010102030101010101040307010101010102010101010104010101010101020101,0x20201041f040b0405010201020d03010401040201010202070201010201020204010101010401040c01020104010104,0x40101020301010203050101020305321f1602141028010802010c080701010104010101070101020101020106010102,0x10203090101010101020101010101010201010101010102010102030101010101010201040301010203050101010101,0x10102010102010102010401040701010101010201010101020201010101010102010102030101010101040101020301,0x3010101010101020101020301010201010201010203010102030f010101010402010101010101010207010101010102,0x20101020201010102010101010101030101010101010101020101020101010101010201010206010101010201010101,0x104030303290c080704010201020d010101010404020102020107020201020101010103010101010101020101020d01,0x10402060104010102020201010201010201010206010101010101010102030101010102020101010103010101010104,0x10202050404010401020101010201042008030401010a010701040104020807020701020301040a0201030101010101,0x10101010401020101020101010101020101010203010101010101020104030202033321130701010102030f07010103,0x130c0204020208010404030104010102010f010701010201010201020703010101010102010102010101010302020701,0x201010203010102030501010203053622150309010301043509022a0419070903010402030101020101010134050302,0x10102030901010101010101010101010101020101020202010102030101020101020202030101020305010101010101,0x20101020101020101020101020306010101010101010102010102010101010202010102030101010101010201010203,0x102010401010201010202020301010101010102020203010102030e0401040201010301020102010102010103020101,0x20a01010101040102010101010101020101040101010101010101010201010201010203010102070101010101010101,0x30101010102020501010101290401010a0404060201020c030602010201010201010302020201010201040101020202,0x50107010601020301010801030202110401020109020101010101010401020401020209040101020302010101040202,0x4010102030101010101040108010102030104030538370904010215040201080c01040104040101010101021d0a1c01,0x901040102030101020301200a121a020601010701170702010201010206040104010201040101020104010108010102,0x40901030202020101020310040303010102030104030101010101010203030104033a23120d03033902040202140b04,0x2030501010203053d211a073c1c0c030e2b193b180303130702060a020701020204041c110311061b0403100801010e,0x30104100101010101020101010101010201010203050101010102020101020301080501010101010102010102030101,0x10101010207010101010101010203010102030202060101010102010102020201010101010401010601010101030202,0x40102020201010202020104060101010101010101020202010102020201010601010201010202060101120202070103,0x401010101030101080102030202030516081407021a070607010303020202020302030d07010c040102020301010101,0x1030502063e0e170101272414060204020305030202040207030c080705020804040101010606020901010104010201,0x340081b10010102031d0b083f100808011c0a0201060301020709010102010102010101030101010103010106010101,0x60b03080301020401060108060203050303431e064212250203410b111a0407080c01040b0203010501020301080104,0x1010102030101020104020203010101010101020206020d01010101030101060101020b01084511441d0202112c1725,0x305010102030504010328030801020d020503010c020102010102010401010203020302010102010401020702140401,0x102010404060106010801024612081b09020806010203010405120303080201030601010201040c0107010403010102,0xb064a2b070a4915010e2d03130201020602010e01010404010848064710030805042303010902080602060904030304,0x5453191b052e5251085003020b120f020b02024f064e0f04044d1601044c09020104150107040303030101020305024b,0x4020202070102010405010104040206010a020204020203010101010305010102030206030b0101020104020601010d,0xd1b010617180208010202020e0201020202020401020305010102030501010211030303020b02020302010101040c01,0x90b050108055d5c5b155a2404080a0559582f57202f0401080f0107050206090407080556550f031319110609010d2c,0x10103050114010402020101020201010203050101020305020d0101020101020302020a63122a626160300a055f5e13,0x20608040104020203010403020807060602030501010201040202030104110603030f03020109030303020602040c01,0x20a0b0b060d01681d2d6703250304070b050301010d0a6602650d03261309640f0207010612051e1604031009022307,0x20305030d01040102010207040305010102030502060501010101010402060a0a6e6d6c6b070c220f0307040b6a0e69,0x190d137675740d03110b737206100e0a02067118030c06050226307009010c030a0b01040305030305216f0801041001,0xa7e1822061214010203011a7d7c052e7b7a0c10310b310b0b26010417050f0f03050101060303170305030b79787724,0x185051f0184018301820181060601160a01807f1109])
def eligible : ℕ := 964902017423320794332076272681499482831093400280662907340652603309254761399622257826501868280571791123428188899127366495845070612026446966783006385303202197899065703847443325144460097901742009963591191916920388456140115406144203844496589304289558528
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem bound : eligible=primeBits (supply.drop 70) := by decide +kernel
def card (j:ℕ) := 70-j/256
def core (j : ℕ) : Row := match j/256 with
  | 3 => getSlice H3TilesP71.tiles3 (j%256)
  | 4 => getSlice H3TilesP71.tiles4 (j%256)
  | 5 => getSlice H3TilesP71.tiles5 (j%256)
  | 6 => getSlice H3TilesP71.tiles6 (j%256)
  | _ => zeroRow
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem good (j:ℕ) : Good (primePool 70).toFinset (card j) (core j) := by
  by_cases h3 : j/256=3
  · simpa only [core,card,h3] using (getSlice_good H3TilesP71.tiles3 (j%256))
  by_cases h4 : j/256=4
  · simpa only [core,card,h4] using (getSlice_good H3TilesP71.tiles4 (j%256))
  by_cases h5 : j/256=5
  · simpa only [core,card,h5] using (getSlice_good H3TilesP71.tiles5 (j%256))
  by_cases h6 : j/256=6
  · simpa only [core,card,h6] using (getSlice_good H3TilesP71.tiles6 (j%256))
  intro i h
  unfold core at h
  split at h <;> simp_all [zeroRow]
def auth (xs:List ShortRec) := xs.all (shortCheck eligible card 71)
abbrev run (o width:ℕ) := shortRun core o width
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound (o width:ℕ) (xs:List ShortRec) (ok:auth xs=true) (i:ℕ) (hit:(run o width xs).testBit i=true) : QRep 71 (o+i) :=
  shortPlain_sound eligible bound core card good o width xs ok i hit
end OMA.FourthBoundary.H3P71

namespace OMA.FourthBoundary.PKVerified71Part0
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows supply 70 71 1417710522 4194304 4194304 256 true (chooseRows H3P71.keys 0 0x939cd81a3ed00bad1c4809581c5598115ef792f9074301184390052d31ee177b793d6fddf806810884036c6e8996279ee81ed2fedb7ffdfe9100294c5dcf012c13e860d23d690000374b1f6aa02aef6db9ebcf6fe84b04d9c44330b7c0208354f9bb7c584920145bae3f8020d07c5bf23d7e7ba01e667ceffebff1ff3dbbfffffd8a412160108ac3bc9f84e0208566052caaaefbdc89d0b9a24e59ebc13bbbe88f12e50ec67be2df7f2eff7fdbf1527adcff3faffbfefdffefafffffff3f2c8022a800c68048a6fe079bfffde4003384a2322c1170e77ebfff7ffc3221e0179a11e77afff23ffdf7efe815cb77fcb6ffffffffffffffff7fffff1020018a7b22a389e7c393f0ef75beffbf7f400c06d55e7be60efed3ef377dffffffa9efcb3fffebffffffffe5ffffffffffffffc021859bf37dbdb7c6fbbfedfcbffffefffcbf77ee7effcfffffffffffffffffffffffffe7f2ffdfffffedffbffffff7fffffffffbfffff7dfffffffffffffffffff))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3P71.run 1417710522 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(QRep 71)) (o:=1417710522) H3P71.auth run (H3P71.sound 1417710522 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def b14 := make (eval% (slice 14)) (eval% (parts (slice 14))) (by decide +kernel)
private def b15 := make (eval% (slice 15)) (eval% (parts (slice 15))) (by decide +kernel)
private def b16 := make (eval% (slice 16)) (eval% (parts (slice 16))) (by decide +kernel)
private def b17 := make (eval% (slice 17)) (eval% (parts (slice 17))) (by decide +kernel)
private def b18 := make (eval% (slice 18)) (eval% (parts (slice 18))) (by decide +kernel)
private def b19 := make (eval% (slice 19)) (eval% (parts (slice 19))) (by decide +kernel)
private def b20 := make (eval% (slice 20)) (eval% (parts (slice 20))) (by decide +kernel)
private def b21 := make (eval% (slice 21)) (eval% (parts (slice 21))) (by decide +kernel)
private def b22 := make (eval% (slice 22)) (eval% (parts (slice 22))) (by decide +kernel)
private def b23 := make (eval% (slice 23)) (eval% (parts (slice 23))) (by decide +kernel)
private def b24 := make (eval% (slice 24)) (eval% (parts (slice 24))) (by decide +kernel)
private def b25 := make (eval% (slice 25)) (eval% (parts (slice 25))) (by decide +kernel)
private def b26 := make (eval% (slice 26)) (eval% (parts (slice 26))) (by decide +kernel)
private def b27 := make (eval% (slice 27)) (eval% (parts (slice 27))) (by decide +kernel)
private def b28 := make (eval% (slice 28)) (eval% (parts (slice 28))) (by decide +kernel)
private def b29 := make (eval% (slice 29)) (eval% (parts (slice 29))) (by decide +kernel)
private def b30 := make (eval% (slice 30)) (eval% (parts (slice 30))) (by decide +kernel)
private def b31 := make (eval% (slice 31)) (eval% (parts (slice 31))) (by decide +kernel)
private def b32 := make (eval% (slice 32)) (eval% (parts (slice 32))) (by decide +kernel)
private def b33 := make (eval% (slice 33)) (eval% (parts (slice 33))) (by decide +kernel)
private def b34 := make (eval% (slice 34)) (eval% (parts (slice 34))) (by decide +kernel)
private def b35 := make (eval% (slice 35)) (eval% (parts (slice 35))) (by decide +kernel)
private def b36 := make (eval% (slice 36)) (eval% (parts (slice 36))) (by decide +kernel)
private def b37 := make (eval% (slice 37)) (eval% (parts (slice 37))) (by decide +kernel)
private def b38 := make (eval% (slice 38)) (eval% (parts (slice 38))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1417710522≤q) (high:q<1421904826) : QRep 6 q ∨ QRep 71 q := by
  have c : joined batches ||| cut (listedBits 1417710522 sixQs) 4194304 = mask 4194304 := by decide +kernel
  exact word_six (entries batches) (by rw [entries_eq];exact c) low high
end OMA.FourthBoundary.PKVerified71Part0

namespace OMA.FourthBoundary.PKVerified71Part1
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows supply 70 71 1421904826 4194304 4194304 256 true (chooseRows H3P71.keys 0 0x6800074dc144d17a00162084826212ac78ddc0004800348286c600a1f1588c1028a1ff9e994068b0021f50111121553c1192077b896febd5c0444693232a024202e0100407b43ca6140dc7a18e73d7ca5fb37bfc8b34380100240d7a028044250963f1852682088e01b9505031a107a3ee717fc0280ef96e6a3662fabffc9d721205901000b01058f5a14901d11240e057709a436962a5500c25c415798a35884240a5638033e19cfa04ffbb6d3046e4b8e6b38d5b4be3eebe9f6fbac4fe031050c8720de19e789e135e474ba821002b0cc80fa064cac08ff59e9905008856f4c69d1bdfbeb6ffc726e800db33d0febf5ffb93fafebede5fcfe500481480a08024477a2b46a6edc3b6fafb66000c0b614d6d406e6cffef1e7db4fdbfb95d09bedeebb5fdff77959ffeafd5fffddfc2135653fefbadc20ce9a6bff7bf77f7fffdafffef7ddfffffffffffedffffffff7fffffc773fffdffffffffffffffffffff5fffffffffffffffffffefffffbffdbf))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3P71.run 1421904826 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(QRep 71)) (o:=1421904826) H3P71.auth run (H3P71.sound 1421904826 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def b14 := make (eval% (slice 14)) (eval% (parts (slice 14))) (by decide +kernel)
private def b15 := make (eval% (slice 15)) (eval% (parts (slice 15))) (by decide +kernel)
private def b16 := make (eval% (slice 16)) (eval% (parts (slice 16))) (by decide +kernel)
private def b17 := make (eval% (slice 17)) (eval% (parts (slice 17))) (by decide +kernel)
private def b18 := make (eval% (slice 18)) (eval% (parts (slice 18))) (by decide +kernel)
private def b19 := make (eval% (slice 19)) (eval% (parts (slice 19))) (by decide +kernel)
private def b20 := make (eval% (slice 20)) (eval% (parts (slice 20))) (by decide +kernel)
private def b21 := make (eval% (slice 21)) (eval% (parts (slice 21))) (by decide +kernel)
private def b22 := make (eval% (slice 22)) (eval% (parts (slice 22))) (by decide +kernel)
private def b23 := make (eval% (slice 23)) (eval% (parts (slice 23))) (by decide +kernel)
private def b24 := make (eval% (slice 24)) (eval% (parts (slice 24))) (by decide +kernel)
private def b25 := make (eval% (slice 25)) (eval% (parts (slice 25))) (by decide +kernel)
private def b26 := make (eval% (slice 26)) (eval% (parts (slice 26))) (by decide +kernel)
private def b27 := make (eval% (slice 27)) (eval% (parts (slice 27))) (by decide +kernel)
private def b28 := make (eval% (slice 28)) (eval% (parts (slice 28))) (by decide +kernel)
private def b29 := make (eval% (slice 29)) (eval% (parts (slice 29))) (by decide +kernel)
private def b30 := make (eval% (slice 30)) (eval% (parts (slice 30))) (by decide +kernel)
private def b31 := make (eval% (slice 31)) (eval% (parts (slice 31))) (by decide +kernel)
private def b32 := make (eval% (slice 32)) (eval% (parts (slice 32))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1421904826≤q) (high:q<1426099130) : QRep 6 q ∨ QRep 71 q := by
  have c : joined batches ||| cut (listedBits 1421904826 sixQs) 4194304 = mask 4194304 := by decide +kernel
  exact word_six (entries batches) (by rw [entries_eq];exact c) low high
end OMA.FourthBoundary.PKVerified71Part1

namespace OMA.FourthBoundary.PKVerified71Part2
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows supply 70 71 1426099130 4194304 4194304 256 true (chooseRows H3P71.keys 1 0x211901400298214211011018060289d6c2ad002114a40a0080c808035a4b2020e30f3ce4e588101282021c0a810063a800001294387b5ea4c492000102c6100c2080810c0d1000046095b880a01c3ac85d3a576444011835000210d010088513795b8102024ab959b340204900028d5037a39c31523e89735bb252d3fdd6e910810064308809219b9b2d10002504c8649980dabe44041a428087c5024771ac88e71c4274159c09e7c9a7793a48502704d72d9efa3a440f7cfe7971d22120b00c2cd6c02509914cc6f8f27ac8980196820800b04592624637e1d484104106b48604a0b774e7b5e77d90214f039eadb5f27a8837d3a4f496ea31010001000f24422b3bd00704b7eaadaf9df62cc4d1100c6369dbf9e7adecbf6fa3c88bfbe859ae917ff36ee9db7ef3b47dfa7f9ed04b4a39aa774f7e6127077cef37defdfebb8df9f67746ff7fbfcafdba7efbb7f5fafefde66b9ffc7db749eff7fdf7bcbffbf6ff5fffde6e7fffeffefafffefdfffd9))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3P71.run 1426099130 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(QRep 71)) (o:=1426099130) H3P71.auth run (H3P71.sound 1426099130 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def b14 := make (eval% (slice 14)) (eval% (parts (slice 14))) (by decide +kernel)
private def b15 := make (eval% (slice 15)) (eval% (parts (slice 15))) (by decide +kernel)
private def b16 := make (eval% (slice 16)) (eval% (parts (slice 16))) (by decide +kernel)
private def b17 := make (eval% (slice 17)) (eval% (parts (slice 17))) (by decide +kernel)
private def b18 := make (eval% (slice 18)) (eval% (parts (slice 18))) (by decide +kernel)
private def b19 := make (eval% (slice 19)) (eval% (parts (slice 19))) (by decide +kernel)
private def b20 := make (eval% (slice 20)) (eval% (parts (slice 20))) (by decide +kernel)
private def b21 := make (eval% (slice 21)) (eval% (parts (slice 21))) (by decide +kernel)
private def b22 := make (eval% (slice 22)) (eval% (parts (slice 22))) (by decide +kernel)
private def b23 := make (eval% (slice 23)) (eval% (parts (slice 23))) (by decide +kernel)
private def b24 := make (eval% (slice 24)) (eval% (parts (slice 24))) (by decide +kernel)
private def b25 := make (eval% (slice 25)) (eval% (parts (slice 25))) (by decide +kernel)
private def b26 := make (eval% (slice 26)) (eval% (parts (slice 26))) (by decide +kernel)
private def b27 := make (eval% (slice 27)) (eval% (parts (slice 27))) (by decide +kernel)
private def b28 := make (eval% (slice 28)) (eval% (parts (slice 28))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1426099130≤q) (high:q<1430293434) : QRep 6 q ∨ QRep 71 q := by
  have c : joined batches ||| cut (listedBits 1426099130 sixQs) 4194304 = mask 4194304 := by decide +kernel
  exact word_six (entries batches) (by rw [entries_eq];exact c) low high
end OMA.FourthBoundary.PKVerified71Part2

namespace OMA.FourthBoundary.PKVerified71Part3
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows supply 70 71 1430293434 4194304 4194304 256 true (chooseRows H3P71.keys 1 0x20000000000014d0c02200448118280c40c601095201109400110d128406104c052b440c040222ccc44002022440080200440854c3b56a4210e8121080140820008204200003c8a293598210b361a40982a5764e00100000acc00110011810100398410800280181108505b4011a5027701940204b9927753b22bd2fd44e910a081124400324f15052880000b4000131d0b009854a04000042001081f52ac10201476b410bc75e7c92f793a48014f04c7238c6a1a440f74f47921d22d0401687c01a96485428e483ad23a4800905290000b622546f2147ea0d482341185f48108a2de768ff5a479105ace1dde9df5d23b885fd3a4f4b0ea6106481a411500e159b3501004b7ea0fae91d22003649449034093f16e9d20f75d2748834969dbae935ba769e9b0fdd7b474887c8ad00221229a334d24f1670b74e91d9a7c8e9201eb76774695ffaf496991fddfa4748c749cd33f37ecffaf59addfb4f68e3fe9d2bacc7ac670fdf3adf48a76cd79f6b11))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3P71.run 1430293434 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(QRep 71)) (o:=1430293434) H3P71.auth run (H3P71.sound 1430293434 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def b14 := make (eval% (slice 14)) (eval% (parts (slice 14))) (by decide +kernel)
private def b15 := make (eval% (slice 15)) (eval% (parts (slice 15))) (by decide +kernel)
private def b16 := make (eval% (slice 16)) (eval% (parts (slice 16))) (by decide +kernel)
private def b17 := make (eval% (slice 17)) (eval% (parts (slice 17))) (by decide +kernel)
private def b18 := make (eval% (slice 18)) (eval% (parts (slice 18))) (by decide +kernel)
private def b19 := make (eval% (slice 19)) (eval% (parts (slice 19))) (by decide +kernel)
private def b20 := make (eval% (slice 20)) (eval% (parts (slice 20))) (by decide +kernel)
private def b21 := make (eval% (slice 21)) (eval% (parts (slice 21))) (by decide +kernel)
private def b22 := make (eval% (slice 22)) (eval% (parts (slice 22))) (by decide +kernel)
private def b23 := make (eval% (slice 23)) (eval% (parts (slice 23))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1430293434≤q) (high:q<1434487738) : QRep 6 q ∨ QRep 71 q := by
  have c : joined batches ||| cut (listedBits 1430293434 sixQs) 4194304 = mask 4194304 := by decide +kernel
  exact word_six (entries batches) (by rw [entries_eq];exact c) low high
end OMA.FourthBoundary.PKVerified71Part3

namespace OMA.FourthBoundary.PKVerified71Part4
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows supply 70 71 1434487738 4194304 4194304 256 true (chooseRows H3P71.keys 1 0x4000000000000048003004000044c0400040042082001008040000004085212000010000001000800001008000011090800001a5605001200040800800040343800180002000409280204082240200003e44004001096000010da20c040013390040035000b8141000000448536010094800a7015f7012203d3bd44e8108080000c52000107910808515200002081009a2c41000270880095082942051020440224d8bc5d67c4a7693a4806a1040d289c6a3a041554f47921d2210000008c2000044489c2c061923a4800220080800500130072005ea01494252158f4830da0d67483f7a43d10818a279e953db23a883fd3a47490ea210000a408850080001b10825007cae5b691d22030421080e74a2373669d23b74d2768824aecebae90dba748e9107dd3a474887588c14128329a334d20e6670d74e905bb748e92074b74f74e91dbbf48e910fdd5a4f4887488601f5ee87ba7487fd3a474a87fe9d23a4c3a4420fdd3a474a8748841d6211))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3P71.run 1434487738 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(QRep 71)) (o:=1434487738) H3P71.auth run (H3P71.sound 1434487738 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def b14 := make (eval% (slice 14)) (eval% (parts (slice 14))) (by decide +kernel)
private def b15 := make (eval% (slice 15)) (eval% (parts (slice 15))) (by decide +kernel)
private def b16 := make (eval% (slice 16)) (eval% (parts (slice 16))) (by decide +kernel)
private def b17 := make (eval% (slice 17)) (eval% (parts (slice 17))) (by decide +kernel)
private def b18 := make (eval% (slice 18)) (eval% (parts (slice 18))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1434487738≤q) (high:q<1438682042) : QRep 6 q ∨ QRep 71 q := by
  have c : joined batches ||| cut (listedBits 1434487738 sixQs) 4194304 = mask 4194304 := by decide +kernel
  exact word_six (entries batches) (by rw [entries_eq];exact c) low high
end OMA.FourthBoundary.PKVerified71Part4

namespace OMA.FourthBoundary.PKVerified71Part5
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows supply 70 71 1438682042 4194304 4194304 256 true (chooseRows H3P71.keys 1 0x140400000080000140000000004080000004000000604000040000000008100000000000000000500400000020000000830020410400000000024010000400000000000080000000008404020204420400201004000000000c02040002800000000001080000430200021002005001c080010a4020063009c408010020000000000002401080020080000802120000a000008428020000200008431000082904084c807c08b493a482521024025ac023a441744b47921d2210202000c0801c11013464219d2084820052400022360011842001620d4955a8130b08b30849e6483a7a4791024526d9a95f5d23a8817d3a47490ea2100324012080000a082502004d3eaa9ae91d22108080002864817306a9d20b35d274881da68daae11fba748f910fdd3a47488748840100a501a734520106b2b74e91d9a748e921ce9349746b0dba74869107dd3a47488748840cf1ee9fba7487fd3a4748a7ee9d23a443a44207dd3a474887c8841d2211))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3P71.run 1438682042 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(QRep 71)) (o:=1438682042) H3P71.auth run (H3P71.sound 1438682042 4194304) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def b14 := make (eval% (slice 14)) (eval% (parts (slice 14))) (by decide +kernel)
private def b15 := make (eval% (slice 15)) (eval% (parts (slice 15))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1438682042≤q) (high:q<1442876346) : QRep 6 q ∨ QRep 71 q := by
  have c : joined batches ||| cut (listedBits 1438682042 sixQs) 4194304 = mask 4194304 := by decide +kernel
  exact word_six (entries batches) (by rw [entries_eq];exact c) low high
end OMA.FourthBoundary.PKVerified71Part5

namespace OMA.FourthBoundary.PKVerified71Part6
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (tiledShortRows supply 70 71 1442876346 2130628 4194304 256 true (chooseRows H3P71.keys 1 0x100000000010000002008000000000000000000005200400000001010010000008000010000000000010000000000201010000000000000000000000000000006004000000000000000000020040000000000000000002000000000080000008000000000080010000020800000c40000000402000902100080000000000020400800000000800000000000002000008000000000010000000400002000810020100442c840220800000a0108000820003c44944821002100001000022000a00100070080200806404000008040000a000c04001000010002d088422016308153845910000624988351023a880b43a47490e2210004000020020820205000200882e98c90c22008248496e04804b1a89920b34d2748804269c1ae91598748e910fdd3a47488748840e402a088024d2012c70364690dba748292036b345546905ba748e910fdd3a47488748840391ee9fba748edd3a474887ee9d23a443a4420edd3a47488748841d2211))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3P71.run 1442876346 2130628
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(QRep 71)) (o:=1442876346) H3P71.auth run (H3P71.sound 1442876346 2130628) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1442876346≤q) (high:q<1445006974) : QRep 6 q ∨ QRep 71 q := by
  have c : joined batches ||| cut (listedBits 1442876346 sixQs) 2130628 = mask 2130628 := by decide +kernel
  exact word_six (entries batches) (by rw [entries_eq];exact c) low high
end OMA.FourthBoundary.PKVerified71Part6

namespace OMA.FourthBoundary.PKComplete71Edge
open OMA.FourthBoundary
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem actual (q : ℕ) (lo : 1417710522≤q) (hi : q<1445006974) : QRep 6 q ∨ QRep 71 q := by
  by_cases h0:q<1421904826
  · exact PKVerified71Part0.actual q (by omega) h0
  by_cases h1:q<1426099130
  · exact PKVerified71Part1.actual q (by omega) h1
  by_cases h2:q<1430293434
  · exact PKVerified71Part2.actual q (by omega) h2
  by_cases h3:q<1434487738
  · exact PKVerified71Part3.actual q (by omega) h3
  by_cases h4:q<1438682042
  · exact PKVerified71Part4.actual q (by omega) h4
  by_cases h5:q<1442876346
  · exact PKVerified71Part5.actual q (by omega) h5
  exact PKVerified71Part6.actual q (by omega) (by omega)
end OMA.FourthBoundary.PKComplete71Edge

namespace OMA.FourthBoundary.H3CoreMirror68
private theorem pools : (earlyPool ReservedLow8.reserve 68).toFinset = (earlyPool ReservedHigh69.reserve 68).toFinset := by decide +kernel
theorem count : (earlyPool ReservedLow8.reserve 68).toFinset.card=68 := by decide +kernel
theorem total : (∑ z∈(earlyPool ReservedLow8.reserve 68).toFinset,w z)=864950308 := by decide +kernel
abbrev packed2 := H3S68.c2.row
theorem good2 : Good (earlyPool ReservedLow8.reserve 68).toFinset 66 packed2 := by rw [pools];exact H3S68.c2.good
abbrev packed3 := H3S68.c3.row
theorem good3 : Good (earlyPool ReservedLow8.reserve 68).toFinset 65 packed3 := by rw [pools];exact H3S68.c3.good
abbrev packed4 := H3S68.c4.row
theorem good4 : Good (earlyPool ReservedLow8.reserve 68).toFinset 64 packed4 := by rw [pools];exact H3S68.c4.good
abbrev packed5 := H3S68.c5.row
theorem good5 : Good (earlyPool ReservedLow8.reserve 68).toFinset 63 packed5 := by rw [pools];exact H3S68.c5.good
abbrev packed6 := H3S68.c6.row
theorem good6 : Good (earlyPool ReservedLow8.reserve 68).toFinset 62 packed6 := by rw [pools];exact H3S68.c6.good
end OMA.FourthBoundary.H3CoreMirror68

namespace OMA.FourthBoundary.H3TileM7T2
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CoreMirror68.packed2
private abbrev ok := H3CoreMirror68.good2
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24
end OMA.FourthBoundary.H3TileM7T2

namespace OMA.FourthBoundary.H3TileM7T3
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CoreMirror68.packed3
private abbrev ok := H3CoreMirror68.good3
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 7)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40
end OMA.FourthBoundary.H3TileM7T3

namespace OMA.FourthBoundary.H3TileM7T4
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CoreMirror68.packed4
private abbrev ok := H3CoreMirror68.good4
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 6)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56
end OMA.FourthBoundary.H3TileM7T4

namespace OMA.FourthBoundary.H3TileM7T5
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CoreMirror68.packed5
private abbrev ok := H3CoreMirror68.good5
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 8)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
private def v64 := eval% (splitBits source 4194304 64 8)
private def p64 := certifiedSlices source ok 4194304 64 v64 (by decide +kernel)
private def v72 := eval% (splitBits source 4194304 72 2)
private def p72 := certifiedSlices source ok 4194304 72 v72 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56 ++ p64 ++ p72
end OMA.FourthBoundary.H3TileM7T5

namespace OMA.FourthBoundary.H3TileM7T6
open OMA.FourthBoundary.CompactWindows
private abbrev source := H3CoreMirror68.packed6
private abbrev ok := H3CoreMirror68.good6
private def v0 := eval% (splitBits source 4194304 0 8)
private def p0 := certifiedSlices source ok 4194304 0 v0 (by decide +kernel)
private def v8 := eval% (splitBits source 4194304 8 8)
private def p8 := certifiedSlices source ok 4194304 8 v8 (by decide +kernel)
private def v16 := eval% (splitBits source 4194304 16 8)
private def p16 := certifiedSlices source ok 4194304 16 v16 (by decide +kernel)
private def v24 := eval% (splitBits source 4194304 24 8)
private def p24 := certifiedSlices source ok 4194304 24 v24 (by decide +kernel)
private def v32 := eval% (splitBits source 4194304 32 8)
private def p32 := certifiedSlices source ok 4194304 32 v32 (by decide +kernel)
private def v40 := eval% (splitBits source 4194304 40 8)
private def p40 := certifiedSlices source ok 4194304 40 v40 (by decide +kernel)
private def v48 := eval% (splitBits source 4194304 48 8)
private def p48 := certifiedSlices source ok 4194304 48 v48 (by decide +kernel)
private def v56 := eval% (splitBits source 4194304 56 8)
private def p56 := certifiedSlices source ok 4194304 56 v56 (by decide +kernel)
private def v64 := eval% (splitBits source 4194304 64 8)
private def p64 := certifiedSlices source ok 4194304 64 v64 (by decide +kernel)
private def v72 := eval% (splitBits source 4194304 72 8)
private def p72 := certifiedSlices source ok 4194304 72 v72 (by decide +kernel)
private def v80 := eval% (splitBits source 4194304 80 6)
private def p80 := certifiedSlices source ok 4194304 80 v80 (by decide +kernel)
def tiles := p0 ++ p8 ++ p16 ++ p24 ++ p32 ++ p40 ++ p48 ++ p56 ++ p64 ++ p72 ++ p80
end OMA.FourthBoundary.H3TileM7T6

namespace OMA.FourthBoundary.H3TilesM7
abbrev tiles2 := H3TileM7T2.tiles
abbrev tiles3 := H3TileM7T3.tiles
abbrev tiles4 := H3TileM7T4.tiles
abbrev tiles5 := H3TileM7T5.tiles
abbrev tiles6 := H3TileM7T6.tiles
end OMA.FourthBoundary.H3TilesM7

namespace OMA.FourthBoundary.H3M7
open OMA.FourthBoundary.CompactWindows
abbrev reserve := ReservedLow8.reserve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def keys : Array ℕ := eval% (expandKeys #[1,2,4,4096,16,2048,16384,32,128,64,512,8192,32768,8,65536,1024,524288,262144,256,131072,1048576,2097152,4194304,8388608,16777216,12,33554432,48,768,3,384,6,24,3072,192,96,12288,1536,24576,67108864,56,98304,14,7,6144,196608,1792,224,49152,1572864,3145728,7680,448,960,112,1920,248,114688,252,496,480,60,30,134217728,57344,130560,14336,31,786432,122880,896,393216,28,61440,63,15,18874368,33554368,25165824,6291456,34078720,30720,3670016,1044480,1020,1048574,7168,131056,260046849,1069547520,2143289344,4292870144,458752,532676608,2097136,253952,264241152,58720258,2032,130023424,1073217536,2147352576,4294901760,34359738360,12582912,31457280,17179869184,34359738368,3840,504,120,2040,536870912,3584,15360,508,159385600,159381504,1900544,4161536,491520,7864320,35653632,6289408,117440512,16906240,4061440,4194048,34619392,1556480,8388480,68157440,168050688,16498688,17330176,7831552,16777214,37749248,4193792,67133440,2072704,1048448,134479872,2096640,287311872,2095104,34078784,1572800,67371008,786416,134742016,268697600,1048575,964689920,8388606,67117056,134219776,4194300,469778432,49148,1006633984,2134900736,8455168,457728,17301504,4194296,67109280,7776,134217856,469762560,1006633088,2113929232,4287299584,7737344,4124672,5242880,8454144,262142,16908288,33570816,245744,67109888,201326596,520093728,1065353216,2139095040,4290772992,8594653184,557056,3112960,4456448,1046528,8404992,16777344,8064,33556480,100663328,262112,528482305,8587837440,17182916608,5275648,4227072,8391680,5120,16781312,33554688,100663298,1069547521,8588886016,17179738112,34364448768,523776,4202496,8256,16576,98048,8392704,16778240,33554433,117440514,260046848,2145386496,4294443008,8589672448,17179836416,34359736320,68721575456,521696,2179072,180224,4194816,3616,12256,8389136,16777220,1048560,50331648,125829120,534773760,1071644672,2146435072,4294836224,8589803520,17179865088,34359738112,68719476608,137440526304,2883584,3162112,4194320,992,25165888,535822336,255,8589869056,17179868160,68719476728,137438953471,274880266240,1114112,3146240,4194312,262016,8388640,266338304,536346624,8589918208,17179869056,68719476732,137438953472,274877906944,549756018688,581632,327680,532480,1049600,2097154,254,2560,65011712,132120576,268173312,536838144,1073709056,2147479552,4294967040,8589934464,68719476736,2061584498688,73728,139264,278528,245760,524544,32512,1049088,2097156,9,111,8184,66584576,133693440,268304384,536862720,1073737728,2147482624,4294967280,8589934560,4329327312896,147456,491776,526336,1572868,14680064,32505856,66977792,134086656,268402688,536869888,1073741760,2147483616,4294967294,8589934591,8778913226752,65540,131080,262160,20,988,524416,16646144,33538048,67076096,134213632,268434944,536870896,1073741808,2147483647,4294967296,17583596118144,9088,15872,32770,65542,8257536,16760832,33550336,67108352,134217664,268435455,1073741824,35182224607296,1152,3600,1835008,28672,4063232,8372224,16777152,67108862,268435456,70367670435864,136,160,510,507904,983040,2096128,4193280,8388544,140737354137602,62,260096,520192,1048320,2096896,4194240,281474943156225,31744,261632,524160,1048572,2097150,562949945032704,32640,64512,262140,1125899902648320,127,4064,8176,16380,131070,262143,2251799809490944,1008,4503599626321920,9007199254609920,18014398509416448,36028797018963712] #[0x18b018a01890218018801870401860185281b191817161501844e0a19018309173201820181191801807f7e047d1b19187c7b197a7978774d127675,0x197281b1918173301960501951b1918500194019319184f1819170192019140281b19181701900b151112018f281b19181715018e018d018c1b1918,0x281b191817161511122e41019c1b19181716325119019b0217164d1819019a281b191817160199011112019840281b191817161511,0x17331101a401a31701a219181716151112140f0d070c042201a11b19181716151112140f01a003019f1b1918019e0316151112142a52019d,0x1aa1b19181716151112140f0d070c04063801a9281b19181716151112140f4101a801a71b1918171654041151191801a60e5301a518,0x1112140f0d070c040655030b13231c01ac19181716151112140f0d070c04063801ab1b19181716151112140f0d070c040626,0x140f0d070c5701b61b1918171615111201b50501b4191817161511121401b318171656021101b202140f01b117161501b001af01ae01ad171615,0x51a0301b9171615111258050f0d070c04220b13092401b8181716151112140f0d070c0406101d390301b71b19181716151112,0x50e031e0101bb16151112140f0d070c0406100b13090a08050e0302010101ba1716151112140f0d070c0406100b13090a08,0x181716151112420b3a0c01c301c2181716151112143a01c1171601c006111201bf01be01bd01bc16151112140f0d070c0406100b13090a08,0xd070c040655030b13090a08212001591716151101c608140f0d070c0406100b1f2401c519181716151112140f0d074301c419,0xc0406100b3b03090a08050e030201015a16151112140f0d070c0406101f0913090a4401051a020101c71716151112140f,0x70c0406100b13090a08050e030201015c151112140f0d070c0406100b13090a08050e030201015b16151112140f0d07,0x1716151112140f0d2701cd01cc17161545142a01cb33115d01ca01c90f0d070c0406100b13090a08050e0302010101c8151112140f0d,0x591716151112140f0d070c0406100b3c1a0201d019181716151112140f0d0725062f01cf19181716151112140f0d270401ce18,0x3020101d116151112140f0d070c0406100b13090a08051a0201015e16151112140f0d070c0406100b13090a08050e031e,0x30201015c151112140f0d070c0406103d0813090a08050e030201015b16151112140f0d070c0406100b13090a08050e,0xb13090a08050e0302010101d30f0d070c0406100b13090a08050e0302010101d21112140f0d070c0406100b13090a08050e,0x1dc19181716151112140f0d070c042201db1817161511600c14460401da1716151112420b01d901d801d701d65f05325301d50b01d4040610,0xb13090a08050e20010101de1716151112140f0d070c0406100b130924052b01dd181716151112140f0d070c040610472444,0xb13090a08050e030201015a16151112140f0d070c0406100b13090a08050e030201015e16151112140f0d070c040610,0xc0406100b13090a08050e0302010101e012140f0d070c0406100b13090a08050e0302010101df151112140f0d070c040610,0x1e501e40b13090a08050e0302010101e3100b13090a08050e0302010101e2070c0406100b13090a08050e0302010101e1140f0d07,0xc0406100b1f24051a01ec181716151112140f0d070c04223c01eb175f0554041112140f0d0701ea01e901e81615111201e701e6323211,0xd070c0406100b13090a08050e0302010101ef1716151112140f0d070c0406100b13090a0a01ee18171601ed051112140f0d07,0xd070c0406100b3008090a08050e0302010101f0151112140f0d070c0406100b13090a08050e030201016116151112140f,0x101f30f0d070c0406100b13090a08050e0302010101f21112140f0d070c0406100b13090a08050e0302010101f1151112140f,0x50e0302010101f6090a08050e0302010101f506100b13090a08050e0302010101f40f0d070c0406100b13090a08050e030201,0xd070c04061001fc08181716151112142a070c0406100b13231c01fb16151112140f0d0701fa111201f901f8050e0302010101f70a08,0x2001016416151112140f0d070c046305101d090a08051a02621716151112140f0d070c0406261f0a01fd1716151112140f,0xe0302010101fe1112140f0d070c0406100b13090a08050e030201016116151112140f0d070c0406103d0813090a08050e,0x100b13090a08050e03020101660f0d070c0406100b01ff01090a08050e030201016512140f0d070c0406100b13090a0805,0x28301028203020101680302010102810b13090a08050e0302010102800d070c0406100b13090a08050e03020101670d070c0406,0x16151112140f0d070c0406100b1f0a08028917161511028809140f0d070c04062613390287331112140f4134028611122e0285450284,0x30201016416151112140f0d070c0406100b13090a08212062171656021112140f0d070c0406100b130924051a034f17,0xa08050e03020101028b12140f0d070c0406100b13090a08050e03020101028a151112140f0d070c0406100b13090a08050e,0x70c0406100b13090a08050e03020101660f0d070c0406100b13090a08050e030201016512140f0d070c0406100b1309,0x111214460294122e0293029202910290028f028e0201016803020101028d0a08050e03020101028c0c0406100b13090a08050e03020101670d,0x26916151112140f0d070c0406100b13090a0505051a1e011716151112140f0d272d261302970296151112140f0d272d100295,0x50e030201010299151112140f0d070c0406100b13090a08050e030201016a151112140f0d070c0402980b0b1f0a08210302,0xb13090a08050e03020101029b140f0d070c0406100b13090a08050e03020101029a151112140f0d070c0406100b13090a08,0x1029f090a08050e03020101029e06100b13090a08050e03020101029d070c0406100b13090a08050e03020101029c070c040610,0xf0d0702ad0e0406101d0902ac02ab0302aa151112140f0d070c3402a911482a02a802a71202a602a56002a44602a302a202a16c6b02a00a08050e030201,0x6a151112140f0d070c0406100b132308050e031e016916151112140f0d070c0406100b132308050e2002171615111214,0xa08050e0302010102af12140f0d070c0406100b13090a08050e0302010102ae12140f0d270406100b130924050e03020101,0xb13090a08050e0302010102b206100b13090a08050e0302010102b12d100b13090a08050e0302010102b00f310c2d100b1309,0x151112140f0d270406100b133b02ba12142a07250602b9122e0d07256d02b80702b70f3102b66c6b02b5210302010102b40e0302010102b3,0x20202bb151112140f0d070c0406100b13090a08050e030201011716151112140f0d070c0406100b13090a1c0e03020216,0x6101d090a1c0e0302010102bd0f310c0406100b13090a08050e0302010102bc1112140f0d070c0406100b13090a08050e03,0x2c40102c30202c2050e0302010102c1084902010102c00b13090a1c0e0302010102bf270406100b13090a08050e03020202be0f0d0725,0x2151112140f0d070c04220b1f02cb12144a040d070c042202ca02c902c8140f0d270406266e02c70f0d070c0406380a3e02c62a2702c5,0x2a070c0406100b13090a08051a020101501545140f310c2d100b1f0a08210303161511122e0d070c0406100b13096f20,0xe0302010102cf06261f0a082120010102ce070c04220b13090a08050e0302010102cd0c0406100b13090a08050e0302010102cc,0x5140f0d070c0406101d090a290202d90d070c2d702002d8070c341f27093402d702d602d502d402d30102d21a1e0102d11a1e0102d01f0a0805,0x2b0101151112140f0d070c0406101d090a083f010111122e0d072506100b132308210e12140f0d0725062613090a0805,0xe0302010102db432613090a082120010102da2a070c0406101d090a08051a0201013311480f0d070c0406100b13090a0805,0x22361c1a03072506101d390e0c0422363e02020406263d0502e31f02e23602e102e07102df0102de1c2b010102dd35290e02dc221d090a1c,0xb13090a082103035d0d072506100b13090a08050e0e140f0d070c04220b1f0a1c1a02023a0c04220b3c0e2c010d0725,0x2308210302010102e60f0d02e506101d30050e0302010102e4140f0d070c2d100b13090a08050e20010111480f0d070c040610,0x6261309244903100b3508212c010b3c1a0302ee022302ed02ec02eb7102ea4002e901014e2920010102e808210302010102e72506100b13,0x3a0c04723508052b020d070c04723508054c01072506101d090a4b010c0406100b13090a1c0e0302010104062f3b0202,0x31e0102f11d090a290302010102f04a06101d30051a1e0102ef0c040610361c1a1e01140f310c040626130924050e03020101,0x13090a02f501011d2308050e03020213090a1c052308051a1e0124083e020208050e2002f4281b1902f3082103020202f21d2329,0x62f30490201010d52632b02070c0406100b13090a08052b02432f2329031e013413090a0808062f231c0e031e01100b,0xe3e033f020e0e03020203020102fb191802fa1c4c0102f93021200202f809371a1e0102f706380a082103020202f62f096f2c010f4a,0x9731d09370e03020204220b3d050e2c01221d090a29031e01103608050e031e011d231c0e030202133b0323290e2421,0x2b0203020202020101010103811703800202ff0302fe370e031e0102fd1339200101426e20023125220b1f0a08050e03020202fc0b1f,0x3038224050e2c01734724050e0303570b351c0e20026d13100b74030b1f371a031330212c01234b0137050a050e200101,0xd03890303880503873f02702c01470a1c1a031f0a1c05130386014b014401050e02020201010385161511038403581a02010103830b74,0x82b020e1e0101010101038e1112140f0d070c0406038d050b1309083f0101081a03030303020101038c161511038b01038a01010f,0x30201010391090a08050e0302010103900d070c0406100b13090a084c010e0301010101038f0f0d070c0406100b1309292c01,0x50e])
def eligible : ℕ := 964902017423320794332076272681499482831093400280662907340652603275261897441251052552104011366317559232834051287617439998485393991867825601873848796634050712595311359495541471721017694420603541706841667781000699877982795667112362853656807353136185344
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem bound : eligible=primeBits ((available reserve).drop 68) := by decide +kernel
def card (j:ℕ) := min (j/256) 68
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem small (j:ℕ) : card j≤68 := Nat.min_le_right _ _
def core (j : ℕ) : Row := match j/256 with
  | 2 => getSlice H3TilesM7.tiles2 (j%256)
  | 3 => getSlice H3TilesM7.tiles3 (j%256)
  | 4 => getSlice H3TilesM7.tiles4 (j%256)
  | 5 => getSlice H3TilesM7.tiles5 (j%256)
  | 6 => getSlice H3TilesM7.tiles6 (j%256)
  | _ => zeroRow
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem good (j:ℕ) : Good (earlyPool reserve 68).toFinset (68-card j) (core j) := by
  by_cases h2 : j/256=2
  · have hc : 68-min 2 68=66 := by decide +kernel
    simpa only [core,card,h2,hc] using (getSlice_good H3TilesM7.tiles2 (j%256))
  by_cases h3 : j/256=3
  · have hc : 68-min 3 68=65 := by decide +kernel
    simpa only [core,card,h3,hc] using (getSlice_good H3TilesM7.tiles3 (j%256))
  by_cases h4 : j/256=4
  · have hc : 68-min 4 68=64 := by decide +kernel
    simpa only [core,card,h4,hc] using (getSlice_good H3TilesM7.tiles4 (j%256))
  by_cases h5 : j/256=5
  · have hc : 68-min 5 68=63 := by decide +kernel
    simpa only [core,card,h5,hc] using (getSlice_good H3TilesM7.tiles5 (j%256))
  by_cases h6 : j/256=6
  · have hc : 68-min 6 68=62 := by decide +kernel
    simpa only [core,card,h6,hc] using (getSlice_good H3TilesM7.tiles6 (j%256))
  intro i h
  unfold core at h
  split at h <;> simp_all [zeroRow]
def auth (xs:List ShortRec) := xs.all (shortCheck eligible card 7) && xs.all (fun r=>decide (864950308+r.2.1≤3000000000))
def run (top width:ℕ) (xs:List ShortRec) := flatBits core (3000000000-top) width (reversePairs 3000000000 864950308 (xs.map fun r=>(r.1,r.2.1)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound (top width:ℕ) (limit:top≤3000000000) (xs:List ShortRec) (ok:auth xs=true) (i:ℕ) (hit:(run top width xs).testBit i=true) : AvoidRep reserve 7 (top-(0+i)) := by
  simp only [auth,Bool.and_eq_true] at ok
  simpa only [Nat.zero_add] using (reverseBatch (C:=3000000000) (top:=top) (len:=width) H3CoreMirror68.count H3CoreMirror68.total limit eligible bound core card small good xs ok.1 ok.2 _ rfl).sound i hit
end OMA.FourthBoundary.H3M7

namespace OMA.FourthBoundary.PKVerified7Part0
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1497710511 4194304 4194304 256 (chooseRows H3M7.keys 8 0x800000ec00cdac01bc6bc01d4908f7dc0844102051094b4a50141044004424040404090c0000841008201080040820202800440000810080200802080018000000810000002102003000400020020010000000000200000422004028000800c00b0000802000004220001100401001100410020800002000000882000000010400800300010251402880064a400a200500004080041001000400100018044a00000008400000001a0000000000040100040026000500959000d00030000262003010000018080000402000200028001500c040000400724000210056c006cd0040020000108008003e003a80d19803c88038e0053080034800900014037000000040200800200cf400710078880eb7840c54c03a2000f2000280003c02340000004002004e00fd500d8a03f14005a400057a403d1007a00070010180000003001e001dd0007bc883f9080c40001f400180003c00000c1300000b5c03e4801f3a007d80407600005e0003040058400060400077800188400770003518028000e003018140001501017800e40060001207061003c001002c018071000040c3c0c80080e810036200801))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1501904814 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1501904814-i))) (o:=0) H3M7.auth run (H3M7.sound 1501904814 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1497710511≤q) (high:q<1501904815) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1501904814-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1501904814 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part0

namespace OMA.FourthBoundary.PKVerified7Part1
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1501904815 4194304 4194304 256 (chooseRows H3M7.keys 19 0x1dc019b5c0378d7803a9211abb850882040a216d614a8282088028808080808324800010820104021020814440000000000010201004010001006000080020000000042040020008000008000000000080000008008440080100010000a05001a000200000000002200802008200120013000000000004404800000020801000a020600820020000a00001481040000000008200200080120051000088200006000008000c00000008000080200080094003200a1201840408404020000632001000000000080400040021004c00191a01880026b00034000f2100f8002a0548000210010008400030033701620806d480c90400b5c03200040034000000080401001c01b8802300085001fae000b38806700017000350001400100000000800400d802b7001eac03d0000968400a0000ec000fa0018002038010001e007b4036a000f2ac0472001a80002e08038400780000122000000bf80ea0803f6540d62000ca0000bc000e4000a00800c0c001bc0003600004800070000d20014006030300003b0003c001c0019000400c002007080c00500201c300080307041000c1e080058001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1506099118 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1506099118-i))) (o:=0) H3M7.auth run (H3M7.sound 1506099118 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1501904815≤q) (high:q<1506099119) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1506099118-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1506099118 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part1

namespace OMA.FourthBoundary.PKVerified7Part2
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1506099119 4194304 4194304 256 (chooseRows H3M7.keys 13 0x401001770066d601de35e00ea4846eef1422081028842584200a082200220202020294800000420804100840020490100000000000408040100400080200002000000000001081000802204000000500000000000000000211006004004404000800000000000000000008802068010808081010000010010000000000000082004000808081002000000420001a000000000000020800800200580004011001080004700060000412100002000200800200630069802648106a00130000230002000000100000042010011001540080803440048200f30000a00020000004406800200008400400310035c04c0402282011400281020b80001000900080000000201004000006a203d0004400033a8006c200114800700009e2001401100000002001003c80ad800f8000e64002d2000388000c8001000020000000000007003da01c08007c60015d00004000173000e8001e00600400c0000f5c072b001fc5403c0200300000340801d000000300000000212001e4000700001e00060000010100c0c0000e00006000400064000400820001a2020010004050d0040081818000e0202000800001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1510293422 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1510293422-i))) (o:=0) H3M7.auth run (H3M7.sound 1510293422 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1506099119≤q) (high:q<1510293423) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1510293422-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1510293422 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part2

namespace OMA.FourthBoundary.PKVerified7Part3
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1510293423 4194304 4194304 256 (chooseRows H3M7.keys 29 0x10017600e6d603de37e04ea48c6ae8342208102884a784202a0822022202120642008021004208041048c0060408018004000000408040100400040000420000000000001081002800200200000442000004100000000211002004080c400002080200000004000000088020080448290802000000144080000000000040820040018001808000080000810001000000000000020800800600880c140100022000000000a4000a80100000000200800e001d0001806808122000910800080001000000000000042010011001a0020580b000024000f308036040a4c00240004001200008400400210008404a400e8800dc00008000050000400184018001000020100400f00726004800070007eb040410003c0010700005400018015008000020010067811e800ff800634003b600079000340003c000640200d000000f802d101dc080f48081e5000550801f200080801c20400680a0001fb207a4001f85807ec000f000006c000318003802402820007a8101a00007c0003e00070400e401008080000e0000b000782064003007010021a142001400c074500800c120c400e0780100e9))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1514487726 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1514487726-i))) (o:=0) H3M7.auth run (H3M7.sound 1514487726 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
def holes : List ℕ := [1514149001]
private def offsets : List ℕ := [338725]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1510293423≤q) (high:q<1514487727) (ok:q∉holes) : AvoidRep H3M7.reserve 7 q := by
  have ne : 1514487726-q ∉ offsets := by
    simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at ok
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false];omega
  have c : joined batches ||| cut (listedBits 0 offsets) 4194304 = mask 4194304 := by decide +kernel
  have found := word_skip (entries batches) offsets (by rw [entries_eq];exact c) (q:=1514487726-q) (by omega) (by omega) ne
  simpa only [Nat.sub_zero,Nat.zero_add,Nat.sub_sub_self (show q≤1514487726 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part3

namespace OMA.FourthBoundary.PKVerified7Part4
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1514487727 4194304 4194304 256 (chooseRows H3M7.keys 5 0x4000037601e6d707de35e04ea4846aec3422081028842184202a08220022020a0202048004004208041008405204080000000000104080401044040000021084000000000090810008002000000800000000000000100002110020040d0400000200020048000000000088802048020804081004000091010000002000014082004003802003000000000088000130020000000002080080020008288402c002800408004002003800040000040200800000a900118051001100004400003080004000000000000020100430007403840020a00a0000a01805c200b8800040004000000108400400f0003140a6d40e80005800028100118000000050018001000020100001601be4017101610007c8200a288034080070000800006001500000002003006181ba8004eb02a08007a0000628083508034000640180e000000b8039b06d4001fd4401e0800ea0003a8000d0000c0050040000101fb80cc8100bc8006e0000fa00006c20010800340000202000af4000dc000604003c00068400800101e0c0000e10006000f0007810200b0108018002201400c078c0080080e0c0008070200100000001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1518682030 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1518682030-i))) (o:=0) H3M7.auth run (H3M7.sound 1518682030 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1514487727≤q) (high:q<1518682031) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1518682030-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1518682030 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part4

namespace OMA.FourthBoundary.PKVerified7Part5
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1518682031 4194304 4194304 256 (chooseRows H3M7.keys 36 0x2006ec03cdae0fbc6bc09d4908d5c86844102051084a0800541044004444040404090000088410082010801600000400000000208900802028040002001000000000000121020110000040000000004000000000000004220040880008010000000000000000000001110040d00010420012480001000060000000800281040080050088001900880001000020800400000000041001000404100040050000408000000140002000080000080401005c0016006b0291900680004802042100400004800800040840200d20034800000150800c00024000098000780006c00048000002108008017a00c40154281850819d0201200030000020017003c002000040200807a01dcc06700180400390001d5800ab0000e0000a0000400220000000400e01fc035400330005b0000c4000030000480006c0008000010000003f01e7a0ff0003d88003f8000d00007020020000300084080040002ef81cf0003e58e08d0001a700018200070000200420400001790002b08005400064000f00010402028100001a0000e0011000c000580a028001c00400280300210011008380000280280003))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1522876334 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1522876334-i))) (o:=0) H3M7.auth run (H3M7.sound 1522876334 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1518682031≤q) (high:q<1522876335) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1522876334-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1522876334 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part5

namespace OMA.FourthBoundary.PKVerified7Part6
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1522876335 4194304 4194304 256 (chooseRows H3M7.keys 37 0x10077701e6d60fde75e04ea4846ae07422081029842580002a08220022020202000002200442080470084082000041000000001040824010040102900000040000000000908100084020300000200000080000000000021100600408000040000008000000000000008880200800084008004000001000000000400001408200400080208000000040008000240002000000000208008006006800040b5002904014000002002080100000040200800c006100828148801000006c00003000080000201000004420100110001404140110001040011a60000000200002600068000001084004001d00b900804018a000c9000220001d0000c00120000001000020100403b00ce20453025c4002e94006600878c000f400019000480048080000600f01b181948038a00380400472000e8000380002c0005001008000003f807c60ff0001f48003d6001800000200011000100040040081001bdc0fe2201e80005c8800a00000f800038000580200600000a10003980005c0003a000500004002118000001a00000000e800680028070000002800001001406080080183a08001e0609001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1527070638 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1527070638-i))) (o:=0) H3M7.auth run (H3M7.sound 1527070638 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1522876335≤q) (high:q<1527070639) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1527070638-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1527070638 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part6

namespace OMA.FourthBoundary.PKVerified7Part7
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1527070639 4194304 4194304 256 (chooseRows H3M7.keys 36 0x80001eee07cdac1fbc6bc29d4908d5d0e84410a251084a0000541044004404040500000000088410082050808000000d000200002081008020080002020000080000000001210200100002000040000000000000000000042204400800000800000000000000000000011100c0101c10800000080001000100000000000281040180210340020800000002000010000800000000041003000400100008498104000008000040000900000000080401008c01c200a10000006480004000040000402000800400008840201360000805080100004180034000080000600000000080000002108018077201910318809c40028a0004300021000000008b03000000004020080da03b08070801c9081ed100174000e800015800018000200200000001801e03c1077200f9c00500000e04001700006200018001800441c000007f01f381f49003d94407c000200000e4000160001800000900000078701fc0807d8101780003200000ce00010000a00090c04001b0000710000b880068000f0001a004030000001c200100018000d000e00a010004000080000380c000380307810000c0700003))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1531264942 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1531264942-i))) (o:=0) H3M7.auth run (H3M7.sound 1531264942 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1527070639≤q) (high:q<1531264943) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1531264942-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1531264942 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part7

namespace OMA.FourthBoundary.PKVerified7Part8
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1531264943 4194304 4194304 256 (chooseRows H3M7.keys 34 0x7bb01f36b07ef1af0a7524235703a11040814421280001504110811010301010000000221041208050000010000800000001822402008020000000000000000000000484080040000800000002804200008000000010880904a1020000001000090040000000000444030440a041204606002044000d40c00000000a0430020404150400300928000200000a003000000000104024031021c2c02101203000013200090002800080000020100406901d480414169401c90000c000310000aa0018104000022100800b8029a0c92435522218010de8002d8005c0001200030000000842006015b80fa2047403e5100e6c80110000d0000c0001800c000000010080202f817f4058c00f00007684007a100740c006820063000090182000000f00780e282ec402fe00174400778000fe4003a000120002001006000003f40d6d8758000fa1001ff000aa0003f410058801a1020070040003fe10779001ff00079c000f500006d0001c800320180310000dc0003e80003c2001d000240005401a0e040000f00004400600020003803818001c601000200c004000e00e130c000a0300800f))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1535459246 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1535459246-i))) (o:=0) H3M7.auth run (H3M7.sound 1535459246 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1531264943≤q) (high:q<1535459247) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1535459246-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1535459246 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part8

namespace OMA.FourthBoundary.PKVerified7Part9
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1535459247 4194304 4194304 256 (chooseRows H3M7.keys 26 0x1007bb03f36b87ef1af1a75242b4523a110418144212800015043100110101010002410002211402480403180002000000000018204020280010800000000000000000004841802c2000442000400000400000000000010880100a02220000000000000000000000004440100400040040140000000000e00010400000a04301200440404e10002c0000000002000318000000410406c001025401203d18015400168001110066000c0000020100408d00b1809501300021a0008c4083080038000100000000221008058800060d4185ca802401019d500740001a0000e0004600400084200a0151805ec1671a0a5800c2800300001f4000500080004000000010080207c81ff1058801740007e5000fb2006e14002c00064000300188040000f01381dd47dd087ee003bf210678000dc4003a0001d0004801004100003fc0f5e07c1801f62103f9401fc0002a00002000188000078040002e680ae0041fc040bac000e800007e00000800300100301000dd8003f00007c0000c200380004a0100c000020b0000e0006000320028038180018000000a01e038008c00e1a06000e0380080c01))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1539653550 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1539653550-i))) (o:=0) H3M7.auth run (H3M7.sound 1539653550 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1535459247≤q) (high:q<1539653551) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1539653550-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1539653550 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part9

namespace OMA.FourthBoundary.PKVerified7Part10
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1539653551 4194304 4194304 256 (chooseRows H3M7.keys 26 0x300fbb03f36b87ef5af1a7524a35423a1104083c461080011504110011011151000000000221040208440402004804044000001820502008000004800008000000048000484280241000000000004100800000000000050880101200802c80010008000000080200004440904420602104200030004000400000080000a04303a00040004000000401050400740000800000004104064085001c0502134100008030280010000000000000020100c00f00818154c606042ba000c0000788006100012008000022101809c8094a0642458204080401d4200980004f0002e0004000000284201601b580d7a3e41016f000d6008300001e4000f80020006000000010080606883f18015900d580076110084a005c00007c00044000000080000001301b83e94dfd407fc00350000c70400580002e000190006001804000001fc0f3e037b001fe4003bc001c00003c40005c00180020060000003b020f78001fe000ff0000f800005ca0018800100300301801f40003150007c0001704020000600380c060000d000080007800280008038100019001001801e008410c01c8e0c00160110000c01))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1543847854 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1543847854-i))) (o:=0) H3M7.auth run (H3M7.sound 1543847854 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1539653551≤q) (high:q<1543847855) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1543847854-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1543847854 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part10

namespace OMA.FourthBoundary.PKVerified7Part11
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1543847855 4194304 4194304 256 (chooseRows H3M7.keys 37 0xe03f7607e6d61fde35e34ea5a4ea807422481028c42500002a082200320a02400000050004420804101801000040000000000030408840102008010003001800000200009081008808000000c82100040000100000000a1108209404208480020004100880000000008881a00804894400c08002010000800000000001409200c11005128500005a00020000d000000000080082080580a604584004271403a0000980020a001080000000040202819e05a302a80b00083920001a300b0000500080480000004420d038502c04204003ec006822039e80030000302007c0008400400508404c0ef8013ec98800758822f92014400038440090004003c00000002010081ab07c62183905ec001da140178800f20000f8400c0000a40040000001e06f07d51c98007d410640801ce8003f00006b00039000c00240200001df83ffd1fa0003fcc08be0003e0000380001d0003000400c008000fd380cca003f8081f21001f04000c80003900060040060000330000f80000d88003400070000000701008000140001a000a0006000f0070000038003102003c06080380381800003c0300001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1548042158 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1548042158-i))) (o:=0) H3M7.auth run (H3M7.sound 1548042158 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def b14 := make (eval% (slice 14)) (eval% (parts (slice 14))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1543847855≤q) (high:q<1548042159) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1548042158-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1548042158 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part11

namespace OMA.FourthBoundary.PKVerified7Part12
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1548042159 4194304 4194304 256 (chooseRows H3M7.keys 6 0x781fbb07f36b0fef1af3a7524235007a110409964200c0001504110011010100012000000221040240040c14401000000000003829582000800100002000000000000000c840832400120200000000044000000000000d0884308208500400010000002400c00000004440100420110800600010004000000000000000a04104600041c4040900020400000010800080000000410416400902140082000001010010040220004220000000020100417102e081d04080003aa80124000510002a0000300000002210181088075a300105b280708001784000400084000080002000000284206a0452038244c7000a0001d4080b00001e000040007001000000001008060f683ba60c400260800e50000310007840007c00000000740040000006f07e81120fd94026100360000e00001d40003f00038000480200000000fec0fce0db8401f65001f4001c0000380000c0001000600200400076a00a50003d4201f88000f00000f0000180002003003900018f0407c0000580801c80028000500300e000000b8000e00072002800780289000180020008016028001a01c1c000012010000000000001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1552236462 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1552236462-i))) (o:=0) H3M7.auth run (H3M7.sound 1552236462 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1548042159≤q) (high:q<1552236463) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1552236462-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1552236462 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part12

namespace OMA.FourthBoundary.PKVerified7Part13
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1552236463 4194304 4194304 256 (chooseRows H3M7.keys 36 0x3e07eec1fcdac3fbc6bce9d4908d041e84413205108420000545044804604040400000000088410082000100000040000000000e0a500822008000280008000004000000321120010000000010000001200000000000034a24840ca0000180008000000000000000005111440109011820000802000000000100000000281040d8201070220000481002000008800000000000104100d04040211148840400288010280000000c80000000008141105240f9210402d32000400032202280001c00006002c00018843a0ca000c31e500172001cd0007301002000370000c00000000000a1080080f6809c4394020980001aa0432000060080002038006000000004060787921de4044800ba0003aa000750000d00001e08030400080060000001dc1ee1d4c3fe203b920099900780000540000b0000c0000000801002003b10e1501c80007b0000c0800780000f00003200040010019000003b0003f0000d40003f00007410003f000030000800800c0404f80000f00001600004800100001000803000000380002400180014801c00c000004000c00400600400078040040000400600003))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1556430766 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1556430766-i))) (o:=0) H3M7.auth run (H3M7.sound 1556430766 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1552236463≤q) (high:q<1556430767) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1556430766-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1556430766 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part13

namespace OMA.FourthBoundary.PKVerified7Part14
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1556430767 4194304 4194304 256 (chooseRows H3M7.keys 2 0xf03fbb1ff36b0fef1af3a7d26234407a11540814520000203524110831414181100180000269040208410000000080000000003820602000000000800020000000800000c8408a15000000008401c0000000000000000d2890110240000000010001400000000000414440923405040401800000016000000000000000a0c301a040c01000c400e6000540000680010000000041040240410bc00800000000400012200740005010000000060305c0a10dcd05ec0a18401d182390000c8000710800000000006210e8108813c4f40009508039800578a00280009d00018000800000028420ce056d83f64de5805f4601cc800a90003c200060004801a000800010381e0e88f7417038031c4009910016010078000068000e6000500100000007f07785edc45900dfc00760001e60001f20003c00038000400300400400ffc2e1c8bc0003f6500fc2001b1000780000c40018004007000001fe980b42003fc000f24001d00000f840030c00200200100003d80007e42007000018000540008402c0c040000d0000c000c000680070038080010003003901c018001c0080c04001a4140000882100001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1560625070 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1560625070-i))) (o:=0) H3M7.auth run (H3M7.sound 1560625070 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def b14 := make (eval% (slice 14)) (eval% (parts (slice 14))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1556430767≤q) (high:q<1560625071) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1560625070-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1560625070 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part14

namespace OMA.FourthBoundary.PKVerified7Part15
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1560625071 4194304 4194304 256 (chooseRows H3M7.keys 37 0x43f07f763fe7d61fde35a74eb4846000f4220810a8800000006a082201220200000000000004422904100000000000000000000070488000088100000000000000000000019091006800001000000000080000000000001a7304220c200010000000000040000000000688882408c402000108000000000000000000000145a214c4409c8000000280001880002800000000000082084d844056a820802c00000001000001000080000000000c020783481b591b80100000a00005c00011800068000200000000c42230549035c028800fa000a20009a0000600003000024001000000050840a018300ffa19c0208c00009000320000080001080300020000000020604c36a3aea0fc6005a000373000380001a000007000008000c0000000001f818e0eb038b00064020500001610003a80004800060000800600000007730fe8012a0007c0001f0000240000b0000000002800800c000007761030a0007c00039000010000012000010000400e8060200780000c40000800006408088001400c0100000010a0011001c0009000e004000002800400740780000028038200000300200009))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1564819374 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1564819374-i))) (o:=0) H3M7.auth run (H3M7.sound 1564819374 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1560625071≤q) (high:q<1564819375) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1564819374-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1564819374 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part15

namespace OMA.FourthBoundary.PKVerified7Part16
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1564819375 4194304 4194304 256 (chooseRows H3M7.keys 28 0x8fc1fefcffcdac7fbcfb8e9dc90cf401ec441020d100000100d41044800004020000000000188410002600000000000000000000e0810008484080060000000001000000032306019300000000400000001000000000003422004028000060001000000000000000000d1300c410000c400000001001004000000080000a89502180001500e400028000120000000000000000010c30171044a091080041001800000000060000800000000018444122ac1a4016c1180100280008080034400000000200000001884fe14f2068024100144001180009400050000300000200072000000a1087282c641d0211900138000d8000540000790000400200000000000041e13185e79c81b281188000fb0000f10001a00001200016000000020000803187fe3d70673000d2003700007600007c000080000e800100080100000f5d3d740394000fc0001e0000880001a0000500000003801800000ee4007e0001d84006800007800003e00000000180180080000648001794001000005000180003001c030100003000021003800300018000000004000c00f00e00000028090600000680c0000001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1569013678 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1569013678-i))) (o:=0) H3M7.auth run (H3M7.sound 1569013678 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1564819375≤q) (high:q<1569013679) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1569013678-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1569013678 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part16

namespace OMA.FourthBoundary.PKVerified7Part17
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1569013679 4194304 4194304 256 (chooseRows H3M7.keys 67 0x21fc3fdd9ffbb78ff78d79d3a92118003d0882040a001880001a82088700548080020000000313b62300000900000000000000001c102100000000200000000000000000006420404201000000000000000000000000000e9c4408004800400010000400000010000001a22408127402140012800000000020000000000152a080d200ac48100001800400800010800040000000209e552030170a9000290204c0802010020800028000000007008d20008fd8840809100000000182000240000400000000000031097c4e740a491900006000280002c8000f00004000000000000040014230bb0dc443294540083b4001f8100408000e0000600090008800000018346f27a5ffa01ff80350001f63001f8000480000200004000000008000000718ec8d3b0620a071000580000ea4000e40001800018000600180200001fde76c004c8001fd000700001b00003a0000200008807003000001be000190003e0000b900002000005810008800300380180301c80003c02003c00000200300006003007020000000004a005000700072008000008002801c01e010001601a0402000d))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1573207982 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1573207982-i))) (o:=0) H3M7.auth run (H3M7.sound 1573207982 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1569013679≤q) (high:q<1573207983) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1573207982-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1573207982 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part17

namespace OMA.FourthBoundary.PKVerified7Part18
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1573207983 4194304 4194304 256 (chooseRows H3M7.keys 15 0x63f83fdddff9b58ff78d71d3a92112203d4886040a200040801a82098008809080000000000310c20184000000000000000000003c102010000030000020000000000000006530448a00040000200000428000000000000e8d4860010100280000000400000000000001a2211a664212900000202000000010000000000152a08412100068400000e00004000002000000000000228219a1248c02922008680100006c00000000180001000007298de3830a5240450fa8005610016100060100100000000400003108648d540b0879e8066002720007f4000900004c00014000800000014210fd0ebe86ea47b0407f20003e100ca00016020010000000a0000000183c6d36f5eb9014804129001b88001b2000790000240000000031004000000eb0f30dcc4fc0004d540c00000f10001e2000190001c000600100000001f3aff810be0203f9c00722001e00002c0000800009007003000001fed41fe0807d1000fe0000d004006800018000100300080001e00007c0000240001900030000f003802000040e80004000e000640078010000018003001401a010001a01e080010180000000604401))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1577402286 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1577402286-i))) (o:=0) H3M7.auth run (H3M7.sound 1577402286 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]
def holes : List ℕ := [1575795404]
private def offsets : List ℕ := [1606882]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1573207983≤q) (high:q<1577402287) (ok:q∉holes) : AvoidRep H3M7.reserve 7 q := by
  have ne : 1577402286-q ∉ offsets := by
    simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at ok
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false];omega
  have c : joined batches ||| cut (listedBits 0 offsets) 4194304 = mask 4194304 := by decide +kernel
  have found := word_skip (entries batches) offsets (by rw [entries_eq];exact c) (q:=1577402286-q) (by omega) (by omega) ne
  simpa only [Nat.sub_zero,Nat.zero_add,Nat.sub_sub_self (show q≤1577402286 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part18

namespace OMA.FourthBoundary.PKVerified7Part19
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1577402287 4194304 4194304 256 (chooseRows H3M7.keys 37 0x3cfe1ff767ff6d63fde352f5ea4840000f422081020040000007a0a220000030010008000000c4288040000080040000000000000f14080620000000100000000000000000194812200000c0004080000000000000000003a9108020400002000100000000000000000068982080a080640030000000080000000000000055e82104811350000800600005040014000000000000182080c9602e26240009400120002800002400048000000001cb201841209a04b080b200190000c0000130000e0000000000000c425932110a10162000f9000e0001f80001880013000080000000000050a4f607ac01462b88020900004c0002000007000008003000280000001e7f39cfb07eb80e100004000760000f00001c4000188000c0001900200000078a7c368853b080324003a00007c08006c0000300005800100040000000fdaae00c020000f40001e00001a0000a0000200004001c004000007f600630001ec00078000038000010100040000c00c0020000a80000080000e000024000d0003800c0100000020000000038001c0018006020006000c00e00300408078070080000700400001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1581596590 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1581596590-i))) (o:=0) H3M7.auth run (H3M7.sound 1581596590 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1577402287≤q) (high:q<1581596591) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1581596590-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1581596590 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part19

namespace OMA.FourthBoundary.PKVerified7Part20
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1581596591 4194304 4194304 256 (chooseRows H3M7.keys 57 0x7cfe1fff67fe6d67fde310f4eac840000f4222c1c20000000006a09aa0000000200000000001d4208440800000008000000000000f040800280001000000000000000000001b2a1400000580000000000090000000000003e11080a80080200806000000010000000000698a12008e444000000000000400000100000000548aa604210030028400800002500000000000000000193488a924005004001a0001a000040001b000048000000003cea0480007f4a8fd00a000390000c0400000001e0000180000001c4b3a1a0112003820039000028001e0000040001c8000c0002800000051bcdc87e147ca4bc200130000bd0003002003400024003800200000001e7c3cdd1c66e0086101e4400f82000f22001f0000100000000010000000000704ff6e28839800359003600007e0000680000d00004000100040000000dca3fc10760001dc0001a8200440000b0000000004001c00800000ff400ea80007c5007940003800001a400048001c00c0000000f44001f000010000040000000038008010000003000030003c0038001d005000006000c00f005000000600403000006001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1585790894 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1585790894-i))) (o:=0) H3M7.auth run (H3M7.sound 1585790894 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1581596591≤q) (high:q<1585790895) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1585790894-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1585790894 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part20

namespace OMA.FourthBoundary.PKVerified7Part21
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1585790895 4194304 4194304 256 (chooseRows H3M7.keys 69 0x7fff7ff76ffe6f67fdf344f6ea6800000f4af090020000040006a18202000402000000002001e420a051000040000000000000000f840800000000000000000000000000001d081020000120002100000000000000000003a19000a02100040000000080040000000000698b120c38000000450012000000000000000000548ca425000100000000c000048000120000000000001a218052020de01c0000480800002000000000000000000003c96002340bc643104b7400300000b4000041800c0000000000001c4f7502501aa0210043a800400001200003c00010200040002000000053a4888dc90408012a00186a00fc0002000004c00000002000000000003c647fdda5e68002a00160000f90000d20001d4000188000000018000000001fdafce72806a080300003600004c0000602000c00004000100040000001d2238400660001f80003a8000680000a0000100006001800400000ea840d40001fa0006800003400001c000040001c00c0000000e80001b000010000042000000020004010000003000010003800380012004000006001e000007000000300482000007))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1589985198 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1589985198-i))) (o:=0) H3M7.auth run (H3M7.sound 1589985198 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1585790895≤q) (high:q<1589985199) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1589985198-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1589985198 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part21

namespace OMA.FourthBoundary.PKVerified7Part22
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1589985199 4194304 4194304 256 (chooseRows H3M7.keys 53 0xfbfe7ff76ffe6d6ffde3c0f5eb0842000f422085522048000006f0c328429020000000000001c4208242a04000000000000000000f04180181002800200000000000000000390c1000000000000000000000004000000003a902204420001000000000000000000000006aac4220e045100404002000200000002000000056aa3c1c1005d00080090200028000080000000000003bece0fa1808054440060000c8800000000000040000000003ca3f14001f880be905d0103320002180002000160000200000001cdafd34c56e14aa0003f2002e0001f080010000280000d0002000000053f5ba1a880ff90311a01900019800070200070000000020000000000076d369ae626f6012b003e0000fc4000a0000190000190001000010002000001faedeff9a05f800750803e00007c80007e0000400007000300040080001fedfe218e200007a0002f0000440000e0000200006001800000000f3800e88002f00006c00001800000600005000180080060000f80001f08001c000020000c0007c00701000000000002000380038001c00600000e001c00f0070000807805030000068001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1594179502 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1594179502-i))) (o:=0) H3M7.auth run (H3M7.sound 1594179502 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1589985199≤q) (high:q<1594179503) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1594179502-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1594179502 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part22

namespace OMA.FourthBoundary.PKVerified7Part23
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1594179503 4194304 4194304 256 (chooseRows H3M7.keys 58 0xfdff7ffbb7ff36b7fff1007a7524000007e39040a10010000003704128081000000800000000e31068202000280000402000000007bb0400001000000000000000000000003cc60a60200000000000000024000000000001d78e018002000000020000000000000000003ee409e0128020000004040006000000000000002e4e1887c1008002a0002100050000000000100000001f1c42a4000a0032081b800060000000009100040000000001fc9e47430d344248035c0039000058100034000f0000000000000fffeadf896fe01a8005f800140000b0000148001040006200020000002fcffe2ef807f401a4001a2000fa0003800003600018000000080000007f71f7d7cc7fc10a0821400007d0000618000580000c0001c00008001100000fdffe779702c0003e0001840003e00003440004000040001c0020800001ffdb9a807c0801d70101a800038000060000100007000e004000007a800f40001b20003e00001800000c000020000e0040020000780000900000e000008000400038002008000001800018003c001c000b000c00007000c003802800000380780000003003))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1598373806 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1598373806-i))) (o:=0) H3M7.auth run (H3M7.sound 1598373806 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]
def holes : List ℕ := [1598052756]
private def offsets : List ℕ := [321050]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1594179503≤q) (high:q<1598373807) (ok:q∉holes) : AvoidRep H3M7.reserve 7 q := by
  have ne : 1598373806-q ∉ offsets := by
    simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at ok
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false];omega
  have c : joined batches ||| cut (listedBits 0 offsets) 4194304 = mask 4194304 := by decide +kernel
  have found := word_skip (entries batches) offsets (by rw [entries_eq];exact c) (q:=1598373806-q) (by omega) (by omega) ne
  simpa only [Nat.sub_zero,Nat.zero_add,Nat.sub_sub_self (show q≤1598373806 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part23

namespace OMA.FourthBoundary.PKVerified7Part24
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1598373807 1388933 4194304 256 (chooseRows H3M7.keys 68 0x3f7fdffeedffcdadffbc621f9d40000001e84414000000000000dd10440008008000000000003d8410280000000000000000000001e38001080000000000000000000000000f2103001000000000200000000000000000007722000004800200000400000000000000000d110044100010000000004000000000000000000e810422a000200020000a800000000000000000000007079881820200040004b00020020040000000010000000000792401800062c02400050002000010000001000100000000000003aa409c80352220200085400440001c000020000020000400020000000e53cb0ec144f0004400860800068000400000c000020004c00400000018fd220b89161a000000280001aa0000c40000c0000100006000038000000001725a08e098b30000c800490000908000bd0000400018000600000000007900ff811a00207b1000580000000001c000020001c0028000000017b00140000770000f0000060000060000000002801000c0001e0000190000340000900030000f001d0200000060000a000f00070003400000000e002400c00c000000a01e0000000d))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1599762739 1388933
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1599762739-i))) (o:=0) H3M7.auth run (H3M7.sound 1599762739 1388933 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1598373807≤q) (high:q<1599762740) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 1388933 := by decide +kernel
  have found := finish_words batches c (1599762739-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1599762739 by omega)] using found
end OMA.FourthBoundary.PKVerified7Part24

namespace OMA.FourthBoundary.PKReserve7Part0
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1417710511 4194304 4194304 256 (chooseRows H3M7.keys 8 0x3e0000008d5de0000000011084b0a56000000004404040404092553c00000002010800408202020a1253e00010080200800080401008002181036800000001000400010000800200084404c801200000000080008000300084009004408802020000000100010001000080008020409402c2092200000000001000100004000060000240000300508010000000000040010000800004000280000400012004a0104098000000004000200010000100004a00000400194000060018c05000000000020000800010000080000c000b480021000d1002cf008407100000000000200008000080001400003000131002ab0008808081a8c41c000000000200004000080003a0001ee00010c0034c403240006e404c01e0660000000000100001000018000d70007a20003da01d3a03c880ac0527a6e0001000020000580000f80005d000d58007770033001a01481f4428000040001700007f000dcf801dec000c52013b005a0a41e80a001fc8003cc003e4000f88038001ea0e0184ab200ed0009401f001f881600d140203b00700730330c3b04c050440580030c18c020d126d))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1421904814 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1421904814-i))) (o:=0) H3M7.auth run (H3M7.sound 1421904814 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1417710511≤q) (high:q<1421904815) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1421904814-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1421904814 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part0

namespace OMA.FourthBoundary.PKReserve7Part1
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1421904815 4194304 4194304 256 (chooseRows H3M7.keys 8 0x2000002000003e0000008d5dc0000000051084b0a57000004004404040404092553c0000008201080040820202461053800010080200800080401008002081060800000001000400010000800200180020200000000004008000800010002400000100421e00000000010001000100008000800c4020000830000000000000100010000400012000014002800000120800000000004001000080000c00008000440014201084088300000000004000200010000100000200090400200001238010d2c9000000000200008000100000800024001ac80090001c0000eb0000024000000000002000080000800024000070000220028800c1002001001910000000000000004000080000200011a00040000b5200621004b000ce010124000000000010000300002800064000b610005a0001000290008c08062000001000020000800001f800680000940004d000f280148020028e00000040000e80007d000dc680180000045401a000801a803200001950003b9c0382801b0806b002a402008483000f98018003e40080000209122202d808005c0441827044070405e000808820818d1001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1426099118 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1426099118-i))) (o:=0) H3M7.auth run (H3M7.sound 1426099118 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
def holes : List ℕ := [1423712395]
private def offsets : List ℕ := [2386723]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1421904815≤q) (high:q<1426099119) (ok:q∉holes) : AvoidRep H3M7.reserve 7 q := by
  have ne : 1426099118-q ∉ offsets := by
    simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at ok
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false];omega
  have c : joined batches ||| cut (listedBits 0 offsets) 4194304 = mask 4194304 := by decide +kernel
  have found := word_skip (entries batches) offsets (by rw [entries_eq];exact c) (q:=1426099118-q) (by omega) (by omega) ne
  simpa only [Nat.sub_zero,Nat.zero_add,Nat.sub_sub_self (show q≤1426099118 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part1

namespace OMA.FourthBoundary.PKReserve7Part2
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1426099119 4194304 4194304 256 (chooseRows H3M7.keys 9 0x1000005f00000046aef00000000288425852b0000020022020202020492a9e0000004100840020410101010869c00008040100400040200804001041411000000000800200008001400100040220080008000002004000400008002600081200408020000000008000800080004000400180000000002000000000000800080002000010001020001401000000c0000000002000800040000e000240000a0010701a00300610000000002000100008000080000000050200022004464020c08800000000010000400008000140002200071400000004e000640002018c000000000010000400004000160001c8005408016e0010806280900c0c000000000100002000040000b0001e5000280001102010a403a000640164920000000000080001800014001f2800380800fe90078000d0000a808310400008000100007c0000780028100042000328009c000600081e0790000020001b80006f0002de800893001aac00be207a0e00f880000ae800342e02da180d9201c181ce0682a24580032c001c01d801d800c8040a4103f00900310220813832038287680140415401860421))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1430293422 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1430293422-i))) (o:=0) H3M7.auth run (H3M7.sound 1430293422 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1426099119≤q) (high:q<1430293423) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1430293422-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1430293422 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part2

namespace OMA.FourthBoundary.PKReserve7Part3
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1430293423 4194304 4194304 256 (chooseRows H3M7.keys 7 0x4000004000057c0000211abb800000040a2109614ac000008008808080808124ba7800020104021000810404040430b400002010040100010080201002410000020000000200080002000100040010000048001000000801000100002001080220010000100000000002000200020001000100400000008201200000000000200020004800004000008001200008000000000000008002000100001800030000100004008940084800000000008000400020000200010400082800d20002580741504500000000040001000020000b0000280000b00011009e5805480030150000000000004000100001000078000ee0014240055401100240061c280000000000040000800010000300007a80018800060000fc0001800161070301000000400020001a00013000300000f400023a00211006000010320e0500002000000003200003f000b2c00380401c20024000f8044874180000008000f900016e00329200710000380002c40000250720100038a000d9e0035000200002000508380a8c00001e0001a40610072803403120000e102200a80f0300c0480e0819d40520035104180001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1434487726 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1434487726-i))) (o:=0) H3M7.auth run (H3M7.sound 1434487726 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1430293423≤q) (high:q<1434487727) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1434487726-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1434487726 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part3

namespace OMA.FourthBoundary.PKReserve7Part4
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1434487727 4194304 4194304 256 (chooseRows H3M7.keys 24 0x200000200002be0000108d5dc0000102051084b0a54000004004404040404092553c00010082010800408202020290d24000100802008000804010080020890a28000000010004000100008002000800510080400000040080008000100004021004000000090000000100010001000080088004802038004001000000000010001000140001200026c000000060082000000000004001000080005c0010800000000880100002000000000000400020001000030001c200080000404000400000200000000000020000800010000c80004400088800000003020048000005000000000000200008000180008400000000000008e0001a80ce0300180a00000000020000400008000e20003f2000d2001a10002000069001a10300a00000002000100009000078003a2001640001be002ec4028402a210868200001000020003480003c8007cc0035080071001a02044022025443000004000690001fc001d880065208070010194019c1803431800302400edc807e200160007a006c0174520038016000380075803a001101c01040e801c003004010060000004088000a083a8052d))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1438682030 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1438682030-i))) (o:=0) H3M7.auth run (H3M7.sound 1438682030 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1434487727≤q) (high:q<1438682031) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1438682030-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1438682030 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part4

namespace OMA.FourthBoundary.PKReserve7Part5
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1438682031 4194304 4194304 256 (chooseRows H3M7.keys 11 0x40000040000d7c0001211abb800082040a2109614bc000008008808080808124a27800020104021000850404240428a40000201004010001008020100143020008000000020008000a000100040010010208000000000801000100062001800000020800400000000002000200020005000100540089280000000000000000200020001800004000808010081180000000000020008002000100006800010010000090002800000000000000008000400020000a00014c000e800042001200014800840000000004000100002000110000200091d0012400014008800100842000000000004000100007000358001b20011a00052400c602800200202000000000040000800000003000007ec003a00070200091801c400000120002000000400000003200020000f14003a42006c100100005000540301e0420002000040003900001e001c1000d1000232001a001d00140a1000000008000fe0007fe007be001f0b2014882022001403443c4400049e001d0000f02002d200b000f8021001c0600350004200b8007a803802023081d801200e00c020000800909192004420b4500c8089))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1442876334 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1442876334-i))) (o:=0) H3M7.auth run (H3M7.sound 1442876334 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1438682031≤q) (high:q<1442876335) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1442876334-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1442876334 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part5

namespace OMA.FourthBoundary.PKReserve7Part6
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1442876335 4194304 4194304 256 (chooseRows H3M7.keys 1 0x1000001000035f00004846aef00020810288425852f0000220022020202020492a9e00208041008400604101010100280000080401004000402008140030610040000000008002000880004001010440000208000010020040004000880000086022040000120000020080008000800040000003400040090004000000040008000800020000100020a002500000580000000008002000800040000e0000400010002440084051301000000000200010000800008000110008800000000d400001e04240000000010000400018000a4000aa0012640092000e4002000040001000000000001000040002c000ca000590009000081c000000c0010004000000000001000020000c000ab0003a2000ca001f10003000063801c005c0b000020010000000008001780000f001e620009600000003c801200c47c000000800010003e80002b00038980608001d300098007201e0220510000020002a00003d0016a80074c0003a00017801e00909e020003e200072a0034c200c40020c03a00c018000840e420280030801e000700c084007540a40300180853004010304400300c0500006840009))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1447070638 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1447070638-i))) (o:=0) H3M7.auth run (H3M7.sound 1447070638 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1442876335≤q) (high:q<1447070639) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1447070638-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1447070638 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part6

namespace OMA.FourthBoundary.PKReserve7Part7
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1447070639 4194304 4194304 256 (chooseRows H3M7.keys 0 0x600006be0000908d5de0004102051084b0a5600004400440404040c093559800410082010800c182060e021455000010080200800580c01008000080000000000001000400010001808204202000800000002004008000800190000c1090249000000000000401000100010002800080c00400000c02000000000800100010003000042000604012f8000040800000001000400100008000240012800800004a0021a01000000000000040002000100013000112000424002000300800a2804000000000020000800050003d8001040040c800820059800420000002220000008000200008000d80029c00037001240034c1010103000700180000000000020000400038001ec003366001c00037000066000b1002080b41d4000400200010001e000368007cc003d7200548c06180068006f0184c0280001000020002b0001c5801f7e01e1000735101b300ea02006c00300000c001f80003d40021c0017ce000fca003b003a012024100007d7001ef400ebc005dc008c40780120206c2401e9106610760038401981813840f001000b0040108604807801c80060147280a2c002801))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1451264942 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1451264942-i))) (o:=0) H3M7.auth run (H3M7.sound 1451264942 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1447070639≤q) (high:q<1451264943) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1451264942-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1451264942 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part7

namespace OMA.FourthBoundary.PKReserve7Part8
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1451264943 4194304 4194304 256 (chooseRows H3M7.keys 10 0x80000380011af0001242357700010408144212ce9dc00011001101010101024955e0010402080420010208084808c7000000402008020022050042202882000040000080040010008400020008022000020000000080100200020000400010204240200080000000100400040004000600800c0000220008100000010020004000c004f0000c80020400080002041400000000400100040002000030010200001001000310020843000000000100008000400014000288000b00040000008000030800000000000800020001c0005e000c900181000a100365000c800224200400000200008000200006000e10006bc0028800d282004006402800a800000000000800010000e000c6000df7000742026128030200214202002a0410001000800040018c0017c000ed0000788016b1015500280018006038d20000400008003740007aa00750007ac00159000c8003040d81603810000d000770003f2801d70007c10003b60009400ec00008888003654005630024c0014f0025001f004c0834000073800b001c000e0806006006107c006d0240010423000018007380120618a028a0801))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1455459246 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1455459246-i))) (o:=0) H3M7.auth run (H3M7.sound 1455459246 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1451264943≤q) (high:q<1455459247) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1455459246-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1455459246 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part8

namespace OMA.FourthBoundary.PKReserve7Part9
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1455459247 4194304 4194304 256 (chooseRows H3M7.keys 12 0x200002c000c6bc0014908d5dc0004102051084b0a560000440044040404040965538004100820108004082120202101200001008020080008040100804a081400000002001000400010000800800080000000280002004008001800a10010000200210000000000004010001000500008008862000000100000400004008001000300034000220039000090204808206000000100040010000800024000a8001040001009280930400000000004000200010002900020200348c000080110804420480000002000200008000d0004580000400cee8103000e4c00c4201100a000000008000200008000d800180002cb000008034a080600086051918c400000000020001c00048004c60037f60059800d3c100c6a01ec8048a0b010000040020001000290005b801f5e006de1017500046400ba80740398f0a8000100006001f78001cf000aea00f00007fa803b801dc03e06004400003c00149800f3e00f91901f84000e9600b2003283a83a00000ff2007fea00b300003401aa005c0160c0c82100f800e70079b07d101a01c218c1d203a00f00c002a402a02041c900601c7a00e2c111))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1459653550 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1459653550-i))) (o:=0) H3M7.auth run (H3M7.sound 1459653550 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def b13 := make (eval% (slice 13)) (eval% (parts (slice 13))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1455459247≤q) (high:q<1459653551) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1459653550-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1459653550 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part9

namespace OMA.FourthBoundary.PKReserve7Part10
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1459653551 4194304 4194304 256 (chooseRows H3M7.keys 19 0x40000400005c0018d7c00a9211abb800882040a210b614ac002088008808080808124aa400082010402100081040c040400a0000020100401000102802000a0400100000000400200180002000900040c1000020000000040080100010020800000080310000002000000080200020016001100080c4000000008000000008010002000200048000240022080602000000000000000200080020005000708040100302000a00048202100000000200080004000200082000840000808061001080801014080000004000400010001200059000000028b0000400102001c8003000000000001000040001000330007100012600c58003110000000001f002000000000000400018000c000050002570009b001e60100c00010000f8416034000080040002000e000064003f00004c0003c600044002e000540001c041000200010002900003aa007b900380000ea80060003200c00a20820000f0004e2000eb803320000d80003da00170007084400080003b4880bc040158001840022000a00101018040068001e001f000f80800020210022400001b01000208090181000800806025090501))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1463847854 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1463847854-i))) (o:=0) H3M7.auth run (H3M7.sound 1463847854 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1459653551≤q) (high:q<1463847855) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1463847854-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1463847854 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part10

namespace OMA.FourthBoundary.PKReserve7Part11
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1463847855 4194304 4194304 256 (chooseRows H3M7.keys 26 0x80002b00031af8015242357700110408144212d295800411001101010101124954800104020804200d120808080c400000004020080a000201014820008100000000008004001003040002000800200400040000008010020002000440014100000024020000000010040004006400520000020010000002000000010020004000c000100004800103002080242011000000004001000400020001300006001000010101028081000001004001000080004003140002800080002842008c001a08010000000800080002000a40016200010002a6c062000070802120260010000000020000800020001200165000bcc01c100071000400160039004000000002000800130005a00063801c3d00377403c510019000e8001800aa4810001000800040028c00282003ec005a1000dc9001008060e01400403c0000004000680043400277e00bd0403a2001c0100c8007001a094020000015001cbc003a6405e11002a00007b2004c00020000001c000df8803ab80035400374806500320040303208008c2018003c0016000c0051c1007b004803c021046800002030c2100a441c80289))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1468042158 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1468042158-i))) (o:=0) H3M7.auth run (H3M7.sound 1468042158 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1463847855≤q) (high:q<1468042159) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1468042158-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1468042158 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part11

namespace OMA.FourthBoundary.PKReserve7Part12
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1468042159 4194304 4194304 256 (chooseRows H3M7.keys 3 0x40001580038d7801a9211abb800882040a210969eac082088008808080808524a84010820104025000810404040420e0001020100401002100822070004400220000004002012800820001000c0408101000000004400801000100006009084001000000800000000802000200020019005005a000001038800000008010002000a000280002400000004004000200000000002000800200010000a8001000010008900108030000000080200080004000200156001d040008880e0601110008078000000004000400010002800012001980039b103840008000198011c008080000010000400010005500040001f460061a00f5000638088032004000000401000400088006700029c01e68000a6001e40002c40074000d12538000000800400020000a003d2003e8403da20072e000ca801d000f80301a4000002000580076400119a01da8a05fa401ee480f0002840480203000001f8003a8003c6807ea80074a0003f8002700074074000c000fae401f30203f2003980040001f00201a0088007d000f801e200f80070820e0282aa06441e0180430c110100071900d070a20205800001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1472236462 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1472236462-i))) (o:=0) H3M7.auth run (H3M7.sound 1472236462 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1468042159≤q) (high:q<1472236463) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1472236462-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1472236462 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part12

namespace OMA.FourthBoundary.PKReserve7Part13
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1472236463 4194304 4194304 256 (chooseRows H3M7.keys 29 0x1000010000d6001e35e006a4846afe00220810288425852b02082200220202020204923800420804100840020412103012820000408040101400040200000000004000000081000800200008020400000202100000400011002004008400010000041004200000040000002008000800080004000000001100002000000082004000800180002000130000000090000010200000000080020008000400002020000008000000001008020000020080020001000080040800245000000000200040000010050000001000100004002480000c0006200300404100012000c404480960000000040001000040030c00a000015080f04002d00010002300c00021000010040010006e0011400eb4007941002c020092c0090001dc0022014008000020010001801fc8003140086000f4c0808300040001f4002c0180241000008001d003a08005a7c0738200c40007008010000600140308800000fe002a4000e5b01e880011000004b8009c843c40441028003ee1005fa000e400022001820074000258440001800028007800340018008b880098001406006018c804405041c20030380b00e1))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1476430766 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1476430766-i))) (o:=0) H3M7.auth run (H3M7.sound 1476430766 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1472236463≤q) (high:q<1476430767) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1476430766-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1476430766 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part13

namespace OMA.FourthBoundary.PKReserve7Part14
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1476430767 4194304 4194304 256 (chooseRows H3M7.keys 8 0x2000060005ae003c6bc00d4908d5de0044102051084b0a56041044004404040404092543008410082010800408202020010000008100802028000804004000000400000001020010024000100080000000300030000000220040080128000800200000280000001000000040100090015000c8080042040000000000000104008001000900500000000000000002000000000000100100040010010800608000000200000400080004000000040000040002000000001002402019000044001230084824000000002000200008007c0002980080403e100200001000000041000200000000080002000280046802780003800020000308800000c0018001c000002008002001cc0070000a0800f7c201df001320002e0803e0107a02a010040000000003002d200371007580035608011410045002c0006002c080000001000780017600184e01eca207500405000060001d002006014000017400c18003f8a00f90002200801e4000a8007500882430001fa000e46001c8001db0072400c040000081000500008000da8056003002c50003a0008009000021a00c00c183088060605201c248001))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1480625070 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1480625070-i))) (o:=0) H3M7.auth run (H3M7.sound 1480625070 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1476430767≤q) (high:q<1480625071) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1480625070-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1480625070 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part14

namespace OMA.FourthBoundary.PKReserve7Part15
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1480625071 4194304 4194304 256 (chooseRows H3M7.keys 26 0x8000300016b800f1af8035242357700110408144212c295850411001101010101024950002104020804200102080808000800002040200802004a111c10000000100008004080040010008400022000000000080080000880100200020002400000000000808000000000100400240004010200500800300800200000004100200040014000100002000c000400018000020000040040010004002a0000100400004000180000520908000001004001000080004000a400848000240004100408001002000000000800080006000900004200521015b000420005604090002000000000000200018000e0044200661000fc404880004a40048020004600a00000080200080065001dc003080025d0005f000600000c0802d9001700ac00000010008002c00e4000e1801e610099c00066000234002b203b00c0308800004003e801e72006d0007be40124400258420c800e01000180120000bd002c50008b500ff60008801001900044001000601a10000f60103c80006e000f000134002600c02061000328002e003c001e000c008084005070a20280081870020824704000201c1400003))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1484819374 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1484819374-i))) (o:=0) H3M7.auth run (H3M7.sound 1484819374 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1480625071≤q) (high:q<1484819375) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1484819374-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1484819374 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part15

namespace OMA.FourthBoundary.PKReserve7Part16
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1484819375 4194304 4194304 256 (chooseRows H3M7.keys 24 0x20002c000dac00bc6bc00d4908d5dc0844102051084b0a541410440044040404060924500084100820108004082001200000000081008020580008040000100000200000010200100040101000080001400400000400002200400800180c210048000004010000000001004010003000800108000040000020008000000104008001005b002280108000820410a000000400200410010004001002a8004040408000000001001c000000000004010004000e0011000090048420020200140006400000280c0000002000200038004e006998000400e4a00000001588028000400080000000080006000d801fd80353c014ae02d200018c000200620040000000402008002001c4002000284001d30001de201e8000640202d000ec02200000004002000b00787007c100f00001dd400526401808028810e0020020000001000fa00d62002bcb01f60206d0080f600170243c00300601020002fc01f58003cb403d00002500003c990210007c01006060007c8001fe0103d8403c000700008003004100200e8001e000f00040001003840003c000c00e00806184042081818580c0604201c29))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1489013678 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1489013678-i))) (o:=0) H3M7.auth run (H3M7.sound 1489013678 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1484819375≤q) (high:q<1489013679) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1489013678-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1489013678 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part16

namespace OMA.FourthBoundary.PKReserve7Part17
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1489013679 4194304 4194304 256 (chooseRows H3M7.keys 26 0xb80036b002f1af0075242357702110408144213c295050411003101010101026950002104020804200102880800000000002040a00802000a0300082400000000000840800400100004000200400000400000200008801002000a000041000020018020400000004010040044003400020008000804000010000000410020004000c0121000208054200608000000000001040040010004012200405008020a8000040003500c0000000100400100008004400744004020084080104005a000000802100000080008000a0050001204000c001bf0002000064000a8003400000000200200018002e00430015c40062840600002e0000080700078000000100802000800d30030200e2c01b4b0037f0006b2001ca802e8002a8082140000100080008039d801f92059c080773000f580031200fe002400607a0000004007f003f5000ee3a07f80014c000390007c000e00080200500000ff00776001fa201fa40019c00002b000cc001c00801010001e84007d8900fe000b4900e0003d00882070000340006c003e021c400841a18000f10060025020186182003070f300201214a0609))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1493207982 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1493207982-i))) (o:=0) H3M7.auth run (H3M7.sound 1493207982 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def b11 := make (eval% (slice 11)) (eval% (parts (slice 11))) (by decide +kernel)
private def b12 := make (eval% (slice 12)) (eval% (parts (slice 12))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1489013679≤q) (high:q<1493207983) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1493207982-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1493207982 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part17

namespace OMA.FourthBoundary.PKReserve7Part18
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1493207983 4194304 4194304 256 (chooseRows H3M7.keys 26 0x8001b80136b806f1af0075242357702110408144217829085041100110301010902490000210402080420010308080080000000204020080200020000100080000000000840800408100004020010080000000000000008801002018200200000008010000800000004401004000400440222000000004008000000000041002002400040409006800009000500000000100001040040010004002200281000080e0000110003c22100000001004001000c80044012840010000900001800020400100801000000080008000a0054400b1c0000104d00000000043001a2001000800000200200008005a00104011a2006c0803a0003480018206a00e9002000100802000800e6002400001000e9c00310000f00001a00025c000000ac0400001000000980358802ec00ec20010f0800c4080b0000a0000800c0700000004005d807f5800600007d1100200000900045000d00180200400003fd003b080162001b000018c000099000ce0016804010000034e4007a0001cc000d4800c000180080004008038108500034001a000841814400900080020020100002002040800400180880f09))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1497402286 4194304
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1497402286-i))) (o:=0) H3M7.auth run (H3M7.sound 1497402286 4194304 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def b4 := make (eval% (slice 4)) (eval% (parts (slice 4))) (by decide +kernel)
private def b5 := make (eval% (slice 5)) (eval% (parts (slice 5))) (by decide +kernel)
private def b6 := make (eval% (slice 6)) (eval% (parts (slice 6))) (by decide +kernel)
private def b7 := make (eval% (slice 7)) (eval% (parts (slice 7))) (by decide +kernel)
private def b8 := make (eval% (slice 8)) (eval% (parts (slice 8))) (by decide +kernel)
private def b9 := make (eval% (slice 9)) (eval% (parts (slice 9))) (by decide +kernel)
private def b10 := make (eval% (slice 10)) (eval% (parts (slice 10))) (by decide +kernel)
private def batches := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1493207983≤q) (high:q<1497402287) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 4194304 := by decide +kernel
  have found := finish_words batches c (1497402286-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1497402286 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part18

namespace OMA.FourthBoundary.PKReserve7Part19
open OMA.FourthBoundary.CompactWindows
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def data : Array ShortRec := eval% (mirroredShortRows (available H3M7.reserve) 68 7 1497402287 308224 4194304 256 (chooseIndices H3M7.keys #[0x150104010d01010323010c0a0602120303030e0f010f040f090108130e0b0e0a0816060101060108010a030401140d19,0x171c0f04091c1006101a1a0f181f030309010203020509010101010202030a020104111b01042004080c170204030e03,0x12131559013a0c120d05140d1c294b090a0e13130c0215031b090b0d0204510d0d04090104061e041402040e08230a0a,0xd1a1c07090a0a19133205070d0e3140040b0b1067040a0a1010115b060b0f100b73060c0e0e1101890a0e111114296610,0x10202020101020101070504060707020403020503020105050a020606040c040808060208070306130506090609050d,0x102010c030102010202010a0102010101040102020101010a0101020203030504]))
private def slice (i:ℕ) := data.extract (96*i) (96*(i+1))
private abbrev run := H3M7.run 1497710510 308224
private def parts (a:Array ShortRec) := proposed run a 32 3
private abbrev make := packWord (Q:=(fun i=>AvoidRep H3M7.reserve 7 (1497710510-i))) (o:=0) H3M7.auth run (H3M7.sound 1497710510 308224 (by decide +kernel)) 32 3
private def b0 := make (eval% (slice 0)) (eval% (parts (slice 0))) (by decide +kernel)
private def b1 := make (eval% (slice 1)) (eval% (parts (slice 1))) (by decide +kernel)
private def b2 := make (eval% (slice 2)) (eval% (parts (slice 2))) (by decide +kernel)
private def b3 := make (eval% (slice 3)) (eval% (parts (slice 3))) (by decide +kernel)
private def batches := [b0,b1,b2,b3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual (q:ℕ) (low:1497402287≤q) (high:q<1497710511) : AvoidRep H3M7.reserve 7 q := by
  have c : joined batches = mask 308224 := by decide +kernel
  have found := finish_words batches c (1497710510-q) (by omega) (by omega)
  simpa only [Nat.zero_add,Nat.sub_sub_self (show q≤1497710510 by omega)] using found
end OMA.FourthBoundary.PKReserve7Part19

namespace OMA.FourthBoundary.PKFullReservedLow8
open OMA.FourthBoundary

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem seed : ReservedLow8.Seed := by
  intro q lo hi ok
  by_cases b0:q<1421904815
  · exact PKReserve7Part0.actual q (by omega) b0
  by_cases b1:q<1426099119
  · exact PKReserve7Part1.actual q (by omega) b1 (by simpa [PKReserve7Part1.holes] using ok)
  by_cases b2:q<1430293423
  · exact PKReserve7Part2.actual q (by omega) b2
  by_cases b3:q<1434487727
  · exact PKReserve7Part3.actual q (by omega) b3
  by_cases b4:q<1438682031
  · exact PKReserve7Part4.actual q (by omega) b4
  by_cases b5:q<1442876335
  · exact PKReserve7Part5.actual q (by omega) b5
  by_cases b6:q<1447070639
  · exact PKReserve7Part6.actual q (by omega) b6
  by_cases b7:q<1451264943
  · exact PKReserve7Part7.actual q (by omega) b7
  by_cases b8:q<1455459247
  · exact PKReserve7Part8.actual q (by omega) b8
  by_cases b9:q<1459653551
  · exact PKReserve7Part9.actual q (by omega) b9
  by_cases b10:q<1463847855
  · exact PKReserve7Part10.actual q (by omega) b10
  by_cases b11:q<1468042159
  · exact PKReserve7Part11.actual q (by omega) b11
  by_cases b12:q<1472236463
  · exact PKReserve7Part12.actual q (by omega) b12
  by_cases b13:q<1476430767
  · exact PKReserve7Part13.actual q (by omega) b13
  by_cases b14:q<1480625071
  · exact PKReserve7Part14.actual q (by omega) b14
  by_cases b15:q<1484819375
  · exact PKReserve7Part15.actual q (by omega) b15
  by_cases b16:q<1489013679
  · exact PKReserve7Part16.actual q (by omega) b16
  by_cases b17:q<1493207983
  · exact PKReserve7Part17.actual q (by omega) b17
  by_cases b18:q<1497402287
  · exact PKReserve7Part18.actual q (by omega) b18
  exact PKReserve7Part19.actual q (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem actual (q : ℕ) (lo : 1417710521≤q) (hi : q≤1949626369) : QRep 8 q := ReservedLow8.original8 seed q lo hi
end OMA.FourthBoundary.PKFullReservedLow8

namespace OMA.FourthBoundary.PKComplete7Edge
open OMA.FourthBoundary
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem seed (q : ℕ) (lo : 1417710511≤q) (hi : q≤1599762739) (ok : q∉ExtendedSeven.exceptions) : AvoidRep ReservedLow8.reserve 7 q := by
  by_cases early : q≤1497710510
  · apply PKFullReservedLow8.seed q lo early
    intro eq
    apply ok
    simp [ExtendedSeven.exceptions,eq]
  by_cases h0:q<1501904815
  · exact PKVerified7Part0.actual q (by omega) h0
  by_cases h1:q<1506099119
  · exact PKVerified7Part1.actual q (by omega) h1
  by_cases h2:q<1510293423
  · exact PKVerified7Part2.actual q (by omega) h2
  by_cases h3:q<1514487727
  · exact PKVerified7Part3.actual q (by omega) h3 (by simp only [ExtendedSeven.exceptions,List.mem_cons,List.not_mem_nil,or_false] at ok; simp only [PKVerified7Part3.holes,List.mem_cons,List.not_mem_nil,or_false];omega)
  by_cases h4:q<1518682031
  · exact PKVerified7Part4.actual q (by omega) h4
  by_cases h5:q<1522876335
  · exact PKVerified7Part5.actual q (by omega) h5
  by_cases h6:q<1527070639
  · exact PKVerified7Part6.actual q (by omega) h6
  by_cases h7:q<1531264943
  · exact PKVerified7Part7.actual q (by omega) h7
  by_cases h8:q<1535459247
  · exact PKVerified7Part8.actual q (by omega) h8
  by_cases h9:q<1539653551
  · exact PKVerified7Part9.actual q (by omega) h9
  by_cases h10:q<1543847855
  · exact PKVerified7Part10.actual q (by omega) h10
  by_cases h11:q<1548042159
  · exact PKVerified7Part11.actual q (by omega) h11
  by_cases h12:q<1552236463
  · exact PKVerified7Part12.actual q (by omega) h12
  by_cases h13:q<1556430767
  · exact PKVerified7Part13.actual q (by omega) h13
  by_cases h14:q<1560625071
  · exact PKVerified7Part14.actual q (by omega) h14
  by_cases h15:q<1564819375
  · exact PKVerified7Part15.actual q (by omega) h15
  by_cases h16:q<1569013679
  · exact PKVerified7Part16.actual q (by omega) h16
  by_cases h17:q<1573207983
  · exact PKVerified7Part17.actual q (by omega) h17
  by_cases h18:q<1577402287
  · exact PKVerified7Part18.actual q (by omega) h18 (by simp only [ExtendedSeven.exceptions,List.mem_cons,List.not_mem_nil,or_false] at ok; simp only [PKVerified7Part18.holes,List.mem_cons,List.not_mem_nil,or_false];omega)
  by_cases h19:q<1581596591
  · exact PKVerified7Part19.actual q (by omega) h19
  by_cases h20:q<1585790895
  · exact PKVerified7Part20.actual q (by omega) h20
  by_cases h21:q<1589985199
  · exact PKVerified7Part21.actual q (by omega) h21
  by_cases h22:q<1594179503
  · exact PKVerified7Part22.actual q (by omega) h22
  by_cases h23:q<1598373807
  · exact PKVerified7Part23.actual q (by omega) h23 (by simp only [ExtendedSeven.exceptions,List.mem_cons,List.not_mem_nil,or_false] at ok; simp only [PKVerified7Part23.holes,List.mem_cons,List.not_mem_nil,or_false];omega)
  exact PKVerified7Part24.actual q (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem actual (q : ℕ) (lo : 1417710521≤q) (hi : q<1599762740) : QRep 7 q :=
  ExtendedSeven.with_holes seed q lo (by omega)
end OMA.FourthBoundary.PKComplete7Edge

namespace OMA.FourthBoundary

theorem compact_four_quotient_windows :
    ∀ k q : ℕ,5≤k → k≤8 → (if k≤6 then 1417710522 else 1417710521)≤q →
      q≤(if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
      QRep k q ∨ QRep (k+65) q :=
  four_edge_criterion PKComplete69.seed PKFullReservedLow8.seed PKComplete71Edge.actual PKComplete7Edge.actual

end OMA.FourthBoundary

namespace OMA.FourthBoundary
private theorem prime_scale {p : ℕ} (pr : p.Prime) (large : 7 ≤ p) : p^4 = 240*(p^4/240)+1 := by
  have cop (q : ℕ) (small : q=2 ∨ q=3 ∨ q=5) : ¬ q ∣ p := by
    intro dvd
    have := (Nat.dvd_prime_two_le pr (show 2 ≤ q by omega)).mp dvd
    omega
  have units : ∀ t : Fin 240, ¬ 2 ∣ t.val → ¬ 3 ∣ t.val → ¬ 5 ∣ t.val → t.val^4%240=1 := by
    set_option maxRecDepth 20000 in decide
  have modp (q : ℕ) (h : q=2 ∨ q=3 ∨ q=5) : ¬ q ∣ p%240 := by
    have divisor : q ∣ 240 := by rcases h with rfl | rfl | rfl <;> decide
    exact fun hmod => cop q h ((Nat.dvd_mod_iff divisor).mp hmod)
  have unit := units ⟨p%240,Nat.mod_lt _ (by decide)⟩ (modp 2 (by simp)) (modp 3 (by simp)) (modp 5 (by simp))
  have congruence := (Nat.mod_modEq p 240).symm.pow 4
  change p^4%240 = (p%240)^4%240 at congruence
  change (p%240)^4%240=1 at unit
  omega

private theorem scale_witness {j q : ℕ} (h : QRep j q) :
    ∃ s : Finset ℕ, (∀ p∈s,p.Prime ∧ 7≤p) ∧ s.card=j ∧ (∑p∈s,p^4)=240*q+s.card := by
  obtain ⟨s,pr,c,eq⟩ := h
  refine ⟨s,pr,c,?_⟩
  calc
    (∑p∈s,p^4) = ∑p∈s,(240*w p+1) := Finset.sum_congr rfl fun p hp => prime_scale (pr p hp).1 (pr p hp).2
    _ = 240*(∑p∈s,w p)+s.card := by rw [Finset.sum_add_distrib,Finset.mul_sum];simp
    _ = 240*q+s.card := by rw [eq]

theorem four_window_power_sums :
    ∀ k q : ℕ, 5≤k → k≤8 → (if k≤6 then 1417710522 else 1417710521)≤q →
       q≤(if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
       ∃ s : Finset ℕ, (∀ p∈s,p.Prime ∧ 7≤p) ∧ (s.card=k ∨ s.card=k+65) ∧ (∑p∈s,p^4)=240*q+s.card := by
  intro k q h₁ h₂ h₃ h₄
  rcases compact_four_quotient_windows k q h₁ h₂ h₃ h₄ with h|h
  · obtain ⟨s,pr,c,eq⟩ := scale_witness h
    exact ⟨s,pr,Or.inl c,eq⟩
  · obtain ⟨s,pr,c,eq⟩ := scale_witness h
    exact ⟨s,pr,Or.inr c,eq⟩
end OMA.FourthBoundary

/-!

The quotient of a prime fourth power by 240 is used as a subset-sum weight.
Two fixed-cardinality intervals and their complements start the calculation.
For each new prime and cardinality, the intervals from skipping and taking
the prime are merged where they overlap or meet. The two widest intervals
are retained. Lean checks each transition and verifies coverage for all 240
residues after adjoining subsets of the small primes 2, 3 and 5.
-/

namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end FourthQuotientCount
namespace FourthQuotientCount.DAG
open Finset

structure Band where
  n : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def empty : Band := ⟨0,0,1,0⟩

def Good (w : ℕ → ℕ) (b : Band) : Prop :=
  ∀ q, b.lo ≤ q → q ≤ b.hi → Reach w (range b.n) b.k q

theorem empty_good (w : ℕ → ℕ) : Good w empty := by
  intro q lhs rhs
  change 1 ≤ q at lhs
  change q ≤ 0 at rhs
  omega

def flip (w : ℕ → ℕ) (b : Band) : Band :=
  let total := ∑ i ∈ range b.n, w i
  if b.lo ≤ b.hi ∧ b.hi ≤ total then ⟨b.n,b.n-b.k,total-b.hi,total-b.lo⟩ else empty

theorem flip_good {w : ℕ → ℕ} {b : Band} (h : Good w b) : Good w (flip w b) := by
  dsimp only [flip]
  split
  · rename_i ok
    intro q hq htop
    let total := ∑ i ∈ range b.n, w i
    change total-b.hi ≤ q at hq
    change q ≤ total-b.lo at htop
    change b.lo ≤ b.hi ∧ b.hi ≤ total at ok
    obtain ⟨s,sub,card,wt⟩ := h (total-q) (by omega) (by omega)
    have hs := Finset.sum_sdiff (f := w) sub
    change (∑ i ∈ range b.n \ s, w i) + (∑ i ∈ s, w i) = total at hs
    refine ⟨range b.n \ s, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub,Finset.card_range,card]
    · omega
  · exact empty_good w

theorem on_larger_prefix {w : ℕ → ℕ} {i j k q : ℕ} (smaller : i ≤ j)
    (h : Reach w (range i) k q) : Reach w (range j) k q := by
  obtain ⟨s,sub,card,sum⟩ := h
  exact ⟨s,sub.trans (Finset.range_mono smaller),card,sum⟩

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG
open Finset

private def extras : List (ℕ × Finset ℕ) :=
  [(0,∅),(16,{2}),(81,{3}),(97,{2,3}),(625,{5}),(641,{2,5}),(706,{3,5}),(722,{2,3,5})]

def allowed (e : ℕ) := e ∈ extras.map Prod.fst

instance (e : ℕ) : Decidable (allowed e) := inferInstanceAs (Decidable (e ∈ extras.map Prod.fst))

def Supported (C m : ℕ) := ∃ s ⊆ C.primesLE, m = ∑ p ∈ s, p^4

theorem add_early {C k q e : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ C) (wt : (∑ p ∈ S,p^4) = 240*q+k)
    (choice : allowed e) (smallEnough : 5 ≤ C) : Supported C (240*q+k+e) := by
  obtain ⟨⟨x,T⟩,member,eq⟩ := List.mem_map.mp choice
  change x=e at eq
  subst x
  have allok : extras.all (fun z => decide (z.2 ⊆ ({2,3,5} : Finset ℕ) ∧ (∑ p ∈ z.2,p^4) = z.1)) = true := by decide
  obtain ⟨sub,sm⟩ := of_decide_eq_true (List.all_eq_true.mp allok (e,T) member)
  have smallPr : ({2,3,5} : Finset ℕ) ⊆ (5 : ℕ).primesLE := by decide
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun p hp ht => by
    have lower := (pr p hp).2.1
    have upper := Nat.le_of_mem_primesLE (smallPr (sub ht))
    omega
  refine ⟨S ∪ T, Finset.union_subset ?_ (sub.trans (smallPr.trans (Nat.primesLE_mono smallEnough))), ?_⟩
  · exact fun p hp => Nat.mem_primesLE.mpr ⟨(pr p hp).2.2,(pr p hp).1⟩
  · rw [Finset.sum_union dis,wt,sm]

theorem indexed_sum {primes w : ℕ → ℕ} {N C n k q e : ℕ} (hn : n ≤ N)
    (pr : ∀ i < N, (primes i).Prime ∧ 7 ≤ primes i ∧ primes i ≤ C ∧ (primes i)^4 = 240*w i+1)
    (inj : ∀ i < N, ∀ j < N, primes i = primes j → i = j)
    (h : Reach w (range n) k q) (choice : allowed e) (smallEnough : 5 ≤ C) : Supported C (240*q+k+e) := by
  obtain ⟨s,hs,card,sum⟩ := h
  have lim (i : ℕ) (hi : i ∈ s) : i < N := (Finset.mem_range.mp (hs hi)).trans_le hn
  apply add_early (S := s.image primes) _ _ choice smallEnough
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(pr i (lim i hi)).1,(pr i (lim i hi)).2.1,(pr i (lim i hi)).2.2.1⟩
  · rw [Finset.sum_image (fun i hi j hj eq => inj i (lim i hi) j (lim j hj) eq)]
    calc
      _ = ∑ i ∈ s, (240*w i+1) := Finset.sum_congr rfl (fun i hi => (pr i (lim i hi)).2.2.2)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum,sum]; simp [card]

abbrev Segment := ℕ × ℕ

def intervalCheck : List Segment → ℕ → ℕ → Bool
  | [], lo, hi => decide (hi < lo)
  | (a,b)::tail, lo, hi => decide (hi<lo) || (decide (a≤lo) && intervalCheck tail (max lo (b+1)) hi)

theorem intervalCheck_sound {F : ℕ → Prop} {segments : List Segment}
    (ok : ∀ I ∈ segments, ∀ q, I.1 ≤ q → q ≤ I.2 → F q) {lo hi : ℕ}
    (check : intervalCheck segments lo hi = true) : ∀ q, lo ≤ q → q ≤ hi → F q := by
  intro q left right
  induction segments generalizing lo with
  | nil => simp [intervalCheck] at check; omega
  | cons s tail ih =>
    obtain ⟨a,b⟩ := s
    have good : ¬ hi < lo := by omega
    simp only [intervalCheck,decide_eq_false good,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at check
    by_cases inside : q ≤ b
    · exact ok (a,b) List.mem_cons_self q (check.1.trans left) inside
    · apply ih (fun I hI => ok I (List.mem_cons_of_mem _ hI)) check.2
      omega

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG.Audit.Data
open Finset

def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240

end FourthQuotientCount.DAG.Audit.Data

namespace FourthQuotientCount.DAG.Audit.Broad
open Finset Data
abbrev Ranges := List (ℕ × ℕ)
abbrev Row := List Ranges

def Valid (w : ℕ → ℕ) (n k : ℕ) (I : ℕ × ℕ) : Prop :=
  Good w ⟨n,k,I.1,I.2⟩

def RowGood (w : ℕ → ℕ) (n : ℕ) (row : Row) : Prop :=
  ∀ k, ∀ I ∈ row[k]?.getD [], Valid w n k I

def insertRange (out : Ranges) (I : ℕ × ℕ) : Ranges :=
  match out with
  | [] => [I]
  | J :: tail =>
    if I.1 ≤ I.2 ∧ J.1 ≤ J.2 ∧ I.1 ≤ J.2+1 ∧ J.1 ≤ I.2+1 then
      (min I.1 J.1,max I.2 J.2) :: tail
    else I :: J :: tail

theorem insertRange_good {w : ℕ → ℕ} {n k : ℕ} {out : Ranges} {I : ℕ × ℕ}
    (old : ∀ J ∈ out, Valid w n k J) (newRange : Valid w n k I) :
    ∀ J ∈ insertRange out I, Valid w n k J := by
  cases out with
  | nil => simpa [insertRange] using newRange
  | cons J tail =>
    simp only [insertRange]
    split
    · rename_i touch
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · have head := old J List.mem_cons_self
        intro q h₁ h₂
        change min I.1 J.1 ≤ q at h₁
        change q ≤ max I.2 J.2 at h₂
        by_cases hi : I.1 ≤ q ∧ q ≤ I.2
        · exact newRange q hi.1 hi.2
        · exact head q (by change J.1 ≤ q; omega) (by change q ≤ J.2; omega)
      · exact old b (List.mem_cons_of_mem _ h)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact newRange
      · exact old b h

def orderedInsert (first : Segment → Segment → Bool) (v : Segment) : Ranges → Ranges
  | [] => [v]
  | x :: xs => if first v x then v :: x :: xs else x :: orderedInsert first v xs

def ordered (first : Segment → Segment → Bool) (xs : Ranges) : Ranges :=
  xs.foldr (orderedInsert first) []

theorem mem_orderedInsert (f : Segment → Segment → Bool) (v I : Segment) (xs : Ranges) :
    I ∈ orderedInsert f v xs ↔ I = v ∨ I ∈ xs := by
  induction xs with
  | nil => simp [orderedInsert]
  | cons x xs ih =>
    by_cases h : f v x <;> simp [orderedInsert,h,ih,or_left_comm]

theorem mem_ordered (f : Segment → Segment → Bool) (I : Segment) (xs : Ranges) :
    I ∈ ordered f xs ↔ I ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [ordered,List.foldr_cons,mem_orderedInsert,List.mem_cons] using
      (or_congr_right (a := I=x) ih)

def selectRanges (inbox : Ranges) : Ranges :=
  let sorted := ordered (fun a b => a.1 ≤ b.1) inbox
  let united := sorted.foldl insertRange []
  (ordered (fun a b => b.2-b.1 ≤ a.2-a.1) united).take 2

theorem selectRanges_good {w : ℕ → ℕ} {n k : ℕ} {inbox : Ranges}
    (old : ∀ I ∈ inbox, Valid w n k I) :
    ∀ I ∈ selectRanges inbox, Valid w n k I := by
  have fold (items acc : Ranges) (ha : ∀ I ∈ acc, Valid w n k I)
      (hi : ∀ I ∈ items, Valid w n k I) :
      ∀ I ∈ items.foldl insertRange acc, Valid w n k I := by
    induction items generalizing acc with
    | nil => exact ha
    | cons I rest ih =>
      exact ih _ (insertRange_good ha (hi _ List.mem_cons_self))
        (fun J h => hi J (List.mem_cons_of_mem _ h))
  intro I hI
  apply fold (ordered (fun a b => a.1 ≤ b.1) inbox) [] (by simp)
    (fun J h => old J ((mem_ordered _ _ _).mp h)) I
  exact (mem_ordered _ _ _).mp (List.mem_of_mem_take hI)

def beginnings (w : ℕ → ℕ) : List Band :=
  let a : Band := ⟨51,11,1796974,75850871⟩
  let b : Band := ⟨72,8,15976560,220000000⟩
  [a,flip w a,b,flip w b]

def added (starts : List Band) (n k : ℕ) : Ranges :=
  (starts.filter (fun b => b.n=n ∧ b.k=k)).map (fun b => (b.lo,b.hi))

def stepCell (w : ℕ → ℕ) (starts : List Band) (n k : ℕ) (old : Row) : Ranges :=
  let kept := old[k]?.getD []
  let took := if k=0 then [] else
    (old[k-1]?.getD []).map (fun I => (I.1+w n,I.2+w n))
  selectRanges (kept ++ took ++ added starts (n+1) k)

def advanceRow (w : ℕ → ℕ) (starts : List Band) (n : ℕ) (old : Row) : Row :=
  (List.range (n+2)).map (fun k => stepCell w starts n k old)

theorem advanceRow_good {w : ℕ → ℕ} {starts : List Band} {n : ℕ} {old : Row}
    (fresh : ∀ b ∈ starts, Good w b) (sound : RowGood w n old) :
    RowGood w (n+1) (advanceRow w starts n old) := by
  intro k I hi
  by_cases hk : k < n+2
  · have eq : (advanceRow w starts n old)[k]?.getD [] = stepCell w starts n k old := by
      simp [advanceRow,hk]
    rw [eq] at hi
    apply selectRanges_good (inbox := _) _ I hi
    intro J hJ
    simp only [List.mem_append] at hJ
    rcases hJ with (keep | take) | start
    · intro q h₁ h₂
      exact on_larger_prefix (Nat.le_succ n) (sound k J keep q h₁ h₂)
    · by_cases zero : k=0
      · simp [zero] at take
      · simp only [if_neg zero,List.mem_map] at take
        obtain ⟨a,ha,rfl⟩ := take
        intro q h₁ h₂
        change a.1+w n ≤ q at h₁
        change q ≤ a.2+w n at h₂
        change Reach w (range (n+1)) k q
        have eqk : k = (k-1)+1 := by omega
        rw [Finset.range_add_one,eqk,reach_step (by simp)]
        exact Or.inr ⟨by omega,sound (k-1) a ha (q-w n) (by change a.1 ≤ q-w n; omega)
          (by change q-w n ≤ a.2; omega)⟩
    · simp only [added,List.mem_map,List.mem_filter,decide_eq_true_eq] at start
      obtain ⟨b,⟨hb,hn,hk'⟩,rfl⟩ := start
      rw [←hn,←hk']
      exact fresh b hb
  · have no : (advanceRow w starts n old)[k]? = none :=
      List.getElem?_eq_none (by simpa [advanceRow] using Nat.le_of_not_gt hk)
    simp [no] at hi

end FourthQuotientCount.DAG.Audit.Broad

namespace FourthQuotientCount.DAG.Audit.Broad
open Finset Data

private def A : Band := ⟨51,11,1796974,75850871⟩
private def B : Band := ⟨72,8,15976560,220000000⟩
private def A' : Band := ⟨51,40,80808448,154862345⟩
private def B' : Band := ⟨72,64,887161744,1091185184⟩
private def starts : List Band := [A,A',B,B']

def Initial : Prop := Good weight ⟨51,11,1796974,75850871⟩ ∧
  Good weight ⟨72,8,15976560,220000000⟩

private theorem seedsGood (h : Initial) : ∀ I ∈ starts, Good weight I := by
  intro I hi
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact h.1
  · have eq : A' = flip weight A := by decide +kernel
    exact eq.symm ▸ flip_good h.1
  · exact h.2
  · have eq : B' = flip weight B := by decide +kernel
    exact eq.symm ▸ flip_good h.2

private theorem checkedAdvance {n : ℕ} {old row : Row} (oldOK : Initial → RowGood weight n old)
    (eq : row = advanceRow weight starts n old) (h : Initial) : RowGood weight (n+1) row :=
  eq.symm ▸ advanceRow_good (seedsGood h) (oldOK h)

private def r50 : Row := []
private theorem h50 (_ : Initial) : RowGood weight 50 r50 := by
  intro k I me
  simp [r50] at me

private def r51 : Row := eval% (advanceRow weight starts 50 r50)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h51 : Initial → RowGood weight 51 r51 := checkedAdvance h50 (by decide +kernel)
private def r52 : Row := eval% (advanceRow weight starts 51 r51)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h52 : Initial → RowGood weight 52 r52 := checkedAdvance h51 (by decide +kernel)
private def r53 : Row := eval% (advanceRow weight starts 52 r52)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h53 : Initial → RowGood weight 53 r53 := checkedAdvance h52 (by decide +kernel)
private def r54 : Row := eval% (advanceRow weight starts 53 r53)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h54 : Initial → RowGood weight 54 r54 := checkedAdvance h53 (by decide +kernel)
private def r55 : Row := eval% (advanceRow weight starts 54 r54)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h55 : Initial → RowGood weight 55 r55 := checkedAdvance h54 (by decide +kernel)
private def r56 : Row := eval% (advanceRow weight starts 55 r55)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h56 : Initial → RowGood weight 56 r56 := checkedAdvance h55 (by decide +kernel)
private def r57 : Row := eval% (advanceRow weight starts 56 r56)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h57 : Initial → RowGood weight 57 r57 := checkedAdvance h56 (by decide +kernel)
private def r58 : Row := eval% (advanceRow weight starts 57 r57)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h58 : Initial → RowGood weight 58 r58 := checkedAdvance h57 (by decide +kernel)
private def r59 : Row := eval% (advanceRow weight starts 58 r58)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h59 : Initial → RowGood weight 59 r59 := checkedAdvance h58 (by decide +kernel)
private def r60 : Row := eval% (advanceRow weight starts 59 r59)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h60 : Initial → RowGood weight 60 r60 := checkedAdvance h59 (by decide +kernel)
private def r61 : Row := eval% (advanceRow weight starts 60 r60)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h61 : Initial → RowGood weight 61 r61 := checkedAdvance h60 (by decide +kernel)
private def r62 : Row := eval% (advanceRow weight starts 61 r61)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h62 : Initial → RowGood weight 62 r62 := checkedAdvance h61 (by decide +kernel)
private def r63 : Row := eval% (advanceRow weight starts 62 r62)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h63 : Initial → RowGood weight 63 r63 := checkedAdvance h62 (by decide +kernel)
private def r64 : Row := eval% (advanceRow weight starts 63 r63)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h64 : Initial → RowGood weight 64 r64 := checkedAdvance h63 (by decide +kernel)
private def r65 : Row := eval% (advanceRow weight starts 64 r64)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h65 : Initial → RowGood weight 65 r65 := checkedAdvance h64 (by decide +kernel)
private def r66 : Row := eval% (advanceRow weight starts 65 r65)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h66 : Initial → RowGood weight 66 r66 := checkedAdvance h65 (by decide +kernel)
private def r67 : Row := eval% (advanceRow weight starts 66 r66)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h67 : Initial → RowGood weight 67 r67 := checkedAdvance h66 (by decide +kernel)
private def r68 : Row := eval% (advanceRow weight starts 67 r67)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h68 : Initial → RowGood weight 68 r68 := checkedAdvance h67 (by decide +kernel)
private def r69 : Row := eval% (advanceRow weight starts 68 r68)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h69 : Initial → RowGood weight 69 r69 := checkedAdvance h68 (by decide +kernel)
private def r70 : Row := eval% (advanceRow weight starts 69 r69)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h70 : Initial → RowGood weight 70 r70 := checkedAdvance h69 (by decide +kernel)
private def r71 : Row := eval% (advanceRow weight starts 70 r70)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h71 : Initial → RowGood weight 71 r71 := checkedAdvance h70 (by decide +kernel)
private def r72 : Row := eval% (advanceRow weight starts 71 r71)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h72 : Initial → RowGood weight 72 r72 := checkedAdvance h71 (by decide +kernel)
private def r73 : Row := eval% (advanceRow weight starts 72 r72)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h73 : Initial → RowGood weight 73 r73 := checkedAdvance h72 (by decide +kernel)
private def r74 : Row := eval% (advanceRow weight starts 73 r73)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h74 : Initial → RowGood weight 74 r74 := checkedAdvance h73 (by decide +kernel)
private def r75 : Row := eval% (advanceRow weight starts 74 r74)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h75 : Initial → RowGood weight 75 r75 := checkedAdvance h74 (by decide +kernel)
private def r76 : Row := eval% (advanceRow weight starts 75 r75)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h76 : Initial → RowGood weight 76 r76 := checkedAdvance h75 (by decide +kernel)
private def r77 : Row := eval% (advanceRow weight starts 76 r76)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h77 : Initial → RowGood weight 77 r77 := checkedAdvance h76 (by decide +kernel)
private def r78 : Row := eval% (advanceRow weight starts 77 r77)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h78 : Initial → RowGood weight 78 r78 := checkedAdvance h77 (by decide +kernel)
private def r79 : Row := eval% (advanceRow weight starts 78 r78)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h79 : Initial → RowGood weight 79 r79 := checkedAdvance h78 (by decide +kernel)
private def r80 : Row := eval% (advanceRow weight starts 79 r79)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h80 : Initial → RowGood weight 80 r80 := checkedAdvance h79 (by decide +kernel)
private def r81 : Row := eval% (advanceRow weight starts 80 r80)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h81 : Initial → RowGood weight 81 r81 := checkedAdvance h80 (by decide +kernel)
private def r82 : Row := eval% (advanceRow weight starts 81 r81)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h82 : Initial → RowGood weight 82 r82 := checkedAdvance h81 (by decide +kernel)
private def r83 : Row := eval% (advanceRow weight starts 82 r82)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h83 : Initial → RowGood weight 83 r83 := checkedAdvance h82 (by decide +kernel)
private def r84 : Row := eval% (advanceRow weight starts 83 r83)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h84 : Initial → RowGood weight 84 r84 := checkedAdvance h83 (by decide +kernel)
private def r85 : Row := eval% (advanceRow weight starts 84 r84)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h85 : Initial → RowGood weight 85 r85 := checkedAdvance h84 (by decide +kernel)
private def r86 : Row := eval% (advanceRow weight starts 85 r85)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h86 : Initial → RowGood weight 86 r86 := checkedAdvance h85 (by decide +kernel)
private def r87 : Row := eval% (advanceRow weight starts 86 r86)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h87 : Initial → RowGood weight 87 r87 := checkedAdvance h86 (by decide +kernel)
private def r88 : Row := eval% (advanceRow weight starts 87 r87)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h88 : Initial → RowGood weight 88 r88 := checkedAdvance h87 (by decide +kernel)
private def r89 : Row := eval% (advanceRow weight starts 88 r88)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h89 : Initial → RowGood weight 89 r89 := checkedAdvance h88 (by decide +kernel)
private def r90 : Row := eval% (advanceRow weight starts 89 r89)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h90 : Initial → RowGood weight 90 r90 := checkedAdvance h89 (by decide +kernel)
private def r91 : Row := eval% (advanceRow weight starts 90 r90)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h91 : Initial → RowGood weight 91 r91 := checkedAdvance h90 (by decide +kernel)
private def r92 : Row := eval% (advanceRow weight starts 91 r91)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h92 : Initial → RowGood weight 92 r92 := checkedAdvance h91 (by decide +kernel)
private def r93 : Row := eval% (advanceRow weight starts 92 r92)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h93 : Initial → RowGood weight 93 r93 := checkedAdvance h92 (by decide +kernel)
private def r94 : Row := eval% (advanceRow weight starts 93 r93)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h94 : Initial → RowGood weight 94 r94 := checkedAdvance h93 (by decide +kernel)
private def r95 : Row := eval% (advanceRow weight starts 94 r94)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h95 : Initial → RowGood weight 95 r95 := checkedAdvance h94 (by decide +kernel)
private def r96 : Row := eval% (advanceRow weight starts 95 r95)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h96 : Initial → RowGood weight 96 r96 := checkedAdvance h95 (by decide +kernel)
private def r97 : Row := eval% (advanceRow weight starts 96 r96)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h97 : Initial → RowGood weight 97 r97 := checkedAdvance h96 (by decide +kernel)
private def r98 : Row := eval% (advanceRow weight starts 97 r97)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h98 : Initial → RowGood weight 98 r98 := checkedAdvance h97 (by decide +kernel)
private def r99 : Row := eval% (advanceRow weight starts 98 r98)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h99 : Initial → RowGood weight 99 r99 := checkedAdvance h98 (by decide +kernel)
private def r100 : Row := eval% (advanceRow weight starts 99 r99)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h100 : Initial → RowGood weight 100 r100 := checkedAdvance h99 (by decide +kernel)
private def r101 : Row := eval% (advanceRow weight starts 100 r100)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h101 : Initial → RowGood weight 101 r101 := checkedAdvance h100 (by decide +kernel)
private def r102 : Row := eval% (advanceRow weight starts 101 r101)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h102 : Initial → RowGood weight 102 r102 := checkedAdvance h101 (by decide +kernel)
private def r103 : Row := eval% (advanceRow weight starts 102 r102)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h103 : Initial → RowGood weight 103 r103 := checkedAdvance h102 (by decide +kernel)
private def r104 : Row := eval% (advanceRow weight starts 103 r103)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h104 : Initial → RowGood weight 104 r104 := checkedAdvance h103 (by decide +kernel)
private def r105 : Row := eval% (advanceRow weight starts 104 r104)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h105 : Initial → RowGood weight 105 r105 := checkedAdvance h104 (by decide +kernel)
private def r106 : Row := eval% (advanceRow weight starts 105 r105)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h106 : Initial → RowGood weight 106 r106 := checkedAdvance h105 (by decide +kernel)
private def r107 : Row := eval% (advanceRow weight starts 106 r106)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h107 : Initial → RowGood weight 107 r107 := checkedAdvance h106 (by decide +kernel)
private def r108 : Row := eval% (advanceRow weight starts 107 r107)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h108 : Initial → RowGood weight 108 r108 := checkedAdvance h107 (by decide +kernel)
private def r109 : Row := eval% (advanceRow weight starts 108 r108)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h109 : Initial → RowGood weight 109 r109 := checkedAdvance h108 (by decide +kernel)
private def r110 : Row := eval% (advanceRow weight starts 109 r109)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h110 : Initial → RowGood weight 110 r110 := checkedAdvance h109 (by decide +kernel)
private def r111 : Row := eval% (advanceRow weight starts 110 r110)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h111 : Initial → RowGood weight 111 r111 := checkedAdvance h110 (by decide +kernel)
private def r112 : Row := eval% (advanceRow weight starts 111 r111)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h112 : Initial → RowGood weight 112 r112 := checkedAdvance h111 (by decide +kernel)
private def r113 : Row := eval% (advanceRow weight starts 112 r112)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h113 : Initial → RowGood weight 113 r113 := checkedAdvance h112 (by decide +kernel)
private def r114 : Row := eval% (advanceRow weight starts 113 r113)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h114 : Initial → RowGood weight 114 r114 := checkedAdvance h113 (by decide +kernel)
private def r115 : Row := eval% (advanceRow weight starts 114 r114)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h115 : Initial → RowGood weight 115 r115 := checkedAdvance h114 (by decide +kernel)
private def r116 : Row := eval% (advanceRow weight starts 115 r115)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h116 : Initial → RowGood weight 116 r116 := checkedAdvance h115 (by decide +kernel)
private def r117 : Row := eval% (advanceRow weight starts 116 r116)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h117 : Initial → RowGood weight 117 r117 := checkedAdvance h116 (by decide +kernel)
private def r118 : Row := eval% (advanceRow weight starts 117 r117)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h118 : Initial → RowGood weight 118 r118 := checkedAdvance h117 (by decide +kernel)
private def r119 : Row := eval% (advanceRow weight starts 118 r118)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h119 : Initial → RowGood weight 119 r119 := checkedAdvance h118 (by decide +kernel)
private def r120 : Row := eval% (advanceRow weight starts 119 r119)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h120 : Initial → RowGood weight 120 r120 := checkedAdvance h119 (by decide +kernel)
private def r121 : Row := eval% (advanceRow weight starts 120 r120)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h121 : Initial → RowGood weight 121 r121 := checkedAdvance h120 (by decide +kernel)
private def r122 : Row := eval% (advanceRow weight starts 121 r121)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h122 : Initial → RowGood weight 122 r122 := checkedAdvance h121 (by decide +kernel)
private def r123 : Row := eval% (advanceRow weight starts 122 r122)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h123 : Initial → RowGood weight 123 r123 := checkedAdvance h122 (by decide +kernel)
private def r124 : Row := eval% (advanceRow weight starts 123 r123)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h124 : Initial → RowGood weight 124 r124 := checkedAdvance h123 (by decide +kernel)
private def r125 : Row := eval% (advanceRow weight starts 124 r124)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h125 : Initial → RowGood weight 125 r125 := checkedAdvance h124 (by decide +kernel)
private def r126 : Row := eval% (advanceRow weight starts 125 r125)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h126 : Initial → RowGood weight 126 r126 := checkedAdvance h125 (by decide +kernel)
private def r127 : Row := eval% (advanceRow weight starts 126 r126)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h127 : Initial → RowGood weight 127 r127 := checkedAdvance h126 (by decide +kernel)
private def r128 : Row := eval% (advanceRow weight starts 127 r127)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h128 : Initial → RowGood weight 128 r128 := checkedAdvance h127 (by decide +kernel)
private def r129 : Row := eval% (advanceRow weight starts 128 r128)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h129 : Initial → RowGood weight 129 r129 := checkedAdvance h128 (by decide +kernel)
private def r130 : Row := eval% (advanceRow weight starts 129 r129)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h130 : Initial → RowGood weight 130 r130 := checkedAdvance h129 (by decide +kernel)
private def r131 : Row := eval% (advanceRow weight starts 130 r130)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h131 : Initial → RowGood weight 131 r131 := checkedAdvance h130 (by decide +kernel)
private def r132 : Row := eval% (advanceRow weight starts 131 r131)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h132 : Initial → RowGood weight 132 r132 := checkedAdvance h131 (by decide +kernel)
private def r133 : Row := eval% (advanceRow weight starts 132 r132)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h133 : Initial → RowGood weight 133 r133 := checkedAdvance h132 (by decide +kernel)
private def r134 : Row := eval% (advanceRow weight starts 133 r133)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h134 : Initial → RowGood weight 134 r134 := checkedAdvance h133 (by decide +kernel)
private def r135 : Row := eval% (advanceRow weight starts 134 r134)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h135 : Initial → RowGood weight 135 r135 := checkedAdvance h134 (by decide +kernel)
private def r136 : Row := eval% (advanceRow weight starts 135 r135)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h136 : Initial → RowGood weight 136 r136 := checkedAdvance h135 (by decide +kernel)
private def r137 : Row := eval% (advanceRow weight starts 136 r136)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h137 : Initial → RowGood weight 137 r137 := checkedAdvance h136 (by decide +kernel)
private def r138 : Row := eval% (advanceRow weight starts 137 r137)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h138 : Initial → RowGood weight 138 r138 := checkedAdvance h137 (by decide +kernel)
private def r139 : Row := eval% (advanceRow weight starts 138 r138)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h139 : Initial → RowGood weight 139 r139 := checkedAdvance h138 (by decide +kernel)
private def r140 : Row := eval% (advanceRow weight starts 139 r139)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem h140 : Initial → RowGood weight 140 r140 := checkedAdvance h139 (by decide +kernel)
def finalRow := r140
theorem finalRow_good (h : Initial) : RowGood weight 140 finalRow := h140 h
end FourthQuotientCount.DAG.Audit.Broad

namespace FourthQuotientCount.DAG.Audit.CompactRoutes
open Finset Broad Data

def translated (memo : ℕ → Band) (pair : ℕ × ℕ) : Segment :=
  let b := memo pair.1
  let z := (b.k+pair.2)/240
  (b.lo+z,b.hi+z)

def pairOK (memo : ℕ → Band) (N r : ℕ) (pair : ℕ × ℕ) : Bool :=
  let b := memo pair.1
  decide (b.n ≤ N ∧ allowed pair.2 ∧ (b.k+pair.2)%240 = r)

def checkResidue (memo : ℕ → Band) (N U r start : ℕ) (pairs : List (ℕ × ℕ)) :=
  pairs.all (pairOK memo N r) &&
    intervalCheck (pairs.map (translated memo)) ((start+239-r)/240) ((U-r)/240)

theorem from_residue {w primes : ℕ → ℕ} {memo : ℕ → Band} {N C r start U : ℕ}
    (sound : ∀ i, Good w (memo i)) (smallEnough : 5 ≤ C)
    (pr : ∀ i < N, (primes i).Prime ∧ 7 ≤ primes i ∧ primes i ≤ C ∧ (primes i)^4 = 240*w i+1)
    (inj : ∀ i < N, ∀ j < N, primes i = primes j → i = j)
    (pairs : List (ℕ × ℕ)) (check : checkResidue memo N U r start pairs = true)
    (m : ℕ) (residue : m%240=r) (lo : start ≤ m) (hi : m ≤ U) : Supported C m := by
  simp only [checkResidue,Bool.and_eq_true] at check
  have all : ∀ I ∈ pairs.map (translated memo), ∀ x, I.1 ≤ x → x ≤ I.2 → Supported C (240*x+r) := by
    intro I hI x hx ht
    obtain ⟨⟨j,e⟩,member,rfl⟩ := List.mem_map.mp hI
    let b := memo j
    have valid := List.all_eq_true.mp check.1 (j,e) member
    change decide (b.n ≤ N ∧ allowed e ∧ (b.k+e)%240=r) = true at valid
    obtain ⟨hn,he,modulus⟩ := of_decide_eq_true valid
    let z := (b.k+e)/240
    change b.lo+z ≤ x at hx
    change x ≤ b.hi+z at ht
    have rep := (sound j) (x-z) (by change b.lo ≤ x-z; omega) (by change x-z ≤ b.hi; omega)
    have result := indexed_sum hn pr inj rep he smallEnough
    have eq : 240*x+r = 240*(x-z)+b.k+e := by dsimp [z] at *; omega
    rw [eq]
    exact result
  have covered := intervalCheck_sound all check.2 (m/240) (by omega) (by omega)
  have eq : 240*(m/240)+r=m := by omega
  rwa [eq] at covered




def getBand (i : ℕ) : Band :=
  match ((finalRow[i/2]?.getD [])[i%2]?) with
  | none => empty
  | some p => ⟨140,i/2,p.1,p.2⟩

theorem all_good (h : Initial) (i : ℕ) : Good weight (getBand i) := by
  unfold getBand
  split
  · exact empty_good _
  · rename_i p hp
    exact finalRow_good h _ p (List.mem_of_getElem? hp)

def qMin (k : ℕ) : ℕ := match k with | 5 | 6 => 1417710522 | _ => 1417710521
def qMax (k : ℕ) : ℕ := match k with
  | 5 => 1528486176 | 6 => 1659379393 | 7 => 1803159181 | _ => 1949626369

def threshold : ℕ := 467910329514
def endpoint : ℕ := 935669206554
def B : ℕ := 340250525752


def pairInfo (r : ℕ) : ℕ × ℕ :=
  if 86 ≤ r ∧ r ≤ 89 then (r-81,81)
  else if 231 ≤ r ∧ r ≤ 234 then (r-226,706) else (0,0)

private def startAt (r : ℕ) : ℕ :=
  let p := pairInfo r
  if p.1 = 0 then B+1 else min threshold (240*(qMax p.1+1)+p.1+p.2)

private def proposals : Array (List (ℕ × ℕ)) := #[
  [(28,706)],
  [(30,706)],
  [(32,706)],
  [(34,706)],
  [(36,706)],
  [(38,706)],
  [(40,706)],
  [(42,706)],
  [(44,706)],
  [(46,706)],
  [(48,706)],
  [(50,706)],
  [(52,706)],
  [(54,706)],
  [(56,706)],
  [(58,706)],
  [(60,706)],
  [(62,706)],
  [(64,706)],
  [(66,706)],
  [(68,706)],
  [(70,706)],
  [(72,706)],
  [(46,0)],
  [(48,0)],
  [(50,0)],
  [(52,0)],
  [(54,0)],
  [(84,706)],
  [(86,706)],
  [(88,706)],
  [(90,706)],
  [(92,706)],
  [(94,706)],
  [(96,706)],
  [(98,706)],
  [(100,706)],
  [(102,706)],
  [(104,706)],
  [(106,706)],
  [(108,706)],
  [(110,706)],
  [(112,706)],
  [(114,706)],
  [(116,706)],
  [(118,706)],
  [(120,706)],
  [(122,706)],
  [(124,706)],
  [(126,706)],
  [(128,706)],
  [(130,706)],
  [(132,706)],
  [(134,706)],
  [(136,706)],
  [(138,706)],
  [(112,0)],
  [(114,0)],
  [(116,0)],
  [(118,0)],
  [(120,0)],
  [(122,0)],
  [(124,0)],
  [(126,0)],
  [(128,0)],
  [(130,0)],
  [(132,0)],
  [(134,0)],
  [(136,0)],
  [(138,0)],
  [(136,722)],
  [(138,722)],
  [(112,16)],
  [(114,16)],
  [(116,16)],
  [(118,16)],
  [(120,16)],
  [(122,16)],
  [(124,16)],
  [(126,16)],
  [(128,16)],
  [(130,16)],
  [(132,16)],
  [(134,16)],
  [(136,16)],
  [(138,16)],
  [(140,16)],
  [(142,16)],
  [(144,16)],
  [(146,16)],
  [(18,81),(148,16)],
  [(20,81)],
  [(22,81)],
  [(24,81)],
  [(26,81)],
  [(28,81)],
  [(30,81)],
  [(32,81)],
  [(34,81)],
  [(36,81)],
  [(38,81)],
  [(40,81)],
  [(42,81)],
  [(44,81)],
  [(46,81)],
  [(48,81)],
  [(50,81)],
  [(52,81)],
  [(54,81)],
  [(56,81)],
  [(58,81)],
  [(60,81)],
  [(62,81)],
  [(64,81)],
  [(66,81)],
  [(68,81)],
  [(70,81)],
  [(72,81)],
  [(42,97)],
  [(44,97)],
  [(46,97)],
  [(48,97)],
  [(50,97)],
  [(84,81)],
  [(86,81)],
  [(88,81)],
  [(90,81)],
  [(92,81)],
  [(94,81)],
  [(96,81)],
  [(98,81)],
  [(100,81)],
  [(102,81)],
  [(104,81)],
  [(106,81)],
  [(108,81)],
  [(110,81)],
  [(112,81)],
  [(114,81)],
  [(116,81)],
  [(118,81)],
  [(120,81)],
  [(122,81)],
  [(124,81)],
  [(126,81)],
  [(128,81)],
  [(130,81)],
  [(132,81)],
  [(134,81)],
  [(136,81)],
  [(138,81)],
  [(108,97)],
  [(110,97)],
  [(112,97)],
  [(114,97)],
  [(116,97)],
  [(118,97)],
  [(120,97)],
  [(122,97)],
  [(124,97)],
  [(126,97)],
  [(128,97)],
  [(130,97)],
  [(132,97)],
  [(134,97)],
  [(136,97)],
  [(138,97)],
  [(44,625)],
  [(46,625)],
  [(48,625)],
  [(50,625)],
  [(52,625)],
  [(54,625)],
  [(56,625)],
  [(58,625)],
  [(60,625)],
  [(62,625)],
  [(64,625)],
  [(66,625)],
  [(68,625)],
  [(70,625)],
  [(72,625)],
  [(42,641)],
  [(44,641)],
  [(46,641)],
  [(48,641)],
  [(50,641)],
  [(84,625)],
  [(86,625)],
  [(88,625)],
  [(90,625)],
  [(92,625)],
  [(94,625)],
  [(96,625)],
  [(98,625)],
  [(100,625)],
  [(102,625)],
  [(104,625)],
  [(106,625)],
  [(108,625)],
  [(110,625)],
  [(112,625)],
  [(114,625)],
  [(116,625)],
  [(118,625)],
  [(120,625)],
  [(122,625)],
  [(124,625)],
  [(126,625)],
  [(128,625)],
  [(130,625)],
  [(132,625)],
  [(134,625)],
  [(136,625)],
  [(138,625)],
  [(108,641)],
  [(110,641)],
  [(112,641)],
  [(114,641)],
  [(116,641)],
  [(118,641)],
  [(120,641)],
  [(122,641)],
  [(124,641)],
  [(126,641)],
  [(128,641)],
  [(130,641)],
  [(132,641)],
  [(134,641)],
  [(136,641)],
  [(138,641)],
  [(140,641)],
  [(142,641)],
  [(144,641)],
  [(146,641)],
  [(18,706),(148,641)],
  [(20,706)],
  [(22,706)],
  [(24,706)],
  [(26,706)]]

def rowInfo (r : ℕ) := (startAt r,proposals[r]?.getD [])

def routing (r : ℕ) : Bool :=
  let a := (rowInfo r).1
  let k := (pairInfo r).1
  let e := (pairInfo r).2
  decide (a ≤ threshold ∧ (a ≤ B+1 ∨
    (5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧ 65 ≤ e ∧ k+e ≤ B ∧ (k+e)%240=r ∧
      qMin k ≤ (B-(k+e))/240+1 ∧ (a-1-(k+e))/240 ≤ qMax k)))


def primeBit (i : ℕ) : Bool := if i < 140 then decide ((atPrime i).Prime ∧ 7 ≤ atPrime i ∧
    atPrime i ≤ 823 ∧ (atPrime i)^4=240*weight i+1) else true
def sortedBit (i : ℕ) : Bool := if i < 139 then decide (atPrime i < atPrime (i+1)) else true
def routeCheck (n : ℕ) : Bool :=
  (checkResidue getBand 140 endpoint n (rowInfo n).1 (rowInfo n).2 && routing n) &&
    (primeBit n && sortedBit n)

private def routeGroup (j : ℕ) := (List.range 8).all (fun t => routeCheck (8*j+t))
set_option maxRecDepth 4000 in
private theorem batch0 : routeGroup 0=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch1 : routeGroup 1=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch2 : routeGroup 2=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch3 : routeGroup 3=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch4 : routeGroup 4=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch5 : routeGroup 5=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch6 : routeGroup 6=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch7 : routeGroup 7=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch8 : routeGroup 8=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch9 : routeGroup 9=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch10 : routeGroup 10=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch11 : routeGroup 11=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch12 : routeGroup 12=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch13 : routeGroup 13=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch14 : routeGroup 14=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch15 : routeGroup 15=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch16 : routeGroup 16=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch17 : routeGroup 17=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch18 : routeGroup 18=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch19 : routeGroup 19=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch20 : routeGroup 20=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch21 : routeGroup 21=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch22 : routeGroup 22=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch23 : routeGroup 23=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch24 : routeGroup 24=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch25 : routeGroup 25=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch26 : routeGroup 26=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch27 : routeGroup 27=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch28 : routeGroup 28=true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem batch29 : routeGroup 29=true := by decide +kernel
private theorem allGroups (j : Fin 30) : routeGroup j.val=true := by
  fin_cases j
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15
  · exact batch16
  · exact batch17
  · exact batch18
  · exact batch19
  · exact batch20
  · exact batch21
  · exact batch22
  · exact batch23
  · exact batch24
  · exact batch25
  · exact batch26
  · exact batch27
  · exact batch28
  · exact batch29
theorem all_flags (r : Fin 240) : routeCheck r.val=true := by
  have group := allGroups ⟨r.val/8,by omega⟩
  have check := List.all_eq_true.mp group (r.val%8)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 8*(r.val/8)+r.val%8=r.val := by omega
  simpa only [eq] using check

theorem checked_routes (r : Fin 240) :
    checkResidue getBand 140 endpoint r.val (rowInfo r.val).1 (rowInfo r.val).2 = true ∧
    routing r.val = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_flags r)).1

theorem primes_ok (i : ℕ) (hi : i < 140) : (atPrime i).Prime ∧ 7 ≤ atPrime i ∧
    atPrime i ≤ 823 ∧ (atPrime i)^4=240*weight i+1 := by
  have raw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_flags ⟨i,by omega⟩)).2).1
  change primeBit i=true at raw
  simpa only [primeBit,if_pos hi,decide_eq_true_eq] using raw

theorem unique_primes (i : ℕ) (hi : i < 140) (j : ℕ) (hj : j < 140) (eq : atPrime i=atPrime j) : i=j := by
  have step (v : Fin 139) : atPrime v.val < atPrime (v.val+1) := by
    have raw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all_flags ⟨v.val,by omega⟩)).2).2
    change sortedBit v.val=true at raw
    simpa only [sortedBit,if_pos v.isLt,decide_eq_true_eq] using raw
  have mono : StrictMono (fun v : Fin 140 => atPrime v.val) :=
    Fin.strictMono_iff_lt_succ.mpr (fun v => step v)
  have same : (⟨i,hi⟩ : Fin 140) = ⟨j,hj⟩ := mono.injective eq
  exact congrArg Fin.val same

def Ordinary (m : ℕ) : Prop := ¬ (∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
    (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧
    q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧
    m=240*q+k+e)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem finite_coverage (hs : Initial) :
    (∀ m : ℕ, 467910329514 ≤ m → m ≤ 935669206554 → Supported 823 m) ∧
    (∀ m : ℕ, 340250525752 < m → m < 467910329514 → Ordinary m → Supported 827 m) := by
  have one (m : ℕ) (start : (rowInfo (m%240)).1 ≤ m) (hi : m ≤ endpoint) : Supported 823 m := by
    let r : Fin 240 := ⟨m%240,Nat.mod_lt _ (by decide)⟩
    exact from_residue (all_good hs) (by decide) primes_ok unique_primes (rowInfo r.val).2
      (checked_routes r).1 m rfl start hi
  constructor
  · intro m low hi
    let r : Fin 240 := ⟨m%240,Nat.mod_lt _ (by decide)⟩
    have bound := of_decide_eq_true (checked_routes r).2
    exact one m (bound.1.trans low) hi
  · intro m low hi ordinary
    let r : Fin 240 := ⟨m%240,Nat.mod_lt _ (by decide)⟩
    have above : (rowInfo (m%240)).1 ≤ m := by
      by_contra! below
      let k := (pairInfo (m%240)).1
      let e := (pairInfo (m%240)).2
      let a := (rowInfo (m%240)).1
      have raw := (checked_routes r).2
      change decide (a ≤ threshold ∧ (a ≤ B+1 ∨ (5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
        65 ≤ e ∧ k+e ≤ B ∧ (k+e)%240=m%240 ∧ qMin k ≤ (B-(k+e))/240+1 ∧
        (a-1-(k+e))/240 ≤ qMax k)))=true at raw
      have h := of_decide_eq_true raw
      change m < a at below
      change B < m at low
      rcases h.2 with small | ⟨hk1,hk2,he,hle,hb,mod,ql,qh⟩
      · omega
      · let q := (m-(k+e))/240
        have eq : m=240*q+k+e := by dsimp [q]; omega
        have qb : qMin k ≤ q ∧ q ≤ qMax k := by dsimp [q]; omega
        apply ordinary
        refine ⟨k,q,e,hk1,hk2,he,?_,?_,eq⟩
        · have casesk : k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
          rcases casesk with hk|hk|hk|hk <;> rw [hk] at qb ⊢ <;> exact qb.1
        · have casesk : k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
          rcases casesk with hk|hk|hk|hk <;> rw [hk] at qb ⊢ <;> exact qb.2
    obtain ⟨s,sub,eq⟩ := one m above (by change m ≤ 935669206554; omega)
    exact ⟨s,sub.trans (Nat.primesLE_mono (by decide)),eq⟩


end FourthQuotientCount.DAG.Audit.CompactRoutes

namespace FourthQuotientCount.DAG.Cells
open Finset
def CellOK (w : ℕ → ℕ) (n k v : ℕ) : Prop :=
  ∀ q, v.testBit q = true → Reach w (range n) k q

def mix (a b d cap : ℕ) : ℕ :=
  a ||| ((b <<< d) &&& ((1 <<< (cap+1))-1))

theorem cell_unit (w : ℕ → ℕ) (n : ℕ) : CellOK w n 0 1 := by
  intro q h
  exact empty_card.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)

theorem cell_empty (w : ℕ → ℕ) (n k : ℕ) : CellOK w n k 0 := by
  intro q h
  simp at h

theorem cell_step (w : ℕ → ℕ) (n k a b cap : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mix a b (w n) cap) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mix,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true,
    Nat.testBit_shiftLeft,decide_eq_true_eq] at h
  rcases h with h | ⟨⟨le,hit⟩,_⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def mixPlain (a b d : ℕ) : ℕ := a ||| (b <<< d)

theorem cell_step_plain (w : ℕ → ℕ) (n k a b : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mixPlain a b (w n)) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mixPlain,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨le,hit⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def clip (v cap : ℕ) := v &&& ((1 <<< (cap+1))-1)

theorem cell_cut {w : ℕ → ℕ} {n k v : ℕ} (h : CellOK w n k v) (cap : ℕ) :
    CellOK w n k (clip v cap) := by
  intro q hq
  simp only [clip,Nat.testBit_land,Bool.and_eq_true] at hq
  exact h q hq.1

theorem cell_band {w : ℕ → ℕ} {n k v lo hi : ℕ} (sound : CellOK w n k v)
    (ok : fullMask v lo hi = true) : Good w ⟨n,k,lo,hi⟩ := by
  intro q a b
  exact sound q (fullMask_sound ok q a b)

end FourthQuotientCount.DAG.Cells

namespace FourthQuotientCount.DAG.Cells
def lowMask (w : ℕ) := (1 <<< w)-1

/-- Pure numerical candidate for a single checkpoint. Every proposed row is compared to its
two certified parents by a kernel-checked equality. -/
def proposal (w : ℕ → ℕ) (n k cap : ℕ) : ℕ := Id.run do
  let mask := lowMask (cap+1)
  let mut row : Array ℕ := (Array.replicate (k+1) 0).set! 0 1
  for i in [:n] do
    let d := w i
    if d ≤ cap then
      for j in [:min k (i+1)] do
        let t := min k (i+1)-j
        row := row.set! t ((row[t]?.getD 0) ||| (((row[t-1]?.getD 0) <<< d) &&& mask))
  return row[k]?.getD 0

def splitGaps (v : ℕ) (origin : ℕ) (spans : List (ℕ × ℕ)) : List ℕ :=
  match spans with
  | [] => [v]
  | (l,r)::rest =>
    (v &&& lowMask (l-origin)) :: splitGaps (v >>> (r-origin)) r rest


end FourthQuotientCount.DAG.Cells

namespace FourthQuotientCount.DAG.Audit.Data.BroadSeeds
open FourthQuotientCount.DAG.Cells
private abbrev wt := FourthQuotientCount.DAG.Audit.Data.weight


noncomputable section

structure Bitmap (n k : ℕ) where
  bits : ℕ
  valid : CellOK wt n k bits

private def zeroBits (n k : ℕ) : Bitmap n k := ⟨0,cell_empty wt n k⟩
private def unitBits (n : ℕ) : Bitmap n 0 := ⟨1,cell_unit wt n⟩

private def combine {n k : ℕ} (s : Bitmap n (k+1)) (t : Bitmap n k) : Bitmap (n+1) (k+1) :=
  ⟨mixPlain s.bits t.bits (wt n),cell_step_plain _ _ _ _ _ s.valid t.valid⟩

private def capBits {n k : ℕ} (c : Bitmap n k) (cap : ℕ) : Bitmap n k :=
  ⟨clip c.bits cap,cell_cut c.valid cap⟩

private def certified {n k : ℕ} (c : Bitmap n k) (bits : ℕ) (eq : bits=c.bits) : Bitmap n k :=
  ⟨bits,eq.symm ▸ c.valid⟩

private noncomputable def basis1 : ℕ := eval% (proposal wt 72 1 13595036)
private noncomputable def basis2 : ℕ := eval% (proposal wt 72 2 22473261)
private noncomputable def basis3 : ℕ := eval% (proposal wt 72 3 30708615)
private noncomputable def basis4 : ℕ := eval% (proposal wt 72 4 34177106)
private noncomputable def basis5 : ℕ := eval% (proposal wt 72 5 44034464)
private noncomputable def basis6 : ℕ := eval% (proposal wt 72 6 64698592)
private noncomputable def basis7 : ℕ := eval% (proposal wt 72 7 85971983)
private noncomputable def basis8 : ℕ := eval% (proposal wt 72 8 89662121)
private noncomputable def basis9 : ℕ := eval% (proposal wt 72 9 14064885)
private noncomputable def basis10 : ℕ := eval% (proposal wt 72 10 14072694)
private noncomputable def basis11 : ℕ := eval% (proposal wt 72 11 14084468)
def c1_1 := combine (zeroBits 0 1) (unitBits 0)
def c2_1 := combine c1_1 (unitBits 1)
def c2_2 := combine (zeroBits 1 2) c1_1
def c3_1 := combine c2_1 (unitBits 2)
def c3_2 := combine c2_2 c2_1
def c3_3 := combine (zeroBits 2 3) c2_2
def c4_1 := combine c3_1 (unitBits 3)
def c4_2 := combine c3_2 c3_1
def c4_3 := combine c3_3 c3_2
def c4_4 := combine (zeroBits 3 4) c3_3
def c5_1 := combine c4_1 (unitBits 4)
def c5_2 := combine c4_2 c4_1
def c5_3 := combine c4_3 c4_2
def c5_4 := combine c4_4 c4_3
def c5_5 := combine (zeroBits 4 5) c4_4
def c6_1 := combine c5_1 (unitBits 5)
def c6_2 := combine c5_2 c5_1
def c6_3 := combine c5_3 c5_2
def c6_4 := combine c5_4 c5_3
def c6_5 := combine c5_5 c5_4
def c6_6 := combine (zeroBits 5 6) c5_5
def c7_1 := combine c6_1 (unitBits 6)
def c7_2 := combine c6_2 c6_1
def c7_3 := combine c6_3 c6_2
def c7_4 := combine c6_4 c6_3
def c7_5 := combine c6_5 c6_4
def c7_6 := combine c6_6 c6_5
def c7_7 := combine (zeroBits 6 7) c6_6
def c8_1 : Bitmap 8 1 := combine c7_1 (unitBits 7)
def c8_2 : Bitmap 8 2 := combine c7_2 c7_1
def c8_3 : Bitmap 8 3 := combine c7_3 c7_2
def c8_4 : Bitmap 8 4 := combine c7_4 c7_3
def c8_5 : Bitmap 8 5 := combine c7_5 c7_4
def c8_6 : Bitmap 8 6 := combine c7_6 c7_5
def c8_7 : Bitmap 8 7 := combine c7_7 c7_6
def c8_8 : Bitmap 8 8 := combine (zeroBits 7 8) c7_7
def c9_1 := combine c8_1 (unitBits 8)
def c9_2 := combine c8_2 c8_1
def c9_3 := combine c8_3 c8_2
def c9_4 := combine c8_4 c8_3
def c9_5 := combine c8_5 c8_4
def c9_6 := combine c8_6 c8_5
def c9_7 := combine c8_7 c8_6
def c9_8 := combine c8_8 c8_7
def c9_9 := combine (zeroBits 8 9) c8_8
def c10_1 := combine c9_1 (unitBits 9)
def c10_2 := combine c9_2 c9_1
def c10_3 := combine c9_3 c9_2
def c10_4 := combine c9_4 c9_3
def c10_5 := combine c9_5 c9_4
def c10_6 := combine c9_6 c9_5
def c10_7 := combine c9_7 c9_6
def c10_8 := combine c9_8 c9_7
def c10_9 := combine c9_9 c9_8
def c10_10 := combine (zeroBits 9 10) c9_9
def c11_1 := combine c10_1 (unitBits 10)
def c11_2 := combine c10_2 c10_1
def c11_3 := combine c10_3 c10_2
def c11_4 := combine c10_4 c10_3
def c11_5 := combine c10_5 c10_4
def c11_6 := combine c10_6 c10_5
def c11_7 := combine c10_7 c10_6
def c11_8 := combine c10_8 c10_7
def c11_9 := combine c10_9 c10_8
def c11_10 := combine c10_10 c10_9
def c11_11 := combine (zeroBits 10 11) c10_10
def c12_1 := combine c11_1 (unitBits 11)
def c12_2 := combine c11_2 c11_1
def c12_3 := combine c11_3 c11_2
def c12_4 := combine c11_4 c11_3
def c12_5 := combine c11_5 c11_4
def c12_6 := combine c11_6 c11_5
def c12_7 := combine c11_7 c11_6
def c12_8 := combine c11_8 c11_7
def c12_9 := combine c11_9 c11_8
def c12_10 := combine c11_10 c11_9
def c12_11 := combine c11_11 c11_10
def c13_1 := combine c12_1 (unitBits 12)
def c13_2 := combine c12_2 c12_1
def c13_3 := combine c12_3 c12_2
def c13_4 := combine c12_4 c12_3
def c13_5 := combine c12_5 c12_4
def c13_6 := combine c12_6 c12_5
def c13_7 := combine c12_7 c12_6
def c13_8 := combine c12_8 c12_7
def c13_9 := combine c12_9 c12_8
def c13_10 := combine c12_10 c12_9
def c13_11 := combine c12_11 c12_10
def c14_1 := combine c13_1 (unitBits 13)
def c14_2 := combine c13_2 c13_1
def c14_3 := combine c13_3 c13_2
def c14_4 := combine c13_4 c13_3
def c14_5 := combine c13_5 c13_4
def c14_6 := combine c13_6 c13_5
def c14_7 := combine c13_7 c13_6
def c14_8 := combine c13_8 c13_7
def c14_9 := combine c13_9 c13_8
def c14_10 := combine c13_10 c13_9
def c14_11 := combine c13_11 c13_10
def c15_1 := combine c14_1 (unitBits 14)
def c15_2 := combine c14_2 c14_1
def c15_3 := combine c14_3 c14_2
def c15_4 := combine c14_4 c14_3
def c15_5 := combine c14_5 c14_4
def c15_6 := combine c14_6 c14_5
def c15_7 := combine c14_7 c14_6
def c15_8 := combine c14_8 c14_7
def c15_9 := combine c14_9 c14_8
def c15_10 := combine c14_10 c14_9
def c15_11 := combine c14_11 c14_10
def c16_1 : Bitmap 16 1 := combine c15_1 (unitBits 15)
def c16_2 : Bitmap 16 2 := combine c15_2 c15_1
def c16_3 : Bitmap 16 3 := combine c15_3 c15_2
def c16_4 : Bitmap 16 4 := combine c15_4 c15_3
def c16_5 : Bitmap 16 5 := combine c15_5 c15_4
def c16_6 : Bitmap 16 6 := combine c15_6 c15_5
def c16_7 : Bitmap 16 7 := combine c15_7 c15_6
def c16_8 : Bitmap 16 8 := combine c15_8 c15_7
def c16_9 : Bitmap 16 9 := combine c15_9 c15_8
def c16_10 : Bitmap 16 10 := combine c15_10 c15_9
def c16_11 : Bitmap 16 11 := combine c15_11 c15_10
def c17_1 := combine c16_1 (unitBits 16)
def c17_2 := combine c16_2 c16_1
def c17_3 := combine c16_3 c16_2
def c17_4 := combine c16_4 c16_3
def c17_5 := combine c16_5 c16_4
def c17_6 := combine c16_6 c16_5
def c17_7 := combine c16_7 c16_6
def c17_8 := combine c16_8 c16_7
def c17_9 := combine c16_9 c16_8
def c17_10 := combine c16_10 c16_9
def c17_11 := combine c16_11 c16_10
def c18_1 := combine c17_1 (unitBits 17)
def c18_2 := combine c17_2 c17_1
def c18_3 := combine c17_3 c17_2
def c18_4 := combine c17_4 c17_3
def c18_5 := combine c17_5 c17_4
def c18_6 := combine c17_6 c17_5
def c18_7 := combine c17_7 c17_6
def c18_8 := combine c17_8 c17_7
def c18_9 := combine c17_9 c17_8
def c18_10 := combine c17_10 c17_9
def c18_11 := combine c17_11 c17_10
def c19_1 := combine c18_1 (unitBits 18)
def c19_2 := combine c18_2 c18_1
def c19_3 := combine c18_3 c18_2
def c19_4 := combine c18_4 c18_3
def c19_5 := combine c18_5 c18_4
def c19_6 := combine c18_6 c18_5
def c19_7 := combine c18_7 c18_6
def c19_8 := combine c18_8 c18_7
def c19_9 := combine c18_9 c18_8
def c19_10 := combine c18_10 c18_9
def c19_11 := combine c18_11 c18_10
def c20_1 := combine c19_1 (unitBits 19)
def c20_2 := combine c19_2 c19_1
def c20_3 := combine c19_3 c19_2
def c20_4 := combine c19_4 c19_3
def c20_5 := combine c19_5 c19_4
def c20_6 := combine c19_6 c19_5
def c20_7 := combine c19_7 c19_6
def c20_8 := combine c19_8 c19_7
def c20_9 := combine c19_9 c19_8
def c20_10 := combine c19_10 c19_9
def c20_11 := combine c19_11 c19_10
def c21_1 := combine c20_1 (unitBits 20)
def c21_2 := combine c20_2 c20_1
def c21_3 := combine c20_3 c20_2
def c21_4 := combine c20_4 c20_3
def c21_5 := combine c20_5 c20_4
def c21_6 := combine c20_6 c20_5
def c21_7 := combine c20_7 c20_6
def c21_8 := combine c20_8 c20_7
def c21_9 := combine c20_9 c20_8
def c21_10 := combine c20_10 c20_9
def c21_11 := combine c20_11 c20_10
def c22_1 := combine c21_1 (unitBits 21)
def c22_2 := combine c21_2 c21_1
def c22_3 := combine c21_3 c21_2
def c22_4 := combine c21_4 c21_3
def c22_5 := combine c21_5 c21_4
def c22_6 := combine c21_6 c21_5
def c22_7 := combine c21_7 c21_6
def c22_8 := combine c21_8 c21_7
def c22_9 := combine c21_9 c21_8
def c22_10 := combine c21_10 c21_9
def c22_11 := combine c21_11 c21_10
def c23_1 := combine c22_1 (unitBits 22)
def c23_2 := combine c22_2 c22_1
def c23_3 := combine c22_3 c22_2
def c23_4 := combine c22_4 c22_3
def c23_5 := combine c22_5 c22_4
def c23_6 := combine c22_6 c22_5
def c23_7 := combine c22_7 c22_6
def c23_8 := combine c22_8 c22_7
def c23_9 := combine c22_9 c22_8
def c23_10 := combine c22_10 c22_9
def c23_11 := combine c22_11 c22_10
def c24_1 : Bitmap 24 1 := combine c23_1 (unitBits 23)
def c24_2 : Bitmap 24 2 := combine c23_2 c23_1
def c24_3 : Bitmap 24 3 := combine c23_3 c23_2
def c24_4 : Bitmap 24 4 := combine c23_4 c23_3
def c24_5 : Bitmap 24 5 := combine c23_5 c23_4
def c24_6 : Bitmap 24 6 := combine c23_6 c23_5
def c24_7 : Bitmap 24 7 := combine c23_7 c23_6
def c24_8 : Bitmap 24 8 := combine c23_8 c23_7
def c24_9 : Bitmap 24 9 := combine c23_9 c23_8
def c24_10 : Bitmap 24 10 := combine c23_10 c23_9
def c24_11 : Bitmap 24 11 := combine c23_11 c23_10
def c25_1 := combine c24_1 (unitBits 24)
def c25_2 := combine c24_2 c24_1
def c25_3 := combine c24_3 c24_2
def c25_4 := combine c24_4 c24_3
def c25_5 := combine c24_5 c24_4
def c25_6 := combine c24_6 c24_5
def c25_7 := combine c24_7 c24_6
def c25_8 := combine c24_8 c24_7
def c25_9 := combine c24_9 c24_8
def c25_10 := combine c24_10 c24_9
def c25_11 := combine c24_11 c24_10
def c26_1 := combine c25_1 (unitBits 25)
def c26_2 := combine c25_2 c25_1
def c26_3 := combine c25_3 c25_2
def c26_4 := combine c25_4 c25_3
def c26_5 := combine c25_5 c25_4
def c26_6 := combine c25_6 c25_5
def c26_7 := combine c25_7 c25_6
def c26_8 := combine c25_8 c25_7
def c26_9 := combine c25_9 c25_8
def c26_10 := combine c25_10 c25_9
def c26_11 := combine c25_11 c25_10
def c27_1 := combine c26_1 (unitBits 26)
def c27_2 := combine c26_2 c26_1
def c27_3 := combine c26_3 c26_2
def c27_4 := combine c26_4 c26_3
def c27_5 := combine c26_5 c26_4
def c27_6 := combine c26_6 c26_5
def c27_7 := combine c26_7 c26_6
def c27_8 := combine c26_8 c26_7
def c27_9 := combine c26_9 c26_8
def c27_10 := combine c26_10 c26_9
def c27_11 := combine c26_11 c26_10
def c28_1 := combine c27_1 (unitBits 27)
def c28_2 := combine c27_2 c27_1
def c28_3 := combine c27_3 c27_2
def c28_4 := combine c27_4 c27_3
def c28_5 := combine c27_5 c27_4
def c28_6 := combine c27_6 c27_5
def c28_7 := combine c27_7 c27_6
def c28_8 := combine c27_8 c27_7
def c28_9 := combine c27_9 c27_8
def c28_10 := combine c27_10 c27_9
def c28_11 := combine c27_11 c27_10
def c29_1 := combine c28_1 (unitBits 28)
def c29_2 := combine c28_2 c28_1
def c29_3 := combine c28_3 c28_2
def c29_4 := combine c28_4 c28_3
def c29_5 := combine c28_5 c28_4
def c29_6 := combine c28_6 c28_5
def c29_7 := combine c28_7 c28_6
def c29_8 := combine c28_8 c28_7
def c29_9 := combine c28_9 c28_8
def c29_10 := combine c28_10 c28_9
def c29_11 := combine c28_11 c28_10
def c30_1 := combine c29_1 (unitBits 29)
def c30_2 := combine c29_2 c29_1
def c30_3 := combine c29_3 c29_2
def c30_4 := combine c29_4 c29_3
def c30_5 := combine c29_5 c29_4
def c30_6 := combine c29_6 c29_5
def c30_7 := combine c29_7 c29_6
def c30_8 := combine c29_8 c29_7
def c30_9 := combine c29_9 c29_8
def c30_10 := combine c29_10 c29_9
def c30_11 := combine c29_11 c29_10
def c31_1 := combine c30_1 (unitBits 30)
def c31_2 := combine c30_2 c30_1
def c31_3 := combine c30_3 c30_2
def c31_4 := combine c30_4 c30_3
def c31_5 := combine c30_5 c30_4
def c31_6 := combine c30_6 c30_5
def c31_7 := combine c30_7 c30_6
def c31_8 := combine c30_8 c30_7
def c31_9 := combine c30_9 c30_8
def c31_10 := combine c30_10 c30_9
def c31_11 := combine c30_11 c30_10
def c32_1 : Bitmap 32 1 := combine c31_1 (unitBits 31)
def c32_2 : Bitmap 32 2 := combine c31_2 c31_1
def c32_3 : Bitmap 32 3 := combine c31_3 c31_2
def c32_4 : Bitmap 32 4 := combine c31_4 c31_3
def c32_5 : Bitmap 32 5 := combine c31_5 c31_4
def c32_6 : Bitmap 32 6 := combine c31_6 c31_5
def c32_7 : Bitmap 32 7 := combine c31_7 c31_6
def c32_8 : Bitmap 32 8 := combine c31_8 c31_7
def c32_9 : Bitmap 32 9 := combine c31_9 c31_8
def c32_10 : Bitmap 32 10 := combine c31_10 c31_9
def c32_11 : Bitmap 32 11 := combine c31_11 c31_10
def c33_1 := combine c32_1 (unitBits 32)
def c33_2 := combine c32_2 c32_1
def c33_3 := combine c32_3 c32_2
def c33_4 := combine c32_4 c32_3
def c33_5 := combine c32_5 c32_4
def c33_6 := combine c32_6 c32_5
def c33_7 := combine c32_7 c32_6
def c33_8 := combine c32_8 c32_7
def c33_9 := combine c32_9 c32_8
def c33_10 := combine c32_10 c32_9
def c33_11 := combine c32_11 c32_10
def c34_1 : Bitmap 34 1 := certified (combine c33_1 (unitBits 33)) ((basis1 &&& ((1 <<< 2531556)-1))) (by decide +kernel)
private noncomputable def upper34_2 : ℕ := eval% ((proposal wt 34 2 4697745) >>> 2941309)
def c34_2 : Bitmap 34 2 := certified (combine c33_2 c33_1) ((basis2 &&& ((1 <<< 2941309)-1)) ||| (upper34_2 <<< 2941309)) (by decide +kernel)
private noncomputable def upper34_3 : ℕ := eval% ((proposal wt 34 3 6751430) >>> 2941370)
def c34_3 : Bitmap 34 3 := certified (combine c33_3 c33_2) ((basis3 &&& ((1 <<< 2941370)-1)) ||| (upper34_3 <<< 2941370)) (by decide +kernel)
private noncomputable def upper34_4 : ℕ := eval% ((proposal wt 34 4 8306851) >>> 2941489)
def c34_4 : Bitmap 34 4 := certified (combine c33_4 c33_3) ((basis4 &&& ((1 <<< 2941489)-1)) ||| (upper34_4 <<< 2941489)) (by decide +kernel)
private noncomputable def upper34_5 : ℕ := eval% ((proposal wt 34 5 9774665) >>> 2941837)
def c34_5 : Bitmap 34 5 := certified (combine c33_5 c33_4) ((basis5 &&& ((1 <<< 2941837)-1)) ||| (upper34_5 <<< 2941837)) (by decide +kernel)
private noncomputable def upper34_6 : ℕ := eval% ((proposal wt 34 6 11001748) >>> 2942380)
def c34_6 : Bitmap 34 6 := certified (combine c33_6 c33_5) ((basis6 &&& ((1 <<< 2942380)-1)) ||| (upper34_6 <<< 2942380)) (by decide +kernel)
private noncomputable def upper34_7 : ℕ := eval% ((proposal wt 34 7 12085684) >>> 2943546)
def c34_7 : Bitmap 34 7 := certified (combine c33_7 c33_6) ((basis7 &&& ((1 <<< 2943546)-1)) ||| (upper34_7 <<< 2943546)) (by decide +kernel)
private noncomputable def upper34_8 : ℕ := eval% ((proposal wt 34 8 12765048) >>> 2946493)
def c34_8 : Bitmap 34 8 := certified (combine c33_8 c33_7) ((basis8 &&& ((1 <<< 2946493)-1)) ||| (upper34_8 <<< 2946493)) (by decide +kernel)
private noncomputable def upper34_9 : ℕ := eval% ((proposal wt 34 9 13353207) >>> 2950341)
def c34_9 : Bitmap 34 9 := certified (combine c33_9 c33_8) ((basis9 &&& ((1 <<< 2950341)-1)) ||| (upper34_9 <<< 2950341)) (by decide +kernel)
private noncomputable def ends34_10 : List ℕ := eval% (splitGaps ((proposal wt 34 10 13899372) >>> 2958150) 0 [(0,3997754)])
def c34_10 : Bitmap 34 10 := certified (combine c33_10 c33_9) ((basis10 &&& ((1 <<< 2958150)-1)) ||| (((1 <<< 3997754)-1) <<< 2958150) ||| ((ends34_10[1]?.getD 0) <<< 6955904)) (by decide +kernel)
private noncomputable def ends34_11 : List ℕ := eval% (splitGaps ((proposal wt 34 11 14368334) >>> 2969924) 0 [(0,5739020)])
def c34_11 : Bitmap 34 11 := certified (combine c33_11 c33_10) ((basis11 &&& ((1 <<< 2969924)-1)) ||| (((1 <<< 5739020)-1) <<< 2969924) ||| ((ends34_11[1]?.getD 0) <<< 8708944)) (by decide +kernel)
def c35_1 := combine c34_1 (unitBits 34)
def c35_2 := combine c34_2 c34_1
def c35_3 := combine c34_3 c34_2
def c35_4 := combine c34_4 c34_3
def c35_5 := combine c34_5 c34_4
def c35_6 := combine c34_6 c34_5
def c35_7 := combine c34_7 c34_6
def c35_8 := combine c34_8 c34_7
def c35_9 := combine c34_9 c34_8
def c35_10 := combine c34_10 c34_9
def c35_11 := combine c34_11 c34_10
def c36_1 := combine c35_1 (unitBits 35)
def c36_2 := combine c35_2 c35_1
def c36_3 := combine c35_3 c35_2
def c36_4 := combine c35_4 c35_3
def c36_5 := combine c35_5 c35_4
def c36_6 := combine c35_6 c35_5
def c36_7 := combine c35_7 c35_6
def c36_8 := combine c35_8 c35_7
def c36_9 := combine c35_9 c35_8
def c36_10 := combine c35_10 c35_9
def c36_11 := combine c35_11 c35_10
def c37_1 := combine c36_1 (unitBits 36)
def c37_2 := combine c36_2 c36_1
def c37_3 := combine c36_3 c36_2
def c37_4 := combine c36_4 c36_3
def c37_5 := combine c36_5 c36_4
def c37_6 := combine c36_6 c36_5
def c37_7 := combine c36_7 c36_6
def c37_8 := combine c36_8 c36_7
def c37_9 := combine c36_9 c36_8
def c37_10 := combine c36_10 c36_9
def c37_11 := combine c36_11 c36_10
def c38_1 := combine c37_1 (unitBits 37)
def c38_2 := combine c37_2 c37_1
def c38_3 := combine c37_3 c37_2
def c38_4 := combine c37_4 c37_3
def c38_5 := combine c37_5 c37_4
def c38_6 := combine c37_6 c37_5
def c38_7 := combine c37_7 c37_6
def c38_8 := combine c37_8 c37_7
def c38_9 := combine c37_9 c37_8
def c38_10 := combine c37_10 c37_9
def c38_11 := combine c37_11 c37_10
def c39_1 := combine c38_1 (unitBits 38)
def c39_2 := combine c38_2 c38_1
def c39_3 := combine c38_3 c38_2
def c39_4 := combine c38_4 c38_3
def c39_5 := combine c38_5 c38_4
def c39_6 := combine c38_6 c38_5
def c39_7 := combine c38_7 c38_6
def c39_8 := combine c38_8 c38_7
def c39_9 := combine c38_9 c38_8
def c39_10 := combine c38_10 c38_9
def c39_11 := combine c38_11 c38_10
def c40_1 : Bitmap 40 1 := combine c39_1 (unitBits 39)
def c40_2 : Bitmap 40 2 := combine c39_2 c39_1
def c40_3 : Bitmap 40 3 := combine c39_3 c39_2
def c40_4 : Bitmap 40 4 := combine c39_4 c39_3
def c40_5 : Bitmap 40 5 := combine c39_5 c39_4
def c40_6 : Bitmap 40 6 := combine c39_6 c39_5
def c40_7 : Bitmap 40 7 := combine c39_7 c39_6
def c40_8 : Bitmap 40 8 := combine c39_8 c39_7
def c40_9 : Bitmap 40 9 := combine c39_9 c39_8
def c40_10 : Bitmap 40 10 := combine c39_10 c39_9
def c40_11 : Bitmap 40 11 := combine c39_11 c39_10
def c41_1 := combine c40_1 (unitBits 40)
def c41_2 := combine c40_2 c40_1
def c41_3 := combine c40_3 c40_2
def c41_4 := combine c40_4 c40_3
def c41_5 := combine c40_5 c40_4
def c41_6 := combine c40_6 c40_5
def c41_7 := combine c40_7 c40_6
def c41_8 := combine c40_8 c40_7
def c41_9 := combine c40_9 c40_8
def c41_10 := combine c40_10 c40_9
def c41_11 := combine c40_11 c40_10
def c42_1 := combine c41_1 (unitBits 41)
def c42_2 := combine c41_2 c41_1
def c42_3 := combine c41_3 c41_2
def c42_4 := combine c41_4 c41_3
def c42_5 := combine c41_5 c41_4
def c42_6 := combine c41_6 c41_5
def c42_7 := combine c41_7 c41_6
def c42_8 := combine c41_8 c41_7
def c42_9 := combine c41_9 c41_8
def c42_10 := combine c41_10 c41_9
def c42_11 := combine c41_11 c41_10
def c43_1 : Bitmap 43 1 := certified (combine c42_1 (unitBits 42)) ((basis1 &&& ((1 <<< 6534331)-1))) (by decide +kernel)
private noncomputable def upper43_2 : ℕ := eval% ((proposal wt 43 2 12809907) >>> 8258841)
def c43_2 : Bitmap 43 2 := certified (combine c42_2 c42_1) ((basis2 &&& ((1 <<< 8258841)-1)) ||| (upper43_2 <<< 8258841)) (by decide +kernel)
private noncomputable def upper43_3 : ℕ := eval% ((proposal wt 43 3 18591107) >>> 8258902)
def c43_3 : Bitmap 43 3 := certified (combine c42_3 c42_2) ((basis3 &&& ((1 <<< 8258902)-1)) ||| (upper43_3 <<< 8258902)) (by decide +kernel)
private noncomputable def upper43_4 : ℕ := eval% ((proposal wt 43 4 24136371) >>> 8259021)
def c43_4 : Bitmap 43 4 := certified (combine c42_4 c42_3) ((basis4 &&& ((1 <<< 8259021)-1)) ||| (upper43_4 <<< 8259021)) (by decide +kernel)
private noncomputable def upper43_5 : ℕ := eval% ((proposal wt 43 5 28608384) >>> 8259369)
def c43_5 : Bitmap 43 5 := certified (combine c42_5 c42_4) ((basis5 &&& ((1 <<< 8259369)-1)) ||| (upper43_5 <<< 8259369)) (by decide +kernel)
private noncomputable def upper43_6 : ℕ := eval% ((proposal wt 43 6 32885991) >>> 8259912)
def c43_6 : Bitmap 43 6 := certified (combine c42_6 c42_5) ((basis6 &&& ((1 <<< 8259912)-1)) ||| (upper43_6 <<< 8259912)) (by decide +kernel)
private noncomputable def upper43_7 : ℕ := eval% ((proposal wt 43 7 36618262) >>> 8261078)
def c43_7 : Bitmap 43 7 := certified (combine c42_7 c42_6) ((basis7 &&& ((1 <<< 8261078)-1)) ||| (upper43_7 <<< 8261078)) (by decide +kernel)
private noncomputable def upper43_8 : ℕ := eval% ((proposal wt 43 8 39859080) >>> 8264025)
def c43_8 : Bitmap 43 8 := certified (combine c42_8 c42_7) ((basis8 &&& ((1 <<< 8264025)-1)) ||| (upper43_8 <<< 8264025)) (by decide +kernel)
private noncomputable def ends43_9 : List ℕ := eval% (splitGaps ((proposal wt 43 9 42800379) >>> 8267873) 0 [(0,11628399)])
def c43_9 : Bitmap 43 9 := certified (combine c42_9 c42_8) ((basis9 &&& ((1 <<< 8267873)-1)) ||| (((1 <<< 11628399)-1) <<< 8267873) ||| ((ends43_9[1]?.getD 0) <<< 19896272)) (by decide +kernel)
private noncomputable def ends43_10 : List ℕ := eval% (splitGaps ((proposal wt 43 10 45331934) >>> 8275682) 0 [(0,17297558)])
def c43_10 : Bitmap 43 10 := certified (combine c42_10 c42_9) ((basis10 &&& ((1 <<< 8275682)-1)) ||| (((1 <<< 17297558)-1) <<< 8275682) ||| ((ends43_10[1]?.getD 0) <<< 25573240)) (by decide +kernel)
private noncomputable def ends43_11 : List ℕ := eval% (splitGaps ((proposal wt 43 11 47498124) >>> 8287456) 0 [(0,22070640)])
def c43_11 : Bitmap 43 11 := certified (combine c42_11 c42_10) ((basis11 &&& ((1 <<< 8287456)-1)) ||| (((1 <<< 22070640)-1) <<< 8287456) ||| ((ends43_11[1]?.getD 0) <<< 30358096)) (by decide +kernel)
def c44_1 := combine c43_1 (unitBits 43)
def c44_2 := combine c43_2 c43_1
def c44_3 := combine c43_3 c43_2
def c44_4 := combine c43_4 c43_3
def c44_5 := combine c43_5 c43_4
def c44_6 := combine c43_6 c43_5
def c44_7 := combine c43_7 c43_6
def c44_8 := combine c43_8 c43_7
def c44_9 := combine c43_9 c43_8
def c44_10 := combine c43_10 c43_9
def c44_11 := combine c43_11 c43_10
def c45_1 := combine c44_1 (unitBits 44)
def c45_2 := combine c44_2 c44_1
def c45_3 := combine c44_3 c44_2
def c45_4 := combine c44_4 c44_3
def c45_5 := combine c44_5 c44_4
def c45_6 := combine c44_6 c44_5
def c45_7 := combine c44_7 c44_6
def c45_8 := combine c44_8 c44_7
def c45_9 := capBits (combine c44_9 c44_8) 53328803
def c45_10 := combine c44_10 c44_9
def c45_11 := combine c44_11 c44_10
def c46_1 := combine c45_1 (unitBits 45)
def c46_2 := combine c45_2 c45_1
def c46_3 := combine c45_3 c45_2
def c46_4 := combine c45_4 c45_3
def c46_5 := combine c45_5 c45_4
def c46_6 := combine c45_6 c45_5
def c46_7 := combine c45_7 c45_6
def c46_8 := combine c45_8 c45_7
def c46_9 := capBits (combine c45_9 c45_8) 52111896
def c46_10 := capBits (combine c45_10 c45_9) 64392294
def c46_11 := combine c45_11 c45_10
def c47_1 := combine c46_1 (unitBits 46)
def c47_2 := combine c46_2 c46_1
def c47_3 := combine c46_3 c46_2
def c47_4 := combine c46_4 c46_3
def c47_5 := combine c46_5 c46_4
def c47_6 := combine c46_6 c46_5
def c47_7 := combine c46_7 c46_6
def c47_8 := combine c46_8 c46_7
def c47_9 := capBits (combine c46_9 c46_8) 49975437
def c47_10 := capBits (combine c46_10 c46_9) 63570473
def c47_11 := capBits (combine c46_11 c46_10) 75850871
def c48_1 : Bitmap 48 1 := combine c47_1 (unitBits 47)
def c48_2 : Bitmap 48 2 := combine c47_2 c47_1
def c48_3 : Bitmap 48 3 := combine c47_3 c47_2
def c48_4 : Bitmap 48 4 := combine c47_4 c47_3
def c48_5 : Bitmap 48 5 := combine c47_5 c47_4
def c48_6 : Bitmap 48 6 := combine c47_6 c47_5
def c48_7 : Bitmap 48 7 := combine c47_7 c47_6
def c48_8 : Bitmap 48 8 := combine c47_8 c47_7
def c48_9 : Bitmap 48 9 := capBits (combine c47_9 c47_8) 48199991
def c48_10 : Bitmap 48 10 := capBits (combine c47_10 c47_9) 62255835
def c48_11 : Bitmap 48 11 := capBits (combine c47_11 c47_10) 75850871
def c49_1 : Bitmap 49 1 := certified (combine c48_1 (unitBits 48)) ((basis1 &&& ((1 <<< 13595037)-1))) (by decide +kernel)
private noncomputable def upper49_2 : ℕ := eval% ((proposal wt 49 2 25875434) >>> 14055854)
def c49_2 : Bitmap 49 2 := certified (combine c48_2 c48_1) ((basis2 &&& ((1 <<< 14055854)-1)) ||| (upper49_2 <<< 14055854)) (by decide +kernel)
private noncomputable def upper49_3 : ℕ := eval% ((proposal wt 49 3 37334011) >>> 14055915)
def c49_3 : Bitmap 49 3 := certified (combine c48_3 c48_2) ((basis3 &&& ((1 <<< 14055915)-1)) ||| (upper49_3 <<< 14055915)) (by decide +kernel)
private noncomputable def upper49_4 : ℕ := eval% ((proposal wt 49 4 48397502) >>> 14056034)
def c49_4 : Bitmap 49 4 := certified (combine c48_4 c48_3) ((basis4 &&& ((1 <<< 14056034)-1)) ||| (upper49_4 <<< 14056034)) (by decide +kernel)
private noncomputable def upper49_5 : ℕ := eval% ((proposal wt 49 5 58701558) >>> 14056382)
def c49_5 : Bitmap 49 5 := certified (combine c48_5 c48_4) ((basis5 &&& ((1 <<< 14056382)-1)) ||| (upper49_5 <<< 14056382)) (by decide +kernel)
private noncomputable def upper49_6 : ℕ := eval% ((proposal wt 49 6 66960389) >>> 14056925)
def c49_6 : Bitmap 49 6 := certified (combine c48_6 c48_5) ((basis6 &&& ((1 <<< 14056925)-1)) ||| (upper49_6 <<< 14056925)) (by decide +kernel)
private noncomputable def upper49_7 : ℕ := eval% ((proposal wt 49 7 73494719) >>> 14058091)
def c49_7 : Bitmap 49 7 := certified (combine c48_7 c48_6) ((basis7 &&& ((1 <<< 14058091)-1)) ||| (upper49_7 <<< 14058091)) (by decide +kernel)
private noncomputable def upper49_8 : ℕ := eval% ((proposal wt 49 8 79770296) >>> 14061038)
def c49_8 : Bitmap 49 8 := certified (combine c48_8 c48_7) ((basis8 &&& ((1 <<< 14061038)-1)) ||| (upper49_8 <<< 14061038)) (by decide +kernel)
private noncomputable def ends49_9 : List ℕ := eval% (splitGaps ((proposal wt 49 9 45257002) >>> 14064886) 0 [(0,27227818)])
def c49_9 : Bitmap 49 9 := certified (capBits (combine c48_9 c48_8) 45257002) ((basis9 &&& ((1 <<< 14064886)-1)) ||| (((1 <<< 27227818)-1) <<< 14064886) ||| ((ends49_9[1]?.getD 0) <<< 41292704)) (by decide +kernel)
private noncomputable def ends49_10 : List ℕ := eval% (splitGaps ((proposal wt 49 10 61795027) >>> 14072695) 0 [(0,38239217)])
def c49_10 : Bitmap 49 10 := certified (capBits (combine c48_10 c48_9) 61795027) ((basis10 &&& ((1 <<< 14072695)-1)) ||| (((1 <<< 38239217)-1) <<< 14072695) ||| ((ends49_10[1]?.getD 0) <<< 52311912)) (by decide +kernel)
private noncomputable def ends49_11 : List ℕ := eval% (splitGaps ((proposal wt 49 11 75850871) >>> 14084469) 0 [(0,47589555)])
def c49_11 : Bitmap 49 11 := certified (capBits (combine c48_11 c48_10) 75850871) ((basis11 &&& ((1 <<< 14084469)-1)) ||| (((1 <<< 47589555)-1) <<< 14084469) ||| ((ends49_11[1]?.getD 0) <<< 61674024)) (by decide +kernel)
def c50_1 := combine c49_1 (unitBits 49)
def c50_2 := combine c49_2 c49_1
def c50_3 := combine c49_3 c49_2
def c50_4 := combine c49_4 c49_3
def c50_5 := combine c49_5 c49_4
def c50_6 := combine c49_6 c49_5
def c50_7 := combine c49_7 c49_6
def c50_8 := combine c49_8 c49_7
def c50_10 := capBits (combine c49_10 c49_9) 59312846
def c50_11 := capBits (combine c49_11 c49_10) 75850871
def c51_1 := combine c50_1 (unitBits 50)
def c51_2 := combine c50_2 c50_1
def c51_3 := combine c50_3 c50_2
def c51_4 := combine c50_4 c50_3
def c51_5 := combine c50_5 c50_4
def c51_6 := combine c50_6 c50_5
def c51_7 := combine c50_7 c50_6
def c51_8 := combine c50_8 c50_7
def c51_11 := capBits (combine c50_11 c50_10) 75850871
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_51_11_1796974 : Good wt ⟨51,11,1796974,75850871⟩ := cell_band c51_11.valid (by decide +kernel)
def c52_1 := combine c51_1 (unitBits 51)
def c52_2 := combine c51_2 c51_1
def c52_3 := combine c51_3 c51_2
def c52_4 := combine c51_4 c51_3
def c52_5 := combine c51_5 c51_4
def c52_6 := combine c51_6 c51_5
def c52_7 := combine c51_7 c51_6
def c52_8 := combine c51_8 c51_7
def c53_1 := combine c52_1 (unitBits 52)
def c53_2 := combine c52_2 c52_1
def c53_3 := combine c52_3 c52_2
def c53_4 := combine c52_4 c52_3
def c53_5 := combine c52_5 c52_4
def c53_6 := combine c52_6 c52_5
def c53_7 := combine c52_7 c52_6
def c53_8 := combine c52_8 c52_7
def c54_1 : Bitmap 54 1 := certified (capBits (combine c53_1 (zeroBits 53 0)) 13592150) ((basis1 &&& ((1 <<< 13592151)-1))) (by decide +kernel)
private noncomputable def upper54_2 : ℕ := eval% ((proposal wt 54 2 41751937) >>> 22473262)
def c54_2 : Bitmap 54 2 := certified (combine c53_2 c53_1) ((basis2 &&& ((1 <<< 22473262)-1)) ||| (upper54_2 <<< 22473262)) (by decide +kernel)
private noncomputable def upper54_3 : ℕ := eval% ((proposal wt 54 3 59928897) >>> 22473323)
def c54_3 : Bitmap 54 3 := certified (combine c53_3 c53_2) ((basis3 &&& ((1 <<< 22473323)-1)) ||| (upper54_3 <<< 22473323)) (by decide +kernel)
private noncomputable def upper54_4 : ℕ := eval% ((proposal wt 54 4 76466922) >>> 22473442)
def c54_4 : Bitmap 54 4 := certified (combine c53_4 c53_3) ((basis4 &&& ((1 <<< 22473442)-1)) ||| (upper54_4 <<< 22473442)) (by decide +kernel)
private noncomputable def upper54_5 : ℕ := eval% ((proposal wt 54 5 90522766) >>> 22473790)
def c54_5 : Bitmap 54 5 := certified (combine c53_5 c53_4) ((basis5 &&& ((1 <<< 22473790)-1)) ||| (upper54_5 <<< 22473790)) (by decide +kernel)
private noncomputable def upper54_6 : ℕ := eval% ((proposal wt 54 6 104117802) >>> 22474333)
def c54_6 : Bitmap 54 6 := certified (combine c53_6 c53_5) ((basis6 &&& ((1 <<< 22474333)-1)) ||| (upper54_6 <<< 22474333)) (by decide +kernel)
private noncomputable def upper54_7 : ℕ := eval% ((proposal wt 54 7 116398200) >>> 22475499)
def c54_7 : Bitmap 54 7 := certified (combine c53_7 c53_6) ((basis7 &&& ((1 <<< 22475499)-1)) ||| (upper54_7 <<< 22475499)) (by decide +kernel)
private noncomputable def ends54_8 : List ℕ := eval% (splitGaps ((proposal wt 54 8 127856777) >>> 22478446) 0 [(0,18870690)])
def c54_8 : Bitmap 54 8 := certified (combine c53_8 c53_7) ((basis8 &&& ((1 <<< 22478446)-1)) ||| (((1 <<< 18870690)-1) <<< 22478446) ||| ((ends54_8[1]?.getD 0) <<< 41349136)) (by decide +kernel)
def c55_2 := capBits (combine c54_2 c54_1) 36065402
def c55_3 := combine c54_3 c54_2
def c55_4 := combine c54_4 c54_3
def c55_5 := combine c54_5 c54_4
def c55_6 := combine c54_6 c54_5
def c55_7 := combine c54_7 c54_6
def c55_8 := combine c54_8 c54_7
def c56_2 : Bitmap 56 2 := capBits (combine c55_2 (zeroBits 55 1)) 20604629
def c56_3 : Bitmap 56 3 := capBits (combine c55_3 c55_2) 60595983
def c56_4 : Bitmap 56 4 := combine c55_4 c55_3
def c56_5 : Bitmap 56 5 := combine c55_5 c55_4
def c56_6 : Bitmap 56 6 := combine c55_6 c55_5
def c56_7 : Bitmap 56 7 := combine c55_7 c55_6
def c56_8 : Bitmap 56 8 := combine c55_8 c55_7
def c57_2 := capBits (combine c56_2 (zeroBits 56 1)) 4507964
def c57_3 := capBits (combine c56_3 c56_2) 46583127
def c57_4 := capBits (combine c56_4 c56_3) 86574481
def c57_5 := combine c56_5 c56_4
def c57_6 := combine c56_6 c56_5
def c57_7 := combine c56_7 c56_6
def c57_8 := combine c56_8 c56_7
private noncomputable def upper58_3 : ℕ := eval% ((proposal wt 58 3 31233997) >>> 30708616)
def c58_3 : Bitmap 58 3 := certified (capBits (combine c57_3 c57_2) 31233997) ((basis3 &&& ((1 <<< 30708616)-1)) ||| (upper58_3 <<< 30708616)) (by decide +kernel)
private noncomputable def upper58_4 : ℕ := eval% ((proposal wt 58 4 73309160) >>> 30708735)
def c58_4 : Bitmap 58 4 := certified (capBits (combine c57_4 c57_3) 73309160) ((basis4 &&& ((1 <<< 30708735)-1)) ||| (upper58_4 <<< 30708735)) (by decide +kernel)
private noncomputable def upper58_5 : ℕ := eval% ((proposal wt 58 5 113300514) >>> 30709083)
def c58_5 : Bitmap 58 5 := certified (capBits (combine c57_5 c57_4) 113300514) ((basis5 &&& ((1 <<< 30709083)-1)) ||| (upper58_5 <<< 30709083)) (by decide +kernel)
private noncomputable def upper58_6 : ℕ := eval% ((proposal wt 58 6 141460301) >>> 30709626)
def c58_6 : Bitmap 58 6 := certified (combine c57_6 c57_5) ((basis6 &&& ((1 <<< 30709626)-1)) ||| (upper58_6 <<< 30709626)) (by decide +kernel)
private noncomputable def upper58_7 : ℕ := eval% ((proposal wt 58 7 159637261) >>> 30710792)
def c58_7 : Bitmap 58 7 := certified (combine c57_7 c57_6) ((basis7 &&& ((1 <<< 30710792)-1)) ||| (upper58_7 <<< 30710792)) (by decide +kernel)
private noncomputable def ends58_8 : List ℕ := eval% (splitGaps ((proposal wt 58 8 176175286) >>> 30713739) 0 [(0,34767101)])
def c58_8 : Bitmap 58 8 := certified (combine c57_8 c57_7) ((basis8 &&& ((1 <<< 30713739)-1)) ||| (((1 <<< 34767101)-1) <<< 30713739) ||| ((ends58_8[1]?.getD 0) <<< 65480840)) (by decide +kernel)
def c59_3 := capBits (combine c58_3 (zeroBits 58 2)) 11927489
def c59_4 := capBits (combine c58_4 c58_3) 61942542
def c59_5 := capBits (combine c58_5 c58_4) 104017705
def c59_6 := capBits (combine c58_6 c58_5) 144009059
def c59_7 := combine c58_7 c58_6
def c59_8 := combine c58_8 c58_7
def c60_4 := capBits (combine c59_4 c59_3) 48939464
def c60_5 := capBits (combine c59_5 c59_4) 98954517
def c60_6 := capBits (combine c59_6 c59_5) 141029680
def c60_7 := capBits (combine c59_7 c59_6) 181021034
def c60_8 := combine c59_8 c59_7
def c61_4 : Bitmap 61 4 := certified (capBits (combine c60_4 (zeroBits 60 3)) 34177106) ((basis4 &&& ((1 <<< 34177107)-1))) (by decide +kernel)
private noncomputable def upper61_5 : ℕ := eval% ((proposal wt 61 5 87918430) >>> 39991892)
def c61_5 : Bitmap 61 5 := certified (capBits (combine c60_5 c60_4) 87918430) ((basis5 &&& ((1 <<< 39991892)-1)) ||| (upper61_5 <<< 39991892)) (by decide +kernel)
private noncomputable def upper61_6 : ℕ := eval% ((proposal wt 61 6 137933483) >>> 39992435)
def c61_6 : Bitmap 61 6 := certified (capBits (combine c60_6 c60_5) 137933483) ((basis6 &&& ((1 <<< 39992435)-1)) ||| (upper61_6 <<< 39992435)) (by decide +kernel)
private noncomputable def upper61_7 : ℕ := eval% ((proposal wt 61 7 180008646) >>> 39993601)
def c61_7 : Bitmap 61 7 := certified (capBits (combine c60_7 c60_6) 180008646) ((basis7 &&& ((1 <<< 39993601)-1)) ||| (upper61_7 <<< 39993601)) (by decide +kernel)
private noncomputable def ends61_8 : List ℕ := eval% (splitGaps ((proposal wt 61 8 220000000) >>> 39996548) 0 [(0,45139980)])
def c61_8 : Bitmap 61 8 := certified (capBits (combine c60_8 c60_7) 220000000) ((basis8 &&& ((1 <<< 39996548)-1)) ||| (((1 <<< 45139980)-1) <<< 39996548) ||| ((ends61_8[1]?.getD 0) <<< 85136528)) (by decide +kernel)
def c62_4 := capBits (combine c61_4 (zeroBits 61 3)) 13758763
def c62_5 := capBits (combine c61_5 c61_4) 74168460
def c62_6 := capBits (combine c61_6 c61_5) 127909784
def c62_7 := capBits (combine c61_7 c61_6) 177924837
def c62_8 := capBits (combine c61_8 c61_7) 220000000
def c63_5 := capBits (combine c62_5 c62_4) 55833926
def c63_6 := capBits (combine c62_6 c62_5) 116243623
private noncomputable def upper63_7 : ℕ := eval% ((proposal wt 63 7 169984947) >>> 50017300)
def c63_7 : Bitmap 63 7 := certified (capBits (combine c62_7 c62_6) 169984947) ((basis7 &&& ((1 <<< 50017300)-1)) ||| (upper63_7 <<< 50017300)) (by decide +kernel)
private noncomputable def ends63_8 : List ℕ := eval% (splitGaps ((proposal wt 63 8 220000000) >>> 50020247) 0 [(0,53458129)])
def c63_8 : Bitmap 63 8 := certified (capBits (combine c62_8 c62_7) 220000000) ((basis8 &&& ((1 <<< 50020247)-1)) ||| (((1 <<< 53458129)-1) <<< 50020247) ||| ((ends63_8[1]?.getD 0) <<< 103478376)) (by decide +kernel)
def c64_5 : Bitmap 64 5 := certified (capBits (combine c63_5 (zeroBits 63 4)) 44034464) ((basis5 &&& ((1 <<< 44034465)-1))) (by decide +kernel)
private noncomputable def upper64_6 : ℕ := eval% ((proposal wt 64 6 105848979) >>> 53742405)
def c64_6 : Bitmap 64 6 := certified (capBits (combine c63_6 c63_5) 105848979) ((basis6 &&& ((1 <<< 53742405)-1)) ||| (upper64_6 <<< 53742405)) (by decide +kernel)
private noncomputable def upper64_7 : ℕ := eval% ((proposal wt 64 7 166258676) >>> 53743571)
def c64_7 : Bitmap 64 7 := certified (capBits (combine c63_7 c63_6) 166258676) ((basis7 &&& ((1 <<< 53743571)-1)) ||| (upper64_7 <<< 53743571)) (by decide +kernel)
private noncomputable def ends64_8 : List ℕ := eval% (splitGaps ((proposal wt 64 8 220000000) >>> 53746518) 0 [(0,56356626)])
def c64_8 : Bitmap 64 8 := certified (capBits (combine c63_8 c63_7) 220000000) ((basis8 &&& ((1 <<< 53746518)-1)) ||| (((1 <<< 56356626)-1) <<< 53746518) ||| ((ends64_8[1]?.getD 0) <<< 110103144)) (by decide +kernel)
def c65_5 := capBits (combine c64_5 (zeroBits 64 4)) 33078276
def c65_6 := capBits (combine c64_6 c64_5) 97775788
def c65_7 := capBits (combine c64_7 c64_6) 159590303
def c65_8 := capBits (combine c64_8 c64_7) 220000000
def c66_5 := capBits (combine c65_5 (zeroBits 65 4)) 24278339
def c66_6 := capBits (combine c65_6 c65_5) 93487973
private noncomputable def upper66_7 : ℕ := eval% ((proposal wt 66 7 158185485) >>> 61816762)
def c66_7 : Bitmap 66 7 := certified (capBits (combine c65_7 c65_6) 158185485) ((basis7 &&& ((1 <<< 61816762)-1)) ||| (upper66_7 <<< 61816762)) (by decide +kernel)
private noncomputable def ends66_8 : List ℕ := eval% (splitGaps ((proposal wt 66 8 220000000) >>> 61819709) 0 [(0,74088675)])
def c66_8 : Bitmap 66 8 := certified (capBits (combine c65_8 c65_7) 220000000) ((basis8 &&& ((1 <<< 61819709)-1)) ||| (((1 <<< 74088675)-1) <<< 61819709) ||| ((ends66_8[1]?.getD 0) <<< 135908384)) (by decide +kernel)
def c67_5 : Bitmap 67 5 := certified (capBits (combine c66_5 (zeroBits 66 4)) 10504826) ((basis5 &&& ((1 <<< 10504827)-1))) (by decide +kernel)
private noncomputable def upper67_6 : ℕ := eval% ((proposal wt 67 6 86092854) >>> 64698593)
def c67_6 : Bitmap 67 6 := certified (capBits (combine c66_6 c66_5) 86092854) ((basis6 &&& ((1 <<< 64698593)-1)) ||| (upper67_6 <<< 64698593)) (by decide +kernel)
private noncomputable def upper67_7 : ℕ := eval% ((proposal wt 67 7 155302488) >>> 64699759)
def c67_7 : Bitmap 67 7 := certified (capBits (combine c66_7 c66_6) 155302488) ((basis7 &&& ((1 <<< 64699759)-1)) ||| (upper67_7 <<< 64699759)) (by decide +kernel)
private noncomputable def ends67_8 : List ℕ := eval% (splitGaps ((proposal wt 67 8 220000000) >>> 64702706) 0 [(0,80619758)])
def c67_8 : Bitmap 67 8 := certified (capBits (combine c66_8 c66_7) 220000000) ((basis8 &&& ((1 <<< 64702706)-1)) ||| (((1 <<< 80619758)-1) <<< 64702706) ||| ((ends67_8[1]?.getD 0) <<< 145322464)) (by decide +kernel)
def c68_6 := capBits (combine c67_6 c67_5) 75202338
def c68_7 := capBits (combine c67_7 c67_6) 150790366
def c68_8 := capBits (combine c67_8 c67_7) 220000000
def c69_6 := capBits (combine c68_6 (zeroBits 68 5)) 63758311
private noncomputable def upper69_7 : ℕ := eval% ((proposal wt 69 7 144411972) >>> 75590275)
def c69_7 : Bitmap 69 7 := certified (capBits (combine c68_7 c68_6) 144411972) ((basis7 &&& ((1 <<< 75590275)-1)) ||| (upper69_7 <<< 75590275)) (by decide +kernel)
private noncomputable def ends69_8 : List ℕ := eval% (splitGaps ((proposal wt 69 8 220000000) >>> 75593222) 0 [(0,102765706)])
def c69_8 : Bitmap 69 8 := certified (capBits (combine c68_8 c68_7) 220000000) ((basis8 &&& ((1 <<< 75593222)-1)) ||| (((1 <<< 102765706)-1) <<< 75593222) ||| ((ends69_8[1]?.getD 0) <<< 178358928)) (by decide +kernel)
def c70_6 : Bitmap 70 6 := certified (capBits (combine c69_6 (zeroBits 69 5)) 53376602) ((basis6 &&& ((1 <<< 53376603)-1))) (by decide +kernel)
private noncomputable def upper70_7 : ℕ := eval% ((proposal wt 70 7 139346339) >>> 80655908)
def c70_7 : Bitmap 70 7 := certified (capBits (combine c69_7 c69_6) 139346339) ((basis7 &&& ((1 <<< 80655908)-1)) ||| (upper70_7 <<< 80655908)) (by decide +kernel)
private noncomputable def ends70_8 : List ℕ := eval% (splitGaps ((proposal wt 70 8 220000000) >>> 80658855) 0 [(0,111356153)])
def c70_8 : Bitmap 70 8 := certified (capBits (combine c69_8 c69_7) 220000000) ((basis8 &&& ((1 <<< 80658855)-1)) ||| (((1 <<< 111356153)-1) <<< 80658855) ||| ((ends70_8[1]?.getD 0) <<< 192015008)) (by decide +kernel)
private noncomputable def upper71_7 : ℕ := eval% ((proposal wt 71 7 134030263) >>> 85971984)
def c71_7 : Bitmap 71 7 := certified (capBits (combine c70_7 c70_6) 134030263) ((basis7 &&& ((1 <<< 85971984)-1)) ||| (upper71_7 <<< 85971984)) (by decide +kernel)
private noncomputable def ends71_8 : List ℕ := eval% (splitGaps ((proposal wt 71 8 220000000) >>> 85974931) 0 [(0,121850749)])
def c71_8 : Bitmap 71 8 := certified (capBits (combine c70_8 c70_7) 220000000) ((basis8 &&& ((1 <<< 85974931)-1)) ||| (((1 <<< 121850749)-1) <<< 85974931) ||| ((ends71_8[1]?.getD 0) <<< 207825680)) (by decide +kernel)
private noncomputable def ends72_8 : List ℕ := eval% (splitGaps ((proposal wt 72 8 220000000) >>> 89662122) 0 [(0,130337878)])
def c72_8 : Bitmap 72 8 := certified (capBits (combine c71_8 c71_7) 220000000) ((basis8 &&& ((1 <<< 89662122)-1)) ||| (((1 <<< 130337878)-1) <<< 89662122) ||| ((ends72_8[1]?.getD 0) <<< 220000000)) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_72_8_15976560 : Good wt ⟨72,8,15976560,220000000⟩ := cell_band c72_8.valid (by decide +kernel)
theorem prefix51 : Good weight ⟨51,11,1796974,75850871⟩ := actual_51_11_1796974
theorem prefix72 : Good weight ⟨72,8,15976560,220000000⟩ := actual_72_8_15976560
end
end FourthQuotientCount.DAG.Audit.Data.BroadSeeds

namespace FourthQuotientCount.DAG.Audit.Two
open Finset
theorem both : (∀ m : ℕ, 467910329514 ≤ m → m ≤ 935669206554 →
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4) ∧ (∀ m : ℕ, 340250525752 < m → m < 467910329514 →
    (¬ (∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
      (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e)) →
    ∃ s ⊆ (827 : ℕ).primesLE, m=∑ p ∈ s,p^4) := CompactRoutes.finite_coverage ⟨Data.BroadSeeds.prefix51, Data.BroadSeeds.prefix72⟩
end FourthQuotientCount.DAG.Audit.Two

theorem OMA.joinedUpperBound : OMA.R_oeis_a121571_R1.H2 :=
  OMA.R_oeis_a121571_R1_H2_R1.main FourthQuotientCount.DAG.Audit.Two.both.1
    FourthQuotientCount.DAG.Audit.Two.both.2 OMA.FourthBoundary.four_window_power_sums

theorem OMA.solution : OMA.R_oeis_a121571_R1.H2 := OMA.joinedUpperBound
