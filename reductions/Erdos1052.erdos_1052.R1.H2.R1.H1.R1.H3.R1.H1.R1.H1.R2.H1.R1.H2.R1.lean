import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! A third repeated prime in the low exceptional row, and order restrictions in the two surviving higher rows. The small-prime shift and Lucas helpers are from the imported reduction. The multiplicative-order argument is from the merged reduction on dyadic prime divisors. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 16 ^ f → (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e) = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    show (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v f b (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem residue_cast (v f b e w : ℕ) (lt : e < 16^f)
    (cert : (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e)=w) : (b : ZMod v)^e = (w : ZMod v) := by
  have h := (powMod_eq v f b e lt).symm.trans cert
  simpa only [ZMod.natCast_mod, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod v)) h

private theorem residue_div (v f b e : ℕ) (hv : 1<v) (lt : e < 16^f)
    (cert : (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e)=v-1) : v ∣ 1+b^e := by
  have h := (powMod_eq v f b e lt).symm.trans cert
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,h,Nat.mod_eq_of_lt hv,show 1+(v-1)=v by omega,Nat.mod_self]

private theorem next_divisor {d e : ℕ} (pos : 0<d) (hd : d∣e) (h : e%(2*d)≠d) : 2*d∣e := by
  obtain ⟨u,hu⟩ := hd
  rcases Nat.even_or_odd u with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨k,by rw [hu,hk]; ring⟩
  · exfalso
    apply h
    rw [show e=d+(2*d)*k by rw [hu,hk]; ring,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

private lemma prime_divisor_in_list {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hd : p ∣ (fs.map fun f => f.1 ^ f.2).prod) : ∃ f ∈ fs, p ∣ f.1 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hpg⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩

private lemma certify_prime (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (product : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (verify : ∀ f ∈ fs, f.1.Prime ∧ a ^ ((p - 1) / f.1) ≠ 1)
    (full_power : a ^ (p - 1) = 1) : p.Prime := by
  refine lucas_primality p a full_power ?_
  intro q hq hdiv
  rw [← product] at hdiv
  obtain ⟨f, hfs, hqf⟩ := prime_divisor_in_list hq fs hdiv
  obtain ⟨hf, hpower⟩ := verify f hfs
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hqf]
  exact hpower

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_19087009 : Nat.Prime 19087009 := by
  refine certify_prime 19087009 11 [(2, 5), (3, 1), (198823, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((11:ℕ) : ZMod 19087009) ^ 9543504 ≠ 1
        have h := residue_cast 19087009 6 11 9543504 19087008 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((19087008:ℕ) : ZMod 19087009) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((11:ℕ) : ZMod 19087009) ^ 6362336 ≠ 1
        have h := residue_cast 19087009 6 11 6362336 13461153 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((13461153:ℕ) : ZMod 19087009) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((11:ℕ) : ZMod 19087009) ^ 96 ≠ 1
        have h := residue_cast 19087009 2 11 96 4715596 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((4715596:ℕ) : ZMod 19087009) ≠ 1) (h.symm.trans eq)⟩
  · change ((11:ℕ) : ZMod 19087009) ^ 19087008 = 1
    simpa only [Nat.cast_one] using residue_cast 19087009 7 11 19087008 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_12150839 : Nat.Prime 12150839 := by
  refine certify_prime 12150839 7 [(2, 1), (7, 1), (449, 1), (1933, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((7:ℕ) : ZMod 12150839) ^ 6075419 ≠ 1
        have h := residue_cast 12150839 6 7 6075419 12150838 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((12150838:ℕ) : ZMod 12150839) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((7:ℕ) : ZMod 12150839) ^ 1735834 ≠ 1
        have h := residue_cast 12150839 6 7 1735834 10910126 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((10910126:ℕ) : ZMod 12150839) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((7:ℕ) : ZMod 12150839) ^ 27062 ≠ 1
        have h := residue_cast 12150839 4 7 27062 3564021 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((3564021:ℕ) : ZMod 12150839) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((7:ℕ) : ZMod 12150839) ^ 6286 ≠ 1
        have h := residue_cast 12150839 4 7 6286 12081739 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((12081739:ℕ) : ZMod 12150839) ≠ 1) (h.symm.trans eq)⟩
  · change ((7:ℕ) : ZMod 12150839) ^ 12150838 = 1
    simpa only [Nat.cast_one] using residue_cast 12150839 6 7 12150838 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_588143137 : Nat.Prime 588143137 := by
  refine certify_prime 588143137 5 [(2, 5), (3, 1), (7, 1), (875213, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((5:ℕ) : ZMod 588143137) ^ 294071568 ≠ 1
        have h := residue_cast 588143137 8 5 294071568 588143136 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((588143136:ℕ) : ZMod 588143137) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((5:ℕ) : ZMod 588143137) ^ 196047712 ≠ 1
        have h := residue_cast 588143137 7 5 196047712 280082904 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((280082904:ℕ) : ZMod 588143137) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((5:ℕ) : ZMod 588143137) ^ 84020448 ≠ 1
        have h := residue_cast 588143137 7 5 84020448 229241521 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((229241521:ℕ) : ZMod 588143137) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((5:ℕ) : ZMod 588143137) ^ 672 ≠ 1
        have h := residue_cast 588143137 3 5 672 25846082 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((25846082:ℕ) : ZMod 588143137) ≠ 1) (h.symm.trans eq)⟩
  · change ((5:ℕ) : ZMod 588143137) ^ 588143136 = 1
    simpa only [Nat.cast_one] using residue_cast 588143137 8 5 588143136 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_4978043511569 : Nat.Prime 4978043511569 := by
  refine certify_prime 4978043511569 3 [(2, 4), (23, 2), (588143137, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 4978043511569) ^ 2489021755784 ≠ 1
        have h := residue_cast 4978043511569 11 3 2489021755784 4978043511568 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((4978043511568:ℕ) : ZMod 4978043511569) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 4978043511569) ^ 216436674416 ≠ 1
        have h := residue_cast 4978043511569 10 3 216436674416 3822989232861 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((3822989232861:ℕ) : ZMod 4978043511569) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_588143137, by
        change ((3:ℕ) : ZMod 4978043511569) ^ 8464 ≠ 1
        have h := residue_cast 4978043511569 4 3 8464 4502878648736 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((4502878648736:ℕ) : ZMod 4978043511569) ≠ 1) (h.symm.trans eq)⟩
  · change ((3:ℕ) : ZMod 4978043511569) ^ 4978043511568 = 1
    simpa only [Nat.cast_one] using residue_cast 4978043511569 11 3 4978043511568 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_56719827770817187 : Nat.Prime 56719827770817187 := by
  refine certify_prime 56719827770817187 2 [(2, 1), (3, 3), (211, 1), (4978043511569, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 56719827770817187) ^ 28359913885408593 ≠ 1
        have h := residue_cast 56719827770817187 14 2 28359913885408593 56719827770817186 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((56719827770817186:ℕ) : ZMod 56719827770817187) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 56719827770817187) ^ 18906609256939062 ≠ 1
        have h := residue_cast 56719827770817187 14 2 18906609256939062 25955653510015941 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((25955653510015941:ℕ) : ZMod 56719827770817187) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 56719827770817187) ^ 268814349624726 ≠ 1
        have h := residue_cast 56719827770817187 12 2 268814349624726 2129760560837941 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((2129760560837941:ℕ) : ZMod 56719827770817187) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_4978043511569, by
        change ((2:ℕ) : ZMod 56719827770817187) ^ 11394 ≠ 1
        have h := residue_cast 56719827770817187 4 2 11394 11653276150335229 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((11653276150335229:ℕ) : ZMod 56719827770817187) ≠ 1) (h.symm.trans eq)⟩
  · change ((2:ℕ) : ZMod 56719827770817187) ^ 56719827770817186 = 1
    simpa only [Nat.cast_one] using residue_cast 56719827770817187 14 2 56719827770817186 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_2340145486368152234801518963213 : Nat.Prime 2340145486368152234801518963213 := by
  refine certify_prime 2340145486368152234801518963213 2 [(2, 2), (3, 2), (257, 1), (367, 1), (12150839, 1), (56719827770817187, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2340145486368152234801518963213) ^ 1170072743184076117400759481606 ≠ 1
        have h := residue_cast 2340145486368152234801518963213 25 2 1170072743184076117400759481606 2340145486368152234801518963212 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((2340145486368152234801518963212:ℕ) : ZMod 2340145486368152234801518963213) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2340145486368152234801518963213) ^ 780048495456050744933839654404 ≠ 1
        have h := residue_cast 2340145486368152234801518963213 25 2 780048495456050744933839654404 669487075955983584599683276527 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((669487075955983584599683276527:ℕ) : ZMod 2340145486368152234801518963213) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2340145486368152234801518963213) ^ 9105624460576467839694626316 ≠ 1
        have h := residue_cast 2340145486368152234801518963213 24 2 9105624460576467839694626316 1747183128740765605055730920901 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1747183128740765605055730920901:ℕ) : ZMod 2340145486368152234801518963213) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2340145486368152234801518963213) ^ 6376418218986790830521850036 ≠ 1
        have h := residue_cast 2340145486368152234801518963213 24 2 6376418218986790830521850036 1010083499685595023284453794137 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1010083499685595023284453794137:ℕ) : ZMod 2340145486368152234801518963213) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_12150839, by
        change ((2:ℕ) : ZMod 2340145486368152234801518963213) ^ 192591267678565425383508 ≠ 1
        have h := residue_cast 2340145486368152234801518963213 20 2 192591267678565425383508 1928851268801754246079494296969 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1928851268801754246079494296969:ℕ) : ZMod 2340145486368152234801518963213) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_56719827770817187, by
        change ((2:ℕ) : ZMod 2340145486368152234801518963213) ^ 41257979411076 ≠ 1
        have h := residue_cast 2340145486368152234801518963213 12 2 41257979411076 1435601549192510429629524698333 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1435601549192510429629524698333:ℕ) : ZMod 2340145486368152234801518963213) ≠ 1) (h.symm.trans eq)⟩
  · change ((2:ℕ) : ZMod 2340145486368152234801518963213) ^ 2340145486368152234801518963212 = 1
    simpa only [Nat.cast_one] using residue_cast 2340145486368152234801518963213 26 2 2340145486368152234801518963212 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_10325199365302686583452476800176680108279237050028369 : Nat.Prime 10325199365302686583452476800176680108279237050028369 := by
  refine certify_prime 10325199365302686583452476800176680108279237050028369 3 [(2, 4), (79, 1), (151, 1), (20143, 1), (60127, 1), (19087009, 1), (2340145486368152234801518963213, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ^ 5162599682651343291726238400088340054139618525014184 ≠ 1
        have h := residue_cast 10325199365302686583452476800176680108279237050028369 43 3 5162599682651343291726238400088340054139618525014184 10325199365302686583452476800176680108279237050028368 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((10325199365302686583452476800176680108279237050028368:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ^ 130698726143071982069018693673122533016192874050992 ≠ 1
        have h := residue_cast 10325199365302686583452476800176680108279237050028369 42 3 130698726143071982069018693673122533016192874050992 1015260954060067957245915353971197117018808805937620 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1015260954060067957245915353971197117018808805937620:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ^ 68378803743726401214917064901832318597875742053168 ≠ 1
        have h := residue_cast 10325199365302686583452476800176680108279237050028369 42 3 68378803743726401214917064901832318597875742053168 1948265073746733836071192763441281558109521394932409 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1948265073746733836071192763441281558109521394932409:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ^ 512594914625561563990094663167188606874806982576 ≠ 1
        have h := residue_cast 10325199365302686583452476800176680108279237050028369 40 3 512594914625561563990094663167188606874806982576 9557836582469730491892734355295919004532353331681192 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((9557836582469730491892734355295919004532353331681192:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ^ 171723175367184236423777617379491411649994795184 ≠ 1
        have h := residue_cast 10325199365302686583452476800176680108279237050028369 40 3 171723175367184236423777617379491411649994795184 4326217548093046972968770919507604334914308118259293 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((4326217548093046972968770919507604334914308118259293:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_19087009, by
        change ((3:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ^ 540954288086870320198019333473184829968867152 ≠ 1
        have h := residue_cast 10325199365302686583452476800176680108279237050028369 38 3 540954288086870320198019333473184829968867152 3971890677830392497254602089491410847089468556222778 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((3971890677830392497254602089491410847089468556222778:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_2340145486368152234801518963213, by
        change ((3:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ^ 4412204038359657697936 ≠ 1
        have h := residue_cast 10325199365302686583452476800176680108279237050028369 18 3 4412204038359657697936 3437893861027325287134854646572125547279220227302247 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((3437893861027325287134854646572125547279220227302247:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ≠ 1) (h.symm.trans eq)⟩
  · change ((3:ℕ) : ZMod 10325199365302686583452476800176680108279237050028369) ^ 10325199365302686583452476800176680108279237050028368 = 1
    simpa only [Nat.cast_one] using residue_cast 10325199365302686583452476800176680108279237050028369 44 3 10325199365302686583452476800176680108279237050028368 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_2230243 : Nat.Prime 2230243 := by
  refine certify_prime 2230243 2 [(2, 1), (3, 1), (7, 1), (53101, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2230243) ^ 1115121 ≠ 1
        have h := residue_cast 2230243 6 2 1115121 2230242 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((2230242:ℕ) : ZMod 2230243) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2230243) ^ 743414 ≠ 1
        have h := residue_cast 2230243 5 2 743414 1325914 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1325914:ℕ) : ZMod 2230243) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2230243) ^ 318606 ≠ 1
        have h := residue_cast 2230243 5 2 318606 634637 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((634637:ℕ) : ZMod 2230243) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2230243) ^ 42 ≠ 1
        have h := residue_cast 2230243 2 2 42 624375 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((624375:ℕ) : ZMod 2230243) ≠ 1) (h.symm.trans eq)⟩
  · change ((2:ℕ) : ZMod 2230243) ^ 2230242 = 1
    simpa only [Nat.cast_one] using residue_cast 2230243 6 2 2230242 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_35683889 : Nat.Prime 35683889 := by
  refine certify_prime 35683889 3 [(2, 4), (2230243, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 35683889) ^ 17841944 ≠ 1
        have h := residue_cast 35683889 7 3 17841944 35683888 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((35683888:ℕ) : ZMod 35683889) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_2230243, by
        change ((3:ℕ) : ZMod 35683889) ^ 16 ≠ 1
        have h := residue_cast 35683889 2 3 16 7362832 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((7362832:ℕ) : ZMod 35683889) ≠ 1) (h.symm.trans eq)⟩
  · change ((3:ℕ) : ZMod 35683889) ^ 35683888 = 1
    simpa only [Nat.cast_one] using residue_cast 35683889 7 3 35683888 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_22434744889 : Nat.Prime 22434744889 := by
  refine certify_prime 22434744889 11 [(2, 3), (3, 2), (31, 2), (324239, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((11:ℕ) : ZMod 22434744889) ^ 11217372444 ≠ 1
        have h := residue_cast 22434744889 9 11 11217372444 22434744888 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((22434744888:ℕ) : ZMod 22434744889) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((11:ℕ) : ZMod 22434744889) ^ 7478248296 ≠ 1
        have h := residue_cast 22434744889 9 11 7478248296 22413221528 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((22413221528:ℕ) : ZMod 22434744889) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((11:ℕ) : ZMod 22434744889) ^ 723701448 ≠ 1
        have h := residue_cast 22434744889 8 11 723701448 59049 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((59049:ℕ) : ZMod 22434744889) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((11:ℕ) : ZMod 22434744889) ^ 69192 ≠ 1
        have h := residue_cast 22434744889 5 11 69192 5253724172 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((5253724172:ℕ) : ZMod 22434744889) ≠ 1) (h.symm.trans eq)⟩
  · change ((11:ℕ) : ZMod 22434744889) ^ 22434744888 = 1
    simpa only [Nat.cast_one] using residue_cast 22434744889 9 11 22434744888 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_2157187 : Nat.Prime 2157187 := by
  refine certify_prime 2157187 2 [(2, 1), (3, 1), (151, 1), (2381, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2157187) ^ 1078593 ≠ 1
        have h := residue_cast 2157187 6 2 1078593 2157186 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((2157186:ℕ) : ZMod 2157187) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2157187) ^ 719062 ≠ 1
        have h := residue_cast 2157187 5 2 719062 2048173 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((2048173:ℕ) : ZMod 2157187) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2157187) ^ 14286 ≠ 1
        have h := residue_cast 2157187 4 2 14286 1354030 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1354030:ℕ) : ZMod 2157187) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((2:ℕ) : ZMod 2157187) ^ 906 ≠ 1
        have h := residue_cast 2157187 3 2 906 1518761 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((1518761:ℕ) : ZMod 2157187) ≠ 1) (h.symm.trans eq)⟩
  · change ((2:ℕ) : ZMod 2157187) ^ 2157186 = 1
    simpa only [Nat.cast_one] using residue_cast 2157187 6 2 2157186 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_280434311 : Nat.Prime 280434311 := by
  refine certify_prime 280434311 19 [(2, 1), (5, 1), (13, 1), (2157187, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change ((19:ℕ) : ZMod 280434311) ^ 140217155 ≠ 1
        have h := residue_cast 280434311 7 19 140217155 280434310 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((280434310:ℕ) : ZMod 280434311) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((19:ℕ) : ZMod 280434311) ^ 56086862 ≠ 1
        have h := residue_cast 280434311 7 19 56086862 129053715 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((129053715:ℕ) : ZMod 280434311) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨(by norm_num), by
        change ((19:ℕ) : ZMod 280434311) ^ 21571870 ≠ 1
        have h := residue_cast 280434311 7 19 21571870 107354680 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((107354680:ℕ) : ZMod 280434311) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_2157187, by
        change ((19:ℕ) : ZMod 280434311) ^ 130 ≠ 1
        have h := residue_cast 280434311 2 19 130 181020773 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((181020773:ℕ) : ZMod 280434311) ≠ 1) (h.symm.trans eq)⟩
  · change ((19:ℕ) : ZMod 280434311) ^ 280434310 = 1
    simpa only [Nat.cast_one] using residue_cast 280434311 8 19 280434310 1 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem prime_2243474489 : Nat.Prime 2243474489 := by
  refine certify_prime 2243474489 3 [(2, 3), (280434311, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨(by norm_num), by
        change ((3:ℕ) : ZMod 2243474489) ^ 1121737244 ≠ 1
        have h := residue_cast 2243474489 8 3 1121737244 2243474488 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((2243474488:ℕ) : ZMod 2243474489) ≠ 1) (h.symm.trans eq)⟩
    · exact ⟨prime_280434311, by
        change ((3:ℕ) : ZMod 2243474489) ^ 8 ≠ 1
        have h := residue_cast 2243474489 1 3 8 6561 (by decide +kernel) (by decide +kernel)
        exact fun eq => (by decide +kernel : ((6561:ℕ) : ZMod 2243474489) ≠ 1) (h.symm.trans eq)⟩
  · change ((3:ℕ) : ZMod 2243474489) ^ 2243474488 = 1
    simpa only [Nat.cast_one] using residue_cast 2243474489 8 3 2243474488 1 (by decide +kernel) (by decide +kernel)

private lemma forced_shift {n b p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (hb : b ∈ n.primeFactors) (hd : p ∣ 1 + b ^ n.factorization b)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpCap : p ≤ 374857981681)
    (next : q ∣ 1 + p) :
    p ∈ n.primeFactors ∧ q ∣ 1 + p ^ n.factorization p := by
  have d := hd.trans (dvd_prod_of_mem (fun t : ℕ => 1 + t ^ n.factorization t) hb)
  rw [prod_eq_two_mul hn] at d
  have hn2 : ¬ p ∣ 2 := by
    intro h
    have small := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    omega
  have hpn := (hp.dvd_mul.mp d).resolve_left hn2
  have positive := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have small : ¬ 2 ≤ n.factorization p := fun h =>
    sparse p hp hp5 hpCap ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  have one : n.factorization p = 1 := by omega
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩, by simpa [one] using next⟩

private lemma excluded_square {n q : ℕ}
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (hp : q.Prime) (hp5 : 5 ≤ q) (hpCap : q ≤ 374857981681)
    (dvd : q ^ 2 ∣ 2 * n) : False := by
  have nottwo : ¬ q ∣ 2 := by
    intro h; have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    omega
  have cop := hp.coprime_iff_not_dvd.mpr nottwo
  exact sparse q hp hp5 hpCap ((cop.pow_left 2).dvd_of_dvd_mul_left dvd)

private lemma single_shift_square {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (hp : q.Prime) (hp5 : 5 ≤ q) (hpCap : q ≤ 374857981681)
    (hm : p ∈ n.primeFactors) (hd : q ^ 2 ∣ 1 + p ^ n.factorization p) : False := by
  have d := hd.trans (dvd_prod_of_mem (fun t : ℕ => 1 + t ^ n.factorization t) hm)
  rw [prod_eq_two_mul hn] at d
  exact excluded_square sparse hp hp5 hpCap d

private lemma distinct_shifts_square {n a b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (hp : q.Prime) (hp5 : 5 ≤ q) (hpCap : q ≤ 374857981681)
    (hab : a ≠ b) (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors)
    (da : q ∣ 1 + a ^ n.factorization a) (db : q ∣ 1 + b ^ n.factorization b) : False := by
  have sub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by simp [insert_subset_iff, ha, hb]
  have d := prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1 + t ^ n.factorization t) sub
  rw [prod_pair hab, prod_eq_two_mul hn] at d
  exact excluded_square sparse hp hp5 hpCap (by
    simpa [pow_two] using (mul_dvd_mul da db).trans d)

private theorem order_eq_two_pow_succ {F : Type*} [Field F] {z : F} {t : ℕ}
    (hne : (-1 : F) ≠ 1) (h : z ^ (2 ^ t) = -1) :
    orderOf z = 2 ^ (t + 1) := by
  have htop : z ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ (2 : ℕ) t, pow_mul, h]
    simp
  obtain ⟨s, hs, horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one htop)
  have hsmall : ¬ orderOf z ∣ 2 ^ t := fun hd =>
    hne (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have hts : t < s := by
    by_contra! hst
    apply hsmall
    rw [horder]
    exact pow_dvd_pow 2 hst
  rw [horder, show s = t + 1 by omega]

private theorem two_pow_succ_dvd_prime_sub_one {q b e t : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hpow : 2 ^ t ∣ e) (hqf : q ∣ b ^ e + 1) :
    2 ^ (t + 1) ∣ q - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsign : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hs' : (0 : ZMod q) = 1 + 1 := by
      simpa only [neg_add_cancel] using congrArg (· + (1 : ZMod q)) he
    have hs : (0 : ZMod q) = (2 : ZMod q) := hs'.trans (by norm_num)
    have hdZ : (q : ℤ) ∣ (2 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 2 q).mp (by exact_mod_cast hs.symm)
    have hd : q ∣ 2 := by exact_mod_cast hdZ
    exact hq2.not_ge (Nat.le_of_dvd (by decide) hd)
  have hcast : (((b ^ e + 1) : ℕ) : ZMod q) = 0 := by
    obtain ⟨m, hm⟩ := hqf
    rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  push_cast at hcast
  have heq : (b : ZMod q) ^ e = -1 := eq_neg_of_add_eq_zero_left hcast
  obtain ⟨m, hm⟩ := hpow
  let z := (b : ZMod q) ^ m
  have hz : z ^ (2 ^ t) = -1 := by
    rw [show z = (b : ZMod q)^m from rfl, ← pow_mul, mul_comm m, ← hm]
    exact heq
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by positivity : (2 : ℕ)^t ≠ 0)] at hz
    exact (neg_ne_zero.mpr one_ne_zero) hz.symm
  have ho := order_eq_two_pow_succ hsign hz
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz0)

private theorem low_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : 926510094425921 ∈ n.primeFactors)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n) :
    ∀ k ∈ ({0,1,3,4,6,7,8,10,11} : Finset ℕ),
      n.factorization 926510094425921 % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro k hk h
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have seed0 : 22434744889 ∣ 1 + 926510094425921 ^ (2 ^ 0 : ℕ) :=
      residue_div 22434744889 1 926510094425921 1 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 prime_22434744889
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 22434744889)
    have seed1 : 22434744889 ∣ 1 + 926510094425921 ^ (2 ^ 0 : ℕ) :=
      residue_div 22434744889 1 926510094425921 1 (by decide) (by decide +kernel) (by decide +kernel)
    have d1_0 := seed1.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m1_1, d1_1⟩ := forced_shift hn sparse pm d1_0 prime_22434744889
      (by decide) (by decide) (by decide : (2243474489 : ℕ) ∣ 1 + 22434744889)
    obtain ⟨m1_2, d1_2⟩ := forced_shift hn sparse m1_1 d1_1 prime_2243474489
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 2243474489)
    exact distinct_shifts_square hn sparse (by decide : Nat.Prime 5) (by decide) (by decide)
      (by decide) m0_1 m1_2 d0_1 d1_2
  · have seed0 : 29 ∣ 1 + 926510094425921 ^ (2 ^ 1 : ℕ) :=
      residue_div 29 1 926510094425921 2 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 (by norm_num : Nat.Prime 29)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 29)
    have seed1 : 11969 ∣ 1 + 926510094425921 ^ (2 ^ 1 : ℕ) :=
      residue_div 11969 1 926510094425921 2 (by decide) (by decide +kernel) (by decide +kernel)
    have d1_0 := seed1.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m1_1, d1_1⟩ := forced_shift hn sparse pm d1_0 (by norm_num : Nat.Prime 11969)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 11969)
    exact distinct_shifts_square hn sparse (by decide : Nat.Prime 5) (by decide) (by decide)
      (by decide) m0_1 m1_1 d0_1 d1_1
  · have seed0 : 97 ∣ 1 + 926510094425921 ^ (2 ^ 3 : ℕ) :=
      residue_div 97 1 926510094425921 8 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 (by norm_num : Nat.Prime 97)
      (by decide) (by decide) (by decide : (7 ^ 2 : ℕ) ∣ 1 + 97)
    exact single_shift_square hn sparse (by decide : Nat.Prime 7) (by decide) (by decide) m0_1 d0_1
  · have seed0 : 29569 ∣ 1 + 926510094425921 ^ (2 ^ 4 : ℕ) :=
      residue_div 29569 2 926510094425921 16 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 (by norm_num : Nat.Prime 29569)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 29569)
    have seed1 : 353 ∣ 1 + 926510094425921 ^ (2 ^ 4 : ℕ) :=
      residue_div 353 2 926510094425921 16 (by decide) (by decide +kernel) (by decide +kernel)
    have d1_0 := seed1.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m1_1, d1_1⟩ := forced_shift hn sparse pm d1_0 (by norm_num : Nat.Prime 353)
      (by decide) (by decide) (by decide : (59 : ℕ) ∣ 1 + 353)
    obtain ⟨m1_2, d1_2⟩ := forced_shift hn sparse m1_1 d1_1 (by norm_num : Nat.Prime 59)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 59)
    exact distinct_shifts_square hn sparse (by decide : Nat.Prime 5) (by decide) (by decide)
      (by decide) m0_1 m1_2 d0_1 d1_2
  · have seed0 : 769 ∣ 1 + 926510094425921 ^ (2 ^ 6 : ℕ) :=
      residue_div 769 2 926510094425921 64 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 (by norm_num : Nat.Prime 769)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 769)
    have seed1 : 118529 ∣ 1 + 926510094425921 ^ (2 ^ 6 : ℕ) :=
      residue_div 118529 2 926510094425921 64 (by decide) (by decide +kernel) (by decide +kernel)
    have d1_0 := seed1.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m1_1, d1_1⟩ := forced_shift hn sparse pm d1_0 (by norm_num : Nat.Prime 118529)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 118529)
    exact distinct_shifts_square hn sparse (by decide : Nat.Prime 5) (by decide) (by decide)
      (by decide) m0_1 m1_1 d0_1 d1_1
  · have seed0 : 7937 ∣ 1 + 926510094425921 ^ (2 ^ 7 : ℕ) :=
      residue_div 7937 2 926510094425921 128 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 (by norm_num : Nat.Prime 7937)
      (by decide) (by decide) (by decide : (7 ^ 2 : ℕ) ∣ 1 + 7937)
    exact single_shift_square hn sparse (by decide : Nat.Prime 7) (by decide) (by decide) m0_1 d0_1
  · have seed0 : 13313 ∣ 1 + 926510094425921 ^ (2 ^ 8 : ℕ) :=
      residue_div 13313 3 926510094425921 256 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 (by norm_num : Nat.Prime 13313)
      (by decide) (by decide) (by decide : (7 : ℕ) ∣ 1 + 13313)
    have seed1 : 7681 ∣ 1 + 926510094425921 ^ (2 ^ 8 : ℕ) :=
      residue_div 7681 3 926510094425921 256 (by decide) (by decide +kernel) (by decide +kernel)
    have d1_0 := seed1.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m1_1, d1_1⟩ := forced_shift hn sparse pm d1_0 (by norm_num : Nat.Prime 7681)
      (by decide) (by decide) (by decide : (167 : ℕ) ∣ 1 + 7681)
    obtain ⟨m1_2, d1_2⟩ := forced_shift hn sparse m1_1 d1_1 (by norm_num : Nat.Prime 167)
      (by decide) (by decide) (by decide : (7 : ℕ) ∣ 1 + 167)
    exact distinct_shifts_square hn sparse (by decide : Nat.Prime 7) (by decide) (by decide)
      (by decide) m0_1 m1_2 d0_1 d1_2
  · have seed0 : 12289 ∣ 1 + 926510094425921 ^ (2 ^ 10 : ℕ) :=
      residue_div 12289 3 926510094425921 1024 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 (by norm_num : Nat.Prime 12289)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 12289)
    have seed1 : 12289 ∣ 1 + 926510094425921 ^ (2 ^ 10 : ℕ) :=
      residue_div 12289 3 926510094425921 1024 (by decide) (by decide +kernel) (by decide +kernel)
    have d1_0 := seed1.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m1_1, d1_1⟩ := forced_shift hn sparse pm d1_0 (by norm_num : Nat.Prime 12289)
      (by decide) (by decide) (by decide : (1229 : ℕ) ∣ 1 + 12289)
    obtain ⟨m1_2, d1_2⟩ := forced_shift hn sparse m1_1 d1_1 (by norm_num : Nat.Prime 1229)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 1229)
    exact distinct_shifts_square hn sparse (by decide : Nat.Prime 5) (by decide) (by decide)
      (by decide) m0_1 m1_2 d0_1 d1_2
  · have seed0 : 40961 ∣ 1 + 926510094425921 ^ (2 ^ 11 : ℕ) :=
      residue_div 40961 3 926510094425921 2048 (by decide) (by decide +kernel) (by decide +kernel)
    have d0_0 := seed0.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0_1, d0_1⟩ := forced_shift hn sparse pm d0_0 (by norm_num : Nat.Prime 40961)
      (by decide) (by decide) (by decide : (6827 : ℕ) ∣ 1 + 40961)
    obtain ⟨m0_2, d0_2⟩ := forced_shift hn sparse m0_1 d0_1 (by norm_num : Nat.Prime 6827)
      (by decide) (by decide) (by decide : (569 : ℕ) ∣ 1 + 6827)
    obtain ⟨m0_3, d0_3⟩ := forced_shift hn sparse m0_2 d0_2 (by norm_num : Nat.Prime 569)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 569)
    have seed1 : 40961 ∣ 1 + 926510094425921 ^ (2 ^ 11 : ℕ) :=
      residue_div 40961 3 926510094425921 2048 (by decide) (by decide +kernel) (by decide +kernel)
    have d1_0 := seed1.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m1_1, d1_1⟩ := forced_shift hn sparse pm d1_0 (by norm_num : Nat.Prime 40961)
      (by decide) (by decide) (by decide : (6827 : ℕ) ∣ 1 + 40961)
    obtain ⟨m1_2, d1_2⟩ := forced_shift hn sparse m1_1 d1_1 (by norm_num : Nat.Prime 6827)
      (by decide) (by decide) (by decide : (569 : ℕ) ∣ 1 + 6827)
    obtain ⟨m1_3, d1_3⟩ := forced_shift hn sparse m1_2 d1_2 (by norm_num : Nat.Prime 569)
      (by decide) (by decide) (by decide : (19 : ℕ) ∣ 1 + 569)
    obtain ⟨m1_4, d1_4⟩ := forced_shift hn sparse m1_3 d1_3 (by norm_num : Nat.Prime 19)
      (by decide) (by decide) (by decide : (5 : ℕ) ∣ 1 + 19)
    exact distinct_shifts_square hn sparse (by decide : Nat.Prime 5) (by decide) (by decide)
      (by decide) m0_3 m1_4 d0_3 d1_4

private theorem forced_companion {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (pm : 926510094425921 ∈ n.primeFactors) (h : n.factorization 926510094425921 % 8 = 4) :
    10325199365302686583452476800176680108279237050028369 ∈ S ∧ n.factorization 10325199365302686583452476800176680108279237050028369 % 2 = 0 ∧ n.factorization 35683889 = 1 := by
  have pp : 35683889 ∣ 1 + 926510094425921 ^ n.factorization 926510094425921 :=
    (by decide +kernel : 35683889 ∣ 1 + 926510094425921 ^ (4:ℕ)).trans
      (one_add_pow_dvd_of_odd_mul (z := 926510094425921) h)
  have rp : 10325199365302686583452476800176680108279237050028369 ∣ 1 + 926510094425921 ^ n.factorization 926510094425921 :=
    (by decide +kernel : 10325199365302686583452476800176680108279237050028369 ∣ 1 + 926510094425921 ^ (4:ℕ)).trans
      (one_add_pow_dvd_of_odd_mul (z := 926510094425921) h)
  obtain ⟨mp, five⟩ := forced_shift hn sparse pm pp prime_35683889
    (by decide) (by decide) (by decide : 5 ∣ 1 + 35683889)
  have div := rp.trans (dvd_prod_of_mem (fun z : ℕ => 1 + z ^ n.factorization z) pm)
  rw [prod_eq_two_mul hn] at div
  have rd := (prime_10325199365302686583452476800176680108279237050028369.dvd_mul.mp div).resolve_left (by decide : ¬10325199365302686583452476800176680108279237050028369 ∣ 2)
  have mr := Nat.mem_primeFactors.mpr ⟨prime_10325199365302686583452476800176680108279237050028369, rd, hn.2.ne'⟩
  have positive := prime_10325199365302686583452476800176680108279237050028369.factorization_pos_of_dvd hn.2.ne' rd
  have parity : n.factorization 10325199365302686583452476800176680108279237050028369 % 2 = 0 := by
    by_contra hpar
    have odd : n.factorization 10325199365302686583452476800176680108279237050028369 % (2 * 1) = 1 := by omega
    have fiveR := (by decide +kernel : 5 ∣ 1 + 10325199365302686583452476800176680108279237050028369 ^ (1:ℕ)).trans
      (one_add_pow_dvd_of_odd_mul (z := 10325199365302686583452476800176680108279237050028369) odd)
    exact distinct_shifts_square hn sparse (by decide : Nat.Prime 5) (by decide)
      (by decide) (by decide) mp mr five fiveR
  have posP := prime_35683889.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mp)
  have oneP : ¬2 ≤ n.factorization 35683889 := fun h2 =>
    sparse _ prime_35683889 (by decide) (by decide)
      ((prime_35683889.pow_dvd_iff_le_factorization hn.2.ne').mpr h2)
  exact ⟨(hS _).mpr ⟨prime_10325199365302686583452476800176680108279237050028369, by decide,
    (prime_10325199365302686583452476800176680108279237050028369.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩, parity, by omega⟩

private theorem level_cases (e : ℕ)
    (h0 : e % 2 ≠ 1)
    (h1 : e % 4 ≠ 2)
    (h3 : e % 16 ≠ 8)
    (h4 : e % 32 ≠ 16)
    (h6 : e % 128 ≠ 64)
    (h7 : e % 256 ≠ 128)
    (h8 : e % 512 ≠ 256)
    (h9 : e % 1024 ≠ 512)
    (h10 : e % 2048 ≠ 1024)
    (h11 : e % 4096 ≠ 2048)
    : e % 8 = 4 ∨ e % 64 = 32 ∨ 4096 ∣ e := by
  by_cases h2 : e%8=4
  · exact Or.inl h2
  by_cases h5 : e%64=32
  · exact Or.inr (Or.inl h5)
  apply Or.inr; apply Or.inr
  have dv0 : 1 ∣ e := one_dvd _
  have dv1 : 2 ∣ e := next_divisor (by decide) dv0 h0
  have dv2 : 4 ∣ e := next_divisor (by decide) dv1 h1
  have dv3 : 8 ∣ e := next_divisor (by decide) dv2 h2
  have dv4 : 16 ∣ e := next_divisor (by decide) dv3 h3
  have dv5 : 32 ∣ e := next_divisor (by decide) dv4 h4
  have dv6 : 64 ∣ e := next_divisor (by decide) dv5 h5
  have dv7 : 128 ∣ e := next_divisor (by decide) dv6 h6
  have dv8 : 256 ∣ e := next_divisor (by decide) dv7 h7
  have dv9 : 512 ∣ e := next_divisor (by decide) dv8 h8
  have dv10 : 1024 ∣ e := next_divisor (by decide) dv9 h9
  have dv11 : 2048 ∣ e := next_divisor (by decide) dv10 h10
  have dv12 : 4096 ∣ e := next_divisor (by decide) dv11 h11
  exact dv12

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S →
    926510094425921 ∈ S →
    n.factorization 3 % 64 = 32 →
    (∀ c ∈ S, 5 ≤ c → 374857981681 < c) →
    (∀ k ∈ ({9, 14, 15, 16, 18, 22} : Finset ℕ),
      n.factorization 926510094425921 % (2 * 2 ^ k) ≠ 2 ^ k) →
    n.factorization 926510094425921 % 8 = 4 → 10325199365302686583452476800176680108279237050028369 ∈ S →
    n.factorization 10325199365302686583452476800176680108279237050028369 % 2 = 0 → n.factorization 35683889 = 1 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S →
    926510094425921 ∈ S →
    n.factorization 3 % 64 = 32 →
    (∀ c ∈ S, 5 ≤ c → 374857981681 < c) →
    (∀ k ∈ ({9, 14, 15, 16, 18, 22} : Finset ℕ),
      n.factorization 926510094425921 % (2 * 2 ^ k) ≠ 2 ^ k) →
    n.factorization 926510094425921 % 64 = 32 →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ 926510094425921 ^ n.factorization 926510094425921 + 1 → 64 ∣ p-1) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S →
    926510094425921 ∈ S →
    n.factorization 3 % 64 = 32 →
    (∀ c ∈ S, 5 ≤ c → 374857981681 < c) →
    (∀ k ∈ ({9, 14, 15, 16, 18, 22} : Finset ℕ),
      n.factorization 926510094425921 % (2 * 2 ^ k) ≠ 2 ^ k) →
    4096 ∣ n.factorization 926510094425921 →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ 926510094425921 ^ n.factorization 926510094425921 + 1 → 8192 ∣ p-1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩ ⟨C,hc⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn S hS size thin three active table3 table5 table7 comp row large old
  have sparse : ∀ p, p.Prime → 5 ≤ p → p ≤ 374857981681 → ¬ p ^ 2 ∣ n := by
    intro p hp lo hi square
    exact (Nat.not_lt_of_ge hi) (large p ((hS p).mpr ⟨hp,by omega,square⟩) lo)
  obtain ⟨hp,_,hd⟩ := (hS _).mp comp
  have div := (dvd_pow_self 926510094425921 (by decide : (2:ℕ) ≠ 0)).trans hd
  have pm := Nat.mem_primeFactors.mpr ⟨hp,div,hn.2.ne'⟩
  have ex := low_exclusions hn pm sparse
  have cases := level_cases (n.factorization 926510094425921)
    (ex 0 (by decide))
    (ex 1 (by decide))
    (ex 3 (by decide))
    (ex 4 (by decide))
    (ex 6 (by decide))
    (ex 7 (by decide))
    (ex 8 (by decide))
    (old 9 (by decide))
    (ex 10 (by decide))
    (ex 11 (by decide))
  rcases cases with lo | med | high
  · obtain ⟨mem,ev,one⟩ := forced_companion hn hS sparse pm lo
    exact (ha n hn S hS three comp row large old lo mem ev one).trans (le_max_left _ _)
  · have mid : 32 ∣ n.factorization 926510094425921 := by omega
    have pr := fun (p : ℕ) (hp : p.Prime) (gt : 2 < p) (d : p ∣ 926510094425921 ^ n.factorization 926510094425921 + 1) =>
      two_pow_succ_dvd_prime_sub_one (t := 5) hp gt mid d
    exact (hb n hn S hS three comp row large old med pr).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have pr := fun (p : ℕ) (hp : p.Prime) (gt : 2 < p) (d : p ∣ 926510094425921 ^ n.factorization 926510094425921 + 1) =>
      two_pow_succ_dvd_prime_sub_one (t := 12) hp gt high d
    exact (hc n hn S hS three comp row large old high pr).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H2_R1
