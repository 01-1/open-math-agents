import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2

/-! Weighted prime path sieve for the exponent eleven residual balance. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
namespace OMA.ElevenSieve
def BB (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
def blocked : Finset ℕ := {7,17,67,83,331,661,257,43,11}
def allowed (m : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ blocked ∧
  (∀ r ∈ blocked, ¬ r ∣ p+1) ∧ (m = true → p ≠ 19 ∧ ¬ 19 ∣ p+1)

def beta0 (p : ℕ) : ℚ :=
  if p = 5 then 32032/24309 else
  if p = 19 then 80080/72927 else
  if p = 23 then 96/91 else
  if p = 31 then 512512/486513 else
  if p = 37 then 76076/72927 else
  if p = 47 then 32032/31191 else
  if p = 53 then 16016/15577 else
  if p = 61 then 496496/486513 else
  if p = 71 then 32032/31413 else
  if p = 73 then 2002/1971 else
  if p = 127 then 96/95 else
  if p = 137 then 92/91 else
  if p = 191 then 64064/63603 else
  if p = 211 then 424424/420579 else
  if p = 281 then 94094/93573 else
  if p = 283 then 284284/282717 else
  if p = 421 then 422422/420579 else
  if p = 487 then 488488/486513 else
  BB p

def beta1 (p : ℕ) : ℚ :=
  if p = 5 then 144/115 else
  if p = 23 then 96/91 else
  if p = 29 then 24/23 else
  if p = 31 then 512512/486513 else
  if p = 47 then 32032/31191 else
  if p = 53 then 16016/15577 else
  if p = 61 then 496496/486513 else
  if p = 71 then 32032/31413 else
  if p = 127 then 96/95 else
  if p = 137 then 92/91 else
  if p = 173 then 116/115 else
  if p = 191 then 64064/63603 else
  if p = 211 then 424424/420579 else
  if p = 281 then 94094/93573 else
  if p = 283 then 284284/282717 else
  if p = 421 then 422422/420579 else
  if p = 487 then 488488/486513 else
  BB p

def beta (b : Bool) (p : ℕ) : ℚ := if b then beta1 p else beta0 p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma beta_bounds (b : Bool) {p : ℕ} (hp : 2 ≤ p) :
    1+1/(p:ℚ) ≤ beta b p ∧ beta b p ≤ BB p := by
  cases b
  · by_cases h5 : p = 5
    · subst p; norm_num [beta,beta0,BB]
    by_cases h19 : p = 19
    · subst p; norm_num [beta,beta0,BB]
    by_cases h23 : p = 23
    · subst p; norm_num [beta,beta0,BB]
    by_cases h31 : p = 31
    · subst p; norm_num [beta,beta0,BB]
    by_cases h37 : p = 37
    · subst p; norm_num [beta,beta0,BB]
    by_cases h47 : p = 47
    · subst p; norm_num [beta,beta0,BB]
    by_cases h53 : p = 53
    · subst p; norm_num [beta,beta0,BB]
    by_cases h61 : p = 61
    · subst p; norm_num [beta,beta0,BB]
    by_cases h71 : p = 71
    · subst p; norm_num [beta,beta0,BB]
    by_cases h73 : p = 73
    · subst p; norm_num [beta,beta0,BB]
    by_cases h127 : p = 127
    · subst p; norm_num [beta,beta0,BB]
    by_cases h137 : p = 137
    · subst p; norm_num [beta,beta0,BB]
    by_cases h191 : p = 191
    · subst p; norm_num [beta,beta0,BB]
    by_cases h211 : p = 211
    · subst p; norm_num [beta,beta0,BB]
    by_cases h281 : p = 281
    · subst p; norm_num [beta,beta0,BB]
    by_cases h283 : p = 283
    · subst p; norm_num [beta,beta0,BB]
    by_cases h421 : p = 421
    · subst p; norm_num [beta,beta0,BB]
    by_cases h487 : p = 487
    · subst p; norm_num [beta,beta0,BB]
    have he : beta false p = BB p := by simp [beta,beta0,h5,h19,h23,h31,h37,h47,h53,h61,h71,h73,h127,h137,h191,h211,h281,h283,h421,h487]
    rw [he]
    exact ⟨one_add_le_B hp,le_rfl⟩
  · by_cases h5 : p = 5
    · subst p; norm_num [beta,beta1,BB]
    by_cases h23 : p = 23
    · subst p; norm_num [beta,beta1,BB]
    by_cases h29 : p = 29
    · subst p; norm_num [beta,beta1,BB]
    by_cases h31 : p = 31
    · subst p; norm_num [beta,beta1,BB]
    by_cases h47 : p = 47
    · subst p; norm_num [beta,beta1,BB]
    by_cases h53 : p = 53
    · subst p; norm_num [beta,beta1,BB]
    by_cases h61 : p = 61
    · subst p; norm_num [beta,beta1,BB]
    by_cases h71 : p = 71
    · subst p; norm_num [beta,beta1,BB]
    by_cases h127 : p = 127
    · subst p; norm_num [beta,beta1,BB]
    by_cases h137 : p = 137
    · subst p; norm_num [beta,beta1,BB]
    by_cases h173 : p = 173
    · subst p; norm_num [beta,beta1,BB]
    by_cases h191 : p = 191
    · subst p; norm_num [beta,beta1,BB]
    by_cases h211 : p = 211
    · subst p; norm_num [beta,beta1,BB]
    by_cases h281 : p = 281
    · subst p; norm_num [beta,beta1,BB]
    by_cases h283 : p = 283
    · subst p; norm_num [beta,beta1,BB]
    by_cases h421 : p = 421
    · subst p; norm_num [beta,beta1,BB]
    by_cases h487 : p = 487
    · subst p; norm_num [beta,beta1,BB]
    have he : beta true p = BB p := by simp [beta,beta1,h5,h23,h29,h31,h47,h53,h61,h71,h127,h137,h173,h191,h211,h281,h283,h421,h487]
    rw [he]
    exact ⟨one_add_le_B hp,le_rfl⟩

lemma edge_large {b : Bool} {c p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) (hle : d ≤ p)
    (hh : (1+1/(c:ℚ))*BB d ≤ beta b c) :
    (1+1/(c:ℚ))*beta b p ≤ beta b c := by
  exact (mul_le_mul_of_nonneg_left ((beta_bounds b hp).2.trans (B_anti hd hle))
    (by positivity)).trans hh

lemma two_c_dvd {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p+1) : 2*c ∣ p+1 := by
  have h2 : 2 ∣ p+1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  exact ((Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)).mul_dvd_of_dvd_of_dvd h2 hd

lemma edge0_5 {p : ℕ} (hg : allowed false p) (hd : 5 ∣ p+1) :
    (1+1/(5:ℚ))*beta false p ≤ beta false 5 := by
  by_cases hl : 22 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 5) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 9 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 9) hg.1)
  · have he : p = 19 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_19 {p : ℕ} (hg : allowed false p) (hd : 19 ∣ p+1) :
    (1+1/(19:ℚ))*beta false p ≤ beta false 19 := by
  by_cases hl : 48 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 19) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 37 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_23 {p : ℕ} (hg : allowed false p) (hd : 23 ∣ p+1) :
    (1+1/(23:ℚ))*beta false p ≤ beta false 23 := by
  by_cases hl : 183 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 23) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 3 := by omega
  interval_cases k
  · have he : p = 45 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 45) hg.1)
  · have he : p = 91 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 91) hg.1)
  · have he : p = 137 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_31 {p : ℕ} (hg : allowed false p) (hd : 31 ∣ p+1) :
    (1+1/(31:ℚ))*beta false p ≤ beta false 31 := by
  by_cases hl : 99 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 31) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 61 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_37 {p : ℕ} (hg : allowed false p) (hd : 37 ∣ p+1) :
    (1+1/(37:ℚ))*beta false p ≤ beta false 37 := by
  by_cases hl : 129 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 37) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 73 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_47 {p : ℕ} (hg : allowed false p) (hd : 47 ∣ p+1) :
    (1+1/(47:ℚ))*beta false p ≤ beta false 47 := by
  by_cases hl : 361 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 47) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 3 := by omega
  interval_cases k
  · have he : p = 93 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 93) hg.1)
  · have he : p = 187 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 187) hg.1)
  · have he : p = 281 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_53 {p : ℕ} (hg : allowed false p) (hd : 53 ∣ p+1) :
    (1+1/(53:ℚ))*beta false p ≤ beta false 53 := by
  by_cases hl : 220 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 53) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 105 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 105) hg.1)
  · have he : p = 211 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_61 {p : ℕ} (hg : allowed false p) (hd : 61 ∣ p+1) :
    (1+1/(61:ℚ))*beta false p ≤ beta false 61 := by
  by_cases hl : 494 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 61) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 4 := by omega
  interval_cases k
  · have he : p = 121 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 121) hg.1)
  · have he : p = 243 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 243) hg.1)
  · have he : p = 365 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 365) hg.1)
  · have he : p = 487 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_71 {p : ℕ} (hg : allowed false p) (hd : 71 ∣ p+1) :
    (1+1/(71:ℚ))*beta false p ≤ beta false 71 := by
  by_cases hl : 362 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 71) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 141 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 141) hg.1)
  · have he : p = 283 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_73 {p : ℕ} (hg : allowed false p) (hd : 73 ∣ p+1) :
    (1+1/(73:ℚ))*beta false p ≤ beta false 73 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 73) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 6 := by omega
  interval_cases k
  · have he : p = 145 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 145) hg.1)
  · have he : p = 291 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 291) hg.1)
  · have he : p = 437 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 437) hg.1)
  · have he : p = 583 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 583) hg.1)
  · have he : p = 729 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 729) hg.1)
  · have he : p = 875 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 875) hg.1)

lemma edge0_127 {p : ℕ} (hg : allowed false p) (hd : 127 ∣ p+1) :
    (1+1/(127:ℚ))*beta false p ≤ beta false 127 := by
  by_cases hl : 761 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 127) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 253 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 253) hg.1)
  · have he : p = 507 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 507) hg.1)

lemma edge0_137 {p : ℕ} (hg : allowed false p) (hd : 137 ∣ p+1) :
    (1+1/(137:ℚ))*beta false p ≤ beta false 137 := by
  by_cases hl : 547 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 137) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 273 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 273) hg.1)

lemma edge0_191 {p : ℕ} (hg : allowed false p) (hd : 191 ∣ p+1) :
    (1+1/(191:ℚ))*beta false p ≤ beta false 191 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 191) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 381 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 381) hg.1)
  · have he : p = 763 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 763) hg.1)

lemma edge0_211 {p : ℕ} (hg : allowed false p) (hd : 211 ∣ p+1) :
    (1+1/(211:ℚ))*beta false p ≤ beta false 211 := by
  by_cases hl : 458 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 211) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 421 := by omega
    subst p
    norm_num [beta,beta0,BB]

lemma edge0_281 {p : ℕ} (hg : allowed false p) (hd : 281 ∣ p+1) :
    (1+1/(281:ℚ))*beta false p ≤ beta false 281 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 281) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 561 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 561) hg.1)

lemma edge0_283 {p : ℕ} (hg : allowed false p) (hd : 283 ∣ p+1) :
    (1+1/(283:ℚ))*beta false p ≤ beta false 283 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 283) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 565 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 565) hg.1)

lemma edge0_421 {p : ℕ} (hg : allowed false1/(283:ℚ))*beta false p ≤ beta false 283 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 283) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 565 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 565) hg.1)

lemma edge0_421 {p : ℕ} (hg : allowed false p) (hd : 421 ∣ p+1) :
    (1+1/(421:ℚ))*beta false p ≤ beta false 421 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 421) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 841 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 841) hg.1)

lemma edge0_487 {p : ℕ} (hg : allowed false p) (hd : 487 ∣ p+1) :
    (1+1/(487:ℚ))*beta false p ≤ beta false 487 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta0,BB])
  have hdiv := two_c_dvd (c := 487) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 973 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 973) hg.1)

lemma edge1_5 {p : ℕ} (hg : allowed true p) (hd : 5 ∣ p+1) :
    (1+1/(5:ℚ))*beta true p ≤ beta true 5 := by
  by_cases hl : 47 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 5) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 4 := by omega
  interval_cases k
  · have he : p = 9 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 9) hg.1)
  · have he : p = 19 := by omega
    subst p
    exact False.elim ((hg.2.2.2.2.2 rfl).1 rfl)
  · have he : p = 29 := by omega
    subst p
    norm_num [beta,beta1,BB]
  · have he : p = 39 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 39) hg.1)

lemma edge1_23 {p : ℕ} (hg : allowed true p) (hd : 23 ∣ p+1) :
    (1+1/(23:ℚ))*beta true p ≤ beta true 23 := by
  by_cases hl : 183 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 23) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 3 := by omega
  interval_cases k
  · have he : p = 45 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 45) hg.1)
  · have he : p = 91 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 91) hg.1)
  · have he : p = 137 := by omega
    subst p
    norm_num [beta,beta1,BB]

lemma edge1_29 {p : ℕ} (hg : allowed true p) (hd : 29 ∣ p+1) :
    (1+1/(29:ℚ))*beta true p ≤ beta true 29 := by
  by_cases hl : 231 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 29) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 3 := by omega
  interval_cases k
  · have he : p = 57 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 57) hg.1)
  · have he : p = 115 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 115) hg.1)
  · have he : p = 173 := by omega
    subst p
    norm_num [beta,beta1,BB]

lemma edge1_31 {p : ℕ} (hg : allowed true p) (hd : 31 ∣ p+1) :
    (1+1/(31:ℚ))*beta true p ≤ beta true 31 := by
  by_cases hl : 99 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 31) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 61 := by omega
    subst p
    norm_num [beta,beta1,BB]

lemma edge1_47 {p : ℕ} (hg : allowed true p) (hd : 47 ∣ p+1) :
    (1+1/(47:ℚ))*beta true p ≤ beta true 47 := by
  by_cases hl : 361 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 47) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 3 := by omega
  interval_cases k
  · have he : p = 93 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 93) hg.1)
  · have he : p = 187 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 187) hg.1)
  · have he : p = 281 := by omega
    subst p
    norm_num [beta,beta1,BB]

lemma edge1_53 {p : ℕ} (hg : allowed true p) (hd : 53 ∣ p+1) :
    (1+1/(53:ℚ))*beta true p ≤ beta true 53 := by
  by_cases hl : 220 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 53) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 105 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 105) hg.1)
  · have he : p = 211 := by omega
    subst p
    norm_num [beta,beta1,BB]

lemma edge1_61 {p : ℕ} (hg : allowed true p) (hd : 61 ∣ p+1) :
    (1+1/(61:ℚ))*beta true p ≤ beta true 61 := by
  by_cases hl : 494 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 61) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 4 := by omega
  interval_cases k
  · have he : p = 121 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 121) hg.1)
  · have he : p = 243 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 243) hg.1)
  · have he : p = 365 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 365) hg.1)
  · have he : p = 487 := by omega
    subst p
    norm_num [beta,beta1,BB]

lemma edge1_71 {p : ℕ} (hg : allowed true p) (hd : 71 ∣ p+1) :
    (1+1/(71:ℚ))*beta true p ≤ beta true 71 := by
  by_cases hl : 362 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 71) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 141 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 141) hg.1)
  · have he : p = 283 := by omega
    subst p
    norm_num [beta,beta1,BB]

lemma edge1_127 {p : ℕ} (hg : allowed true p) (hd : 127 ∣ p+1) :
    (1+1/(127:ℚ))*beta true p ≤ beta true 127 := by
  by_cases hl : 761 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 127) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 253 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 253) hg.1)
  · have he : p = 507 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 507) hg.1)

lemma edge1_137 {p : ℕ} (hg : allowed true p) (hd : 137 ∣ p+1) :
    (1+1/(137:ℚ))*beta true p ≤ beta true 137 := by
  by_cases hl : 547 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 137) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 273 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 273) hg.1)

lemma edge1_173 {p : ℕ} (hg : allowed true p) (hd : 173 ∣ p+1) :
    (1+1/(173:ℚ))*beta true p ≤ beta true 173 := by
  by_cases hl : 691 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 173) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 345 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 345) hg.1)

lemma edge1_191 {p : ℕ} (hg : allowed true p) (hd : 191 ∣ p+1) :
    (1+1/(191:ℚ))*beta true p ≤ beta true 191 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 191) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 2 := by omega
  interval_cases k
  · have he : p = 381 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 381) hg.1)
  · have he : p = 763 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 763) hg.1)

lemma edge1_211 {p : ℕ} (hg : allowed true p) (hd : 211 ∣ p+1) :
    (1+1/(211:ℚ))*beta true p ≤ beta true 211 := by
  by_cases hl : 458 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 211) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 421 := by omega
    subst p
    norm_num [beta,beta1,BB]

lemma edge1_281 {p : ℕ} (hg : allowed true p) (hd : 281 ∣ p+1) :
    (1+1/(281:ℚ))*beta true p ≤ beta true 281 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 281) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 561 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 561) hg.1)

lemma edge1_283 {p : ℕ} (hg : allowed true p) (hd : 283 ∣ p+1) :
    (1+1/(283:ℚ))*beta true p ≤ beta true 283 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 283) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 565 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 565) hg.1)

lemma edge1_421 {p : ℕ} (hg : allowed true p) (hd : 421 ∣ p+1) :
    (1+1/(421:ℚ))*beta true p ≤ beta true 421 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 421) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 841 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 841) hg.1)

lemma edge1_487 {p : ℕ} (hg : allowed true p) (hd : 487 ∣ p+1) :
    (1+1/(487:ℚ))*beta true p ≤ beta true 487 := by
  by_cases hl : 1000 ≤ p
  · exact edge_large hg.1.two_le (by norm_num) hl (by norm_num [beta,beta1,BB])
  have hdiv := two_c_dvd (c := 487) (by norm_num) (by decide) hg.1 hg.2.1 hd
  obtain ⟨k,hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 1 := by omega
  interval_cases k
  · have he : p = 973 := by omega
    subst p
    exact False.elim ((by norm_num : ¬ Nat.Prime 973) hg.1)

lemma edge0 {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hg : allowed false p) (hd : c ∣ p+1) :
    (1+1/(c:ℚ))*beta false p ≤ beta false c := by
  by_cases h5 : c = 5
  · subst c; exact edge0_5 hg hd
  by_cases h19 : c = 19
  · subst c; exact edge0_19 hg hd
  by_cases h23 : c = 23
  · subst c; exact edge0_23 hg hd
  by_cases h31 : c = 31
  · subst c; exact edge0_31 hg hd
  by_cases h37 : c = 37
  · subst c; exact edge0_37 hg hd
  by_cases h47 : c = 47
  · subst c; exact edge0_47 hg hd
  by_cases h53 : c = 53
  · subst c; exact edge0_53 hg hd
  by_cases h61 : c = 61
  · subst c; exact edge0_61 hg hd
  by_cases h71 : c = 71
  · subst c; exact edge0_71 hg hd
  by_cases h73 : c = 73
  · subst c; exact edge0_73 hg hd
  by_cases h127 : c = 127
  · subst c; exact edge0_127 hg hd
  by_cases h137 : c = 137
  · subst c; exact edge0_137 hg hd
  by_cases h191 : c = 191
  · subst c; exact edge0_191 hg hd
  by_cases h211 : c = 211
  · subst c; exact edge0_211 hg hd
  by_cases h281 : c = 281
  · subst c; exact edge0_281 hg hd
  by_cases h283 : c = 283
  · subst c; exact edge0_283 hg hd
  by_cases h421 : c = 421
  · subst c; exact edge0_421 hg hd
  by_cases h487 : c = 487
  · subst c; exact edge0_487 hg hd
  have he : beta false c = BB c := by simp [beta,beta0,h5,h19,h23,h31,h37,h47,h53,h61,h71,h73,h127,h137,h191,h211,h281,h283,h421,h487]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (beta_bounds _ hg.1.two_le).2
    (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hg.1 hg.2.1 hd))

lemma edge1 {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hg : allowed true p) (hd : c ∣ p+1) :
    (1+1/(c:ℚ))*beta true p ≤ beta true c := by
  by_cases h5 : c = 5
  · subst c; exact edge1_5 hg hd
  by_cases h23 : c = 23
  · subst c; exact edge1_23 hg hd
  by_cases h29 : c = 29
  · subst c; exact edge1_29 hg hd
  by_cases h31 : c = 31
  · subst c; exact edge1_31 hg hd
  by_cases h47 : c = 47
  · subst c; exact edge1_47 hg hd
  by_cases h53 : c = 53
  · subst c; exact edge1_53 hg hd
  by_cases h61 : c = 61
  · subst c; exact edge1_61 hg hd
  by_cases h71 : c = 71
  · subst c; exact edge1_71 hg hd
  by_cases h127 : c = 127
  · subst c; exact edge1_127 hg hd
  by_cases h137 : c = 137
  · subst c; exact edge1_137 hg hd
  by_cases h173 : c = 173
  · subst c; exact edge1_173 hg hd
  by_cases h191 : c = 191
  · subst c; exact edge1_191 hg hd
  by_cases h211 : c = 211
  · subst c; exact edge1_211 hg hd
  by_cases h281 : c = 281
  · subst c; exact edge1_281 hg hd
  by_cases h283 : c = 283
  · subst c; exact edge1_283 hg hd
  by_cases h421 : c = 421
  · subst c; exact edge1_421 hg hd
  by_cases h487 : c = 487
  · subst c; exact edge1_487 hg hd
  have he : beta true c = BB c := by simp [beta,beta1,h5,h23,h29,h31,h47,h53,h61,h71,h127,h137,h173,h191,h211,h281,h283,h421,h487]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (beta_bounds _ hg.1.two_le).2
    (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hg.1 hg.2.1 hd))

lemma edge {b : Bool} {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hg : allowed b p) (hd : c ∣ p+1) :
    (1+1/(c:ℚ))*beta b p ≤ beta b c := by
  cases b
  · exact edge0 hc hc2 hg hd
  · exact edge1 hc hc2 hg hd

end OMA.ElevenSieve


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
namespace OMA.ElevenSieve

def t : ℚ := 101/100
def exceptional : Finset ℕ := {5,23,47}
def delta (b : Bool) (p : ℕ) : ℚ := if p ∈ exceptional then beta b p / t else 1

lemma delta_ge (b : Bool) (p : ℕ) : 1 ≤ delta b p := by
  by_cases h :  (hc2 : c ≠ 2) (hg : allowed b p) (hd : c ∣ p+1) :
    (1+1/(c:ℚ))*beta b p ≤ beta b c := by
  cases b
  · exact edge0 hc hc2 hg hd
  · exact edge1 hc hc2 hg hd

end OMA.ElevenSieve


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
namespace OMA.ElevenSieve

def t : ℚ := 101/100
def exceptional : Finset ℕ := {5,23,47}
def delta (b : Bool) (p : ℕ) : ℚ := if p ∈ exceptional then beta b p / t else 1

lemma delta_ge (b : Bool) (p : ℕ) : 1 ≤ delta b p := by
  by_cases h : p ∈ exceptional
  · simp only [exceptional,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> cases b <;> norm_num [delta,exceptional,beta,beta0,beta1,t]
  · simp [delta,h]

lemma fact_three {q k j : ℕ} (he : q+1=2^k*3^j) : (q+1).factorization 3 = j := by
  rw [he, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply]
  norm_num [Nat.prime_two.factorization, Nat.prime_three.factorization]

lemma root_weight {b : Bool} {q k j : ℕ} (hq : allowed b q) (hk : 1≤k) (hj : 1≤j)
    (he : q+1=2^k*3^j) : beta b q ≤ t^j*delta b q := by
  by_cases hlarge : 201 ≤ q
  · have hB := (beta_bounds b hq.1.two_le).2.trans (B_anti (by norm_num : 2≤201) hlarge)
    have hpow : t ≤ t^j := by
      simpa using pow_le_pow_right₀ (show (1:ℚ)≤t by norm_num [t]) hj
    have h1 : BB 201 = t := by norm_num [BB,t]
    change beta b q ≤ BB 201 at hB
    rw [h1] at hB
    exact hB.trans (hpow.trans (le_mul_of_one_le_right (pow_nonneg (by norm_num [t]) _) (delta_ge b q)))
  have hkhi : k ≤ 7 := by
    by_contra! hh
    have h1 := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤k by omega)
    have h2 := Nat.le_mul_of_pos_right (2^k) (show 0<3^j by positivity)
    norm_num at h1
    omega
  have hjhi : j ≤ 4 := by
    by_contra! hh
    have h1 := Nat.pow_le_pow_right (by decide : 0<3) (show 5≤j by omega)
    have h2 := Nat.le_mul_of_pos_left (3^j) (show 0<2^k by positivity)
    norm_num at h1
    omega
  interval_cases j <;> interval_cases k
  · norm_num at he
    have hqval : q = 5 := by omega
    subst q
    cases b <;> norm_num [beta,beta0,beta1,BB,delta,t,exceptional]
  · norm_num at he
    have hqval : q = 11 := by omega
    subst q
    exact False.elim (hq.2.2.2.1 (by decide : 11 ∈ blocked))
  · norm_num at he
    have hqval : q = 23 := by omega
    subst q
    cases b <;> norm_num [beta,beta0,beta1,BB,delta,t,exceptional]
  · norm_num at he
    have hqval : q = 47 := by omega
    subst q
    cases b <;> norm_num [beta,beta0,beta1,BB,delta,t,exceptional]
  · norm_num at he
    have hqval : q = 95 := by omega
    subst q
    exact False.elim ((by norm_num : ¬ Nat.Prime 95) hq.1)
  · norm_num at he
    have hqval : q = 191 := by omega
    subst q
    cases b <;> norm_num [beta,beta0,beta1,BB,delta,t,exceptional]
  · norm_num at he
    omega
  · norm_num at he
    have hqval : q = 17 := by omega
    subst q
    exact False.elim (hq.2.2.2.1 (by decide : 17 ∈ blocked))
  · norm_num at he
    have hqval : q = 35 := by omega
    subst q
    exact False.elim ((by norm_num : ¬ Nat.Prime 35) hq.1)
  · norm_num at he
    have hqval : q = 71 := by omega
    subst q
    cases b <;> norm_num [beta,beta0,beta1,BB,delta,t,exceptional]
  · norm_num at he
    have hqval : q = 143 := by omega
    subst q
    exact False.elim ((by norm_num : ¬ Nat.Prime 143) hq.1)
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    have hqval : q = 53 := by omega
    subst q
    cases b <;> norm_num [beta,beta0,beta1,BB,delta,t,exceptional]
  · norm_num at he
    have hqval : q = 107 := by omega
    subst q
    cases b <;> norm_num [beta,beta0,beta1,BB,delta,t,exceptional]
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    have hqval : q = 161 := by omega
    subst q
    exact False.elim ((by norm_num : ¬ Nat.Prime 161) hq.1)
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    omega
  · norm_num at he
    omega

end OMA.ElevenSieve

namespace OMA.ElevenSieve
lemma one_le_beta (b : Bool) {p : ℕ} (hp : 2≤p) : 1≤beta b p := by
  have h := (beta_bounds b hp).1
  have h0 : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

def deltaR (b : Bool) (R : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ R then delta b p else 1
def betaR (b : Bool) (R : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ R then beta b p else 1

lemma deltaR_ge (b : Bool) (R : Finset ℕ) (p : ℕ) : 1≤deltaR b R p := by
  unfold deltaR
  split_ifs
  · exact delta_ge b p
  · rfl

lemma delta_prod (b : Bool) {R L : Finset ℕ} (hsub : L ⊆ R) :
    ∏ q∈L, delta b q ≤ deltaR b R 5 * deltaR b R 23 * delta b 47 := by
  classical
  have hs : (L.filter (fun p => p∈exceptional)) ⊆ exceptional := fun p hp => (mem_filter.mp hp).2
  have hp := prod_le_prod_of_subset_of_one_le (f := deltaR b R) hs
    (fun q _ => zero_le_one.trans (deltaR_ge b R q)) (fun q _ _ => deltaR_ge b R q)
  have he : ∏ q∈L.filter (fun p => p∈exceptional), deltaR b R q = ∏ q∈L, delta b q := by
    rw [prod_filter]
    apply prod_congr rfl
    intro q hq
    by_cases h : q∈exceptional <;> simp [deltaR, hsub hq,delta,h]
  rw [he] at hp
  have he2 : ∏ q∈exceptional, deltaR b R q = deltaR b R 5 * deltaR b R 23 * deltaR b R 47 := by
    simp [exceptional,prod_insert, mul_assoc]
  rw [he2] at hp
  have h47 : deltaR b R 47 ≤ delta b 47 := by
    unfold deltaR
    split_ifs
    · rfl
    · exact delta_ge b 47
  exact hp.trans (mul_le_mul_of_nonneg_left h47
    (mul_nonneg (zero_le_one.trans (deltaR_ge b R 5)) (zero_le_one.trans (deltaR_ge b R 23))))

def cap (b : Bool) (R : Finset ℕ) : ℚ :=
  (betaR b R 31 * beta b 127 * (2048/2047)) *
    (t^6 * (deltaR b R 5 * deltaR b R 23 * delta b 47))

lemma root_form {q : ℕ} (hp : q.Prime) (hp2 : q≠2)
    (hleaf : ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c=3) :
    ∃ k, 1≤k ∧ q+1=2^k*3^((q+1).factorization 3) := by
  obtain ⟨k,j,he⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_mul_pow_of_odd_primes_eq
    (M := q+1) (z:=3) (by omega) hleaf
  have hj := fact_three he
  have hk : 1≤k := by
    by_contra! h
    have hk0 : k=0 := by omega
    have ho := hp.odd_of_ne_two hp2
    obtain ⟨d,hd⟩ := ho
    rw [hk0,pow_zero,one_mul] at he
    have h3 : (3^j:ℕ)%2=1 := by simp [Nat.pow_mod]
    omega
  exact ⟨k,hk,by rw [hj]; exact he⟩

lemma root_products (b : Bool) {R L : Finset ℕ} (hsub : L⊆R)
    (hallow : ∀ q∈R, allowed b q)
    (hform : ∀ q∈L, ∃ k, 1≤k ∧ q+1=2^k*3^((q+1).factorization 3))
    (hbud : ∑ q∈R, (q+1).factorization 3 ≤6)
    (h3 : 3∉R) (h7 : 7∉R) :
    ∏ q∈L, beta b q ≤ cap b R := by
  classical
  let L0 := L.filter (fun q => (q+1).factorization 3=0)
  let L1 := L.filter (fun q => (q+1).factorization 3≠0)
  have hL0 : L0⊆R := (filter_subset _ _).trans hsub
  have hL1 : L1⊆R := (filter_subset _ _).trans hsub
  have hMeq : ∏ q∈L0, beta b q = ∏ q∈L0, betaR b R q := by
    apply prod_congr rfl
    intro q hq
    simp [betaR,hL0 hq]
  have hM := mersenne_bound (betaR b R) L0
    (fun q hq => (hallow q (hL0 hq)).1)
    (fun q hq => by
      obtain ⟨k,hk,he⟩ := hform q (mem_filter.mp hq).1
      rw [(mem_filter.mp hq).2,pow_zero,mul_one] at he
      exact ⟨k,he⟩)
    (fun q hq => by
      have h := beta_bounds b (hallow q (hL0 hq)).1.two_le
      have hpos : 0<beta b q := lt_of_lt_of_le (by positivity) h.1
      simpa [betaR,hL0 hq,BB] using (show 0<beta b q ∧ beta b q≤BB q from ⟨hpos,h.2⟩))
    (by
      have h31 : 1≤betaR b R 31 := by
        unfold betaR
        split_ifs <;> first | exact one_le_beta b (by decide) | rfl
      have h127 : 1≤betaR b R 127 := by
        unfold betaR
        split_ifs <;> first | exact one_le_beta b (by decide) | rfl
      simpa [betaR,h3,h7] using And.intro (show 1≤(1:ℚ) by norm_num) (And.intro (show 1≤(1:ℚ) by norm_num) (And.intro h31 h127)))
  have h127 : betaR b R 127≤beta b 127 := by
    unfold betaR
    split_ifs
    · rfl
    · exact one_le_beta b (by decide)
  have h31pos : 0≤betaR b R 31 := by
    unfold betaR
    split_ifs
    · exact zero_le_one.trans (one_le_beta b (by decide))
    · norm_num
  have hM0 : ∏ q∈L0, beta b q ≤ betaR b R 31*beta b 127*(2048/2047) := by
    rw [hMeq]
    have hh := hM
    simp only [betaR, h3,h7,if_false,one_mul] at hh
    -- avoid unfolding betaR on the remaining arguments by folding
    change (∏ q∈L0, betaR b R q) ≤ betaR b R 31*betaR b R 127*(2048/2047) at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h127 h31pos) (by norm_num))
  have hL1bud : ∑ q∈L1,(q+1).factorization 3 ≤6 :=
    (sum_le_sum_of_subset_of_nonneg hL1 (fun _ _ _ => Nat.zero_le _)).trans hbud
  have hProd := prod_le_prod
    (f := beta b) (g := fun q => t^((q+1).factorization 3)*delta b q)
    (s:=L1)
    (fun q hq => zero_le_one.trans (one_le_beta b (hallow q (hL1 hq)).1.two_le))
    (fun q hq => by
      obtain ⟨k,hk,he⟩ := hform q (mem_filter.mp hq).1
      exact root_weight (hallow q (hL1 hq)) hk (by have := (mem_filter.mp hq).2; omega) he)
  rw [prod_mul_distrib, prod_pow_eq_pow_sum] at hProd
  have ht : 1≤t := by norm_num [t]
  have hL1bound : ∏ q∈L1,beta b q ≤ t^6*(deltaR b R 5*deltaR b R 23*delta b 47) :=
    hProd.trans (mul_le_mul (pow_le_pow_right₀ ht hL1bud) (delta_prod b hL1)
      (prod_nonneg fun q _ => zero_le_one.trans (delta_ge b q)) (by positivity))
  have hsplit := prod_filter_mul_prod_filter_not L (fun q => (q+1).factorization 3=0) (beta b)
  change (∏ q∈L0,beta b q)*(∏ q∈L1,beta b q) = ∏ q∈L,beta b q at hsplit
  rw [← hsplit]
  exact mul_le_mul hM0 hL1bound
    (prod_nonneg fun q hq => zero_le_one.trans (one_le_beta b (hallow q (hL1 hq)).1.two_le))
    (by exact mul_nonneg (mul_nonneg h31pos (zero_le_one.trans (one_le_beta b (by decide)))) (by norm_num))

end OMA.ElevenSieve

namespace OMA.ElevenSieve
lemma normalized_upper (b : Bool) {a : ℕ} {R : Finset ℕ}
    (hR : ∀ p∈R, p.Prime ∧ p≠2 ∧ p∉insert 3 blocked)
    (h257 : ∀ p∈R, ¬257∣p+1)
    (E : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p))
    (hbud : ∑ p∈R,(p+1).factorization 3≤6)
    (h19 : b=true → 19∉R) :
    ∏ p∈R,(1+1/(p:ℚ)) ≤ cap b R := by
  classical
  have hP : ∀ p∈R,p.Prime∧p≠2 := fun p hp => ⟨(hR p hp).1,(hR p hp).2.1⟩
  have hK : ∀ c : ℕ,c.Prime → c∣3^6*257 → c∈({3,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with hd | hd
    · have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
      simp [he]
    · have he := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp hd
      simp [he]
  obtain ⟨closure,_,unique,_,_,_,_,_⟩ := facts (m:=a) (K':=2^18) (K:=3^6*257) (P:=R) (N:={3,257}) hP hK (by exact E)
  have h3 : 3∉R := fun h => (hR 3 h).2.2 (mem_insert_self _ _)
  have h7 : 7∉R := fun h => (hR 7 h).2.2 (by decide)
  have hcert : ∀ r∈blocked,r.Prime ∧ r≠2 ∧ r≠3 := by
    intro r hr
    simp only [blocked,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hallow : ∀ p∈R,allowed b p := by
    intro p hp
    have ⟨hpp,hp2,hpf⟩ := hR p hp
    refine ⟨hpp,hp2,fun h => hpf (mem_insert.mpr (Or.inl h)),fun h => hpf (mem_insert_of_mem h),?_,?_⟩
    · intro r hr hd
      by_cases he : r=257
      · subst r; exact h257 p hp hd
      have ⟨hrp,hr2,hr3⟩ := hcert r hr
      exact (hR r (closure r hrp hr2 (by simp [hr3,he]) p hp hd)).2.2 (mem_insert_of_mem hr)
    · intro hb
      have hh := h19 hb
      refine ⟨fun he => hh (he ▸ hp),?_⟩
      intro hd
      exact hh (closure 19 (by norm_num) (by decide) (by decide) p hp hd)
  obtain ⟨g,hg⟩ := exists_child ({3,257}:Finset ℕ)
  have hgR : ∀ p∈R,g p≠1 → g p∈R := by
    intro p hp hn
    have ⟨hgP,hg2,hgN⟩ := (hg p).2.2.1 hn
    exact closure _ hgP hg2 hgN p hp (hg p).1
  have hg1 : ∀ p∈R,g p∈R → g p≠1 := by
    intro p hp h he
    exact Nat.not_prime_one (he ▸ (hR (g p) h).1)
  have hpath := path_bound g (beta b) R.card R rfl
    (fun p hp => (hP p hp).1.pos)
    (fun p hp h => by
      have ⟨hc,hc2,_⟩ := (hg p).2.2.1 (hg1 p hp h)
      have hh := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.two_le
      omega)
    (fun p hp p' hp' h he => by
      have ⟨hc,hc2,hcN⟩ := (hg p).2.2.1 (hg1 p hp h)
      exact unique _ hc hc2 hcN p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (beta_bounds b (hP p hp).1.two_le).1)
    (fun p hp h => edge (hP _ h).1 (hP _ h).2 (hallow p hp) (hg p).1)
  let L := R.filter (fun p => g p∉R)
  have hsub : L⊆R := filter_subset _ _
  have hform : ∀ q∈L,∃ k,1≤k ∧ q+1=2^k*3^((q+1).factorization 3) := by
    intro q hq
    have hqR := hsub hq
    apply root_form (hP q hqR).1 (hP q hqR).2
    intro c hc hc2 hd
    have hgq : g q=1 := by
      by_contra hn
      exact (mem_filter.mp hq).2 (hgR q hqR hn)
    have hN := (hg q).2.1 hgq c hc hc2 hd
    simp only [mem_insert,mem_singleton] at hN
    exact hN.resolve_right (fun he => h257 q hqR (he ▸ hd))
  exact hpath.trans (root_products b hsub hallow hform hbud h3 h7)

lemma normalized_lower {a : ℕ} {R : Finset ℕ}
    (ha : 8≤a) (hR : ∀ p∈R,p.Prime ∧ p≠2)
    (E : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p)) :
    (187353:ℚ)/131073 ≤ ∏ p∈R,(1+1/(p:ℚ)) := by
  have hprod0 : (∏ p∈R,p)≠0 := prod_ne_zero_iff.mpr (fun p hp => (hR p hp).1.ne_zero)
  have hdiv : 2^18 ∣ 2^(a+1)*(3^6*257)*(∏ p∈R,p) := by
    rw [← E]
    exact (dvd_mul_left (2^18) (2^a+1)).mul_right _
  have hf := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity : 2^(a+1)*(3^6*257)*(∏ p∈R,p)≠0)).mp hdiv
  have hz : ∀ p∈R,p.factorization 2=0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (hR p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hR p hp).1).mp hd).symm)
  have hsum : ∑ p∈R,p.factorization 2=0 := sum_eq_zero hz
  rw [Nat.factorization_mul (by positivity) hprod0,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply (fun p hp => (hR p hp).1.ne_zero),hsum,
    Nat.factorization_pow,Finsupp.smul_apply,
    show (3^6*257:ℕ).factorization 2=0 by exact Nat.factorization_eq_zero_of_not_dvd (by decide)] at hf
  have h2 : (2:ℕ).factorization 2=1 := by simp [Nat.prime_two.factorization]
  rw [h2] at hf
  simp at hf
  have ha17 : 17≤a := by omega
  have hY : 0<∏ p∈R,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast (hR p hp).1.pos)
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  norm_num at hcast
  rw [pow_succ] at hcast
  have he : ∏ p∈R,(1+1/(p:ℚ)) = (∏ p∈R,((p:ℚ)+1))/(∏ p∈R,(p:ℚ)) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hpos : (0:ℚ)<p := by exact_mod_cast (hR p hp).1.pos
    field_simp
  have hEq : (1+1/(2:ℚ)^a)*(∏ p∈R,(1+1/(p:ℚ)))=187353/131072 := by
    rw [he]
    field_simp
    nlinarith only [hcast]
  have hpow : (2:ℚ)^17≤(2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha17
  have hT : (1:ℚ)+1/(2:ℚ)^a≤131073/131072 := by
    have hh := one).1.pos)
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  norm_num at hcast
  rw [pow_succ] at hcast
  have he : ∏ p∈R,(1+1/(p:ℚ)) = (∏ p∈R,((p:ℚ)+1))/(∏ p∈R,(p:ℚ)) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hpos : (0:ℚ)<p := by exact_mod_cast (hR p hp).1.pos
    field_simp
  have hEq : (1+1/(2:ℚ)^a)*(∏ p∈R,(1+1/(p:ℚ)))=187353/131072 := by
    rw [he]
    field_simp
    nlinarith only [hcast]
  have hpow : (2:ℚ)^17≤(2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha17
  have hT : (1:ℚ)+1/(2:ℚ)^a≤131073/131072 := by
    have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ)<(2:ℚ)^17) hpow
    norm_num at hh
    rw [one_div] at *
    linarith
  have hpos : 0≤∏ p∈R,(1+1/(p:ℚ)) := prod_nonneg fun p _ => by positivity
  have hh := mul_le_mul_of_nonneg_right hT hpos
  rw [hEq] at hh
  linarith

lemma cap_no5 (R : Finset ℕ) (h5 : 5∉R) : cap false R < (187353:ℚ)/131073 := by
  by_cases h31 : 31∈R <;> by_cases h23 : 23∈R <;>
    norm_num [cap,betaR,deltaR,h5,h31,h23,delta,exceptional,beta,beta0,beta1,t,BB]
lemma cap_no19_no31 (R : Finset ℕ) (h31 : 31∉R) : cap true R < (187353:ℚ)/131073 := by
  by_cases h5 : 5∈R <;> by_cases h23 : 23∈R <;>
    norm_num [cap,betaR,deltaR,h5,h31,h23,delta,exceptional,beta,beta0,beta1,t,BB]
lemma cap_no23_no31 (R : Finset ℕ) (h23 : 23∉R) (h31 : 31∉R) : cap false R < (187353:ℚ)/131073 := by
  by_cases h5 : 5∈R <;>
    norm_num [cap,betaR,deltaR,h5,h31,h23,delta,exceptional,beta,beta0,beta1,t,BB]
lemma cap_no19_no23 (R : Finset ℕ) (h23 : 23∉R) : cap true R < (187353:ℚ)/131073 := by
  by_cases h5 : 5∈R <;> by_cases h31 : 31∈R <;>
    norm_num [cap,betaR,deltaR,h5,h31,h23,delta,exceptional,beta,beta0,beta1,t,BB]

lemma full_sieve (a : ℕ) (R : Finset ℕ) (ha : 8≤a)
    (hR : ∀ p∈R,p.Prime ∧ p≠2 ∧ p∉insert 3 blocked)
    (h257 : ∀ p∈R,¬257∣p+1)
    (E : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p))
    (hbud : ∑ p∈R,(p+1).factorization 3≤6) :
    5∈R ∧ (19∈R∨31∈R) ∧ (23∈R∨31∈R) ∧ (19∈R∨23∈R) := by
  have hlow := normalized_lower ha (fun p hp => ⟨(hR p hp).1,(hR p hp).2.1⟩) E
  have hu := normalized_upper false hR h257 E hbud (by intro h; contradiction)
  refine ⟨?_,?_,?_,?_⟩
  · by_contra h
    exact (not_lt_of_ge (hlow.trans hu)) (cap_no5 R h)
  · by_contra! h
    have hu' := normalized_upper true hR h257 E hbud (fun _ => h.1)
    exact (not_lt_of_ge (hlow.trans hu')) (cap_no19_no31 R h.2)
  · by_contra! h
    exact (not_lt_of_ge (hlow.trans hu)) (cap_no23_no31 R h.1 h.2)
  · by_contra! h
    have hu' := normalized_upper true hR h257 E hbud (fun _ => h.1)
    exact (not_lt_of_ge (hlow.trans hu')) (cap_no19_no23 R h.2)

end OMA.ElevenSieve


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2.H1 := by
  intro a R ha hR h257 E hbud
  exact OMA.ElevenSieve.full_sieve a R ha hR h257 E hbud
