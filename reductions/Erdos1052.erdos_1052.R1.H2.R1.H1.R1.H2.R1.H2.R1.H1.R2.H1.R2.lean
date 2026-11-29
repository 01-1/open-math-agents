import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-! Exclude 9|a for a>=128 and a=2 mod 4 with the unique repeated odd prime 5 of exponent four. The forced Wall core and a sharpened Mersenne-tail bound give incompatible abundance estimates. The remaining cases are split by 3|a; uses the ancestor source and path lemmas, with credit to the original authors. -/

namespace WallGap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open scoped BigOperators
theorem beta_ge {p : ℕ} (hp : 2 ≤ p) : (fun x : ℕ => (1+1/(x:ℚ))) p ≤ (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) p := by
  by_cases h : p=524287
  · subst p; norm_num 
  by_cases h' : p=1048573
  · subst p; norm_num 
  · simpa [h,h'] using one_add_le_B hp

theorem beta_le {p : ℕ} : (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) p ≤ (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) p := by
  by_cases h : p=524287
  · subst p; norm_num 
  by_cases h' : p=1048573
  · subst p; norm_num 
  · simp [h,h']

theorem beta_step {p c : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hc : c.Prime) (hc2 : c≠2) (hd : c ∣ p+1) :
    (fun x : ℕ => (1+1/(x:ℚ))) c * (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) p ≤ (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) c := by
  have h2 := two_mul_le hc hc2 hp hp2 hd
  have h0 : 0 ≤ (fun x : ℕ => (1+1/(x:ℚ))) c := by positivity
  have hmul : 2*c ∣ p+1 := (Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm |>.mul_dvd_of_dvd_of_dvd
    (by obtain h|h := hp.eq_two_or_odd; contradiction; omega) hd
  by_cases h : c=524287
  · subst c
    by_cases h' : p=1048573
    · subst p; norm_num 
    · obtain ⟨k,hk⟩ := hmul
      have hk2 : 2≤k := by
        by_contra! hl
        interval_cases k <;> omega
      have hge : 2097147 ≤ p := by omega
      have hh : (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) p ≤ (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 2097147 := beta_le.trans (B_anti (by decide) hge)
      refine (mul_le_mul_of_nonneg_left hh h0).trans ?_
      norm_num 
  by_cases h' : c=1048573
  · subst c
    obtain ⟨k,hk⟩ := hmul
    have hne : p≠2097145 := by
      intro he; subst p
      rcases (Nat.dvd_prime hp).mp (by decide : 5 ∣ 2097145) with h|h <;> omega
    have hk2 : 2≤k := by
      by_contra! hl
      interval_cases k <;> omega
    have hge : 4194291 ≤ p := by omega
    have hh : (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) p ≤ (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291 := beta_le.trans (B_anti (by decide) hge)
    simpa  using mul_le_mul_of_nonneg_left hh h0
  · exact (mul_le_mul_of_nonneg_left beta_le h0).trans
      (by simpa [h,h'] using B_step hc.two_le h2)

theorem mersenne_gap {p k : ℕ} (hp : p.Prime) (hgt : 262144 < p) (he : p+1=2^k) :
    p=524287 ∨ 2147483647 ≤ p := by
  have hk : 19 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤18 by omega)
    omega
  by_cases h : k≥31
  · right
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have hk' : k≤30 := by omega
  interval_cases k
  · left; omega
  · have hp' : p=1048575 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 3 ∣ 1048575) with h|h <;> omega
  · have hp' : p=2097151 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 7 ∣ 2097151) with h|h <;> omega
  · have hp' : p=4194303 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 3 ∣ 4194303) with h|h <;> omega
  · have hp' : p=8388607 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 47 ∣ 8388607) with h|h <;> omega
  · have hp' : p=16777215 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 3 ∣ 16777215) with h|h <;> omega
  · have hp' : p=33554431 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 31 ∣ 33554431) with h|h <;> omega
  · have hp' : p=67108863 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 3 ∣ 67108863) with h|h <;> omega
  · have hp' : p=134217727 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 7 ∣ 134217727) with h|h <;> omega
  · have hp' : p=268435455 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 3 ∣ 268435455) with h|h <;> omega
  · have hp' : p=536870911 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 233 ∣ 536870911) with h|h <;> omega
  · have hp' : p=1073741823 := by omega
    subst p
    rcases (Nat.dvd_prime hp).mp (by decide : 3 ∣ 1073741823) with h|h <;> omega

theorem extra_upper {Q : Finset ℕ}
    (hP : ∀ p ∈ Q, p.Prime ∧ p≠2)
    (hlarge : ∀ p ∈ Q, 262144 < p)
    (hclose : ∀ p ∈ Q, ∀ c : ℕ, c.Prime → c≠2 → c ∣ p+1 → c ∈ Q)
    (huniq : ∀ c : ℕ, c.Prime → c≠2 → ∀ p ∈ Q, ∀ p' ∈ Q,
      c ∣ p+1 → c ∣ p'+1 → p=p') :
    ∏ p ∈ Q, (fun x : ℕ => (1+1/(x:ℚ))) p ≤ 1+1/(280000:ℚ) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  have hgp : ∀ p ∈ Q, g p≠1 → (g p).Prime ∧ g p≠2 ∧ g p∈Q := by
    intro p hp hne
    obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
    exact ⟨hc,hc2,hclose p hp _ hc hc2 (hg p).1⟩
  have hnon : ∀ p ∈ Q, g p∈Q → g p≠1 := by
    intro p hp hc he
    have := (hP _ hc).1
    rw [he] at this
    exact Nat.not_prime_one this
  have hpath := path_bound g (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) Q.card Q rfl
    (fun p hp => (hP p hp).1.pos)
    (fun p hp hc => by
      have hc' := hgp p hp (hnon p hp hc)
      have := two_mul_le hc'.1 hc'.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc'.1.two_le
      omega)
    (fun p hp p' hp' hc he => by
      have hc' := hgp p hp (hnon p hp hc)
      exact huniq _ hc'.1 hc'.2.1 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => beta_ge (hP p hp).1.two_le)
    (fun p hp hc => by
      have hc' := hgp p hp (hnon p hp hc)
      exact beta_step (hP p hp).1 (hP p hp).2 hc'.1 hc'.2.1 (hg p).1)
  let R := Q.filter (fun p => g p∉Q)
  have hR : ∀ p ∈ R, p∈Q := fun p hp => (Finset.mem_filter.mp hp).1
  have hm : ∀ p ∈ R, ∃ k, p+1=2^k := by
    intro p hp
    have h1 : g p=1 := by
      by_contra h
      exact (Finset.mem_filter.mp hp).2 (hgp p (hR p hp) h).2.2
    exact two_pow_of_no_odd_prime (fun c hc hc2 hd => by
      have := (hg p).2.1 h1 c hc hc2 hd
      simpa using this)
  let T := R.erase 524287
  have hT : ∀ p∈T, p∈R := fun p hp => Finset.mem_of_mem_erase hp
  have hbig : ∀ p∈T, 2147483647 ≤ p := by
    intro p hp
    obtain ⟨k,hk⟩ := hm p (hT p hp)
    exact (mersenne_gap (hP p (hR p (hT p hp))).1 (hlarge p (hR p (hT p hp))) hk).resolve_left
      (Finset.ne_of_mem_erase hp)
  have hdouble : ∀ p∈T, ∀ p'∈T, p<p' → 2*p+1≤p' := by
    intro p hp p' hp' hlt
    obtain ⟨k,hk⟩ := hm p (hT p hp)
    obtain ⟨k',hk'⟩ := hm p' (hT p' hp')
    have hkk : k<k' := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have htail := tail_bound T.card T 2147483647 rfl (by decide) hbig hdouble
  have htail' : ∏ p ∈ T, (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) p ≤ (2147483648:ℚ)/2147483644 := by
    refine (Finset.prod_le_prod (fun p hp => le_trans (by positivity) (beta_ge (by have := hbig p hp; omega))) (fun p hp => beta_le)).trans ?_
    have he : (((2147483647:ℕ):ℚ)+1)/(((2147483647:ℕ):ℚ)-3) = (2147483648:ℚ)/2147483644 := by norm_num
    rw [he] at htail
    exact htail
  have hB : 1≤(fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) 524287 := by norm_num 
  have hRprod : ∏ p∈R, (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) p ≤ (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) 524287 * ((2147483648:ℚ)/2147483644) := by
    by_cases h : 524287∈R
    · rw [← Finset.mul_prod_erase R (fun x : ℕ => ite (x=524287) ((fun x : ℕ => (1+1/(x:ℚ))) 524287 * (fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) (ite (x=1048573) ((fun x : ℕ => (1+1/(x:ℚ))) 1048573 * (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) 4194291) ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x))) h]
      exact mul_le_mul_of_nonneg_left htail' (by linarith)
    · have ht : T=R := Finset.erase_eq_of_notMem h
      rw [ht] at htail'
      exact htail'.trans (by nlinarith)
  exact hpath.trans (hRprod.trans (by norm_num ))


theorem wall_abundance :
    (626/625:ℚ)*(∏ p∈({3,7,11,13,19,37,79,109,157,313} : Finset ℕ), (fun x : ℕ => (1+1/(x:ℚ))) p) = 2/(1+1/(2:ℚ)^18) := by
  norm_num [Finset.prod_insert]

set_option maxHeartbeats 3000000 in
theorem no_nine_balance {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (no5 : 5∉P)
    (E : (2^m+1)*626*∏ p∈P,(p+1) = 2^(m+1)*625*∏ p∈P,p)
    (hm : 128 ≤ m) (h4 : m % 4 = 2) (h9 : 9 ∣ m) : False := by
  classical
  let A : Finset ℕ := ({3,7,11,13,19,37,79,109,157,313} : Finset ℕ)
  have hK : ∀ c : ℕ, c.Prime → c∣625 → c∈({5}:Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num))
  obtain ⟨s1,s2,s3,s4,_,_,s7,s8⟩ := facts hP hK E
  have ns : ∀ {c : ℕ}, c≠5 → c∉({5}:Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  have h18 : 1+2^18∣1+2^m := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=18) (by omega)
  have sd : ∀ c : ℕ, c∣1+2^18 → c∣2^m+1 := fun c hc => by
    simpa [add_comm] using hc.trans h18
  have w13 := s2 13 (by norm_num) (by decide) (ns (by decide)) (sd 13 (by decide))
  have w37 := s2 37 (by norm_num) (by decide) (ns (by decide)) (sd 37 (by decide))
  have w109 := s2 109 (by norm_num) (by decide) (ns (by decide)) (sd 109 (by decide))
  have w313 := s7 313 (by norm_num) (by decide) (ns (by decide)) (by decide)
  have w7 := s1 7 (by norm_num) (by decide) (ns (by decide)) 13 w13 (by decide)
  have w19 := s1 19 (by norm_num) (by decide) (ns (by decide)) 37 w37 (by decide)
  have w11 := s1 11 (by norm_num) (by decide) (ns (by decide)) 109 w109 (by decide)
  have w3 := s1 3 (by norm_num) (by decide) (ns (by decide)) 11 w11 (by decide)
  have w157 := s1 157 (by norm_num) (by decide) (ns (by decide)) 313 w313 (by decide)
  have w79 := s1 79 (by norm_num) (by decide) (ns (by decide)) 157 w157 (by decide)
  have hW : A⊆P := by
    intro p hp
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  let Q := P \ A
  have hQP : ∀ p∈Q, p∈P := fun p hp => (Finset.mem_sdiff.mp hp).1
  have hQW : ∀ p∈Q, p∉A := fun p hp => (Finset.mem_sdiff.mp hp).2
  have split : (∏ p∈Q,(fun x : ℕ => (1+1/(x:ℚ))) p)*(∏ p∈A,(fun x : ℕ => (1+1/(x:ℚ))) p) = ∏ p∈P,(fun x : ℕ => (1+1/(x:ℚ))) p := Finset.prod_sdiff hW
  have hpos : ∀ p∈P, 0 < (p:ℚ) := fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hcast := congrArg (Nat.cast : ℕ→ℚ) E
  push_cast at hcast
  have hbal : (1+1/(2:ℚ)^m)*(626/625)*(∏ p∈P,(fun x : ℕ => (1+1/(x:ℚ))) p) = 2 := by
    have hY : 0 < ∏ p∈P,(p:ℚ) := Finset.prod_pos hpos
    have ee : (∏ p∈P,(fun x : ℕ => (1+1/(x:ℚ))) p) = (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 := (hpos p hp).ne'
      field_simp
    rw [ee]
    field_simp
    rw [pow_succ] at hcast
    linarith
  rw [← split] at hbal
  have hbalQ : (1+1/(2:ℚ)^m)*(∏ p∈Q,(fun x : ℕ => (1+1/(x:ℚ))) p) = 1+1/(2:ℚ)^18 := by
    have ee : (1+1/(2:ℚ)^m)*(626/625)*((∏ p∈Q,(fun x : ℕ => (1+1/(x:ℚ))) p)*(∏ p∈A,(fun x : ℕ => (1+1/(x:ℚ))) p)) =
        ((1+1/(2:ℚ)^m)*(∏ p∈Q,(fun x : ℕ => (1+1/(x:ℚ))) p))*((626/625)*(∏ p∈A,(fun x : ℕ => (1+1/(x:ℚ))) p)) := by ring
    have hA : (626/625:ℚ)*(∏ p∈A, (fun x : ℕ => (1+1/(x:ℚ))) p) = 2/(1+1/(2:ℚ)^18) := wall_abundance
    rw [ee,hA] at hbal
    norm_num at hbal ⊢
    linarith
  have h1 : 1 ≤ ∏ p∈Q,(fun x : ℕ => (1+1/(x:ℚ))) p := Finset.one_le_prod (fun p hp => by exact le_add_of_nonneg_right (by positivity))
  have hltQ : ∏ p∈Q,(fun x : ℕ => (1+1/(x:ℚ))) p < 1+1/(2:ℚ)^18 := by
    have hh : 0 < (1/(2:ℚ)^m)*(∏ p∈Q,(fun x : ℕ => (1+1/(x:ℚ))) p) := mul_pos (by positivity) (by linarith)
    nlinarith
  have hlarge : ∀ p∈Q, 262144<p := by
    intro p hp
    have hle : (fun x : ℕ => (1+1/(x:ℚ))) p ≤ ∏ q∈Q,(fun x : ℕ => (1+1/(x:ℚ))) q := by
      rw [← Finset.mul_prod_erase Q (fun x : ℕ => (1+1/(x:ℚ))) hp]
      have hr : 1≤∏ q∈Q.erase p,(fun x : ℕ => (1+1/(x:ℚ))) q := Finset.one_le_prod (fun q hq => by exact le_add_of_nonneg_right (by positivity))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (by positivity)
    have hl := hle.trans_lt hltQ
    have hp0 := hpos p (hQP p hp)
    have hp' : (262144:ℚ)<p := by
      rw [show (2:ℚ)^18 = 262144 by norm_num] at hl
      have := (div_lt_iff₀ hp0).mp (show 1/(p:ℚ)<1/262144 by linarith)
      linarith
    exact_mod_cast hp'
  have hwallblock : ∀ p∈Q, ∀ c∈A, c.Prime → c∣p+1 → False := by
    intro p hp c hc hcP hd
    have hpp := hQP p hp
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := s3 3 hcP (by decide) (ns (by decide)) p hpp 11 w11 hd (by decide)
      exact hQW p hp (by rw [eq]; decide)
    · have eq := s3 7 hcP (by decide) (ns (by decide)) p hpp 13 w13 hd (by decide)
      exact hQW p hp (by rw [eq]; decide)
    · have eq := s3 11 hcP (by decide) (ns (by decide)) p hpp 109 w109 hd (by decide)
      exact hQW p hp (by rw [eq]; decide)
    · exact s4 13 hcP (by decide) (ns (by decide)) (sd 13 (by decide)) p hpp hd
    · have eq := s3 19 hcP (by decide) (ns (by decide)) p hpp 37 w37 hd (by decide)
      exact hQW p hp (by rw [eq]; decide)
    · exact s4 37 hcP (by decide) (ns (by decide)) (sd 37 (by decide)) p hpp hd
    · have eq := s3 79 hcP (by decide) (ns (by decide)) p hpp 157 w157 hd (by decide)
      exact hQW p hp (by rw [eq]; decide)
    · exact s4 109 hcP (by decide) (ns (by decide)) (sd 109 (by decide)) p hpp hd
    · have eq := s3 157 hcP (by decide) (ns (by decide)) p hpp 313 w313 hd (by decide)
      exact hQW p hp (by rw [eq]; decide)
    · exact s8 313 hcP (by decide) (ns (by decide)) (by decide) p hpp hd
  have hfive : ∀ p∈Q, ¬ 5∣p+1 := by
    intro p hp hd
    have hW3 : 5^3 ∣ ∏ q∈A,(q+1) := by decide
    have hQ5 := hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hp)
    have hP4 : 5^4 ∣ ∏ q∈P,(q+1) := by
      rw [← Finset.prod_sdiff hW (f:=fun q => q+1)]
      exact (by simpa [pow_succ, mul_comm] using mul_dvd_mul hQ5 hW3)
    have hL : 5^5 ∣ (2^m+1)*626*∏ q∈P,(q+1) := by
      have hseed := sd 5 (by decide)
      have hseed' : 5∣(2^m+1)*626 := hseed.mul_right _
      simpa [pow_succ,mul_comm] using mul_dvd_mul hseed' hP4
    rw [E] at hL
    have h2 : 625*5∣625*(2^(m+1)*∏ q∈P,q) := by
      simpa only [mul_left_comm,mul_assoc] using (show 625*5∣2^(m+1)*625*∏ q∈P,q from hL)
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0<625) h2
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h3 with h|h
    · have hh := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) Nat.prime_two).mp
          (Nat.Prime.dvd_of_dvd_pow (by norm_num) h)
      omega
    · obtain ⟨q,hq,hqd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num : Nat.Prime 5)) _).mp h
      have eq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) (hP q hq).1).mp hqd
      exact no5 (eq ▸ hq)
  have hclose : ∀ p∈Q, ∀ c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈Q := by
    intro p hp c hc hc2 hd
    have hc5 : c≠5 := by rintro rfl; exact hfive p hp hd
    exact Finset.mem_sdiff.mpr ⟨s1 c hc hc2 (ns hc5) p (hQP p hp) hd,
      fun h => hwallblock p hp c h hc hd⟩
  have hu := extra_upper (fun p hp => hP p (hQP p hp)) hlarge hclose
    (fun c hc hc2 p hp p' hp' hd hd' => s3 c hc hc2 (ns (by rintro rfl; exact hfive p hp hd))
      p (hQP p hp) p' (hQP p' hp') hd hd')
  have hm128 : 1/(2:ℚ)^m ≤ 1/(2:ℚ)^128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have hmax := mul_le_mul (show 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^128 by linarith) hu
    (by linarith : 0≤∏ p∈Q,(fun x : ℕ => (1+1/(x:ℚ))) p) (by positivity)
  rw [hbalQ] at hmax
  norm_num at hmax

end WallGap

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n → 3 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q ≤ B

theorem no_nine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4)
    (h4 : padicValNat 2 n % 4 = 2) (ha : 128 ≤ padicValNat 2 n) :
    ¬ 9 ∣ padicValNat 2 n := by
  intro h9
  have h5n : 5 ∣ n := (dvd_pow_self 5 two_ne_zero).trans ((hS 5).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
    exact hr5 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h5n,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  exact WallGap.no_nine_balance hP (fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self _)) E ha h4 h9

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hS he h4 ha hsmall h5 h27 q hq hd
  by_cases h3 : 3 ∣ padicValNat 2 n
  · exact (hA n hn hS he h4 ha hsmall h5 h3 (no_nine hn hS he h4 ha) q hq hd).trans (Nat.le_max_left A B)
  · exact (hB n hn hS he h4 ha hsmall h5 h3 q hq hd).trans (Nat.le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R2
