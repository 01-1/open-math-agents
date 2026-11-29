import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3
/-! Prime-power obstructions for the exponent of 2 in the repeated-17 branch. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17} : Finset ℕ) → 64 < p) →
    (67 ∣ n → ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17,67} : Finset ℕ) → 1450 < p) →
    padicValNat 2 n = 4*m → m.Prime → 251 ≤ m →
    (∃ q : ℕ, q.Prime ∧ 100000 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      ¬ q ∣ 17^(n.factorization 17)+1 ∧ 24*m ∣ q-1 ∧ 24*m^2 < (m.log2+3)*q ∧ orderOf (-(16 : ZMod q)) = m) → (∃ q : ℕ, q.Prime ∧ q ∣ 2^(padicValNat 2 n)+1 ∧ q ≤ A ∧ 24*m ∣ q-1)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17} : Finset ℕ) → 64 < p) →
    (67 ∣ n → ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17,67} : Finset ℕ) → 1450 < p) →
    padicValNat 2 n = 4*m → ¬ m.Prime → 63001 ≤ m →
    (∀ r : ℕ, r.Prime → r ∣ m → 251 ≤ r) →
    (∀ r j : ℕ, r.Prime → r^(j+1) ∣ m →
      let M := r^(j+1)
      ∃ q : ℕ, q.Prime ∧ 100000 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      ¬ q ∣ 17^(n.factorization 17)+1 ∧ 24*M ∣ q-1 ∧ 24*M^2 < (M.log2+3)*q ∧ orderOf (-(16 : ZMod q)) = M) → (∀ r j : ℕ, r.Prime → r^(j+1) ∣ m → ∃ q : ℕ, q.Prime ∧
      q ∣ 2^(padicValNat 2 n)+1 ∧ q ≤ A ∧ 24*r^(j+1) ∣ q-1)

section
private lemma arithmetic_context {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    (2^(padicValNat 2 n)+1 ∣ n) ∧ 5 ≤ padicValNat 2 n ∧
    (∀ q p : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → p.Prime → p ≠ 2 → p ≠ 17 →
        p ∣ n → q ∣ p+1 → q ∣ n) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 11 → p ≠ 17 → p ∣ n → p%3 ≠ 2) := by
  classical
  let a := padicValNat 2 n
  have pr : Nat.Prime 17 := by decide
  obtain ⟨hzn,hs⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr,hzn,h.2.ne'⟩) (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have hn (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have hm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using h17⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc pr).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close,_,unique,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  have two : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have twoMem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by dsimp [a] at two; omega),h.2.ne'⟩
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  let f := fun p : ℕ => 1+p^n.factorization p
  have seed : 2^a+1 ∣ 2*n := by
    rw [← bal, ← two, Nat.add_comm]
    exact Finset.dvd_prod_of_mem f twoMem
  have ea : 0 < a := by dsimp [a]; omega
  have seedOdd : Odd (2^a+1) := by
    have ev := dvd_pow_self 2 ea.ne'
    rw [Nat.odd_iff]; omega
  have h3mem : 3 ∈ P := by
    rcases present with hd | hd
    · exact close 3 (by decide) (by decide) (by decide) 5 (hm 5 (by decide) (by decide) (by decide) hd) (by decide)
    · exact close 3 (by decide) (by decide) (by decide) 11 (hm 11 (by decide) (by decide) (by decide) hd) (by decide)
  have mem (p : ℕ) (hp : p.Prime) (hd : p ∣ n) := Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩
  have sm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) :
      f p = 1+p := by dsimp [f]; rw [hs _ (mem _ hp hd) h2 h17,pow_one]
  have f3 := sm 3 (by decide) (by decide) (by decide) (hn 3 h3mem)
  have f7 := sm 7 (by decide) (by decide) (by decide) h7
  have sub (x : ℕ) (xp : x.Prime) (xd : x ∣ n) : ({3,7,x} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact mem _ (by decide) (hn 3 h3mem)
    · exact mem _ (by decide) h7
    · exact mem _ xp xd
  have v : 64 ∣ 2*n := by
    rw [← bal]
    rcases present with hd | hd
    · apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ f (sub 5 (by decide) hd))
      have f5 := sm 5 (by decide) (by decide) (by decide) hd
      norm_num [Finset.prod_insert,Finset.prod_singleton,f3,f7,f5]
    · apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ f (sub 11 (by decide) hd))
      have f11 := sm 11 (by decide) (by decide) (by decide) hd
      norm_num [Finset.prod_insert,Finset.prod_singleton,f3,f7,f11]
  have v5 := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mp (show 2^5 ∣ n by omega)
  rw [two] at v5
  refine ⟨seedOdd.coprime_two_right.dvd_of_dvd_mul_left seed,v5,?_,?_⟩
  · intro q p qp q2 q17 pp p2 p17 pn hd
    exact hn q (close q qp q2 (by simpa using q17) p (hm p pp p2 p17 pn) hd)
  · intro p pp p2 p5 p11 p17 pn rem
    have pm := hm p pp p2 p17 pn
    rcases present with hd | hd
    · exact p5 (unique 3 (by decide) (by decide) (by decide) p pm 5
        (hm 5 (by decide) (by decide) (by decide) hd) (by omega) (by decide))
    · exact p11 (unique 3 (by decide) (by decide) (by decide) p pm 11
        (hm 11 (by decide) (by decide) (by decide) hd) (by omega) (by decide))

private lemma seed_squarefree {n a : ℕ} (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (seed : 2^a+1 ∣ n) (ha : 0 < a) (h17 : ¬17 ∣ a) : Squarefree (2^a+1) := by
  have periodic := (show 2^136 ≡ 1 [MOD 289] by decide +kernel).pow (a/136)
  have modpow : 2^a ≡ 2^(a%136) [MOD 289] := by
    calc 2^a = 2^(136*(a/136)+a%136) := by rw [Nat.div_add_mod]
         _ = (2^136)^(a/136)*2^(a%136) := by rw [pow_add,pow_mul]
         _ ≡ 1^(a/136)*2^(a%136) [MOD 289] := periodic.mul_right _
         _ = _ := by simp
  have no : ¬ 289 ∣ 2^a+1 := by
    intro d
    have hd := Nat.mod_eq_zero_of_dvd d
    have eq := (modpow.add_right 1)
    have tab : ∀ i : Fin 136, (2^i.val+1)%289 = 0 → i.val%17 = 0 := by decide +kernel
    change (2^a+1)%289 = (2^(a%136)+1)%289 at eq
    have val := tab ⟨a%136,by omega⟩ (eq.symm.trans hd)
    change a%136%17=0 at val
    omega
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro q qp dbl
  have qd : q ∣ 2^a+1 := (dvd_mul_right q q).trans dbl
  have even := dvd_pow_self 2 ha.ne'
  have q2 : q ≠ 2 := by rintro rfl; omega
  have eq := (rep q).mp ⟨qp,q2,by simpa only [pow_two] using dbl.trans seed⟩
  subst q
  exact no dbl


private lemma factor_list {L : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime)
    (hp : ∀ t ∈ L, Nat.Prime t.1)
    (hd : q ∣ (L.map (fun t => t.1^t.2)).prod) : q ∈ L.map Prod.fst := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp t (by simp))).mp (hq.dvd_of_dvd_pow h)))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hp x (by simp [hx])) h))

private lemma digit_power (n g : ℕ) (digits : List ℕ) (a v : ℕ)
    (h : (v : ZMod n) = (g : ZMod n)^a) :
    ((digits.foldl (fun x d => (x^16*g^d)%n) v : ℕ) : ZMod n) =
      (g : ZMod n)^(digits.foldl (fun x d => x*16+d) a) := by
  induction digits generalizing a v with
  | nil => exact h
  | cons d t ih =>
    apply ih
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,h,pow_add,pow_mul]

private lemma hex_certificate {n g : ℕ} (top : List ℕ)
    (L : List ((ℕ × ℕ) × List ℕ))
    (eqn : n-1 = ((L.map Prod.fst).map (fun t => t.1^t.2)).prod)
    (primes : ∀ t ∈ L.map Prod.fst, Nat.Prime t.1)
    (one : top.foldl (fun x d => x*16+d) 0 = n-1 ∧ top.foldl (fun x d => (x^16*g^d)%n) 1 = 1)
    (rest : L.all (fun t => decide (t.2.foldl (fun x d => x*16+d) 0 = (n-1)/t.1.1 ∧
      t.2.foldl (fun x d => (x^16*g^d)%n) 1 % n ≠ 1 % n)) = true) : Nat.Prime n := by
  have dp (D : List ℕ) := digit_power n g D 0 1 (by simp)
  apply lucas_primality n (g : ZMod n)
  · have val := dp top
    rw [one.1,one.2,Nat.cast_one] at val
    exact val.symm
  · intro q qp qd bad
    rw [eqn] at qd
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp (factor_list qp primes qd)
    obtain ⟨t,ht,et⟩ := List.mem_map.mp hx
    have vc := of_decide_eq_true (List.all_eq_true.mp rest t ht)
    have val := dp t.2
    have hq : t.1.1=q := et ▸ ex
    rw [vc.1,hq,bad] at val
    exact vc.2 ((ZMod.natCast_eq_natCast_iff _ 1 n).mp (by simpa using val))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_16823 : Nat.Prime 16823 := by
  apply hex_certificate (g := 5) [4,1,11,6] [((2,1),[2,0,13,11]),((13,1),[5,0,14]),((647,1),[1,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(13,1),(647,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 647)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_21211 : Nat.Prime 21211 := by
  apply hex_certificate (g := 2) [5,2,13,10] [((2,1),[2,9,6,13]),((3,1),[1,11,9,14]),((5,1),[1,0,9,2]),((7,1),[11,13,6]),((101,1),[13,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(7,1),(101,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 101)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_25793 : Nat.Prime 25793 := by
  apply hex_certificate (g := 3) [6,4,12,0] [((2,6),[3,2,6,0]),((13,1),[7,12,0]),((31,1),[3,4,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(13,1),(31,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 31)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_26717 : Nat.Prime 26717 := by
  apply hex_certificate (g := 2) [6,8,5,12] [((2,2),[3,4,2,14]),((6679,1),[4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(6679,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 6679)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_28751 : Nat.Prime 28751 := by
  apply hex_certificate (g := 14) [7,0,4,14] [((2,1),[3,8,2,7]),((5,4),[1,6,7,6]),((23,1),[4,14,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,4),(23,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 23)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_36767 : Nat.Prime 36767 := by
  apply hex_certificate (g := 5) [8,15,9,14] [((2,1),[4,7,12,15]),((31,1),[4,10,2]),((593,1),[3,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(31,1),(593,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 593)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_38737 : Nat.Prime 38737 := by
  apply hex_certificate (g := 5) [9,7,5,0] [((2,4),[4,11,10,8]),((3,2),[3,2,7,0]),((269,1),[9,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,2),(269,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 269)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_40577 : Nat.Prime 40577 := by
  apply hex_certificate (g := 3) [9,14,8,0] [((2,7),[4,15,4,0]),((317,1),[8,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,7),(317,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 317)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_56533 : Nat.Prime 56533 := by
  apply hex_certificate (g := 5) [13,12,13,4] [((2,2),[6,14,6,10]),((3,1),[4,9,9,12]),((7,1),[1,15,8,12]),((673,1),[5,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(7,1),(673,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 673)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_63533 : Nat.Prime 63533 := by
  apply hex_certificate (g := 3) [15,8,2,12] [((2,2),[7,12,1,6]),((7,1),[2,3,7,4]),((2269,1),[1,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(7,1),(2269,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 2269)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_65537 : Nat.Prime 65537 := by
  apply hex_certificate (g := 3) [1,0,0,0,0] [((2,16),[8,0,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,16)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl
    exact (by norm_num : Nat.Prime 2)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_71347 : Nat.Prime 71347 := by
  apply hex_certificate (g := 2) [1,1,6,11,2] [((2,1),[8,11,5,9]),((3,1),[5,12,14,6]),((11,1),[1,9,5,6]),((23,1),[12,1,14]),((47,1),[5,14,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(11,1),(23,1),(47,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 47)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_80513 : Nat.Prime 80513 := by
  apply hex_certificate (g := 3) [1,3,10,8,0] [((2,7),[9,13,4,0]),((17,1),[1,2,8,0]),((37,1),[8,8,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,7),(17,1),(37,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 37)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_96497 : Nat.Prime 96497 := by
  apply hex_certificate (g := 3) [1,7,8,15,0] [((2,4),[11,12,7,8]),((37,1),[10,3,0]),((163,1),[2,5,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(37,1),(163,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 163)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_101653 : Nat.Prime 101653 := by
  apply hex_certificate (g := 5) [1,8,13,1,4] [((2,2),[12,6,8,10]),((3,1),[8,4,5,12]),((43,1),[9,3,12]),((197,1),[2,0,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(43,1),(197,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 197)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_107773 : Nat.Prime 107773 := by
  apply hex_certificate (g := 2) [1,10,4,15,12] [((2,2),[13,2,7,14]),((3,1),[8,12,5,4]),((7,1),[3,12,2,4]),((1283,1),[5,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(7,1),(1283,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 1283)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_116131 : Nat.Prime 116131 := by
  apply hex_certificate (g := 2) [1,12,5,10,2] [((2,1),[14,2,13,1]),((3,1),[9,7,3,6]),((5,1),[5,10,11,10]),((7,2),[4,0,12,14]),((79,1),[5,11,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(7,2),(79,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 79)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_121283 : Nat.Prime 121283 := by
  apply hex_certificate (g := 5) [1,13,9,12,2] [((2,1),[14,12,14,1]),((7,1),[4,3,10,14]),((8663,1),[14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(7,1),(8663,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 8663)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_128291 : Nat.Prime 128291 := by
  apply hex_certificate (g := 2) [1,15,5,2,2] [((2,1),[15,10,9,1]),((5,1),[6,4,3,10]),((12829,1),[10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,1),(12829,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 12829)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_129749 : Nat.Prime 129749 := by
  apply hex_certificate (g := 2) [1,15,10,13,4] [((2,2),[15,13,6,10]),((163,1),[3,1,12]),((199,1),[2,8,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(163,1),(199,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 163)
    · exact (by norm_num : Nat.Prime 199)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_130267 : Nat.Prime 130267 := by
  apply hex_certificate (g := 5) [1,15,12,13,10] [((2,1),[15,14,6,13]),((3,2),[10,9,9,14]),((7237,1),[1,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(7237,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7237)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_226697 : Nat.Prime 226697 := by
  apply hex_certificate (g := 3) [3,7,5,8,8] [((2,3),[1,11,10,12,4]),((43,1),[1,4,9,8]),((659,1),[1,5,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(43,1),(659,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 659)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_229153 : Nat.Prime 229153 := by
  apply hex_certificate (g := 15) [3,7,15,2,0] [((2,5),[1,11,15,9,0]),((3,1),[1,2,10,6,0]),((7,1),[7,15,14,0]),((11,1),[5,1,6,0]),((31,1),[1,12,14,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,1),(7,1),(11,1),(31,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 31)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_266837 : Nat.Prime 266837 := by
  apply hex_certificate (g := 2) [4,1,2,5,4] [((2,2),[2,0,9,2,10]),((19,1),[3,6,13,12]),((3511,1),[4,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(19,1),(3511,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 3511)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_430139 : Nat.Prime 430139 := by
  apply hex_certificate (g := 2) [6,9,0,3,10] [((2,1),[3,4,8,1,13]),((431,1),[3,14,6]),((499,1),[3,5,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(431,1),(499,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 431)
    · exact (by norm_num : Nat.Prime 499)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_500177 : Nat.Prime 500177 := by
  apply hex_certificate (g := 3) [7,10,1,13,0] [((2,4),[3,13,0,14,8]),((43,1),[2,13,7,0]),((727,1),[2,11,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(43,1),(727,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 727)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_580837 : Nat.Prime 580837 := by
  apply hex_certificate (g := 5) [8,13,12,14,4] [((2,2),[4,6,14,7,2]),((3,1),[2,15,4,4,12]),((97,1),[1,7,6,4]),((499,1),[4,8,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(97,1),(499,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 97)
    · exact (by norm_num : Nat.Prime 499)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_953431 : Nat.Prime 953431 := by
  apply hex_certificate (g := 3) [14,8,12,5,6] [((2,1),[7,4,6,2,11]),((3,1),[4,13,9,7,2]),((5,1),[2,14,8,13,14]),((61,1),[3,13,0,14]),((521,1),[7,2,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(61,1),(521,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 61)
    · exact (by norm_num : Nat.Prime 521)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_971851 : Nat.Prime 971851 := by
  apply hex_certificate (g := 3) [14,13,4,4,10] [((2,1),[7,6,10,2,5]),((3,1),[4,15,1,6,14]),((5,2),[2,15,7,4,2]),((11,1),[1,5,9,1,14]),((19,1),[12,7,12,14]),((31,1),[7,10,7,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,2),(11,1),(19,1),(31,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 31)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1416167 : Nat.Prime 1416167 := by
  apply hex_certificate (g := 5) [1,5,9,11,14,6] [((2,1),[10,12,13,15,3]),((71,1),[4,13,14,10]),((9973,1),[8,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(71,1),(9973,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 71)
    · exact (by norm_num : Nat.Prime 9973)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1460773 : Nat.Prime 1460773 := by
  apply hex_certificate (g := 7) [1,6,4,10,2,4] [((2,2),[11,2,5,1,2]),((3,2),[7,6,14,0,12]),((40577,1),[2,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,2),(40577,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_40577
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2099863 : Nat.Prime 2099863 := by
  apply hex_certificate (g := 3) [2,0,0,10,9,6] [((2,1),[1,0,0,5,4,11]),((3,2),[10,10,14,3,2]),((43,1),[11,14,12,2]),((2713,1),[3,0,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(43,1),(2713,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 2713)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2234417 : Nat.Prime 2234417 := by
  apply hex_certificate (g := 3) [2,2,1,8,3,0] [((2,4),[1,1,0,12,1,8]),((359,1),[1,8,5,0]),((389,1),[1,6,7,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(359,1),(389,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 359)
    · exact (by norm_num : Nat.Prime 389)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2894911 : Nat.Prime 2894911 := by
  apply hex_certificate (g := 3) [2,12,2,12,3,14] [((2,1),[1,6,1,6,1,15]),((3,1),[14,11,9,6,10]),((5,1),[8,13,5,10,6]),((96497,1),[1,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(96497,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact prime_96497
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3994121 : Nat.Prime 3994121 := by
  apply hex_certificate (g := 3) [3,12,15,2,0,8] [((2,3),[1,14,7,9,0,4]),((5,1),[12,3,0,6,8]),((13,1),[4,11,0,2,8]),((7681,1),[2,0,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(5,1),(13,1),(7681,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 7681)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_5304641 : Nat.Prime 5304641 := by
  apply hex_certificate (g := 3) [5,0,15,1,4,0] [((2,6),[2,8,7,8,10,0]),((5,1),[1,0,3,0,4,0]),((11,2),[7,5,11,12,0]),((137,1),[9,7,4,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(5,1),(11,2),(137,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 137)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17161759 : Nat.Prime 17161759 := by
  apply hex_certificate (g := 3) [1,0,5,13,14,1,14] [((2,1),[8,2,14,15,0,15]),((3,2),[5,7,4,10,0,10]),((953431,1),[1,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(953431,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_953431
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17875337 : Nat.Prime 17875337 := by
  apply hex_certificate (g := 3) [1,1,0,12,1,8,8] [((2,3),[8,8,6,0,12,4]),((2234417,1),[8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(2234417,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_2234417
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_25781083 : Nat.Prime 25781083 := by
  apply hex_certificate (g := 5) [1,8,9,6,3,5,10] [((2,1),[12,4,11,1,10,13]),((3,1),[8,3,2,1,1,14]),((37,1),[10,10,1,13,2]),((116131,1),[13,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(37,1),(116131,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 37)
    · exact prime_116131
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_79882421 : Nat.Prime 79882421 := by
  apply hex_certificate (g := 2) [4,12,2,14,8,11,4] [((2,2),[2,6,1,7,4,5,10]),((5,1),[15,3,12,8,2,4]),((3994121,1),[1,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(5,1),(3994121,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact prime_3994121
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_117085139 : Nat.Prime 117085139 := by
  apply hex_certificate (g := 2) [6,15,10,9,3,13,2] [((2,1),[3,7,13,4,9,14,9]),((73,1),[1,8,7,9,4,2]),((787,1),[2,4,5,2,6]),((1019,1),[1,12,0,13,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(73,1),(787,1),(1019,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 73)
    · exact (by norm_num : Nat.Prime 787)
    · exact (by norm_num : Nat.Prime 1019)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_119782433 : Nat.Prime 119782433 := by
  apply hex_certificate (g := 3) [7,2,3,11,12,2,0] [((2,5),[3,9,1,13,14,1,0]),((7,1),[1,0,5,1,10,14,0]),((11,1),[10,6,2,8,6,0]),((173,1),[10,9,0,10,0]),((281,1),[6,8,1,2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(7,1),(11,1),(173,1),(281,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 173)
    · exact (by norm_num : Nat.Prime 281)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_128083471 : Nat.Prime 128083471 := by
  apply hex_certificate (g := 3) [7,10,2,6,6,0,14] [((2,1),[3,13,1,3,3,0,7]),((3,1),[2,8,11,7,7,5,10]),((5,1),[1,8,6,14,1,3,6]),((307,1),[6,5,13,11,10]),((13907,1),[2,3,15,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(307,1),(13907,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 307)
    · exact (by norm_num : Nat.Prime 13907)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_160214521 : Nat.Prime 160214521 := by
  apply hex_certificate (g := 7) [9,8,12,10,13,15,8] [((2,3),[4,12,6,5,6,15,12]),((3,1),[3,2,14,14,4,10,8]),((5,1),[1,14,8,14,15,9,8]),((359,1),[6,12,15,4,8]),((3719,1),[10,8,4,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(5,1),(359,1),(3719,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 359)
    · exact (by norm_num : Nat.Prime 3719)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_164892691 : Nat.Prime 164892691 := by
  apply hex_certificate (g := 10) [9,13,4,1,0,1,2] [((2,1),[4,14,10,0,8,0,9]),((3,2),[3,4,6,11,0,0,6]),((5,1),[1,15,7,3,6,6,10]),((17,1),[9,4,0,0,15,2]),((107773,1),[5,15,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(5,1),(17,1),(107773,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact prime_107773
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_184481113 : Nat.Prime 184481113 := by
  apply hex_certificate (g := 15) [10,15,14,15,5,5,8] [((2,3),[5,7,15,7,10,10,12]),((3,1),[3,10,10,5,1,12,8]),((37,1),[4,12,1,4,7,8]),((83,1),[2,1,14,10,4,8]),((2503,1),[1,1,15,14,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(37,1),(83,1),(2503,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 83)
    · exact (by norm_num : Nat.Prime 2503)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_231769777 : Nat.Prime 231769777 := by
  apply hex_certificate (g := 5) [13,13,0,8,6,11,0] [((2,4),[6,14,8,4,3,5,8]),((3,1),[4,9,10,13,7,9,0]),((7,1),[1,15,9,3,7,13,0]),((37,1),[5,15,9,4,15,0]),((103,1),[2,2,5,5,13,0]),((181,1),[1,3,8,9,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(7,1),(37,1),(103,1),(181,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 103)
    · exact (by norm_num : Nat.Prime 181)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_414570151 : Nat.Prime 414570151 := by
  apply hex_certificate (g := 3) [1,8,11,5,13,6,10,6] [((2,1),[12,5,10,14,11,5,3]),((3,5),[8,3,12,9,12,14,2]),((5,2),[4,15,1,2,10,14,14]),((149,1),[2,10,7,4,8,14]),((229,1),[1,11,9,15,10,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,5),(5,2),(149,1),(229,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 149)
    · exact (by norm_num : Nat.Prime 229)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_490520489 : Nat.Prime 490520489 := by
  apply hex_certificate (g := 3) [1,13,3,12,11,15,10,8] [((2,3),[14,9,14,5,15,13,4]),((5233,1),[1,6,14,2,8]),((11717,1),[10,3,8,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(5233,1),(11717,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5233)
    · exact (by norm_num : Nat.Prime 11717)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_616318177 : Nat.Prime 616318177 := by
  apply hex_certificate (g := 5) [2,4,11,12,4,4,14,0] [((2,5),[1,2,5,14,2,2,7,0]),((3,1),[12,3,14,12,1,10,0]),((37,1),[15,14,2,11,6,0]),((167,1),[3,8,5,0,2,0]),((1039,1),[9,0,13,2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,1),(37,1),(167,1),(1039,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 167)
    · exact (by norm_num : Nat.Prime 1039)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_670297921 : Nat.Prime 670297921 := by
  apply hex_certificate (g := 7) [2,7,15,3,14,15,4,0] [((2,6),[1,3,15,9,15,7,10,0]),((3,1),[13,5,1,4,15,12,0]),((5,1),[7,15,13,9,6,4,0]),((37,1),[1,1,4,6,14,4,0]),((113,1),[5,10,8,3,4,0]),((167,1),[3,13,3,14,12,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(3,1),(5,1),(37,1),(113,1),(167,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 113)
    · exact (by norm_num : Nat.Prime 167)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_859638761 : Nat.Prime 859638761 := by
  apply hex_certificate (g := 3) [3,3,3,13,0,11,14,8] [((2,3),[1,9,9,14,8,5,15,4]),((5,1),[10,3,15,6,8,12,8]),((37,1),[1,6,2,8,3,12,8]),((580837,1),[5,12,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(5,1),(37,1),(580837,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 37)
    · exact prime_580837
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1406926747 : Nat.Prime 1406926747 := by
  apply hex_certificate (g := 2) [5,3,13,11,15,15,9,10] [((2,1),[2,9,14,13,15,15,12,13]),((3,5),[1,11,15,3,15,15,13,14]),((2894911,1),[1,14,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,5),(2894911,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_2894911
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1562147729 : Nat.Prime 1562147729 := by
  apply hex_certificate (g := 3) [5,13,1,12,7,11,9,0] [((2,4),[2,14,8,14,3,13,12,8]),((4603,1),[5,2,13,11,0]),((21211,1),[1,1,15,11,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(4603,1),(21211,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 4603)
    · exact prime_21211
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2491255997 : Nat.Prime 2491255997 := by
  apply hex_certificate (g := 2) [9,4,7,13,8,12,11,12] [((2,2),[4,10,3,14,12,6,5,14]),((9803,1),[3,14,0,11,4]),((63533,1),[9,9,2,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(9803,1),(63533,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 9803)
    · exact prime_63533
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2931542417 : Nat.Prime 2931542417 := by
  apply hex_certificate (g := 3) [10,14,11,11,12,9,9,0] [((2,4),[5,7,5,13,14,4,12,8]),((11,1),[15,14,2,8,6,11,0]),((1913,1),[1,7,6,2,1,0]),((8707,1),[5,2,3,3,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(11,1),(1913,1),(8707,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 1913)
    · exact (by norm_num : Nat.Prime 8707)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3855260977 : Nat.Prime 3855260977 := by
  apply hex_certificate (g := 5) [14,5,12,10,9,13,3,0] [((2,4),[7,2,14,5,4,14,9,8]),((3,1),[4,12,9,8,13,15,1,0]),((7,1),[2,0,13,3,12,13,5,0]),((43,1),[5,5,8,0,15,9,0]),((266837,1),[3,8,7,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(7,1),(43,1),(266837,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 43)
    · exact prime_266837
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6877110089 : Nat.Prime 6877110089 := by
  apply hex_certificate (g := 3) [1,9,9,14,8,5,15,4,8] [((2,3),[12,12,15,4,2,15,10,4]),((859638761,1),[8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(859638761,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_859638761
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_11855874553 : Nat.Prime 11855874553 := by
  apply hex_certificate (g := 5) [2,12,2,10,10,4,9,15,8] [((2,3),[1,6,1,5,5,2,4,15,12]),((3,1),[14,11,8,14,1,8,10,8]),((41,1),[1,1,3,12,5,9,3,8]),((1283,1),[8,13,0,0,10,8]),((9391,1),[1,3,4,3,8,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(41,1),(1283,1),(9391,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 41)
    · exact (by norm_num : Nat.Prime 1283)
    · exact (by norm_num : Nat.Prime 9391)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_33045535519 : Nat.Prime 33045535519 := by
  apply hex_certificate (g := 3) [7,11,1,10,10,13,11,1,14] [((2,1),[3,13,8,13,5,6,13,8,15]),((3,1),[2,9,0,8,14,4,9,0,10]),((43,1),[2,13,12,14,6,4,5,10]),((128083471,1),[1,0,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(43,1),(128083471,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 43)
    · exact prime_128083471
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_35303273521 : Nat.Prime 35303273521 := by
  apply hex_certificate (g := 19) [8,3,8,3,13,3,4,3,0] [((2,4),[4,1,12,1,14,9,10,1,8]),((3,1),[2,11,13,6,9,11,12,1,0]),((5,1),[1,10,4,13,9,0,10,7,0]),((79,1),[1,10,10,2,12,12,13,0]),((1303,1),[1,9,13,6,11,5,0]),((1429,1),[1,7,8,15,7,7,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,1),(79,1),(1303,1),(1429,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 79)
    · exact (by norm_num : Nat.Prime 1303)
    · exact (by norm_num : Nat.Prime 1429)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_43872038849 : Nat.Prime 43872038849 := by
  apply hex_certificate (g := 3) [10,3,6,15,10,2,15,12,0] [((2,6),[5,1,11,7,13,1,7,14,0]),((11,1),[14,13,11,9,10,7,4,0]),((41,1),[3,15,12,7,10,9,12,0]),((307,1),[8,8,4,9,1,4,0]),((4951,1),[8,7,3,6,4,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(11,1),(41,1),(307,1),(4951,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 41)
    · exact (by norm_num : Nat.Prime 307)
    · exact (by norm_num : Nat.Prime 4951)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_106358882131 : Nat.Prime 106358882131 := by
  apply hex_certificate (g := 3) [1,8,12,3,7,11,11,15,5,2] [((2,1),[12,6,1,11,13,13,15,10,9]),((3,2),[8,4,1,2,9,3,15,12,6]),((5,1),[4,15,3,14,5,8,12,10,10]),((809,1),[7,13,6,1,1,0,2]),((1460773,1),[1,1,12,6,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(5,1),(809,1),(1460773,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 809)
    · exact prime_1460773
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_172186773197 : Nat.Prime 172186773197 := by
  apply hex_certificate (g := 2) [2,8,1,7,2,1,10,6,12,12] [((2,2),[1,4,0,11,9,0,13,3,6,6]),((139,1),[4,9,13,5,14,1,14,4]),((8423,1),[1,3,7,14,13,5,4]),((36767,1),[4,7,7,5,11,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(139,1),(8423,1),(36767,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 139)
    · exact (by norm_num : Nat.Prime 8423)
    · exact prime_36767
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_487824887233 : Nat.Prime 487824887233 := by
  apply hex_certificate (g := 5) [7,1,9,4,10,1,0,13,12,0] [((2,6),[3,8,12,10,5,0,8,6,14,0]),((3,5),[2,5,13,12,3,5,10,15,4,0]),((1091,1),[1,10,10,6,11,15,4,0]),((28751,1),[1,0,2,14,6,4,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(3,5),(1091,1),(28751,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 1091)
    · exact prime_28751
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_715219449257 : Nat.Prime 715219449257 := by
  apply hex_certificate (g := 3) [10,6,8,6,6,6,11,5,10,8] [((2,3),[5,3,4,3,3,3,5,10,13,4]),((13,1),[12,12,15,4,2,15,10,4,8]),((6877110089,1),[6,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(13,1),(6877110089,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 13)
    · exact prime_6877110089
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1150846739177 : Nat.Prime 1150846739177 := by
  apply hex_certificate (g := 3) [1,0,11,15,3,12,15,10,2,14,8] [((2,3),[8,5,15,9,14,7,13,1,7,4]),((347,1),[12,5,10,14,11,5,3,8]),((414570151,1),[10,13,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(347,1),(414570151,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 347)
    · exact prime_414570151
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1181818467481 : Nat.Prime 1181818467481 := by
  apply hex_certificate (g := 13) [1,1,3,2,9,13,14,11,4,9,8] [((2,3),[8,9,9,4,14,15,5,10,4,12]),((3,1),[5,11,11,8,9,15,9,1,8,8]),((5,1),[3,7,0,8,5,15,11,13,11,8]),((7,1),[2,7,4,15,1,15,13,0,10,8]),((1406926747,1),[3,4,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(5,1),(7,1),(1406926747,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact prime_1406926747
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply hex_certificate (g := 6) [1,9,9,9,9,8,12,12,12,12,12] [((2,2),[12,12,12,12,12,6,6,6,6,6]),((3,3),[8,8,8,8,8,4,4,4,4,4]),((5,1),[5,1,14,11,8,2,8,15,5,12]),((11,1),[2,5,3,12,8,1,2,9,14,4]),((31,1),[13,3,6,8,0,6,9,11,4]),((41,1),[9,15,13,8,0,4,15,14,12]),((43,1),[9,8,6,8,12,3,4,6,4]),((5419,1),[1,3,5,9,9,8,6,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,3),(5,1),(11,1),(31,1),(41,1),(43,1),(5419,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 41)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 5419)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2543176502813 : Nat.Prime 2543176502813 := by
  apply hex_certificate (g := 2) [2,5,0,2,1,2,1,12,14,1,12] [((2,2),[1,2,8,1,0,9,0,14,7,0,14]),((11,1),[3,5,13,4,7,7,6,15,13,4]),((37,1),[1,0,0,0,14,5,3,12,14,12]),((1562147729,1),[6,5,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(11,1),(37,1),(1562147729,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 37)
    · exact prime_1562147729
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply hex_certificate (g := 3) [2,10,10,10,10,10,10,10,10,10,10] [((2,1),[1,5,5,5,5,5,5,5,5,5,5]),((3,1),[14,3,8,14,3,8,14,3,8,14]),((7,2),[6,1,8,6,1,8,6,1,8,6]),((43,1),[15,14,0,3,15,8,0,15,14]),((127,1),[5,6,0,1,5,8,0,5,6]),((337,1),[2,0,6,9,5,6,5,8,10]),((5419,1),[2,0,3,15,15,14,15,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(7,2),(43,1),(127,1),(337,1),(5419,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 127)
    · exact (by norm_num : Nat.Prime 337)
    · exact (by norm_num : Nat.Prime 5419)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_10802801697427 : Nat.Prime 10802801697427 := by
  apply hex_certificate (g := 2) [9,13,3,3,9,2,8,6,2,9,2] [((2,1),[4,14,9,9,12,9,4,3,1,4,9]),((3,2),[3,4,6,6,8,6,2,12,11,8,6]),((17,1),[9,3,15,4,4,13,10,11,7,2]),((35303273521,1),[1,3,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(17,1),(35303273521,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact prime_35303273521
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_46571330499581 : Nat.Prime 46571330499581 := by
  apply hex_certificate (g := 2) [2,10,5,11,3,11,9,12,7,3,15,12] [((2,2),[1,5,2,13,9,13,12,14,3,9,15,14]),((5,1),[8,7,8,10,5,8,5,11,0,12,12]),((130267,1),[1,5,4,15,1,14,11,4]),((17875337,1),[2,7,12,1,1,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(5,1),(130267,1),(17875337,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact prime_130267
    · exact prime_17875337
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_53807065687951 : Nat.Prime 53807065687951 := by
  apply hex_certificate (g := 6) [3,0,14,15,14,15,0,9,6,7,8,14] [((2,1),[1,8,7,7,15,7,8,4,11,3,12,7]),((3,1),[1,0,4,15,15,10,5,8,7,7,13,10]),((5,2),[9,12,9,9,6,3,5,1,4,11,6]),((47,1),[1,0,10,8,13,4,1,8,15,13,2]),((131,1),[5,15,10,2,1,1,10,8,13,10]),((257,1),[3,0,11,15,2,15,13,9,8,14]),((226697,1),[14,2,5,11,5,9,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,2),(47,1),(131,1),(257,1),(226697,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 47)
    · exact (by norm_num : Nat.Prime 131)
    · exact (by norm_num : Nat.Prime 257)
    · exact prime_226697
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_119992081455319 : Nat.Prime 119992081455319 := by
  apply hex_certificate (g := 3) [6,13,2,1,13,5,6,4,1,8,13,6] [((2,1),[3,6,9,0,14,10,11,2,0,12,6,11]),((3,1),[2,4,6,0,9,12,7,6,11,2,15,2]),((121283,1),[3,10,15,8,6,0,7,2]),((164892691,1),[11,1,10,9,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(121283,1),(164892691,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_121283
    · exact prime_164892691
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_550340348533427 : Nat.Prime 550340348533427 := by
  apply hex_certificate (g := 2) [1,15,4,8,8,1,8,15,10,13,10,11,2] [((2,1),[15,10,4,4,0,12,7,13,6,13,5,9]),((11,1),[2,13,8,0,11,12,7,3,14,5,5,6]),((757,1),[10,9,4,4,10,14,13,4,10,10]),((33045535519,1),[4,1,0,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(11,1),(757,1),(33045535519,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 757)
    · exact prime_33045535519
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_661225890731381 : Nat.Prime 661225890731381 := by
  apply hex_certificate (g := 2) [2,5,9,6,1,10,6,5,5,5,5,7,4] [((2,2),[1,2,12,11,0,13,3,2,10,10,10,11,10]),((5,1),[7,8,4,6,11,10,13,13,13,13,14,4]),((13,1),[2,14,4,2,9,6,10,4,1,10,4,4]),((2543176502813,1),[1,0,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(5,1),(13,1),(2543176502813,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 13)
    · exact prime_2543176502813
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_701037741981271 : Nat.Prime 701037741981271 := by
  apply hex_certificate (g := 12) [2,7,13,9,7,1,1,9,5,11,14,5,6] [((2,1),[1,3,14,12,11,8,8,12,10,13,15,2,11]),((3,1),[13,4,8,7,11,0,8,7,3,15,7,2]),((5,1),[7,15,8,4,9,13,1,13,15,2,13,14]),((43,1),[14,13,3,14,2,10,4,3,10,0,2]),((6803,1),[1,7,15,14,2,8,10,0,1,2]),((79882421,1),[8,5,14,8,11,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(43,1),(6803,1),(79882421,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 6803)
    · exact prime_79882421
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1515091275310643 : Nat.Prime 1515091275310643 := by
  apply hex_certificate (g := 2) [5,6,1,15,7,10,13,4,4,6,6,3,2] [((2,1),[2,11,0,15,11,13,6,10,2,3,3,1,9]),((641,1),[2,2,6,5,3,11,13,6,9,3,2]),((1181818467481,1),[5,0,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(641,1),(1181818467481,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 641)
    · exact prime_1181818467481
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8111309451846641 : Nat.Prime 8111309451846641 := by
  apply hex_certificate (g := 3) [1,12,13,1,3,1,6,6,8,10,6,3,15,0] [((2,4),[14,6,8,9,8,11,3,4,5,3,1,15,8]),((5,1),[5,12,3,7,0,4,7,11,5,4,7,3,0]),((13,1),[2,3,7,7,9,15,4,3,2,0,7,11,0]),((2357,1),[3,2,1,4,1,10,5,4,2,3,0]),((25793,1),[4,9,3,8,4,12,10,15,15,0]),((128291,1),[14,11,8,8,14,2,3,5,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(5,1),(13,1),(2357,1),(25793,1),(128291,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 2357)
    · exact prime_25793
    · exact prime_128291
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12375752136761179 : Nat.Prime 12375752136761179 := by
  apply hex_certificate (g := 3) [2,11,15,7,10,14,5,5,15,0,9,15,5,10] [((2,1),[1,5,15,11,13,7,2,10,15,8,4,15,10,13]),((3,3),[14,10,7,14,4,12,7,5,0,3,5,1,14]),((11,3),[3,15,15,3,14,6,4,14,7,5,4,4,14]),((172186773197,1),[1,1,8,12,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,3),(11,3),(172186773197,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact prime_172186773197
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_42926547185607307 : Nat.Prime 42926547185607307 := by
  apply hex_certificate (g := 3) [9,8,8,1,7,7,9,12,6,14,10,2,8,10] [((2,1),[4,12,4,0,11,11,12,14,3,7,5,1,4,5]),((3,1),[3,2,13,5,13,2,8,9,7,10,3,6,2,14]),((13,1),[11,11,11,3,0,9,5,14,1,2,0,3,2]),((550340348533427,1),[4,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(13,1),(550340348533427,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 13)
    · exact prime_550340348533427
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_43464340002838801 : Nat.Prime 43464340002838801 := by
  apply hex_certificate (g := 13) [9,10,6,10,9,6,4,2,4,4,1,9,1,0] [((2,4),[4,13,3,5,4,11,2,1,2,2,0,12,8,8]),((3,1),[3,3,7,8,13,12,12,0,12,1,5,13,11,0]),((5,2),[1,14,14,2,1,14,0,13,4,0,13,1,13,0]),((193,1),[12,12,13,2,5,10,8,10,4,13,1,0]),((401,1),[6,2,9,4,7,12,0,4,0,0,1,0]),((3607,1),[10,15,5,9,11,12,13,14,9,7,0]),((129749,1),[4,13,15,14,13,5,1,12,13,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,2),(193,1),(401,1),(3607,1),(129749,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 193)
    · exact (by norm_num : Nat.Prime 401)
    · exact (by norm_num : Nat.Prime 3607)
    · exact prime_129749
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_64082150767423457 : Nat.Prime 64082150767423457 := by
  apply hex_certificate (g := 3) [14,3,10,10,6,0,6,8,14,15,6,15,14,0] [((2,5),[7,1,13,5,3,0,3,4,7,7,11,7,15,0]),((43,1),[5,4,11,6,7,7,3,8,14,7,15,10,0]),((46571330499581,1),[5,6,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(43,1),(46571330499581,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 43)
    · exact prime_46571330499581
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_99183883609707151 : Nat.Prime 99183883609707151 := by
  apply hex_certificate (g := 15) [1,6,0,5,15,3,7,7,6,0,0,1,2,8,14] [((2,1),[11,0,2,15,9,11,11,11,0,0,0,9,4,7]),((3,1),[7,5,7,5,1,2,7,12,10,10,11,0,13,10]),((5,2),[4,6,7,9,7,1,7,14,0,0,0,3,11,6]),((661225890731381,1),[9,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,2),(661225890731381,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact prime_661225890731381
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_148509025641134149 : Nat.Prime 148509025641134149 := by
  apply hex_certificate (g := 2) [2,0,15,9,12,2,12,0,7,4,7,7,8,4,4] [((2,2),[1,0,7,12,14,1,6,0,3,10,3,11,12,2,2]),((3,1),[10,15,13,14,11,9,5,7,12,2,7,13,6,12]),((12375752136761179,1),[12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(12375752136761179,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_12375752136761179
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_219974503780354777 : Nat.Prime 219974503780354777 := by
  apply hex_certificate (g := 5) [3,0,13,8,1,10,5,4,13,7,8,8,10,13,8] [((2,3),[1,8,6,12,0,13,2,10,6,11,12,4,5,6,12]),((3,1),[1,0,4,8,0,8,12,6,15,2,8,2,14,4,8]),((53,1),[14,11,14,13,2,13,1,2,8,14,10,7,8]),((79,1),[9,14,4,7,9,15,13,11,13,7,9,10,8]),((263,1),[2,15,8,11,4,11,4,5,14,14,0,6,8]),((419,1),[1,13,13,7,11,12,15,14,10,14,7,4,8]),((2687,1),[4,10,7,4,15,6,4,15,9,9,2,8]),((7393,1),[1,11,0,15,11,14,4,0,12,13,13,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(53,1),(79,1),(263,1),(419,1),(2687,1),(7393,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 53)
    · exact (by norm_num : Nat.Prime 79)
    · exact (by norm_num : Nat.Prime 263)
    · exact (by norm_num : Nat.Prime 419)
    · exact (by norm_num : Nat.Prime 2687)
    · exact (by norm_num : Nat.Prime 7393)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply hex_certificate (g := 11) [1,1,0,0,11,6,12,2,5,3,0,8,0,1,3,13,0] [((2,4),[8,8,0,5,11,6,1,2,9,8,4,0,0,9,14,8]),((3,3),[5,10,10,14,7,9,6,1,11,10,13,5,5,11,15,0]),((7,1),[2,6,13,13,0,15,7,3,0,6,14,13,11,9,11,0]),((73,1),[3,11,10,0,4,15,13,0,0,10,10,1,5,5,0]),((2347,1),[1,13,10,12,6,2,9,14,11,9,11,3,7,0]),((26717,1),[2,9,11,5,1,3,10,2,14,14,6,1,0]),((1416167,1),[12,9,6,14,3,15,15,5,3,11,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,3),(7,1),(73,1),(2347,1),(26717,1),(1416167,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 73)
    · exact (by norm_num : Nat.Prime 2347)
    · exact prime_26717
    · exact prime_1416167
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6963303732703100243107 : Nat.Prime 6963303732703100243107 := by
  apply hex_certificate (g := 5) [1,7,9,7,11,4,0,6,11,11,10,10,7,14,1,8,12,10,2] [((2,1),[11,12,11,13,10,0,3,5,13,13,5,3,15,0,12,6,5,1]),((3,1),[7,13,13,3,12,0,2,3,14,8,14,2,10,0,8,4,3,6]),((11701,1),[8,4,2,3,11,4,12,12,4,0,0,6,15,5,10]),((99183883609707151,1),[1,1,2,3,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(11701,1),(99183883609707151,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11701)
    · exact prime_99183883609707151
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_10920513604018498900801 : Nat.Prime 10920513604018498900801 := by
  apply hex_certificate (g := 11) [2,5,0,0,0,9,2,0,15,7,14,7,7,7,7,1,3,4,0] [((2,6),[1,2,8,0,0,4,9,0,7,11,15,3,11,11,11,8,9,10,0]),((3,1),[12,5,5,5,8,6,0,5,2,10,2,7,13,2,5,11,12,0]),((5,2),[7,6,6,6,8,3,9,12,11,2,14,4,11,1,6,10,4,0]),((53,1),[11,2,11,7,11,8,2,11,5,1,10,6,7,10,14,4,0]),((42926547185607307,1),[3,14,1,12,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(3,1),(5,2),(53,1),(42926547185607307,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 53)
    · exact prime_42926547185607307
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_161570233917996756046751 : Nat.Prime 161570233917996756046751 := by
  apply hex_certificate (g := 7) [2,2,3,6,11,13,6,12,2,0,10,1,7,6,7,15,1,3,9,14] [((2,1),[1,1,1,11,5,14,11,6,1,0,5,0,11,11,3,15,8,9,12,15]),((5,3),[6,13,7,11,15,7,12,0,6,8,6,11,1,4,12,9,13,8,6]),((113,1),[4,13,8,2,12,15,1,13,11,13,7,6,13,10,9,12,7,14]),((137,1),[3,15,14,14,11,2,4,14,11,8,4,13,7,10,6,3,2,14]),((2503,1),[3,7,15,13,1,14,10,8,8,14,9,5,7,7,15,7,2]),((971851,1),[2,4,14,10,3,7,15,11,14,13,14,0,12,1,10]),((17161759,1),[2,1,7,2,7,11,10,13,9,14,15,12,10,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,3),(113,1),(137,1),(2503,1),(971851,1),(17161759,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 113)
    · exact (by norm_num : Nat.Prime 137)
    · exact (by norm_num : Nat.Prime 2503)
    · exact prime_971851
    · exact prime_17161759
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_252859540275487731718277 : Nat.Prime 252859540275487731718277 := by
  apply hex_certificate (g := 2) [3,5,8,11,8,11,0,11,8,13,4,11,6,1,2,5,9,8,8,4] [((2,2),[1,10,12,5,12,5,8,5,12,6,10,5,11,0,9,2,12,12,4,2]),((97,1),[8,13,5,0,9,11,13,4,9,7,3,5,12,8,15,7,0,4]),((430139,1),[8,2,8,7,11,6,2,9,11,10,10,14,5,4,12]),((1515091275310643,1),[9,15,2,9,9,6,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(97,1),(430139,1),(1515091275310643,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 97)
    · exact prime_430139
    · exact prime_1515091275310643
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1425343275103126327372769 : Nat.Prime 1425343275103126327372769 := by
  apply hex_certificate (g := 3) [1,2,13,13,4,0,3,8,6,7,1,15,7,7,8,15,3,10,11,14,0] [((2,5),[9,6,14,10,0,1,12,3,3,8,15,11,11,12,7,9,13,5,15,0]),((17,1),[1,1,12,1,2,13,6,2,4,2,15,0,7,0,8,6,12,13,14,0]),((43,1),[7,0,4,14,14,3,8,11,5,4,1,4,10,4,1,3,3,10,0]),((277,1),[1,1,6,15,2,2,6,6,0,8,6,14,6,8,15,3,4,6,0]),((219974503780354777,1),[6,2,13,14,14,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(17,1),(43,1),(277,1),(219974503780354777,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 277)
    · exact prime_219974503780354777
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply hex_certificate (g := 17) [15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0] [((2,4),[7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8]),((3,1),[5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0]),((5,1),[3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]),((23,1),[10,7,9,12,7,11,1,6,14,10,6,4,13,4,2,2,0,11,12,9,0]),((89,1),[2,11,5,0,11,5,6,1,15,7,8,10,3,12,9,2,13,13,10,7,0]),((353,1),[10,14,11,11,12,9,9,0,15,15,15,5,1,4,4,3,6,6,15,0]),((397,1),[9,11,5,14,1,11,11,0,10,5,10,15,5,11,8,7,6,0,11,0]),((683,1),[5,10,4,15,1,0,7,8,4,11,5,0,15,0,3,12,5,2,13,0]),((2113,1),[1,13,3,0,15,0,7,12,2,13,2,15,0,0,3,12,3,4,15,0]),((2931542417,1),[1,6,0,15,15,15,15,15,15,15,15,14,9,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,1),(23,1),(89,1),(353,1),(397,1),(683,1),(2113,1),(2931542417,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 89)
    · exact (by norm_num : Nat.Prime 353)
    · exact (by norm_num : Nat.Prime 397)
    · exact (by norm_num : Nat.Prime 683)
    · exact (by norm_num : Nat.Prime 2113)
    · exact prime_2931542417
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_692709477974487648734443327 : Nat.Prime 692709477974487648734443327 := by
  apply hex_certificate (g := 3) [2,3,12,15,14,15,0,0,11,12,10,11,7,7,2,2,7,4,6,7,7,3,14] [((2,1),[1,1,14,7,15,7,8,0,5,14,5,5,11,11,9,1,3,10,3,3,11,9,15]),((3,2),[11,14,15,15,10,5,5,9,4,3,9,2,7,11,6,2,6,12,13,2,6,10]),((715219449257,1),[3,7,0,13,14,12,14,10,9,4,8,0,14]),((53807065687951,1),[11,11,5,7,3,3,8,12,5,14,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(715219449257,1),(53807065687951,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_715219449257
    · exact prime_53807065687951
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_406716369713635222935883841065321 : Nat.Prime 406716369713635222935883841065321 := by
  apply hex_certificate (g := 14) [1,4,0,13,7,11,7,7,13,5,12,7,0,11,13,15,9,1,1,10,0,5,11,4,13,1,6,8] [((2,3),[10,0,6,11,13,11,11,14,10,14,3,8,5,14,15,12,8,8,13,0,2,13,10,6,8,11,4]),((3,1),[6,10,15,2,9,2,7,15,1,14,13,0,3,15,5,3,0,5,14,0,1,14,6,15,0,7,8]),((5,1),[4,0,2,11,2,4,11,2,10,12,1,6,8,12,6,5,0,3,8,6,7,8,10,9,0,4,8]),((29,1),[11,1,0,4,4,1,14,12,14,3,8,13,10,6,9,11,1,2,8,13,7,0,2,10,8,8]),((37,1),[8,10,11,14,2,5,13,5,5,8,6,8,1,10,12,12,9,2,0,0,2,7,7,11,4,8]),((41,1),[7,13,3,4,15,6,6,15,5,12,4,4,15,8,15,7,0,13,1,15,5,11,13,3,2,8]),((151,1),[2,1,15,15,1,15,4,15,6,7,0,10,4,0,3,5,8,4,6,9,2,6,7,14,13,8]),((3739,1),[1,5,15,7,10,0,10,8,8,5,15,3,13,13,1,4,6,8,7,4,11,1,6,11,8]),((16823,1),[4,14,1,14,1,7,7,6,6,6,15,2,0,11,3,9,4,7,8,1,9,9,13,8]),((8111309451846641,1),[11,2,2,3,12,8,0,12,0,1,2,15,14,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(5,1),(29,1),(37,1),(41,1),(151,1),(3739,1),(16823,1),(8111309451846641,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 29)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 41)
    · exact (by norm_num : Nat.Prime 151)
    · exact (by norm_num : Nat.Prime 3739)
    · exact prime_16823
    · exact prime_8111309451846641
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4015437153292634231779389251064917 : Nat.Prime 4015437153292634231779389251064917 := by
  apply hex_certificate (g := 2) [12,5,15,9,15,1,3,4,2,0,15,8,2,13,2,8,13,15,9,13,13,15,11,9,1,4,5,4] [((2,2),[6,2,15,12,15,8,9,10,1,0,7,12,1,6,9,4,6,15,12,14,14,15,13,12,8,10,2,10]),((11,1),[1,1,15,15,7,3,0,4,11,13,2,13,13,5,8,15,5,10,2,5,9,15,15,9,8,13,7,12]),((23,1),[8,9,11,9,0,0,13,6,5,9,11,7,12,6,5,15,3,7,6,2,11,1,14,4,14,12,12]),((3061,1),[1,0,8,14,10,12,3,7,8,10,15,14,12,2,10,0,7,11,1,3,4,15,0,2,8,4]),((10802801697427,1),[1,4,2,6,6,11,6,15,8,1,2,13,10,14,14,10,13,12]),((119992081455319,1),[1,13,0,6,8,10,10,8,2,4,11,15,14,13,15,12,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(11,1),(23,1),(3061,1),(10802801697427,1),(119992081455319,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 3061)
    · exact prime_10802801697427
    · exact prime_119992081455319
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_163603443575307332430047071855052284747907 : Nat.Prime 163603443575307332430047071855052284747907 := by
  apply hex_certificate (g := 2) [1,14,0,12,9,8,13,1,9,4,1,7,7,7,11,5,4,3,8,2,5,1,14,14,11,15,12,8,2,13,11,14,0,8,2] [((2,1),[15,0,6,4,12,6,8,12,10,0,11,11,11,13,10,10,1,12,1,2,8,15,7,5,15,14,4,1,6,13,15,0,4,1]),((2819,1),[2,11,10,9,5,3,0,2,14,13,14,1,4,2,2,4,2,9,12,9,6,14,12,8,11,1,10,12,14,4,13,6]),((71347,1),[1,11,9,10,0,14,13,3,1,2,14,1,13,10,15,7,13,11,5,10,3,1,9,10,12,3,11,14,14,7,6]),((406716369713635222935883841065321,1),[1,7,15,9,14,10,3,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(2819,1),(71347,1),(406716369713635222935883841065321,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 2819)
    · exact prime_71347
    · exact prime_406716369713635222935883841065321
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 := by
  apply hex_certificate (g := 3) [3,2,9,10,6,5,12,3,6,3,14,7,4,9,4,7,8,6,9,6,10,3,4,0,6,9,5,1,6,5,3,9,14,12,0] [((2,6),[1,9,4,13,3,2,14,1,11,1,15,3,10,4,10,3,12,3,4,11,5,1,10,0,3,4,10,8,11,2,9,12,15,6,0]),((5,1),[10,1,14,14,1,2,7,1,3,15,11,0,14,10,7,14,7,11,7,11,10,4,0,1,5,1,0,4,7,7,1,15,12,0]),((11,1),[4,9,9,10,12,2,9,0,9,1,5,0,6,10,9,6,9,5,3,8,3,3,4,6,6,10,10,4,15,0,5,4,4,0]),((9767,1),[1,5,3,8,11,4,0,5,4,13,0,11,9,2,15,9,12,12,8,1,11,15,9,3,2,2,12,15,6,3,4,0]),((1150846739177,1),[3,0,5,8,8,12,7,6,9,9,2,2,1,6,4,0,3,12,1,8,7,15,0,12,0]),((6963303732703100243107,1),[2,2,5,1,6,6,8,12,1,11,1,8,15,1,2,4,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(5,1),(11,1),(9767,1),(1150846739177,1),(6963303732703100243107,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 9767)
    · exact prime_1150846739177
    · exact prime_6963303732703100243107
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := by
  apply hex_certificate (g := 7) [10,9,8,6,5,6,12,15,7,0,0,7,2,12,3,3,1,14,1,2,13,12,3,7,6,6,11,12,7,9,7,7,5,12,3,0] [((2,4),[5,4,12,3,2,11,6,7,11,8,0,3,9,6,1,9,8,15,0,9,6,14,1,11,11,3,5,14,3,12,11,11,10,14,1,8]),((3,1),[3,8,8,2,1,12,14,15,13,0,0,2,6,4,1,1,0,10,0,6,4,9,6,7,12,12,14,9,7,13,13,2,7,4,1,0]),((83,1),[2,0,10,13,15,1,14,4,2,1,14,14,14,0,6,12,8,13,8,2,1,7,15,2,0,1,4,12,6,13,12,6,13,1,0]),((10909,1),[3,15,10,6,12,3,15,8,8,15,10,0,11,2,0,12,3,3,2,15,7,7,12,9,2,4,15,4,8,3,13,15,0]),((490520489,1),[5,12,12,5,9,3,1,9,0,8,6,15,15,13,4,12,13,3,7,12,3,15,0,3,5,13,8,11,0]),((692709477974487648734443327,1),[4,11,11,13,4,6,11,5,13,12,4,7,13,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(83,1),(10909,1),(490520489,1),(692709477974487648734443327,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 83)
    · exact (by norm_num : Nat.Prime 10909)
    · exact prime_490520489
    · exact prime_692709477974487648734443327
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply hex_certificate (g := 17) [15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0] [((2,4),[7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8]),((3,3),[5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0]),((5,1),[3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]),((7,1),[2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0]),((13,1),[1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0]),((19,1),[12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0]),((37,1),[6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0]),((73,1),[3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0]),((97,1),[2,7,11,14,2,13,0,5,6,15,0,0,2,7,11,14,2,13,0,5,6,15,0,0,2,7,11,14,2,13,0,5,6,15,0]),((109,1),[2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0]),((241,1),[15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0]),((257,1),[15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0]),((433,1),[8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0]),((577,1),[6,10,14,6,3,13,10,5,0,5,4,12,4,9,2,14,1,13,11,3,3,7,14,0,7,9,1,8,13,1,13,4,15,0]),((673,1),[5,11,10,6,9,6,3,10,15,0,0,0,5,11,10,6,9,6,3,10,15,0,0,0,5,11,10,6,9,6,3,10,15,0]),((38737,1),[1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0]),((487824887233,1),[2,1,15,0,15,1,1,2,14,1,14,1,14,1,14,1,14,1,11,15,15,0,15,0,12,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,3),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(97,1),(109,1),(241,1),(257,1),(433,1),(577,1),(673,1),(38737,1),(487824887233,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 73)
    · exact (by norm_num : Nat.Prime 97)
    · exact (by norm_num : Nat.Prime 109)
    · exact (by norm_num : Nat.Prime 241)
    · exact (by norm_num : Nat.Prime 257)
    · exact (by norm_num : Nat.Prime 433)
    · exact (by norm_num : Nat.Prime 577)
    · exact (by norm_num : Nat.Prime 673)
    · exact prime_38737
    · exact prime_487824887233
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_302231429220543108236732017630881391885393600268795969 : Nat.Prime 302231429220543108236732017630881391885393600268795969 := by
  apply hex_certificate (g := 3) [3,2,7,12,11,2,2,11,4,6,5,14,12,2,4,1,13,0,12,12,10,9,6,14,4,4,14,7,2,4,13,6,3,4,15,3,14,4,2,12,9,0,0,4,0] [((2,6),[1,9,3,14,5,9,1,5,10,3,2,15,6,1,2,0,14,8,6,6,5,4,11,7,2,2,7,3,9,2,6,11,1,10,7,9,15,2,1,6,4,8,0,2,0]),((79,1),[10,3,9,10,8,15,2,1,4,11,11,11,2,10,15,5,10,14,5,6,6,5,13,9,15,12,7,1,14,2,4,14,7,1,4,3,11,2,12,10,11,12,0]),((2491255997,1),[5,7,0,10,6,4,11,14,8,2,11,11,6,15,11,9,7,15,8,14,9,13,8,14,2,2,10,13,4,0,9,7,0,10,5,4,0]),((148509025641134149,1),[1,8,7,15,2,6,9,11,0,14,8,10,2,9,7,13,13,2,6,2,8,0,0,14,8,14,11,10,3,4,0]),((161570233917996756046751,1),[1,7,9,12,3,2,9,4,10,11,9,8,2,14,4,14,15,11,12,3,14,9,1,7,12,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(79,1),(2491255997,1),(148509025641134149,1),(161570233917996756046751,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 79)
    · exact prime_2491255997
    · exact prime_148509025641134149
    · exact prime_161570233917996756046751
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457 : Nat.Prime 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by
  apply hex_certificate (g := 3) [12,15,9,1,7,2,11,8,6,8,6,11,14,12,15,0,2,15,4,3,13,0,9,3,7,10,13,10,9,1,13,3,9,3,14,2,3,9,1,3,12,2,1,3,11,10,12,0,5,1,9,10,12,13,7,3,5,6,5,3,9,0,3,8,8,4,8,0] [((2,7),[6,7,12,8,11,9,5,12,3,4,3,5,15,6,7,8,1,7,10,1,14,8,4,9,11,13,6,13,4,8,14,9,12,9,15,1,1,12,8,9,14,1,0,9,13,13,6,0,2,8,12,13,6,6,11,9,10,11,2,9,12,8,1,12,4,2,4,0]),((17,1),[12,3,5,11,11,7,4,4,2,6,0,11,3,9,5,10,8,6,13,6,6,9,15,4,3,7,6,4,4,13,0,3,5,14,0,2,1,7,9,10,2,0,1,2,9,1,10,5,15,2,7,3,9,4,3,0,5,1,3,15,9,6,12,11,12,8,0]),((37,1),[5,9,12,2,5,11,1,15,4,15,11,15,15,7,12,1,12,15,3,15,14,11,7,14,0,11,9,12,12,9,7,0,3,15,15,3,1,15,9,9,13,7,6,2,7,10,4,5,5,3,11,8,9,0,3,1,14,0,2,4,2,2,11,0,10,8,0]),((252859540275487731718277,1),[3,14,0,6,3,0,14,2,2,9,15,3,6,9,10,5,13,11,0,3,6,14,2,5,15,7,10,5,15,6,12,1,2,8,0,13,9,15,13,0,11,14,14,12,15,13,10,8,0]),((302231429220543108236732017630881391885393600268795969,1),[4,1,12,7,14,14,5,1,11,1,1,5,1,10,13,8,10,15,13,15,6,4,8,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,7),(17,1),(37,1),(252859540275487731718277,1),(302231429220543108236732017630881391885393600268795969,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 37)
    · exact prime_252859540275487731718277
    · exact prime_302231429220543108236732017630881391885393600268795969
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 : Nat.Prime 33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 := by
  apply hex_certificate (g := 7) [15,12,15,7,4,1,0,10,13,8,10,2,3,0,7,12,15,13,3,6,11,14,1,8,14,11,9,11,0,15,3,1,10,8,9,5,4,11,1,6,2,1,5,12,3,0,13,12,3,8,12,11,13,10,8,14,3,9,10,10,1,0,3,15,7,12,1,1,1,11,11,7,13,3,13,12,0,9,2,14,0] [((2,5),[7,14,7,11,10,0,8,5,6,12,5,1,1,8,3,14,7,14,9,11,5,15,0,12,7,5,12,13,8,7,9,8,13,4,4,10,10,5,8,11,1,0,10,14,1,8,6,14,1,12,6,5,14,13,4,7,1,12,13,5,0,8,1,15,11,14,0,8,8,13,13,11,14,9,14,14,0,4,9,7,0]),((3,1),[5,4,5,2,6,11,0,3,9,13,8,11,6,5,7,14,15,15,1,2,3,15,5,13,10,3,13,14,5,10,6,5,14,2,13,12,6,14,5,12,11,5,12,9,6,5,9,14,11,13,9,9,4,8,13,10,1,3,3,8,11,0,1,5,2,9,5,11,0,9,3,13,4,6,9,14,10,13,11,10,0]),((43,1),[5,14,2,0,7,7,7,5,2,6,14,14,15,4,4,6,5,2,4,15,14,7,7,10,6,3,9,2,15,15,11,3,3,8,12,6,6,15,4,9,11,9,1,0,7,1,6,15,11,5,14,0,11,0,9,4,2,13,4,5,3,11,10,0,8,13,6,11,9,3,3,14,7,2,8,13,6,8,10,0]),((117085139,1),[2,4,3,15,6,6,11,13,0,0,14,11,12,5,11,6,0,14,9,4,6,6,2,14,2,5,1,11,12,4,5,2,13,10,12,2,9,0,5,9,4,8,1,13,8,14,1,12,8,15,10,9,6,6,0,9,11,15,10,2,15,8,14,15,8,12,1,6,10,14,0,11,5,10,0]),((106358882131,1),[10,3,7,1,9,0,9,3,9,4,10,13,12,2,11,7,12,4,11,12,5,1,12,14,14,5,10,13,3,13,5,2,5,1,9,12,11,13,11,15,9,0,15,14,12,9,3,13,8,9,6,8,1,7,6,6,3,8,6,3,12,11,3,15,13,12,15,6,2,5,10,0]),((4015437153292634231779389251064917,1),[1,4,7,1,11,2,4,15,5,4,3,1,12,9,10,11,3,15,9,13,6,7,6,1,6,3,7,0,11,7,3,15,14,0,1,9,3,14,13,7,0,2,9,0,0,11,12,13,4,0,2,7,6,0]),((163603443575307332430047071855052284747907,1),[8,6,11,1,11,6,0,3,1,3,13,2,12,1,10,4,11,7,14,15,10,8,0,13,0,8,15,11,4,12,13,10,7,0,9,2,12,15,7,3,1,1,4,14,11,10,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,1),(43,1),(117085139,1),(106358882131,1),(4015437153292634231779389251064917,1),(163603443575307332430047071855052284747907,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 43)
    · exact prime_117085139
    · exact prime_106358882131
    · exact prime_4015437153292634231779389251064917
    · exact prime_163603443575307332430047071855052284747907
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 := by
  apply hex_certificate (g := 29) [15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0] [((2,4),[7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8]),((3,1),[5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0]),((5,1),[3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]),((23,1),[10,7,9,12,7,11,1,6,14,10,6,4,13,4,2,2,0,11,12,9,0,0,10,7,9,12,7,11,1,6,14,10,6,4,13,4,2,2,0,11,12,9,0,0,10,7,9,12,7,11,1,6,14,10,6,4,13,4,2,2,0,11,12,9,0,0,10,7,9,12,7,11,1,6,14,10,6,4,13,4,2,2,0,11,12,9,0]),((89,1),[2,11,5,0,11,5,6,1,15,7,8,10,3,12,9,2,13,13,10,7,0,0,2,11,5,0,11,5,6,1,15,7,8,10,3,12,9,2,13,13,10,7,0,0,2,11,5,0,11,5,6,1,15,7,8,10,3,12,9,2,13,13,10,7,0,0,2,11,5,0,11,5,6,1,15,7,8,10,3,12,9,2,13,13,10,7,0]),((257,1),[15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0]),((353,1),[10,14,11,11,12,9,9,0,15,15,15,5,1,4,4,3,6,6,15,0,0,0,10,14,11,11,12,9,9,0,15,15,15,5,1,4,4,3,6,6,15,0,0,0,10,14,11,11,12,9,9,0,15,15,15,5,1,4,4,3,6,6,15,0,0,0,10,14,11,11,12,9,9,0,15,15,15,5,1,4,4,3,6,6,15,0]),((397,1),[9,11,5,14,1,11,11,0,10,5,10,15,5,11,8,7,6,0,11,0,0,0,9,11,5,14,1,11,11,0,10,5,10,15,5,11,8,7,6,0,11,0,0,0,9,11,5,14,1,11,11,0,10,5,10,15,5,11,8,7,6,0,11,0,0,0,9,11,5,14,1,11,11,0,10,5,10,15,5,11,8,7,6,0,11,0]),((683,1),[5,10,4,15,1,0,7,8,4,11,5,0,15,0,3,12,5,2,13,0,0,0,5,10,4,15,1,0,7,8,4,11,5,0,15,0,3,12,5,2,13,0,0,0,5,10,4,15,1,0,7,8,4,11,5,0,15,0,3,12,5,2,13,0,0,0,5,10,4,15,1,0,7,8,4,11,5,0,15,0,3,12,5,2,13,0]),((2113,1),[1,13,3,0,15,0,7,12,2,13,2,15,0,0,3,12,3,4,15,0,0,0,1,13,3,0,15,0,7,12,2,13,2,15,0,0,3,12,3,4,15,0,0,0,1,13,3,0,15,0,7,12,2,13,2,15,0,0,3,12,3,4,15,0,0,0,1,13,3,0,15,0,7,12,2,13,2,15,0,0,3,12,3,4,15,0]),((65537,1),[15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0,0,0,0,0,15,0,15,0]),((229153,1),[4,4,14,8,4,6,10,6,6,12,8,11,13,11,1,3,10,6,9,6,9,6,5,1,10,14,4,15,15,0,2,10,0,10,11,11,8,2,15,0,0,0,0,0,4,4,14,8,4,6,10,6,6,12,8,11,13,11,1,3,10,6,9,6,9,6,5,1,10,14,4,15,15,0,2,10,0,10,11,11,8,2,15,0]),((5304641,1),[2,15,10,0,8,15,6,7,5,4,6,4,6,6,12,2,10,5,8,5,12,13,0,6,10,2,6,11,1,12,11,15,5,11,9,0,13,14,2,13,2,13,2,12,15,13,8,12,9,13,12,5,13,8,12,8,12,6,6,10,8,7,10,7,6,0,2,6,8,10,12,2,1,0,6,13,13,1,9,12,4,15,0]),((119782433,1),[2,1,11,15,4,8,11,13,2,4,12,13,14,9,4,12,3,12,3,12,3,12,1,10,7,12,15,3,7,15,1,7,6,14,5,2,15,0,0,0,0,0,0,0,2,1,11,15,4,8,11,13,2,4,12,13,14,9,4,12,3,12,3,12,3,12,1,10,7,12,15,3,7,15,1,7,6,14,5,2,15,0]),((2931542417,1),[1,6,0,15,15,15,15,15,15,15,15,14,9,15,0,0,0,0,0,0,0,0,1,6,0,15,15,15,15,15,15,15,15,14,9,15,0,0,0,0,0,0,0,0,1,6,0,15,15,15,15,15,15,15,15,14,9,15,0,0,0,0,0,0,0,0,1,6,0,15,15,15,15,15,15,15,15,14,9,15,0]),((43872038849,1),[1,7,9,6,6,10,8,4,10,7,6,9,10,6,9,6,9,6,9,6,9,6,7,15,0,0,2,12,1,1,14,15,2,12,15,0,0,0,0,0,0,0,0,0,1,7,9,6,6,10,8,4,10,7,6,9,10,6,9,6,9,6,9,6,9,6,7,15,0,0,2,12,1,1,14,15,2,12,15,0]),((275509565477848842604777623828011666349761,1),[4,12,2,14,10,7,7,9,10,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,4,10,6,7,14,15,1,12,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,1),(23,1),(89,1),(257,1),(353,1),(397,1),(683,1),(2113,1),(65537,1),(229153,1),(5304641,1),(119782433,1),(2931542417,1),(43872038849,1),(275509565477848842604777623828011666349761,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 89)
    · exact (by norm_num : Nat.Prime 257)
    · exact (by norm_num : Nat.Prime 353)
    · exact (by norm_num : Nat.Prime 397)
    · exact (by norm_num : Nat.Prime 683)
    · exact (by norm_num : Nat.Prime 2113)
    · exact prime_65537
    · exact prime_229153
    · exact prime_5304641
    · exact prime_119782433
    · exact prime_2931542417
    · exact prime_43872038849
    · exact prime_275509565477848842604777623828011666349761
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 : Nat.Prime 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 := by
  apply hex_certificate (g := 37) [15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0] [((2,4),[7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8]),((3,1),[5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0]),((5,1),[3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]),((149,1),[1,9,13,15,7,4,14,14,14,11,7,11,12,14,4,6,8,11,4,4,13,3,6,14,0,15,9,0,6,12,5,7,11,9,10,8,7,10,1,6,6,15,12,7,6,7,3,0,3,5,5,12,14,1,2,12,12,5,10,15,5,9,7,1,7,15,3,13,15,4,1,3,0,0,1,9,13,15,7,4,14,14,14,11,7,11,12,14,4,6,8,11,4,4,13,3,6,14,0,15,9,0,6,12,5,7,11,9,10,8,7,10,1,6,6,15,12,7,6,7,3,0,3,5,5,12,14,1,2,12,12,5,10,15,5,9,7,1,7,15,3,13,15,4,1,3,0]),((223,1),[1,1,4,9,8,9,13,3,4,11,13,5,9,7,9,9,14,5,10,9,15,8,0,8,1,10,7,8,9,11,0,11,8,12,1,15,1,0,2,3,10,7,10,12,4,3,12,12,6,8,8,8,10,13,6,9,10,14,8,15,9,0,11,6,9,8,11,15,12,7,13,1,0,0,1,1,4,9,8,9,13,3,4,11,13,5,9,7,9,9,14,5,10,9,15,8,0,8,1,10,7,8,9,11,0,11,8,12,1,15,1,0,2,3,10,7,10,12,4,3,12,12,6,8,8,8,10,13,6,9,10,14,8,15,9,0,11,6,9,8,11,15,12,7,13,1,0]),((257,1),[15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0]),((593,1),[6,8,0,3,13,12,2,4,10,11,5,12,5,11,14,13,6,9,4,15,6,8,7,2,6,0,3,14,9,2,5,2,6,14,0,15,1,5,8,15,4,12,13,1,5,9,12,4,13,4,12,13,14,5,10,4,0,5,9,6,3,5,1,2,15,8,3,4,3,5,15,0,0,0,6,8,0,3,13,12,2,4,10,11,5,12,5,11,14,13,6,9,4,15,6,8,7,2,6,0,3,14,9,2,5,2,6,14,0,15,1,5,8,15,4,12,13,1,5,9,12,4,13,4,12,13,14,5,10,4,0,5,9,6,3,5,1,2,15,8,3,4,3,5,15,0]),((1777,1),[2,2,11,5,15,1,7,0,14,15,13,11,4,1,6,5,6,9,7,2,1,6,14,5,12,5,10,5,6,0,3,9,12,2,12,3,12,5,14,15,2,2,13,10,13,2,12,1,7,7,13,10,1,10,5,10,14,5,3,2,2,0,1,14,1,9,12,7,5,15,15,0,0,0,2,2,11,5,15,1,7,0,14,15,13,11,4,1,6,5,6,9,7,2,1,6,14,5,12,5,10,5,6,0,3,9,12,2,12,3,12,5,14,15,2,2,13,10,13,2,12,1,7,7,13,10,1,10,5,10,14,5,3,2,2,0,1,14,1,9,12,7,5,15,15,0]),((80513,1),[12,4,1,15,1,2,15,11,6,10,3,1,4,4,9,3,14,1,5,13,4,0,5,14,2,11,9,11,11,1,5,0,6,1,6,0,1,9,11,1,11,10,3,2,10,4,3,7,9,8,6,6,0,7,12,4,8,1,9,0,13,6,6,2,9,3,12,8,15,1,14,1,14,1,1,13,12,2,12,14,14,6,7,7,11,0,9,13,4,14,0,0,8,4,10,1,8,3,11,6,4,6,3,0,9,1,8,0,8,1,12,8,3,0,2,7,10,15,3,13,10,10,4,9,7,11,13,10,1,13,6,0,5,1,0,11,7,15,4,14,1,8,15,0]),((25781083,1),[9,12,12,11,4,11,4,11,4,6,6,4,15,0,15,0,15,1,1,8,2,3,12,3,12,3,12,2,8,10,2,13,2,13,2,13,3,6,15,9,14,1,14,1,14,1,9,3,7,12,3,12,3,12,3,14,10,15,6,9,6,9,6,9,5,5,13,0,0,0,0,0,0,0,9,12,12,11,4,11,4,11,4,6,6,4,15,0,15,0,15,1,1,8,2,3,12,3,12,3,12,2,8,10,2,13,2,13,2,13,3,6,15,9,14,1,14,1,14,1,9,3,7,12,3,12,3,12,3,14,10,15,6,9,6,9,6,9,5,5,13,0]),((184481113,1),[1,5,14,9,6,14,14,3,12,4,7,3,0,15,0,15,0,15,0,9,9,4,11,3,5,6,1,13,15,2,4,11,4,11,4,11,4,12,10,9,14,2,3,9,8,7,9,2,7,12,3,12,3,12,3,11,14,4,9,6,8,0,10,13,2,10,7,0,0,0,0,0,0,0,1,5,14,9,6,14,14,3,12,4,7,3,0,15,0,15,0,15,0,9,9,4,11,3,5,6,1,13,15,2,4,11,4,11,4,11,4,12,10,9,14,2,3,9,8,7,9,2,7,12,3,12,3,12,3,11,14,4,9,6,8,0,10,13,2,10,7,0]),((231769777,1),[1,1,7,0,14,12,9,4,11,5,4,0,3,12,3,12,3,12,3,7,14,0,0,1,1,7,0,14,14,12,2,13,2,13,2,13,2,14,4,4,3,11,15,6,7,8,8,1,3,0,15,0,15,0,15,0,10,11,2,13,3,14,9,14,1,11,15,0,0,0,0,0,0,0,1,1,7,0,14,12,9,4,11,5,4,0,3,12,3,12,3,12,3,7,14,0,0,1,1,7,0,14,14,12,2,13,2,13,2,13,2,14,4,4,3,11,15,6,7,8,8,1,3,0,15,0,15,0,15,0,10,11,2,13,3,14,9,14,1,11,15,0]),((616318177,1),[6,8,15,0,15,0,15,0,15,4,3,8,7,8,7,8,7,8,9,2,11,4,11,4,11,4,11,5,8,6,9,6,9,6,9,6,9,13,2,5,10,5,10,5,10,5,13,10,1,14,1,14,1,14,1,15,12,1,14,1,14,1,14,1,14,15,0,0,0,0,0,0,0,0,6,8,15,0,15,0,15,0,15,4,3,8,7,8,7,8,7,8,9,2,11,4,11,4,11,4,11,5,8,6,9,6,9,6,9,6,9,13,2,5,10,5,10,5,10,5,13,10,1,14,1,14,1,14,1,15,12,1,14,1,14,1,14,1,14,15,0]),((20988936657440586486151264256610222593863921,1),[15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0]),((6152896135288560374679945371974689688835168151742564408104565373600581564260451457,1),[1,2,9,2,8,15,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,0,11,8,11,8,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,1),(149,1),(223,1),(257,1),(593,1),(1777,1),(80513,1),(25781083,1),(184481113,1),(231769777,1),(616318177,1),(20988936657440586486151264256610222593863921,1),(6152896135288560374679945371974689688835168151742564408104565373600581564260451457,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 149)
    · exact (by norm_num : Nat.Prime 223)
    · exact (by norm_num : Nat.Prime 257)
    · exact (by norm_num : Nat.Prime 593)
    · exact (by norm_num : Nat.Prime 1777)
    · exact prime_80513
    · exact prime_25781083
    · exact prime_184481113
    · exact prime_231769777
    · exact prime_616318177
    · exact prime_20988936657440586486151264256610222593863921
    · exact prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 : Nat.Prime 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 := by
  apply hex_certificate (g := 31) [15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0] [((2,4),[7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8]),((3,1),[5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0]),((5,1),[3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]),((173,1),[1,6,4,8,9,8,8,0,13,3,11,1,10,8,12,7,13,11,1,7,12,3,6,10,10,1,6,1,12,0,7,4,15,13,2,0,10,4,5,7,6,4,11,6,1,9,3,14,3,12,12,1,14,15,12,15,4,1,3,2,6,6,3,0,14,11,5,14,12,10,13,0,11,12,0,4,8,6,11,14,15,10,2,11,0,0,1,6,4,8,9,8,8,0,13,3,11,1,10,8,12,7,13,11,1,7,12,3,6,10,10,1,6,1,12,0,7,4,15,13,2,0,10,4,5,7,6,4,11,6,1,9,3,14,3,12,12,1,14,15,12,15,4,1,3,2,6,6,3,0,14,11,5,14,12,10,13,0,11,12,0,4,8,6,11,14,15,10,2,11,0]),((257,1),[15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0]),((431,1),[8,15,1,12,7,9,11,10,7,8,8,10,5,12,0,7,10,15,12,7,8,9,12,3,15,9,6,14,7,1,6,9,11,0,15,7,10,6,4,6,10,5,10,14,9,7,6,13,4,1,4,13,2,14,4,11,6,6,2,0,10,2,1,14,4,1,14,5,3,12,8,12,11,12,4,0,11,5,2,0,0,10,1,0,0,0,8,15,1,12,7,9,11,10,7,8,8,10,5,12,0,7,10,15,12,7,8,9,12,3,15,9,6,14,7,1,6,9,11,0,15,7,10,6,4,6,10,5,10,14,9,7,6,13,4,1,4,13,2,14,4,11,6,6,2,0,10,2,1,14,4,1,14,5,3,12,8,12,11,12,4,0,11,5,2,0,0,10,1,0]),((4129,1),[14,15,0,3,15,8,11,15,14,5,2,8,4,13,13,0,7,3,0,3,11,9,4,2,13,7,1,5,5,4,15,1,11,14,5,8,5,10,11,5,13,9,13,15,9,3,13,0,1,3,12,8,2,4,2,6,6,1,12,7,4,5,15,0,11,0,8,4,13,14,14,5,3,8,2,13,1,3,15,7,12,1,15,0,15,0,0,1,14,12,15,8,3,1,0,11,12,8,10,3,2,0,7,13,14,13,3,7,10,14,1,9,13,11,9,11,15,15,3,2,9,8,9,6,3,11,1,7,1,1,5,13,2,0,13,13,2,8,12,12,12,10,8,15,2,9,10,11,0,0,4,0,6,12,1,2,0,11,11,8,12,3,13,12,15,9,2,15,0]),((9719,1),[6,5,8,10,15,8,14,3,12,3,13,0,7,5,2,2,14,0,3,12,3,13,13,2,6,8,1,15,12,11,4,11,7,14,1,0,12,7,11,13,2,13,3,3,8,5,13,12,11,11,6,9,6,10,3,4,7,15,5,11,3,0,15,1,0,10,5,3,10,15,2,9,14,1,14,5,0,14,3,9,10,9,0,0,0,0,6,5,8,10,15,8,14,3,12,3,13,0,7,5,2,2,14,0,3,12,3,13,13,2,6,8,1,15,12,11,4,11,7,14,1,0,12,7,11,13,2,13,3,3,8,5,13,12,11,11,6,9,6,10,3,4,7,15,5,11,3,0,15,1,0,10,5,3,10,15,2,9,14,1,14,5,0,14,3,9,10,9,0]),((101653,1),[9,11,5,5,14,4,3,4,5,15,13,10,0,1,5,3,11,8,7,8,7,6,0,11,2,0,14,7,10,6,15,9,1,0,7,3,2,9,9,6,9,6,10,0,4,11,15,4,13,9,13,12,9,4,3,6,10,11,13,2,1,14,1,13,15,7,4,8,10,5,1,1,0,6,2,7,9,13,12,9,3,0,0,0,0,0,9,11,5,5,14,4,3,4,5,15,13,10,0,1,5,3,11,8,7,8,7,6,0,11,2,0,14,7,10,6,15,9,1,0,7,3,2,9,9,6,9,6,10,0,4,11,15,4,13,9,13,12,9,4,3,6,10,11,13,2,1,14,1,13,15,7,4,8,10,5,1,1,0,6,2,7,9,13,12,9,3,0]),((500177,1),[1,15,9,1,12,8,8,10,15,9,3,15,3,13,8,4,7,12,3,12,3,11,11,13,15,5,1,10,1,0,5,7,3,15,4,6,2,10,4,11,4,11,4,13,4,4,6,7,13,3,15,10,13,15,3,15,2,3,9,3,0,15,0,15,0,7,2,10,9,12,14,12,5,0,11,15,3,15,10,13,15,0,0,0,0,0,1,15,9,1,12,8,8,10,15,9,3,15,3,13,8,4,7,12,3,12,3,11,11,13,15,5,1,10,1,0,5,7,3,15,4,6,2,10,4,11,4,11,4,13,4,4,6,7,13,3,15,10,13,15,3,15,2,3,9,3,0,15,0,15,0,7,2,10,9,12,14,12,5,0,11,15,3,15,10,13,15,0]),((2099863,1),[7,8,5,0,10,7,8,7,8,7,9,6,9,1,9,12,7,8,7,8,7,10,5,9,11,11,1,6,9,6,9,6,13,2,11,14,14,10,5,10,5,10,6,1,13,15,6,4,13,2,13,2,13,3,12,3,7,4,2,1,14,1,14,1,15,15,15,6,0,11,12,3,12,3,12,7,8,6,4,9,0,0,0,0,0,0,7,8,5,0,10,7,8,7,8,7,9,6,9,1,9,12,7,8,7,8,7,10,5,9,11,11,1,6,9,6,9,6,13,2,11,14,14,10,5,10,5,10,6,1,13,15,6,4,13,2,13,2,13,3,12,3,7,4,2,1,14,1,14,1,15,15,15,6,0,11,12,3,12,3,12,7,8,6,4,9,0]),((3855260977,1),[1,0,12,6,11,13,15,9,5,12,8,1,6,12,15,7,0,13,15,14,7,12,8,3,15,10,3,13,4,11,15,9,15,12,0,15,15,15,15,15,15,15,15,14,15,3,9,4,2,0,6,10,3,7,14,9,3,0,8,15,2,0,1,8,3,7,12,0,5,12,2,11,4,0,6,0,3,15,0,0,0,0,0,0,0,0,1,0,12,6,11,13,15,9,5,12,8,1,6,12,15,7,0,13,15,14,7,12,8,3,15,10,3,13,4,11,15,9,15,12,0,15,15,15,15,15,15,15,15,14,15,3,9,4,2,0,6,10,3,7,14,9,3,0,8,15,2,0,1,8,3,7,12,0,5,12,2,11,4,0,6,0,3,15,0]),((1759217765581,1),[9,6,9,6,9,11,4,11,4,11,5,14,1,14,1,14,1,14,1,14,1,11,12,3,12,3,11,0,15,0,15,0,10,5,10,5,10,5,10,5,10,5,10,15,0,15,0,15,5,10,5,10,5,11,8,7,8,7,8,7,8,7,8,7,6,1,14,1,14,0,11,4,11,4,11,0,0,0,0,0,0,0,0,0,0,0,9,6,9,6,9,11,4,11,4,11,5,14,1,14,1,14,1,14,1,14,1,11,12,3,12,3,11,0,15,0,15,0,10,5,10,5,10,5,10,5,10,5,10,15,0,15,0,15,5,10,5,10,5,11,8,7,8,7,8,7,8,7,8,7,6,1,14,1,14,0,11,4,11,4,11,0]),((2932031007403,1),[5,10,5,10,5,10,5,10,5,10,4,15,0,15,0,15,0,15,0,15,1,0,7,8,7,8,7,8,7,8,7,8,4,11,4,11,4,11,4,11,4,11,5,0,15,0,15,0,15,0,15,0,15,0,3,12,3,12,3,12,3,12,3,12,5,2,13,2,13,2,13,2,13,2,13,0,0,0,0,0,0,0,0,0,0,0,5,10,5,10,5,10,5,10,5,10,4,15,0,15,0,15,0,15,0,15,1,0,7,8,7,8,7,8,7,8,7,8,4,11,4,11,4,11,4,11,4,11,5,0,15,0,15,0,15,0,15,0,15,0,3,12,3,12,3,12,3,12,3,12,5,2,13,2,13,2,13,2,13,2,13,0]),((64082150767423457,1),[1,0,14,14,13,8,9,12,6,13,7,12,6,6,13,1,7,15,14,9,1,7,11,9,6,14,3,1,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,14,15,1,1,2,7,6,3,9,2,8,3,9,9,2,14,8,0,1,6,14,8,4,6,9,1,12,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,14,14,13,8,9,12,6,13,7,12,6,6,13,1,7,15,14,9,1,7,11,9,6,14,3,1,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,14,15,1,1,2,7,6,3,9,2,8,3,9,9,2,14,8,0,1,6,14,8,4,6,9,1,12,14,15,0]),((1425343275103126327372769,1),[12,12,5,11,9,8,7,9,0,1,11,8,13,1,7,9,15,11,6,7,1,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,3,3,10,4,6,7,8,6,15,14,4,7,2,14,8,6,0,4,9,8,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,12,5,11,9,8,7,9,0,1,11,8,13,1,7,9,15,11,6,7,1,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,3,3,10,4,6,7,8,6,15,14,4,7,2,14,8,6,0,4,9,8,14,15,0]),((33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689,1),[15,3,13,4,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,2,12,15,14,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,1),(173,1),(257,1),(431,1),(4129,1),(9719,1),(101653,1),(500177,1),(2099863,1),(3855260977,1),(1759217765581,1),(2932031007403,1),(64082150767423457,1),(1425343275103126327372769,1),(33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 173)
    · exact (by norm_num : Nat.Prime 257)
    · exact (by norm_num : Nat.Prime 431)
    · exact (by norm_num : Nat.Prime 4129)
    · exact (by norm_num : Nat.Prime 9719)
    · exact prime_101653
    · exact prime_500177
    · exact prime_2099863
    · exact prime_3855260977
    · exact prime_1759217765581
    · exact prime_2932031007403
    · exact prime_64082150767423457
    · exact prime_1425343275103126327372769
    · exact prime_33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689
  · decide +kernel
  · decide +kernel



set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17183 : Nat.Prime 17183 := by
  apply hex_certificate (g := 5) [4,3,1,14] [((2,1),[2,1,8,15]),((11,2),[6,1,10]),((71,1),[15,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(11,2),(71,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 71)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17443 : Nat.Prime 17443 := by
  apply hex_certificate (g := 2) [4,4,2,2] [((2,1),[2,2,1,1]),((3,3),[1,6,11,6]),((17,1),[4,0,2]),((19,1),[3,9,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,3),(17,1),(19,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 19)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17449 : Nat.Prime 17449 := by
  apply hex_certificate (g := 14) [4,4,2,8] [((2,3),[2,2,1,4]),((3,1),[1,6,11,8]),((727,1),[1,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(727,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 727)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22133 : Nat.Prime 22133 := by
  apply hex_certificate (g := 2) [5,6,7,4] [((2,2),[2,11,3,10]),((11,1),[7,13,12]),((503,1),[2,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(11,1),(503,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 503)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_23633 : Nat.Prime 23633 := by
  apply hex_certificate (g := 5) [5,12,5,0] [((2,4),[2,14,2,8]),((7,1),[13,3,0]),((211,1),[7,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(7,1),(211,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 211)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_23827 : Nat.Prime 23827 := by
  apply hex_certificate (g := 2) [5,13,1,2] [((2,1),[2,14,8,9]),((3,1),[1,15,0,6]),((11,1),[8,7,6]),((19,2),[4,14,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(11,1),(19,2)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 19)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_23833 : Nat.Prime 23833 := by
  apply hex_certificate (g := 5) [5,13,1,8] [((2,3),[2,14,8,12]),((3,2),[1,15,0,8]),((331,1),[4,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,2),(331,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 331)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_24943 : Nat.Prime 24943 := by
  apply hex_certificate (g := 5) [6,1,6,14] [((2,1),[3,0,11,7]),((3,1),[2,0,7,10]),((4157,1),[6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(4157,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 4157)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_26317 : Nat.Prime 26317 := by
  apply hex_certificate (g := 6) [6,6,12,12] [((2,2),[3,3,6,6]),((3,2),[2,2,4,4]),((17,1),[6,0,12]),((43,1),[2,6,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,2),(17,1),(43,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 43)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_27031 : Nat.Prime 27031 := by
  apply hex_certificate (g := 6) [6,9,9,6] [((2,1),[3,4,12,11]),((3,1),[2,3,3,2]),((5,1),[1,5,1,14]),((17,1),[6,3,6]),((53,1),[1,15,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(17,1),(53,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 53)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_28001 : Nat.Prime 28001 := by
  apply hex_certificate (g := 3) [6,13,6,0] [((2,5),[3,6,11,0]),((5,3),[1,5,14,0]),((7,1),[15,10,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(5,3),(7,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_31643 : Nat.Prime 31643 := by
  apply hex_certificate (g := 2) [7,11,9,10] [((2,1),[3,13,12,13]),((13,1),[9,8,2]),((1217,1),[1,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(13,1),(1217,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 1217)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_33053 : Nat.Prime 33053 := by
  apply hex_certificate (g := 2) [8,1,1,12] [((2,2),[4,0,8,14]),((8263,1),[4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(8263,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 8263)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_34367 : Nat.Prime 34367 := by
  apply hex_certificate (g := 5) [8,6,3,14] [((2,1),[4,3,1,15]),((17183,1),[2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(17183,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_17183
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_43441 : Nat.Prime 43441 := by
  apply hex_certificate (g := 11) [10,9,11,0] [((2,4),[5,4,13,8]),((3,1),[3,8,9,0]),((5,1),[2,1,15,0]),((181,1),[15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,1),(181,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 181)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_43691 : Nat.Prime 43691 := by
  apply hex_certificate (g := 6) [10,10,10,10] [((2,1),[5,5,5,5]),((5,1),[2,2,2,2]),((17,1),[10,0,10]),((257,1),[10,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,1),(17,1),(257,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 257)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_44267 : Nat.Prime 44267 := by
  apply hex_certificate (g := 2) [10,12,14,10] [((2,1),[5,6,7,5]),((22133,1),[2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(22133,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_22133
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_46307 : Nat.Prime 46307 := by
  apply hex_certificate (g := 2) [11,4,14,2] [((2,1),[5,10,7,1]),((13,2),[13,14,10]),((137,1),[1,5,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(13,2),(137,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 137)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_47777 : Nat.Prime 47777 := by
  apply hex_certificate (g := 3) [11,10,10,0] [((2,5),[5,13,5,0]),((1493,1),[2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(1493,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 1493)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_48341 : Nat.Prime 48341 := by
  apply hex_certificate (g := 3) [11,12,13,4] [((2,2),[5,14,6,10]),((5,1),[2,5,12,4]),((2417,1),[1,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(5,1),(2417,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 2417)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_60889 : Nat.Prime 60889 := by
  apply hex_certificate (g := 21) [14,13,13,8] [((2,3),[7,6,14,12]),((3,1),[4,15,4,8]),((43,1),[5,8,8]),((59,1),[4,0,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(43,1),(59,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 59)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_61681 : Nat.Prime 61681 := by
  apply hex_certificate (g := 29) [15,0,15,0] [((2,4),[7,8,7,8]),((3,1),[5,0,5,0]),((5,1),[3,0,3,0]),((257,1),[15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,1),(257,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 257)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_72251 : Nat.Prime 72251 := by
  apply hex_certificate (g := 7) [1,1,10,3,10] [((2,1),[8,13,1,13]),((5,3),[3,8,7,2]),((17,2),[1,0,9,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,3),(17,2)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_76511 : Nat.Prime 76511 := by
  apply hex_certificate (g := 7) [1,2,10,13,14] [((2,1),[9,5,6,15]),((5,1),[3,11,12,6]),((7,1),[2,10,11,2]),((1093,1),[4,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,1),(7,1),(1093,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 1093)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_77359 : Nat.Prime 77359 := by
  apply hex_certificate (g := 3) [1,2,14,2,14] [((2,1),[9,7,1,7]),((3,1),[6,4,11,10]),((12893,1),[6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(12893,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 12893)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_87931 : Nat.Prime 87931 := by
  apply hex_certificate (g := 10) [1,5,7,7,10] [((2,1),[10,11,11,13]),((3,2),[7,2,7,14]),((5,1),[4,4,11,2]),((977,1),[5,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(5,1),(977,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 977)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_96001 : Nat.Prime 96001 := by
  apply hex_certificate (g := 7) [1,7,7,0,0] [((2,8),[11,11,8,0]),((3,1),[7,13,0,0]),((5,3),[4,11,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,8),(3,1),(5,3)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_98213 : Nat.Prime 98213 := by
  apply hex_certificate (g := 2) [1,7,15,10,4] [((2,2),[11,15,13,2]),((43,1),[8,14,12]),((571,1),[10,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(43,1),(571,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 571)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_100799 : Nat.Prime 100799 := by
  apply hex_certificate (g := 17) [1,8,9,11,14] [((2,1),[12,4,13,15]),((101,1),[3,14,6]),((499,1),[12,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(101,1),(499,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 101)
    · exact (by norm_num : Nat.Prime 499)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_115903 : Nat.Prime 115903 := by
  apply hex_certificate (g := 3) [1,12,4,11,14] [((2,1),[14,2,5,15]),((3,2),[9,6,14,10]),((47,1),[9,10,2]),((137,1),[3,4,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(47,1),(137,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 47)
    · exact (by norm_num : Nat.Prime 137)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_117709 : Nat.Prime 117709 := by
  apply hex_certificate (g := 2) [1,12,11,12,12] [((2,2),[14,5,14,6]),((3,1),[9,9,4,4]),((17,1),[1,11,0,12]),((577,1),[12,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(17,1),(577,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 577)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_121369 : Nat.Prime 121369 := by
  apply hex_certificate (g := 7) [1,13,10,1,8] [((2,3),[14,13,0,12]),((3,1),[9,14,0,8]),((13,1),[2,4,7,8]),((389,1),[1,3,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(13,1),(389,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 389)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_123931 : Nat.Prime 123931 := by
  apply hex_certificate (g := 3) [1,14,4,1,10] [((2,1),[15,2,0,13]),((3,6),[10,1,5,14]),((5,1),[6,0,13,2]),((17,1),[1,12,7,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,6),(5,1),(17,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_131071 : Nat.Prime 131071 := by
  apply hex_certificate (g := 3) [1,15,15,15,14] [((2,1),[15,15,15,15]),((3,1),[10,10,10,10]),((5,1),[6,6,6,6]),((17,1),[1,14,1,14]),((257,1),[1,15,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(17,1),(257,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 257)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_137737 : Nat.Prime 137737 := by
  apply hex_certificate (g := 5) [2,1,10,0,8] [((2,3),[1,0,13,0,4]),((3,2),[11,3,5,8]),((1913,1),[4,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,2),(1913,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 1913)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_150769 : Nat.Prime 150769 := by
  apply hex_certificate (g := 13) [2,4,12,15,0] [((2,4),[1,2,6,7,8]),((3,3),[12,4,5,0]),((349,1),[1,11,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,3),(349,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 349)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_155569 : Nat.Prime 155569 := by
  apply hex_certificate (g := 13) [2,5,15,11,0] [((2,4),[1,2,15,13,8]),((3,1),[12,10,9,0]),((7,1),[5,6,13,0]),((463,1),[1,5,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(7,1),(463,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 463)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_170353 : Nat.Prime 170353 := by
  apply hex_certificate (g := 5) [2,9,9,7,0] [((2,4),[1,4,12,11,8]),((3,2),[13,13,13,0]),((7,1),[5,15,1,0]),((13,2),[3,3,3,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,2),(7,1),(13,2)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_176417 : Nat.Prime 176417 := by
  apply hex_certificate (g := 3) [2,11,1,2,0] [((2,5),[1,5,8,9,0]),((37,1),[1,2,10,0]),((149,1),[4,10,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(37,1),(149,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 149)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_180361 : Nat.Prime 180361 := by
  apply hex_certificate (g := 21) [2,12,0,8,8] [((2,3),[1,6,0,4,4]),((3,3),[14,10,13,8]),((5,1),[8,12,14,8]),((167,1),[4,3,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,3),(5,1),(167,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 167)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_184711 : Nat.Prime 184711 := by
  apply hex_certificate (g := 3) [2,13,1,8,6] [((2,1),[1,6,8,12,3]),((3,1),[15,0,8,2]),((5,1),[9,0,4,14]),((47,1),[15,5,10]),((131,1),[5,8,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(47,1),(131,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 47)
    · exact (by norm_num : Nat.Prime 131)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_187507 : Nat.Prime 187507 := by
  apply hex_certificate (g := 3) [2,13,12,7,2] [((2,1),[1,6,14,3,9]),((3,2),[15,4,2,6]),((11,1),[4,2,9,6]),((947,1),[12,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(11,1),(947,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 947)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_216173 : Nat.Prime 216173 := by
  apply hex_certificate (g := 2) [3,4,12,6,12] [((2,2),[1,10,6,3,6]),((11,1),[4,12,12,4]),((17,3),[3,1,10,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(11,1),(17,3)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 17)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_243367 : Nat.Prime 243367 := by
  apply hex_certificate (g := 3) [3,11,6,10,6] [((2,1),[1,13,11,5,3]),((3,1),[1,3,12,14,2]),((47,1),[1,4,3,10]),((863,1),[1,1,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(47,1),(863,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 47)
    · exact (by norm_num : Nat.Prime 863)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_268501 : Nat.Prime 268501 := by
  apply hex_certificate (g := 6) [4,1,8,13,4] [((2,2),[2,0,12,6,10]),((3,1),[1,5,13,9,12]),((5,3),[13,1,12,4]),((179,1),[5,13,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(5,3),(179,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 179)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_340801 : Nat.Prime 340801 := by
  apply hex_certificate (g := 11) [5,3,3,4,0] [((2,6),[2,9,9,10,0]),((3,1),[1,11,11,12,0]),((5,2),[1,0,10,4,0]),((71,1),[1,2,12,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(3,1),(5,2),(71,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 71)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_348937 : Nat.Prime 348937 := by
  apply hex_certificate (g := 5) [5,5,3,0,8] [((2,3),[2,10,9,8,4]),((3,1),[1,12,6,5,8]),((7,1),[12,2,11,8]),((31,1),[2,11,15,8]),((67,1),[1,4,5,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,1),(7,1),(31,1),(67,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 67)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_354689 : Nat.Prime 354689 := by
  apply hex_certificate (g := 3) [5,6,9,8,0] [((2,7),[2,11,4,12,0]),((17,1),[5,1,8,0]),((163,1),[8,8,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,7),(17,1),(163,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 163)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_371851 : Nat.Prime 371851 := by
  apply hex_certificate (g := 7) [5,10,12,8,10] [((2,1),[2,13,6,4,5]),((3,1),[1,14,4,2,14]),((5,2),[1,2,2,8,2]),((37,1),[2,7,4,2]),((67,1),[1,5,10,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,2),(37,1),(67,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 67)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_406247 : Nat.Prime 406247 := by
  apply hex_certificate (g := 5) [6,3,2,14,6] [((2,1),[3,1,9,7,3]),((229,1),[6,14,14]),((887,1),[1,12,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(229,1),(887,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 229)
    · exact (by norm_num : Nat.Prime 887)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_419527 : Nat.Prime 419527 := by
  apply hex_certificate (g := 5) [6,6,6,12,6] [((2,1),[3,3,3,6,3]),((3,3),[2,2,2,4,2]),((17,1),[6,0,6,6]),((457,1),[3,9,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,3),(17,1),(457,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 457)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_433507 : Nat.Prime 433507 := by
  apply hex_certificate (g := 2) [6,9,13,6,2] [((2,1),[3,4,14,11,1]),((3,1),[2,3,4,7,6]),((72251,1),[6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(72251,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_72251
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_470837 : Nat.Prime 470837 := by
  apply hex_certificate (g := 2) [7,2,15,3,4] [((2,2),[3,9,7,9,10]),((117709,1),[4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(117709,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_117709
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_504337 : Nat.Prime 504337 := by
  apply hex_certificate (g := 5) [7,11,2,1,0] [((2,4),[3,13,9,0,8]),((3,1),[2,9,0,11,0]),((7,1),[1,1,9,7,0]),((19,1),[6,7,11,0]),((79,1),[1,8,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(7,1),(19,1),(79,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 79)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_591181 : Nat.Prime 591181 := by
  apply hex_certificate (g := 2) [9,0,5,4,12] [((2,2),[4,8,2,10,6]),((3,1),[3,0,1,12,4]),((5,1),[1,12,13,13,12]),((59,1),[2,7,2,4]),((167,1),[13,13,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(5,1),(59,1),(167,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 59)
    · exact (by norm_num : Nat.Prime 167)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_622277 : Nat.Prime 622277 := by
  apply hex_certificate (g := 2) [9,7,14,12,4] [((2,2),[4,11,15,6,2]),((155569,1),[4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(155569,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_155569
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_644801 : Nat.Prime 644801 := by
  apply hex_certificate (g := 3) [9,13,6,12,0] [((2,6),[4,14,11,6,0]),((5,2),[1,15,7,12,0]),((13,1),[12,1,12,0]),((31,1),[5,1,4,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(5,2),(13,1),(31,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 31)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_842887 : Nat.Prime 842887 := by
  apply hex_certificate (g := 3) [12,13,12,8,6] [((2,1),[6,6,14,4,3]),((3,4),[4,4,9,8,2]),((11,2),[1,2,11,5,2]),((43,1),[4,12,9,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,4),(11,2),(43,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 43)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_994769 : Nat.Prime 994769 := by
  apply hex_certificate (g := 3) [15,2,13,13,0] [((2,4),[7,9,6,14,8]),((79,1),[3,1,3,0]),((787,1),[4,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(79,1),(787,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 79)
    · exact (by norm_num : Nat.Prime 787)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1028149 : Nat.Prime 1028149 := by
  apply hex_certificate (g := 2) [15,11,0,3,4] [((2,2),[7,13,8,1,10]),((3,1),[5,3,10,11,12]),((11,1),[1,6,13,1,12]),((7789,1),[8,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(11,1),(7789,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 7789)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1074001 : Nat.Prime 1074001 := by
  apply hex_certificate (g := 7) [1,0,6,3,5,0] [((2,4),[8,3,1,10,8]),((3,1),[5,7,6,7,0]),((5,3),[3,4,7,1,0]),((179,1),[1,7,7,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,3),(179,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 179)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1177637 : Nat.Prime 1177637 := by
  apply hex_certificate (g := 2) [1,1,15,8,2,4] [((2,2),[8,15,12,1,2]),((37,1),[7,12,5,4]),((73,1),[3,15,0,4]),((109,1),[2,10,3,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(37,1),(73,1),(109,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 73)
    · exact (by norm_num : Nat.Prime 109)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1205951 : Nat.Prime 1205951 := by
  apply hex_certificate (g := 13) [1,2,6,6,11,14] [((2,1),[9,3,3,5,15]),((5,2),[3,10,14,2,6]),((89,1),[3,4,14,14]),((271,1),[1,1,6,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,2),(89,1),(271,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 89)
    · exact (by norm_num : Nat.Prime 271)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1603673 : Nat.Prime 1603673 := by
  apply hex_certificate (g := 5) [1,8,7,8,5,8] [((2,3),[12,3,12,2,12]),((7,2),[3,7,14,14,8]),((4091,1),[1,8,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(7,2),(4091,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 4091)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1790539 : Nat.Prime 1790539 := by
  apply hex_certificate (g := 7) [1,11,5,2,4,10] [((2,1),[13,10,9,2,5]),((3,1),[9,1,11,6,14]),((107,1),[4,1,5,14]),((2789,1),[2,8,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(107,1),(2789,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 107)
    · exact (by norm_num : Nat.Prime 2789)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1923169 : Nat.Prime 1923169 := by
  apply hex_certificate (g := 7) [1,13,5,8,6,0] [((2,5),[14,10,12,3,0]),((3,1),[9,12,8,2,0]),((13,1),[2,4,1,14,0]),((23,1),[1,4,6,10,0]),((67,1),[7,0,2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,1),(13,1),(23,1),(67,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 67)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1934483 : Nat.Prime 1934483 := by
  apply hex_certificate (g := 2) [1,13,8,4,9,2] [((2,1),[14,12,2,4,9]),((11,1),[2,10,14,15,6]),((87931,1),[1,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(11,1),(87931,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact prime_87931
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2020001 : Nat.Prime 2020001 := by
  apply hex_certificate (g := 3) [1,14,13,2,10,0] [((2,5),[15,6,9,5,0]),((5,4),[6,2,10,2,0]),((101,1),[4,14,2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(5,4),(101,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 101)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2582029 : Nat.Prime 2582029 := by
  apply hex_certificate (g := 6) [2,7,6,6,0,12] [((2,2),[1,3,11,3,0,6]),((3,2),[13,2,2,0,4]),((17,1),[2,5,1,4,12]),((4219,1),[2,6,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,2),(17,1),(4219,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 4219)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2787601 : Nat.Prime 2787601 := by
  apply hex_certificate (g := 7) [2,10,8,9,1,0] [((2,4),[1,5,4,4,8,8]),((3,1),[14,2,13,11,0]),((5,2),[8,8,1,13,0]),((23,1),[1,13,9,7,0]),((101,1),[6,11,13,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,2),(23,1),(101,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 101)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3411721 : Nat.Prime 3411721 := by
  apply hex_certificate (g := 21) [3,4,0,15,0,8] [((2,3),[1,10,0,7,8,4]),((3,8),[1,1,5,10,5,8]),((5,1),[10,6,9,6,8]),((13,1),[4,0,1,2,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,8),(5,1),(13,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 13)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3775501 : Nat.Prime 3775501 := by
  apply hex_certificate (g := 10) [3,9,9,12,0,12] [((2,2),[1,12,12,14,0,6]),((3,2),[1,3,3,4,0,4]),((5,3),[11,8,5,9,12]),((839,1),[1,1,9,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,2),(5,3),(839,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 839)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4260133 : Nat.Prime 4260133 := by
  apply hex_certificate (g := 5) [4,1,0,1,2,4] [((2,2),[2,0,8,0,9,2]),((3,2),[1,5,10,11,0,12]),((17,1),[3,13,2,14,4]),((6961,1),[2,6,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,2),(17,1),(6961,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 6961)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4988699 : Nat.Prime 4988699 := by
  apply hex_certificate (g := 2) [4,12,1,15,1,10] [((2,1),[2,6,0,15,8,13]),((11,1),[6,14,11,8,14]),((13,1),[5,13,11,0,2]),((17443,1),[1,1,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(11,1),(13,1),(17443,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 13)
    · exact prime_17443
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6700417 : Nat.Prime 6700417 := by
  apply hex_certificate (g := 5) [6,6,3,13,8,0] [((2,7),[3,3,1,14,12,0]),((3,1),[2,2,1,4,8,0]),((17449,1),[1,8,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,7),(3,1),(17449,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_17449
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8475067 : Nat.Prime 8475067 := by
  apply hex_certificate (g := 2) [8,1,5,1,11,10] [((2,1),[4,0,10,8,13,13]),((3,2),[2,11,1,11,3,14]),((470837,1),[1,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(470837,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_470837
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8583937 : Nat.Prime 8583937 := by
  apply hex_certificate (g := 7) [8,2,15,11,0,0] [((2,8),[4,1,7,13,8,0]),((3,1),[2,11,10,9,0,0]),((11177,1),[3,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,8),(3,1),(11177,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11177)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_11249177 : Nat.Prime 11249177 := by
  apply hex_certificate (g := 3) [10,11,10,6,1,8] [((2,3),[5,5,13,3,0,12]),((59,1),[2,14,8,12,8]),((23833,1),[1,13,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(59,1),(23833,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 59)
    · exact prime_23833
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12729539 : Nat.Prime 12729539 := by
  apply hex_certificate (g := 2) [12,2,3,12,12,2] [((2,1),[6,1,1,14,6,1]),((661,1),[4,11,3,10]),((9629,1),[5,2,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(661,1),(9629,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 661)
    · exact (by norm_num : Nat.Prime 9629)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12896021 : Nat.Prime 12896021 := by
  apply hex_certificate (g := 2) [12,4,12,7,1,4] [((2,2),[6,2,6,3,8,10]),((5,1),[2,7,5,11,0,4]),((644801,1),[1,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(5,1),(644801,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact prime_644801
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_14267419 : Nat.Prime 14267419 := by
  apply hex_certificate (g := 2) [13,9,11,4,1,10] [((2,1),[6,12,13,10,0,13]),((3,1),[4,8,9,1,5,14]),((11,1),[1,3,12,10,8,14]),((216173,1),[4,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(11,1),(216173,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact prime_216173
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_14928377 : Nat.Prime 14928377 := by
  apply hex_certificate (g := 3) [14,3,12,9,15,8] [((2,3),[7,1,14,4,15,12]),((19,1),[11,15,13,2,8]),((98213,1),[9,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(19,1),(98213,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 19)
    · exact prime_98213
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_19192897 : Nat.Prime 19192897 := by
  apply hex_certificate (g := 15) [1,2,4,13,12,4,0] [((2,6),[9,2,6,14,2,0]),((3,3),[6,1,9,14,12,0]),((29,1),[10,1,9,4,0]),((383,1),[12,3,12,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(3,3),(29,1),(383,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 29)
    · exact (by norm_num : Nat.Prime 383)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22253377 : Nat.Prime 22253377 := by
  apply hex_certificate (g := 5) [1,5,3,8,15,4,0] [((2,6),[10,9,12,7,10,0]),((3,1),[7,1,2,15,12,0]),((115903,1),[12,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(3,1),(115903,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_115903
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22366891 : Nat.Prime 22366891 := by
  apply hex_certificate (g := 3) [1,5,5,4,10,10,10] [((2,1),[10,10,10,5,5,5]),((3,2),[7,1,12,3,8,14]),((5,1),[4,4,4,2,2,2]),((7,1),[3,0,12,1,8,6]),((13,1),[1,10,4,0,13,2]),((2731,1),[1,15,15,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(5,1),(7,1),(13,1),(2731,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 2731)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22624001 : Nat.Prime 22624001 := by
  apply hex_certificate (g := 3) [1,5,9,3,7,0,0] [((2,8),[10,12,9,11,8,0]),((5,3),[4,5,0,11,0,0]),((7,1),[3,1,5,1,0,0]),((101,1),[3,6,11,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,8),(5,3),(7,1),(101,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 101)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22851329 : Nat.Prime 22851329 := by
  apply hex_certificate (g := 3) [1,5,12,10,15,0,0] [((2,8),[10,14,5,7,8,0]),((23,1),[15,2,9,0,0]),((3881,1),[1,7,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,8),(23,1),(3881,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 3881)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_34156781 : Nat.Prime 34156781 := by
  apply hex_certificate (g := 3) [2,0,9,3,0,14,12] [((2,2),[1,0,4,9,8,7,6]),((5,1),[6,8,3,12,15,12]),((7,1),[4,10,7,4,11,4]),((29,1),[1,1,15,8,13,12]),((47,1),[11,1,6,13,4]),((179,1),[2,14,9,6,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(5,1),(7,1),(29,1),(47,1),(179,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 29)
    · exact (by norm_num : Nat.Prime 47)
    · exact (by norm_num : Nat.Prime 179)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_36558773 : Nat.Prime 36558773 := by
  apply hex_certificate (g := 2) [2,2,13,13,7,11,4] [((2,2),[1,1,6,14,11,13,10]),((17,1),[2,0,13,0,7,4]),((43,1),[12,15,9,1,12]),((12503,1),[11,6,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(17,1),(43,1),(12503,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 43)
    · exact (by norm_num : Nat.Prime 12503)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_40932193 : Nat.Prime 40932193 := by
  apply hex_certificate (g := 5) [2,7,0,9,3,6,0] [((2,5),[1,3,8,4,9,11,0]),((3,1),[13,0,3,1,2,0]),((7,1),[5,9,3,9,10,0]),((17,1),[2,4,11,13,6,0]),((3583,1),[2,12,10,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,1),(7,1),(17,1),(3583,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 3583)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_46239731 : Nat.Prime 46239731 := by
  apply hex_certificate (g := 6) [2,12,1,8,15,15,2] [((2,1),[1,6,0,12,7,15,9]),((5,1),[8,13,1,12,12,10]),((19,1),[2,5,2,2,8,6]),((243367,1),[11,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,1),(19,1),(243367,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 19)
    · exact prime_243367
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_62770849 : Nat.Prime 62770849 := by
  apply hex_certificate (g := 13) [3,11,13,12,14,10,0] [((2,5),[1,13,14,14,7,5,0]),((3,1),[1,3,15,4,4,14,0]),((7,1),[8,8,13,4,6,0]),((29,1),[2,1,0,7,2,0]),((3221,1),[4,12,2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,1),(7,1),(29,1),(3221,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 29)
    · exact (by norm_num : Nat.Prime 3221)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_70247461 : Nat.Prime 70247461 := by
  apply hex_certificate (g := 2) [4,2,15,14,4,2,4] [((2,2),[2,1,7,15,2,1,2]),((3,1),[1,6,5,4,12,0,12]),((5,1),[13,6,6,0,13,4]),((37,1),[1,12,15,8,5,4]),((31643,1),[8,10,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(5,1),(37,1),(31643,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 37)
    · exact prime_31643
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_72778369 : Nat.Prime 72778369 := by
  apply hex_certificate (g := 7) [4,5,6,8,2,8,0] [((2,7),[2,2,11,4,1,4,0]),((3,1),[1,7,2,2,11,8,0]),((13,1),[5,5,6,12,8,0]),((61,1),[1,2,3,4,8,0]),((239,1),[4,10,5,8,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,7),(3,1),(13,1),(61,1),(239,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 61)
    · exact (by norm_num : Nat.Prime 239)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_180970973 : Nat.Prime 180970973 := by
  apply hex_certificate (g := 2) [10,12,9,6,5,13,12] [((2,2),[5,6,4,11,2,14,14]),((7,1),[1,8,10,7,12,4,4]),((13,1),[13,4,6,10,4,12]),((19,1),[9,1,5,6,3,4]),((137,1),[1,4,2,7,15,12]),((191,1),[14,7,5,2,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(7,1),(13,1),(19,1),(137,1),(191,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 137)
    · exact (by norm_num : Nat.Prime 191)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_183619517 : Nat.Prime 183619517 := by
  apply hex_certificate (g := 2) [10,15,1,12,15,11,12] [((2,2),[5,7,8,14,7,13,14]),((17,1),[10,4,12,15,15,12]),((61,1),[2,13,14,14,6,12]),((44267,1),[1,0,3,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(17,1),(61,1),(44267,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 61)
    · exact prime_44267
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_202029703 : Nat.Prime 202029703 := by
  apply hex_certificate (g := 3) [12,0,10,11,10,8,6] [((2,1),[6,0,5,5,13,4,3]),((3,1),[4,0,3,9,3,8,2]),((7,1),[1,11,8,6,3,12,10]),((79,1),[2,7,0,5,9,10]),((60889,1),[12,15,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(7,1),(79,1),(60889,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 79)
    · exact prime_60889
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_229668251 : Nat.Prime 229668251 := by
  apply hex_certificate (g := 7) [13,11,0,7,5,9,10] [((2,1),[6,13,8,3,10,12,13]),((5,3),[2,11,12,14,4,5,2]),((7,1),[1,15,4,10,3,1,6]),((37,1),[5,14,11,7,1,2]),((3547,1),[15,12,14,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,3),(7,1),(37,1),(3547,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 3547)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_318194713 : Nat.Prime 318194713 := by
  apply hex_certificate (g := 10) [1,2,15,7,4,4,1,8] [((2,3),[9,7,11,10,2,0,12]),((3,2),[6,5,2,6,12,0,8]),((11,1),[1,11,9,6,3,4,8]),((17,1),[1,1,13,9,10,9,8]),((23633,1),[3,4,9,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,2),(11,1),(17,1),(23633,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 17)
    · exact prime_23633
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_916978591 : Nat.Prime 916978591 := by
  apply hex_certificate (g := 11) [3,6,10,7,15,11,9,14] [((2,1),[1,11,5,3,15,13,12,15]),((3,3),[1,2,3,7,15,14,8,10]),((5,1),[10,14,14,6,5,8,6]),((11,1),[4,15,7,15,15,9,10]),((59,1),[14,13,2,6,15,10]),((5233,1),[2,10,12,7,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,3),(5,1),(11,1),(59,1),(5233,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 59)
    · exact (by norm_num : Nat.Prime 5233)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1303841543 : Nat.Prime 1303841543 := by
  apply hex_certificate (g := 5) [4,13,11,7,0,11,0,6] [((2,1),[2,6,13,11,8,5,8,3]),((337,1),[3,11,0,9,2,6]),((1934483,1),[2,10,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(337,1),(1934483,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 337)
    · exact prime_1934483
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1326700741 : Nat.Prime 1326700741 := by
  apply hex_certificate (g := 13) [4,15,1,3,13,8,12,4] [((2,2),[2,7,8,9,14,12,6,2]),((3,1),[1,10,5,11,15,2,14,12]),((5,1),[15,13,0,12,4,15,4]),((17,2),[4,10,6,13,0,8,4]),((76511,1),[4,3,11,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(5,1),(17,2),(76511,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact prime_76511
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3173389601 : Nat.Prime 3173389601 := by
  apply hex_certificate (g := 6) [11,13,2,6,1,5,2,0] [((2,5),[5,14,9,3,0,10,9,0]),((5,2),[2,5,13,4,6,10,10,0]),((571,1),[5,4,12,13,6,0]),((6947,1),[6,15,8,6,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(5,2),(571,1),(6947,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 571)
    · exact (by norm_num : Nat.Prime 6947)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3249797293 : Nat.Prime 3249797293 := by
  apply hex_certificate (g := 2) [12,1,11,3,15,8,10,12] [((2,2),[6,0,13,9,15,12,5,6]),((3,2),[4,0,9,1,5,2,14,4]),((7,1),[1,11,10,11,15,14,15,4]),((12896021,1),[15,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,2),(7,1),(12896021,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact prime_12896021
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4204230617 : Nat.Prime 4204230617 := by
  apply hex_certificate (g := 3) [15,10,9,7,7,7,13,8] [((2,3),[7,13,4,11,11,11,14,12]),((421,1),[9,8,6,0,15,8]),((809,1),[4,15,4,12,1,8]),((1543,1),[2,9,9,3,6,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(421,1),(809,1),(1543,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 421)
    · exact (by norm_num : Nat.Prime 809)
    · exact (by norm_num : Nat.Prime 1543)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4852463129 : Nat.Prime 4852463129 := by
  apply hex_certificate (g := 3) [1,2,1,3,10,11,6,1,8] [((2,3),[9,0,9,13,5,11,0,12]),((193,1),[1,7,15,10,4,1,8]),((271,1),[1,1,1,3,8,6,8]),((11597,1),[6,6,2,7,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(193,1),(271,1),(11597,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 193)
    · exact (by norm_num : Nat.Prime 271)
    · exact (by norm_num : Nat.Prime 11597)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12752487613 : Nat.Prime 12752487613 := by
  apply hex_certificate (g := 2) [2,15,8,1,11,8,4,11,12] [((2,2),[1,7,12,0,13,12,2,5,14]),((3,3),[15,13,5,14,8,1,9,4]),((67,1),[11,5,8,4,10,9,4]),((947,1),[12,13,7,10,5,4]),((1861,1),[6,8,8,15,8,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,3),(67,1),(947,1),(1861,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 67)
    · exact (by norm_num : Nat.Prime 947)
    · exact (by norm_num : Nat.Prime 1861)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_26159806891 : Nat.Prime 26159806891 := by
  apply hex_certificate (g := 3) [6,1,7,3,14,15,9,10,10] [((2,1),[3,0,11,9,15,7,12,13,5]),((3,2),[2,0,7,11,15,10,8,8,14]),((5,1),[1,3,7,13,9,6,5,2,2]),((7,2),[13,14,11,15,13,10,8,6]),((17,1),[5,11,11,8,6,9,0,10]),((348937,1),[1,2,4,13,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(5,1),(7,2),(17,1),(348937,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 17)
    · exact prime_348937
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_48980415881 : Nat.Prime 48980415881 := by
  apply hex_certificate (g := 7) [11,6,7,7,5,13,5,8,8] [((2,3),[5,11,3,11,10,14,10,12,4]),((5,1),[2,4,7,14,4,5,13,14,8]),((11,1),[1,0,9,6,7,12,13,9,8]),((631,1),[4,10,0,7,0,11,8]),((176417,1),[4,3,12,8,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(5,1),(11,1),(631,1),(176417,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 631)
    · exact prime_176417
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_75676151107 : Nat.Prime 75676151107 := by
  apply hex_certificate (g := 3) [1,1,9,14,10,6,6,13,4,2] [((2,1),[8,12,15,5,3,3,6,10,1]),((3,2),[5,13,15,8,12,12,15,1,6]),((4204230617,1),[1,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(4204230617,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_4204230617
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_125180975503 : Nat.Prime 125180975503 := by
  apply hex_certificate (g := 3) [1,13,2,5,5,14,1,9,8,14] [((2,1),[14,9,2,10,15,0,12,12,7]),((3,4),[9,11,7,1,15,5,13,13,10]),((11,1),[2,10,6,4,14,5,15,6,10]),((70247461,1),[6,15,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,4),(11,1),(70247461,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact prime_70247461
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_224561296787 : Nat.Prime 224561296787 := by
  apply hex_certificate (g := 2) [3,4,4,8,14,5,7,5,9,2] [((2,1),[1,10,2,4,7,2,11,10,12,9]),((71,1),[11,12,8,5,0,8,13,14]),((317,1),[2,10,3,9,4,0,15,10]),((4988699,1),[10,15,13,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(71,1),(317,1),(4988699,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 71)
    · exact (by norm_num : Nat.Prime 317)
    · exact prime_4988699
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_269089806001 : Nat.Prime 269089806001 := by
  apply hex_certificate (g := 37) [3,14,10,7,0,0,9,6,11,0] [((2,4),[1,15,5,3,8,0,4,11,5,8]),((3,1),[1,4,14,2,5,5,8,7,9,0]),((5,3),[12,8,7,12,12,14,10,15,0]),((41,1),[1,8,7,3,1,15,7,3,0]),((107,1),[9,5,14,5,11,0,1,0]),((10223,1),[1,9,1,10,4,5,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,3),(41,1),(107,1),(10223,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 41)
    · exact (by norm_num : Nat.Prime 107)
    · exact (by norm_num : Nat.Prime 10223)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_275192035619 : Nat.Prime 275192035619 := by
  apply hex_certificate (g := 2) [4,0,1,2,11,9,3,9,2,2] [((2,1),[2,0,0,9,5,12,9,12,9,1]),((47,1),[1,5,12,15,14,7,14,7,14]),((191,1),[5,5,14,0,12,13,5,14]),((331,1),[3,1,8,14,1,8,2,6]),((46307,1),[5,10,10,13,15,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(47,1),(191,1),(331,1),(46307,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 47)
    · exact (by norm_num : Nat.Prime 191)
    · exact (by norm_num : Nat.Prime 331)
    · exact prime_46307
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_286297736737 : Nat.Prime 286297736737 := by
  apply hex_certificate (g := 7) [4,2,10,8,10,12,12,6,2,0] [((2,5),[2,1,5,4,5,6,6,3,1,0]),((3,1),[1,6,3,8,3,9,9,7,6,0]),((11,1),[6,0,15,5,5,8,6,6,0]),((79,2),[13,8,0,2,2,15,14,0]),((43441,1),[6,4,9,0,2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,1),(11,1),(79,2),(43441,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 79)
    · exact prime_43441
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_500723902013 : Nat.Prime 500723902013 := by
  apply hex_certificate (g := 2) [7,4,9,5,7,8,6,6,3,12] [((2,2),[3,10,4,10,11,12,3,3,1,14]),((125180975503,1),[4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(125180975503,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_125180975503
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1113491139767 : Nat.Prime 1113491139767 := by
  apply hex_certificate (g := 5) [1,0,3,4,1,3,14,6,12,11,6] [((2,1),[8,1,10,0,9,15,3,6,5,11]),((79,1),[3,4,8,1,13,15,4,6,10]),((821,1),[5,0,13,6,14,10,9,14]),((8583937,1),[1,15,10,11,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(79,1),(821,1),(8583937,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 79)
    · exact (by norm_num : Nat.Prime 821)
    · exact prime_8583937
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1467129352609 : Nat.Prime 1467129352609 := by
  apply hex_certificate (g := 11) [1,5,5,9,7,11,9,5,1,10,0] [((2,5),[10,10,12,11,13,12,10,8,13,0]),((3,2),[7,1,13,13,3,13,12,5,14,0]),((17,1),[1,4,1,7,15,11,13,7,10,0]),((67,1),[5,1,9,3,0,9,13,14,0]),((491,1),[11,2,1,9,14,12,14,0]),((9109,1),[9,9,9,10,3,2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,2),(17,1),(67,1),(491,1),(9109,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 67)
    · exact (by norm_num : Nat.Prime 491)
    · exact (by norm_num : Nat.Prime 9109)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1481124532001 : Nat.Prime 1481124532001 := by
  apply hex_certificate (g := 3) [1,5,8,13,9,14,6,12,15,2,0] [((2,5),[10,12,6,12,15,3,6,7,9,0]),((5,3),[4,4,15,8,6,1,5,12,10,0]),((2053,1),[2,11,0,0,5,12,10,0]),((180361,1),[7,13,4,14,2,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(5,3),(2053,1),(180361,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 2053)
    · exact prime_180361
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1864388056649 : Nat.Prime 1864388056649 := by
  apply hex_certificate (g := 3) [1,11,2,1,6,3,0,1,6,4,8] [((2,3),[13,9,0,11,1,8,0,11,2,4]),((13,2),[2,1,6,4,2,11,1,5,6,8]),((19,1),[1,6,13,8,11,15,2,9,9,8]),((173,1),[2,8,2,5,9,1,0,6,8]),((419527,1),[4,3,12,15,7,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(13,2),(19,1),(173,1),(419527,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 173)
    · exact prime_419527
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1920034729213 : Nat.Prime 1920034729213 := by
  apply hex_certificate (g := 2) [1,11,15,0,10,15,12,14,12,15,12] [((2,2),[13,15,8,5,7,14,7,6,7,14]),((3,1),[9,5,0,3,10,9,10,4,5,4]),((2549,1),[2,12,14,5,10,15,8,12]),((62770849,1),[7,7,7,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(2549,1),(62770849,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 2549)
    · exact prime_62770849
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1983342450029 : Nat.Prime 1983342450029 := by
  apply hex_certificate (g := 2) [1,12,13,12,8,6,12,1,5,6,12] [((2,2),[14,6,14,4,3,6,0,10,11,6]),((23,1),[1,4,1,3,13,8,2,13,7,4]),((1511,1),[4,14,3,12,11,9,11,4]),((14267419,1),[2,1,15,0,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(23,1),(1511,1),(14267419,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 1511)
    · exact prime_14267419
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2879347902817 : Nat.Prime 2879347902817 := by
  apply hex_certificate (g := 15) [2,9,14,6,6,8,2,4,9,6,0] [((2,5),[1,4,15,3,3,4,1,2,4,11,0]),((3,1),[13,15,7,7,8,0,12,3,2,0]),((7,1),[5,15,12,5,8,0,5,3,10,0]),((11,1),[3,12,15,2,0,11,13,8,2,0]),((17,1),[2,7,6,15,7,1,1,3,6,0]),((19,1),[2,3,4,8,12,3,7,13,2,0]),((1205951,1),[2,4,6,14,10,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,1),(7,1),(11,1),(17,1),(19,1),(1205951,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 19)
    · exact prime_1205951
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_14233598036243 : Nat.Prime 14233598036243 := by
  apply hex_certificate (g := 2) [12,15,2,0,4,8,14,0,9,1,2] [((2,1),[6,7,9,0,2,4,7,0,4,8,9]),((13,1),[15,14,14,12,10,8,7,6,13,10]),((53,1),[3,14,8,7,5,4,12,11,0,10]),((23827,1),[2,3,9,11,2,14,14,6]),((433507,1),[1,15,5,0,0,4,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(13,1),(53,1),(23827,1),(433507,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 53)
    · exact prime_23827
    · exact prime_433507
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_18632456228623 : Nat.Prime 18632456228623 := by
  apply hex_certificate (g := 3) [1,0,15,2,3,4,14,15,4,15,0,14] [((2,1),[8,7,9,1,10,7,7,10,7,8,7]),((3,1),[5,10,6,1,1,10,5,1,10,5,10]),((59,1),[4,9,8,7,6,7,13,10,4,10]),((1109,1),[3,14,9,6,12,15,0,13,6]),((1381,1),[3,2,4,2,15,10,0,15,6]),((34367,1),[2,0,5,0,11,9,7,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(59,1),(1109,1),(1381,1),(34367,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 59)
    · exact (by norm_num : Nat.Prime 1109)
    · exact (by norm_num : Nat.Prime 1381)
    · exact prime_34367
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_27439122228481 : Nat.Prime 27439122228481 := by
  apply hex_certificate (g := 7) [1,8,15,4,10,11,2,2,2,5,0,0] [((2,8),[12,7,10,5,5,9,1,1,2,8,0]),((3,3),[8,5,1,8,14,6,0,11,7,0,0]),((5,1),[4,15,13,11,11,13,3,10,1,0,0]),((17,1),[1,7,7,12,13,13,4,13,5,0,0]),((79,1),[5,0,13,14,8,5,4,11,0,0]),((591181,1),[2,12,4,3,9,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,8),(3,3),(5,1),(17,1),(79,1),(591181,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 79)
    · exact prime_591181
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_51942142483141 : Nat.Prime 51942142483141 := by
  apply hex_certificate (g := 2) [2,15,3,13,11,8,15,3,9,10,12,4] [((2,2),[1,7,9,14,13,12,7,9,12,13,6,2]),((3,1),[15,11,15,3,13,10,6,8,8,14,12]),((5,1),[9,7,2,11,14,9,7,1,14,15,4]),((7,1),[6,11,15,10,12,11,5,1,6,1,12]),((13,1),[3,10,2,4,9,4,13,13,0,13,4]),((83,1),[9,1,11,5,1,14,11,1,10,12]),((2399,1),[5,0,10,8,8,14,7,11,12]),((47777,1),[4,0,12,13,0,8,4,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(5,1),(7,1),(13,1),(83,1),(2399,1),(47777,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 83)
    · exact (by norm_num : Nat.Prime 2399)
    · exact prime_47777
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_90955997072327 : Nat.Prime 90955997072327 := by
  apply hex_certificate (g := 5) [5,2,11,9,5,7,14,5,4,11,12,6] [((2,1),[2,9,5,12,10,11,15,2,10,5,14,3]),((23,1),[3,9,8,12,1,0,9,15,8,2,10]),((1028149,1),[5,4,5,14,1,6,14]),((1923169,1),[2,13,1,10,9,8,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(23,1),(1028149,1),(1923169,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 23)
    · exact prime_1028149
    · exact prime_1923169
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_737539985835313 : Nat.Prime 737539985835313 := by
  apply hex_certificate (g := 5) [2,9,14,12,9,14,8,13,13,0,5,3,0] [((2,4),[1,4,15,6,4,15,4,6,14,8,2,9,8]),((3,1),[13,15,9,8,10,2,15,4,5,7,1,0]),((11,1),[3,12,15,11,1,5,2,11,5,13,9,0]),((17,1),[2,7,7,5,4,9,14,14,14,2,3,0]),((1777,1),[6,0,10,2,12,7,3,8,3,0]),((46239731,1),[15,3,6,2,1,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(11,1),(17,1),(1777,1),(46239731,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 1777)
    · exact prime_46239731
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_800502326409847 : Nat.Prime 800502326409847 := by
  apply hex_certificate (g := 3) [2,13,8,0,13,7,8,12,14,11,10,7,6] [((2,1),[1,6,12,0,6,11,12,6,7,5,13,3,11]),((3,1),[15,2,10,15,2,8,4,4,14,8,13,2]),((41,1),[1,1,12,1,14,3,11,10,1,13,8,6]),((43,1),[1,0,14,14,7,3,14,12,15,14,6,2]),((75676151107,1),[2,9,5,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(41,1),(43,1),(75676151107,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 41)
    · exact (by norm_num : Nat.Prime 43)
    · exact prime_75676151107
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1286423268572711 : Nat.Prime 1286423268572711 := by
  apply hex_certificate (g := 11) [4,9,1,15,14,12,1,15,4,3,14,2,6] [((2,1),[2,4,8,15,15,6,0,15,10,1,15,1,3]),((5,1),[14,9,15,15,12,0,6,4,0,12,6,14]),((67,1),[1,1,7,6,6,13,14,1,4,1,14,2]),((1920034729213,1),[2,9,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,1),(67,1),(1920034729213,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 67)
    · exact prime_1920034729213
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8447100712364371 : Nat.Prime 8447100712364371 := by
  apply hex_certificate (g := 2) [1,14,0,2,9,7,14,5,5,7,10,9,5,2] [((2,1),[15,0,1,4,11,15,2,10,11,13,4,10,9]),((3,1),[10,0,0,13,13,4,12,7,2,8,13,12,6]),((5,1),[6,0,0,8,4,12,7,7,7,14,14,10,10]),((7,1),[4,4,9,8,3,6,9,14,7,15,3,9,14]),((1177637,1),[1,10,11,8,10,2,2,6,10]),((34156781,1),[14,11,13,8,14,5,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,1),(7,1),(1177637,1),(34156781,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact prime_1177637
    · exact prime_34156781
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12458723489217613 : Nat.Prime 12458723489217613 := by
  apply hex_certificate (g := 5) [2,12,4,3,2,4,9,11,14,13,15,12,4,12] [((2,2),[1,6,2,1,9,2,4,13,15,6,15,14,2,6]),((3,4),[14,12,1,0,12,3,3,15,9,15,14,12,4]),((17,1),[2,9,10,8,9,10,14,13,1,12,3,8,12]),((2897,1),[3,14,9,4,13,6,0,0,12,8,12]),((10093,1),[1,1,15,6,7,8,6,12,1,15,12]),((77359,1),[2,5,7,15,5,15,2,1,7,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,4),(17,1),(2897,1),(10093,1),(77359,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 2897)
    · exact (by norm_num : Nat.Prime 10093)
    · exact prime_77359
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22625271329336833 : Nat.Prime 22625271329336833 := by
  apply hex_certificate (g := 5) [5,0,6,1,9,0,7,12,8,8,2,14,0,0] [((2,9),[2,8,3,0,12,8,3,14,4,4,1,7,0,0]),((3,1),[1,10,12,11,3,0,2,9,8,2,11,10,0,0]),((13,1),[6,2,14,14,3,11,10,12,15,6,6,0,0]),((31,1),[2,9,7,12,10,13,10,11,10,1,2,0,0]),((263,1),[4,14,3,13,13,15,6,0,14,2,0,0]),((1009,1),[1,4,6,4,13,14,6,1,0,14,0,0]),((137737,1),[2,6,3,14,14,10,3,14,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,9),(3,1),(13,1),(31,1),(263,1),(1009,1),(137737,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 263)
    · exact (by norm_num : Nat.Prime 1009)
    · exact prime_137737
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_41113485425223749 : Nat.Prime 41113485425223749 := by
  apply hex_certificate (g := 2) [9,2,1,0,7,15,4,6,3,15,10,8,4,4] [((2,2),[4,9,0,8,3,15,10,3,1,15,13,4,2,2]),((37,1),[3,15,2,9,11,10,7,15,3,14,1,15,4]),((149,1),[15,10,15,4,13,3,12,12,14,2,3,4]),((1864388056649,1),[5,6,2,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(37,1),(149,1),(1864388056649,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 149)
    · exact prime_1864388056649
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_84471007123643711 : Nat.Prime 84471007123643711 := by
  apply hex_certificate (g := 14) [1,2,12,1,9,14,14,15,5,6,12,9,13,3,14] [((2,1),[9,6,0,12,15,7,7,10,11,6,4,14,9,15]),((5,1),[3,12,0,5,2,15,12,10,10,15,5,2,10,6]),((8447100712364371,1),[10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,1),(8447100712364371,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact prime_8447100712364371
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_168942014247287423 : Nat.Prime 168942014247287423 := by
  apply hex_certificate (g := 5) [2,5,8,3,3,13,13,14,10,13,9,3,10,7,14] [((2,1),[1,2,12,1,9,14,14,15,5,6,12,9,13,3,15]),((84471007123643711,1),[2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(84471007123643711,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_84471007123643711
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_238495197879143209 : Nat.Prime 238495197879143209 := by
  apply hex_certificate (g := 19) [3,4,15,4,14,1,14,6,14,3,9,0,11,2,8] [((2,3),[1,10,7,10,7,0,15,3,7,1,12,8,5,9,4]),((3,6),[1,1,10,6,15,5,15,7,10,1,3,0,3,11,8]),((17,1),[3,1,13,7,6,11,3,3,10,9,0,0,10,8]),((33053,1),[6,8,15,15,15,9,13,11,7,4,8]),((72778369,1),[12,3,5,3,2,7,2,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,6),(17,1),(33053,1),(72778369,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact prime_33053
    · exact prime_72778369
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_432120791096026381 : Nat.Prime 432120791096026381 := by
  apply hex_certificate (g := 2) [5,15,15,3,3,9,1,14,13,5,6,14,5,0,12] [((2,2),[2,15,15,9,9,12,8,15,6,10,11,7,2,8,6]),((3,2),[1,15,15,11,11,13,11,4,15,1,12,15,7,0,4]),((5,1),[1,3,3,0,10,5,0,6,2,10,10,15,10,9,12]),((17,1),[5,10,4,14,5,3,14,0,12,8,14,0,4,12]),((127,1),[12,1,6,9,4,4,12,7,3,9,4,15,4]),((419,1),[3,10,9,15,9,10,0,10,4,8,15,8,4]),((14153,1),[1,11,12,4,12,14,14,3,12,0,10,12]),((187507,1),[2,1,8,9,2,5,15,2,15,12,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,2),(5,1),(17,1),(127,1),(419,1),(14153,1),(187507,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 127)
    · exact (by norm_num : Nat.Prime 419)
    · exact (by norm_num : Nat.Prime 14153)
    · exact prime_187507
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1869533805437661607 : Nat.Prime 1869533805437661607 := by
  apply hex_certificate (g := 3) [1,9,15,1,14,11,1,7,4,0,11,2,3,1,10,6] [((2,1),[12,15,8,15,5,8,11,10,0,5,9,1,8,13,3]),((3,1),[8,10,5,15,9,0,7,12,0,3,11,6,5,14,2]),((622277,1),[2,11,11,8,0,13,2,6,5,6,14]),((500723902013,1),[3,8,15,8,9,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(622277,1),(500723902013,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_622277
    · exact prime_500723902013
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_4710883168879506001 : Nat.Prime 4710883168879506001 := by
  apply hex_certificate (g := 19) [4,1,6,0,6,11,4,8,6,3,6,13,15,2,5,0] [((2,4),[2,0,11,0,3,5,10,4,3,1,11,6,15,9,2,8]),((3,2),[1,5,12,10,12,14,6,13,7,6,7,9,15,11,7,0]),((5,3),[13,1,3,4,8,10,8,1,3,14,2,12,10,1,0]),((41,2),[1,9,8,3,4,9,1,6,0,1,5,6,9,13,0]),((184711,1),[1,7,3,2,2,1,5,2,4,15,3,0]),((842887,1),[5,1,5,4,9,7,13,13,15,3,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,2),(5,3),(41,2),(184711,1),(842887,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 41)
    · exact prime_184711
    · exact prime_842887
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_18446744069414584321 : Nat.Prime 18446744069414584321 := by
  apply hex_certificate (g := 7) [15,15,15,15,15,15,15,15,0,0,0,0,0,0,0,0] [((2,32),[7,15,15,15,15,15,15,15,8,0,0,0,0,0,0,0]),((3,1),[5,5,5,5,5,5,5,5,0,0,0,0,0,0,0,0]),((5,1),[3,3,3,3,3,3,3,3,0,0,0,0,0,0,0,0]),((17,1),[15,0,15,0,15,0,15,0,0,0,0,0,0,0,0]),((257,1),[15,15,0,0,15,15,0,0,0,0,0,0,0,0]),((65537,1),[15,15,15,15,0,0,0,0,0,0,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,32),(3,1),(5,1),(17,1),(257,1),(65537,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 257)
    · exact prime_65537
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_47970133603445383501 : Nat.Prime 47970133603445383501 := by
  apply hex_certificate (g := 6) [2,9,9,11,8,2,6,5,11,0,13,6,4,2,1,4,12] [((2,2),[1,4,12,13,12,1,3,2,13,8,6,11,2,1,0,10,6]),((3,1),[13,13,14,8,0,12,12,9,0,4,7,6,11,5,12,4]),((5,3),[8,5,2,4,13,4,7,8,9,12,4,7,3,9,13,12]),((19,1),[2,3,0,9,11,1,2,13,3,6,9,9,7,11,0,4]),((89,1),[7,7,10,14,0,12,10,5,15,1,2,6,2,2,12]),((1483,1),[7,2,14,11,2,3,7,2,15,9,13,10,6,4]),((12752487613,1),[14,0,3,5,14,9,3,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(5,3),(19,1),(89,1),(1483,1),(12752487613,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 89)
    · exact (by norm_num : Nat.Prime 1483)
    · exact prime_12752487613
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_59105668059197932127 : Nat.Prime 59105668059197932127 := by
  apply hex_certificate (g := 5) [3,3,4,4,1,8,3,15,1,13,0,10,5,0,2,5,14] [((2,1),[1,9,10,2,0,12,1,15,8,14,8,5,2,8,1,2,15]),((29,1),[1,12,4,8,14,1,3,13,4,13,13,0,11,9,7,6]),((37,1),[1,6,2,11,4,8,12,1,5,8,10,10,8,3,8,6]),((8475067,1),[6,5,7,12,6,10,10,9,10,3,10]),((3249797293,1),[4,3,12,0,15,2,1,9,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(29,1),(37,1),(8475067,1),(3249797293,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 29)
    · exact (by norm_num : Nat.Prime 37)
    · exact prime_8475067
    · exact prime_3249797293
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_64174511176018260947 : Nat.Prime 64174511176018260947 := by
  apply hex_certificate (g := 2) [3,7,10,9,9,10,9,14,7,4,8,14,7,7,3,13,2] [((2,1),[1,11,13,4,12,13,4,15,3,10,4,7,3,11,9,14,9]),((24943,1),[9,2,3,15,13,8,3,14,8,7,12,4,14]),((1286423268572711,1),[12,2,13,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(24943,1),(1286423268572711,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_24943
    · exact prime_1286423268572711
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_75233667462026213617 : Nat.Prime 75233667462026213617 := by
  apply hex_certificate (g := 5) [4,1,4,1,3,10,13,15,3,9,15,14,15,11,8,15,0] [((2,4),[2,0,10,0,9,13,6,15,9,12,15,15,7,13,12,7,8]),((3,1),[1,5,12,0,6,8,15,5,1,3,5,4,15,14,8,5,0]),((7,1),[9,5,2,7,6,1,15,14,3,11,6,11,6,3,9,0]),((83,1),[12,9,4,4,9,0,9,1,10,9,10,0,5,5,0]),((9803,1),[1,11,4,3,15,7,11,1,12,0,5,4,13,0]),((275192035619,1),[1,0,4,11,8,10,5,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(7,1),(83,1),(9803,1),(275192035619,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 83)
    · exact (by norm_num : Nat.Prime 9803)
    · exact prime_275192035619
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_94291866932171243501 : Nat.Prime 94291866932171243501 := by
  apply hex_certificate (g := 3) [5,1,12,9,0,0,1,6,5,2,4,7,7,15,15,14,12] [((2,2),[2,8,14,4,8,0,0,11,2,9,2,3,11,15,15,15,6]),((5,3),[1,0,5,11,6,6,6,10,13,13,4,1,7,15,15,15,12]),((11,1),[7,6,15,5,13,1,9,4,13,4,12,5,1,7,4,4]),((557,1),[2,5,9,6,12,0,2,7,10,12,7,10,15,1,12]),((1603673,1),[3,5,7,9,13,8,8,5,12,1,12,12]),((19192897,1),[4,7,7,13,12,12,15,15,4,14,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(5,3),(11,1),(557,1),(1603673,1),(19192897,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 557)
    · exact prime_1603673
    · exact prime_19192897
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_243039394706896008911 : Nat.Prime 243039394706896008911 := by
  apply hex_certificate (g := 7) [13,2,12,13,9,6,1,12,14,13,10,7,13,3,6,12,14] [((2,1),[6,9,6,6,12,11,0,14,7,6,13,3,14,9,11,6,7]),((5,1),[2,10,2,9,1,14,0,5,12,9,2,1,9,0,10,15,6]),((13,1),[1,0,3,7,3,2,14,14,8,8,6,15,5,15,0,8,6]),((1869533805437661607,1),[8,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,1),(13,1),(1869533805437661607,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 13)
    · exact prime_1869533805437661607
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply hex_certificate (g := 11) [1,4,10,12,7,15,4,5,14,15,10,15,14,3,9,2,13,0] [((2,4),[10,5,6,3,15,10,2,15,7,13,7,15,1,12,9,6,8]),((3,2),[6,14,4,2,10,6,12,10,5,3,10,10,1,3,0,15,0]),((79,1),[4,2,15,14,5,14,13,12,2,5,13,15,3,12,3,0]),((36558773,1),[9,7,12,12,8,11,13,6,9,9,0]),((916978591,1),[6,0,13,5,2,1,7,11,3,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,2),(79,1),(36558773,1),(916978591,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 79)
    · exact prime_36558773
    · exact prime_916978591
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2567116593690176996441 : Nat.Prime 2567116593690176996441 := by
  apply hex_certificate (g := 6) [8,11,2,9,14,6,3,12,12,11,6,9,12,9,4,4,5,8] [((2,3),[4,5,9,4,15,3,1,14,6,5,11,4,14,4,10,2,2,12]),((5,1),[1,11,13,5,2,14,0,12,2,8,10,14,12,1,13,10,7,8]),((7,1),[1,3,14,1,6,10,0,8,10,15,5,8,4,1,5,2,14,8]),((100799,1),[5,10,7,10,11,8,2,2,12,10,14,1,10,8]),((90955997072327,1),[1,10,14,10,8,14,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(5,1),(7,1),(100799,1),(90955997072327,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact prime_100799
    · exact prime_90955997072327
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_5519485418336288303251 : Nat.Prime 5519485418336288303251 := by
  apply hex_certificate (g := 3) [1,2,11,3,6,3,15,5,8,7,13,6,2,12,8,14,8,9,2] [((2,1),[9,5,9,11,1,15,10,12,3,14,11,1,6,4,7,4,4,9]),((3,1),[6,3,11,12,11,15,12,8,2,9,12,11,9,8,4,13,8,6]),((5,3),[3,11,13,7,10,6,4,4,14,5,14,0,8,14,9,4,14,10]),((179,1),[1,10,11,14,12,5,4,13,15,12,14,7,14,15,10,2,6]),((41113485425223749,1),[2,0,12,6,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(5,3),(179,1),(41113485425223749,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 179)
    · exact prime_41113485425223749
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_9069145208822883441487 : Nat.Prime 9069145208822883441487 := by
  apply hex_certificate (g := 5) [1,14,11,10,3,10,12,3,13,0,8,10,3,12,12,5,11,4,14] [((2,1),[15,5,13,1,13,6,1,14,8,4,5,1,14,6,2,13,10,7]),((3,1),[10,3,14,1,3,9,6,9,10,13,8,11,14,14,12,9,1,10]),((23,1),[1,5,6,0,2,8,14,1,4,3,2,8,8,3,5,1,14,2]),((389,1),[1,4,3,8,11,15,5,10,0,9,9,1,9,8,8,7,6]),((168942014247287423,1),[13,1,11,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(23,1),(389,1),(168942014247287423,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 389)
    · exact prime_168942014247287423
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_13076104954312123998277 : Nat.Prime 13076104954312123998277 := by
  apply hex_certificate (g := 2) [2,12,4,13,11,6,8,14,15,12,6,0,11,9,11,14,0,4,4] [((2,2),[1,6,2,6,13,11,4,7,7,14,3,0,5,12,13,15,0,2,2]),((3,1),[14,12,4,9,2,2,15,10,9,7,5,9,3,3,15,5,6,12]),((4852463129,1),[2,7,3,6,10,12,1,8,2,14,4]),((224561296787,1),[13,8,14,12,0,8,9,2,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(4852463129,1),(224561296787,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_4852463129
    · exact prime_224561296787
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply hex_certificate (g := 3) [2,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10] [((2,1),[1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]),((3,1),[14,3,8,14,3,8,14,3,8,14,3,8,14,3,8,14,3,8,14]),((7,1),[6,1,8,6,1,8,6,1,8,6,1,8,6,1,8,6,1,8,6]),((79,1),[8,10,4,2,15,8,7,0,5,6,6,9,13,11,4,6,3,6]),((2731,1),[3,15,15,14,0,0,0,15,15,15,8,0,0,3,15,15,14]),((8191,1),[1,5,5,6,0,0,0,5,5,5,8,0,0,1,5,5,6]),((121369,1),[1,7,0,9,15,2,5,5,5,5,8,3,6,9,3,10]),((22366891,1),[2,0,0,0,15,15,15,15,15,15,11,15,15,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(7,1),(79,1),(2731,1),(8191,1),(121369,1),(22366891,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 79)
    · exact (by norm_num : Nat.Prime 2731)
    · exact (by norm_num : Nat.Prime 8191)
    · exact prime_121369
    · exact prime_22366891
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply hex_certificate (g := 3) [7,15,15,15,15,15,15,15,15,15,0,0,0,0,0,0,0,0,0,0] [((2,40),[3,15,15,15,15,15,15,15,15,15,8,0,0,0,0,0,0,0,0,0]),((7,1),[1,2,4,9,2,4,9,2,4,9,0,0,0,0,0,0,0,0,0,0]),((79,1),[1,9,14,12,8,14,9,5,1,0,0,0,0,0,0,0,0,0,0]),((8191,1),[4,0,0,2,0,0,1,0,0,0,0,0,0,0,0,0,0]),((121369,1),[4,5,1,13,13,7,0,0,0,0,0,0,0,0,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,40),(7,1),(79,1),(8191,1),(121369,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 79)
    · exact (by norm_num : Nat.Prime 8191)
    · exact prime_121369
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_33202453557274884104344751 : Nat.Prime 33202453557274884104344751 := by
  apply hex_certificate (g := 17) [1,11,7,6,14,4,9,13,2,10,10,11,3,8,9,4,7,13,5,4,10,14] [((2,1),[13,11,11,7,2,4,14,9,5,5,5,9,12,4,10,3,14,10,10,5,7]),((5,3),[5,7,14,2,13,11,9,0,8,8,8,10,4,14,10,7,15,7,7,5,6]),((14983,1),[7,8,2,1,4,11,4,8,10,13,10,6,2,11,14,11,6,2]),((180970973,1),[2,8,11,12,15,8,7,15,11,8,9,5,15,8,6]),((48980415881,1),[2,6,8,8,5,6,1,1,4,13,1,11,14])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,3),(14983,1),(180970973,1),(48980415881,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 14983)
    · exact prime_180970973
    · exact prime_48980415881
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_75582488424179347083438319 : Nat.Prime 75582488424179347083438319 := by
  apply hex_certificate (g := 6) [3,14,8,5,3,6,14,8,5,6,5,12,12,11,12,9,5,7,2,8,14,14] [((2,1),[1,15,4,2,9,11,7,4,2,11,2,14,6,5,14,4,10,11,9,4,7,7]),((3,2),[1,4,13,7,1,2,4,13,7,2,1,14,14,14,9,8,7,2,6,2,15,10]),((17,1),[3,10,13,7,11,11,3,5,0,5,15,12,15,12,0,8,12,10,8,0,14]),((67,1),[14,14,14,2,4,0,9,10,1,15,15,3,12,2,0,12,12,3,7,10]),((853,1),[1,2,12,3,7,0,13,0,15,11,9,11,6,6,4,6,10,1,3,6]),((5399,1),[2,15,6,14,8,0,0,12,6,4,15,12,10,11,1,10,15,4,2]),((800502326409847,1),[1,5,15,11,12,12,14,12,0,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,2),(17,1),(67,1),(853,1),(5399,1),(800502326409847,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 67)
    · exact (by norm_num : Nat.Prime 853)
    · exact (by norm_num : Nat.Prime 5399)
    · exact prime_800502326409847
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_21034716362691221244732364781 : Nat.Prime 21034716362691221244732364781 := by
  apply hex_certificate (g := 3) [4,3,15,7,8,2,7,2,14,6,15,13,13,2,1,3,1,6,6,1,13,7,14,12] [((2,2),[2,1,15,11,12,1,3,9,7,3,7,14,14,9,0,9,8,11,3,0,14,11,15,6]),((5,1),[13,9,7,14,6,14,3,12,7,12,12,5,13,3,7,0,4,7,9,15,7,15,12]),((23,1),[2,15,4,8,0,1,11,4,1,11,1,15,14,0,0,13,4,7,3,8,14,15,4]),((907,1),[1,3,2,14,15,15,4,7,10,9,14,9,5,14,9,3,1,3,9,5,4,4]),((8719,1),[1,15,14,13,14,11,0,3,1,8,8,3,3,8,0,6,13,10,5,5,4]),((406247,1),[10,15,6,14,6,1,14,8,12,5,6,1,0,3,5,5,7,3,4]),((14233598036243,1),[5,4,0,1,2,1,14,0,10,9,1,14,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(5,1),(23,1),(907,1),(8719,1),(406247,1),(14233598036243,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 907)
    · exact (by norm_num : Nat.Prime 8719)
    · exact prime_406247
    · exact prime_14233598036243
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2973952464167943375245794685394763 : Nat.Prime 2973952464167943375245794685394763 := by
  apply hex_certificate (g := 2) [9,2,10,0,8,14,10,13,0,3,9,7,2,12,10,5,12,10,8,5,8,11,6,10,9,15,4,10] [((2,1),[4,9,5,0,4,7,5,6,8,1,12,11,9,6,5,2,14,5,4,2,12,5,11,5,4,15,10,5]),((3,1),[3,0,14,0,2,15,8,15,0,1,3,2,6,4,3,7,4,3,8,1,13,9,2,3,8,10,6,14]),((14928377,1),[10,4,12,9,5,11,10,15,0,0,0,3,5,3,7,10,14,15,15,12,1,10]),((33202453557274884104344751,1),[5,5,6,11,11,13,6])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,1),(14928377,1),(33202453557274884104344751,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_14928377
    · exact prime_33202453557274884104344751
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_22267324975555118037241283257146989 : Nat.Prime 22267324975555118037241283257146989 := by
  apply hex_certificate (g := 2) [4,4,9,13,13,2,7,7,9,3,2,6,15,8,11,6,7,0,1,13,3,4,15,7,13,9,14,6,12] [((2,2),[2,2,4,14,14,9,3,11,12,9,9,3,7,12,5,11,3,8,0,14,9,10,7,11,14,12,15,3,6]),((170353,1),[1,10,6,5,11,2,1,3,3,12,11,1,8,9,9,0,10,2,15,1,7,10,15,2,12]),((12729539,1),[5,10,6,15,5,1,2,4,10,3,4,14,14,5,6,1,1,8,9,7,1,2,4]),((2567116593690176996441,1),[7,14,3,9,6,4,13,7,4,4,12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(170353,1),(12729539,1),(2567116593690176996441,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact prime_170353
    · exact prime_12729539
    · exact prime_2567116593690176996441
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_130106157326452186912370564274107987 : Nat.Prime 130106157326452186912370564274107987 := by
  apply hex_certificate (g := 2) [1,9,0,14,11,10,9,3,10,2,3,7,1,14,8,4,13,7,4,14,1,14,3,10,3,12,11,6,5,2] [((2,1),[12,8,7,5,13,4,9,13,1,1,11,8,15,4,2,6,11,10,7,0,15,1,13,1,14,5,11,2,9]),((31,1),[12,14,14,13,3,14,9,1,9,14,10,14,6,7,6,1,12,8,11,6,10,7,0,10,3,7,6,14]),((67,1),[5,15,11,14,0,2,3,4,1,7,11,15,8,0,1,2,7,15,4,1,6,8,0,8,8,12,4,6]),((1489,1),[4,4,14,13,14,3,10,11,12,7,8,3,2,10,2,12,9,11,9,2,15,10,9,11,11,11,2]),((21034716362691221244732364781,1),[5,14,6,1,5,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(31,1),(67,1),(1489,1),(21034716362691221244732364781,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 67)
    · exact (by norm_num : Nat.Prime 1489)
    · exact prime_21034716362691221244732364781
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_267207899706661416446895399085763869 : Nat.Prime 267207899706661416446895399085763869 := by
  apply hex_certificate (g := 2) [3,3,7,6,5,13,13,9,10,14,5,13,3,10,8,8,13,4,1,5,14,7,11,9,14,3,6,13,1,12] [((2,2),[1,9,11,11,2,14,14,12,13,7,2,14,9,13,4,4,6,10,0,10,15,3,13,12,15,1,11,6,8,14]),((3,1),[1,1,2,7,7,4,9,13,14,4,12,9,11,14,2,13,9,12,0,7,4,13,3,13,15,6,7,9,11,4]),((22267324975555118037241283257146989,1),[12])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,1),(22267324975555118037241283257146989,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact prime_22267324975555118037241283257146989
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_3457985087701649672129542329150878771058091627 : Nat.Prime 3457985087701649672129542329150878771058091627 := by
  apply hex_certificate (g := 2) [9,11,0,15,11,8,13,6,14,12,14,9,11,4,1,15,6,9,5,12,9,11,14,4,4,8,13,7,0,14,3,8,5,4,10,6,6,10] [((2,1),[4,13,8,7,13,12,6,11,7,6,7,4,13,10,0,15,11,4,10,14,4,13,15,2,2,4,6,11,8,7,1,12,2,10,5,3,3,5]),((3,5),[3,3,10,15,14,8,4,7,10,4,4,13,14,6,11,5,2,3,1,14,13,14,10,1,6,13,9,13,0,4,11,13,7,1,8,12,12,14]),((13,1),[11,14,13,8,4,5,15,4,13,4,13,0,13,13,11,0,8,1,10,13,0,14,10,2,12,15,12,13,9,11,5,9,0,5,11,9,2]),((59,1),[2,10,0,12,15,1,0,10,8,14,5,9,6,9,4,0,14,12,13,8,0,7,9,0,5,9,2,13,4,13,9,14,7,6,6,9,14]),((149,1),[1,0,10,6,10,0,11,12,0,4,13,2,10,7,1,9,11,5,6,8,7,0,15,4,6,14,14,8,11,4,3,6,2,8,0,4,2]),((233,1),[10,10,5,14,2,15,1,1,7,15,5,10,13,14,1,3,2,1,5,11,13,12,11,8,14,5,7,4,8,6,4,8,14,0,13,10]),((267207899706661416446895399085763869,1),[3,0,3,5,10,11,5,15,2])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(3,5),(13,1),(59,1),(149,1),(233,1),(267207899706661416446895399085763869,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 59)
    · exact (by norm_num : Nat.Prime 149)
    · exact (by norm_num : Nat.Prime 233)
    · exact prime_267207899706661416446895399085763869
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_66189877376416536910469571972801055096366238040551 : Nat.Prime 66189877376416536910469571972801055096366238040551 := by
  apply hex_certificate (g := 7) [2,13,4,9,15,8,12,0,10,15,15,14,7,2,2,5,15,1,10,0,7,8,1,6,6,1,8,14,13,7,4,4,7,13,1,4,6,12,8,1,14,6] [((2,1),[1,6,10,4,15,12,6,0,5,7,15,15,3,9,1,2,15,8,13,0,3,12,0,11,3,0,12,7,6,11,10,2,3,14,8,10,3,6,4,0,15,3]),((5,2),[9,0,14,12,11,5,9,11,12,12,12,7,13,3,10,12,9,14,12,14,4,13,1,4,6,11,6,2,11,0,13,11,2,9,13,10,15,4,13,2,14]),((31,1),[1,7,5,15,15,12,4,2,6,11,5,10,0,9,5,13,14,8,1,0,12,2,1,12,1,1,5,1,15,11,7,14,3,0,0,10,8,10,9,5,10]),((3967,1),[2,14,12,2,15,12,13,7,3,7,2,11,3,14,13,0,6,1,11,4,3,5,0,1,11,15,10,8,1,2,5,8,6,5,12,9,1,1,10]),((22851329,1),[2,1,4,0,2,13,6,13,2,7,13,14,11,9,3,0,2,11,6,2,4,12,4,13,1,15,4,11,2,4,9,14,4,7,14,6]),((51942142483141,1),[15,5,6,11,13,8,7,13,8,12,2,9,4,7,12,4,2,1,12,2,2,3,2,7,4,9,1,0,10,14]),((9069145208822883441487,1),[1,7,9,5,0,15,10,1,1,6,11,12,14,1,3,13,0,4,6,6,8,14,3,10])] (by decide +kernel)
  · change ∀ t ∈ ([(2,1),(5,2),(31,1),(3967,1),(22851329,1),(51942142483141,1),(9069145208822883441487,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 3967)
    · exact prime_22851329
    · exact prime_51942142483141
    · exact prime_9069145208822883441487
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_463840287723948480420768289862982274834648178479273 : Nat.Prime 463840287723948480420768289862982274834648178479273 := by
  apply hex_certificate (g := 7) [1,3,13,5,15,5,5,13,10,2,6,3,6,15,5,6,2,10,10,10,14,4,4,3,2,6,5,15,5,14,10,6,2,13,11,8,1,15,13,13,0,10,8] [((2,3),[9,14,10,15,10,10,14,13,1,3,1,11,7,10,11,1,5,5,5,7,2,2,1,9,3,2,15,10,15,5,3,1,6,13,12,0,15,14,14,8,5,4]),((3,6),[6,9,12,10,7,1,15,3,6,2,1,2,5,1,12,11,8,14,3,10,1,6,11,11,7,7,5,1,15,8,12,11,9,14,8,0,10,9,15,0,3,8]),((23,1),[13,12,12,7,14,2,10,14,0,4,5,2,12,0,15,6,11,9,8,4,5,11,15,6,8,9,11,6,3,3,11,15,3,4,8,6,15,3,5,9,8]),((3457985087701649672129542329150878771058091627,1),[2,0,11,15,8])] (by decide +kernel)
  · change ∀ t ∈ ([(2,3),(3,6),(23,1),(3457985087701649672129542329150878771058091627,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 23)
    · exact prime_3457985087701649672129542329150878771058091627
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_59172164645028610815834244303800378546656478925516031549 : Nat.Prime 59172164645028610815834244303800378546656478925516031549 := by
  apply hex_certificate (g := 2) [2,6,9,12,9,4,6,0,2,15,11,5,2,8,12,8,6,0,10,6,3,2,4,12,6,11,4,0,11,8,11,3,3,1,15,10,2,14,7,3,9,7,1,12,6,3,12] [((2,2),[1,3,4,14,4,10,3,0,1,7,13,10,9,4,6,4,3,0,5,3,1,9,2,6,3,5,10,0,5,12,5,9,9,8,15,13,1,7,3,9,12,11,8,14,3,1,14]),((163,1),[3,12,10,4,3,15,6,9,8,5,0,9,10,12,6,11,6,3,15,6,14,2,10,0,13,10,11,4,2,13,1,3,2,7,3,10,6,5,3,9,7,7,8,9,4]),((27031,1),[5,13,9,12,14,12,0,12,1,4,14,12,0,13,8,7,1,1,0,5,4,2,4,14,12,4,15,9,15,14,2,7,11,3,5,8,11,12,0,1,11,2,4]),((183619517,1),[3,8,7,2,6,1,0,12,8,6,15,3,3,8,9,8,3,13,4,8,0,9,11,6,12,2,13,13,5,13,8,7,7,4,7,1,9,4,14,12]),((75233667462026213617,1),[9,7,7,10,0,6,2,3,0,11,0,15,13,6,6,12,6,9,13,1,0,2,3,1,6,11,4,9,15,12]),((243039394706896008911,1),[2,14,14,3,13,14,5,13,0,5,7,4,2,3,9,1,7,0,12,15,14,13,9,4,9,15,2,5,0,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(163,1),(27031,1),(183619517,1),(75233667462026213617,1),(243039394706896008911,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 163)
    · exact prime_27031
    · exact prime_183619517
    · exact prime_75233667462026213617
    · exact prime_243039394706896008911
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_471211668918301561515489208246219513333426679953187468148445645729 : Nat.Prime 471211668918301561515489208246219513333426679953187468148445645729 := by
  apply hex_certificate (g := 21) [4,7,9,7,3,11,13,13,1,8,9,0,3,15,3,7,7,7,2,9,11,7,13,12,12,0,10,7,10,8,14,1,7,14,13,7,15,3,2,4,3,11,6,0,11,14,5,3,10,7,1,8,11,10,0] [((2,5),[2,3,12,11,9,13,14,14,8,12,4,8,1,15,9,11,11,11,9,4,13,11,14,14,6,0,5,3,13,4,7,0,11,15,6,11,15,9,9,2,1,13,11,0,5,15,2,9,13,3,8,12,5,13,0]),((3,2),[1,7,13,13,1,3,15,4,5,13,8,5,6,10,6,7,13,2,6,3,3,13,4,9,9,5,8,13,3,8,4,11,2,10,4,7,15,11,11,6,11,14,7,5,9,4,12,6,8,13,0,8,3,14,0]),((11,1),[6,8,2,1,12,11,7,0,2,3,11,10,8,10,7,15,3,8,15,6,13,12,14,4,0,0,15,3,13,14,5,15,4,4,2,2,13,6,0,6,2,7,13,2,8,9,3,3,13,11,12,6,14,0]),((79,1),[14,7,15,13,8,4,6,11,3,15,6,5,4,1,8,3,2,0,14,14,14,2,6,3,10,7,6,3,5,10,5,9,1,9,6,10,12,6,2,1,2,8,1,12,5,5,4,15,14,3,2,6,0]),((2267,1),[8,1,5,9,8,5,1,14,1,9,2,15,1,5,8,2,2,3,12,0,11,4,6,14,3,8,1,0,8,12,11,6,14,13,15,12,15,9,2,4,3,7,5,6,9,9,15,1,2,4,14,0]),((1790539,1),[2,9,14,12,12,12,14,1,13,2,4,7,2,1,12,5,4,15,3,3,8,2,11,12,0,4,14,1,15,4,2,3,0,11,2,12,1,10,8,3,5,4,2,11,11,6,5,14,14,0]),((463840287723948480420768289862982274834648178479273,1),[3,9,11,15,2,12,13,13,1,5,2,10,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,5),(3,2),(11,1),(79,1),(2267,1),(1790539,1),(463840287723948480420768289862982274834648178479273,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 79)
    · exact (by norm_num : Nat.Prime 2267)
    · exact prime_1790539
    · exact prime_463840287723948480420768289862982274834648178479273
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_15652605325219818652993083172107461429783643502979960839389487552451781198261880337 : Nat.Prime 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 := by
  apply hex_certificate (g := 3) [2,1,0,0,10,8,9,11,4,12,11,9,8,5,14,15,4,15,7,12,2,1,2,4,10,2,14,1,7,7,12,13,7,8,3,6,13,6,4,0,11,6,1,4,5,12,2,13,1,14,12,2,6,3,0,4,3,3,14,10,6,9,13,9,9,8,6,1,0] [((2,4),[1,0,8,0,5,4,4,13,10,6,5,12,12,2,15,7,10,7,11,14,1,0,9,2,5,1,7,0,11,11,14,6,11,12,1,11,6,11,2,0,5,11,0,10,2,14,1,6,8,15,6,1,3,1,8,2,1,9,15,5,3,4,14,12,12,12,3,0,8]),((71,1),[7,6,15,14,12,4,14,4,3,12,4,13,9,10,12,14,10,4,0,0,7,7,8,0,7,13,12,4,6,4,3,14,15,13,2,10,10,13,15,11,5,10,6,13,7,7,9,15,1,4,12,4,1,9,4,12,7,3,1,3,8,4,13,14,1,7,0]),((79,1),[6,10,15,1,14,14,8,5,13,4,15,11,3,6,14,0,9,9,14,0,0,3,11,4,4,10,2,5,2,9,7,12,10,9,3,3,5,1,13,4,15,0,0,14,2,0,15,9,14,8,8,9,5,10,12,9,9,1,8,12,10,14,8,0,4,15,0]),((48341,1),[2,12,11,13,13,13,7,5,2,9,2,14,10,6,4,10,13,3,5,15,10,12,4,15,5,8,5,3,0,9,2,4,9,4,2,0,2,0,0,8,4,0,4,10,11,6,7,12,4,14,1,2,4,9,4,3,0,15,2,4,8,3,5,13,0]),((432120791096026381,1),[5,8,0,13,7,9,11,7,10,10,8,15,10,7,10,7,15,2,12,0,13,3,13,15,5,13,13,11,4,1,1,4,3,2,15,1,9,7,0,8,3,2,11,0,13,10,15,3,8,1,3,10,5,0]),((64174511176018260947,1),[9,7,12,8,9,11,14,12,2,10,5,12,9,0,1,13,6,3,4,5,11,12,1,0,12,9,12,8,7,7,6,1,13,9,4,7,10,14,7,5,15,7,8,15,3,9,10,0,6,7,11,0]),((130106157326452186912370564274107987,1),[1,5,1,2,11,9,14,9,4,6,3,4,7,14,8,14,4,1,6,1,4,1,2,2,15,7,12,11,9,9,14,11,3,5,13,3,7,15,11,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(71,1),(79,1),(48341,1),(432120791096026381,1),(64174511176018260947,1),(130106157326452186912370564274107987,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 71)
    · exact (by norm_num : Nat.Prime 79)
    · exact prime_48341
    · exact prime_432120791096026381
    · exact prime_64174511176018260947
    · exact prime_130106157326452186912370564274107987
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 : Nat.Prime 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 := by
  apply hex_certificate (g := 7) [4,9,1,14,9,12,6,11,10,3,8,10,9,7,9,3,13,5,7,10,5,15,8,10,7,0,9,14,2,9,14,7,0,3,11,15,9,7,0,7,8,7,7,6,3,9,4,8,6,10,14,13,2,1,15,14,4,5,0,15,6,15,14,14,9,3,5,3,3,5,0] [((2,4),[2,4,8,15,4,14,3,5,13,1,12,5,4,11,12,9,14,10,11,13,2,15,12,5,3,8,4,15,1,4,15,3,8,1,13,15,12,11,8,3,12,3,11,11,1,12,10,4,3,5,7,6,9,0,15,15,2,2,8,7,11,7,15,7,4,9,10,9,9,10,8]),((3,2),[1,8,5,15,8,9,7,9,3,6,8,3,8,7,13,11,15,1,13,3,7,5,2,14,2,5,8,10,0,13,15,7,10,11,14,10,8,7,10,13,2,13,2,7,6,8,6,13,7,8,15,9,11,5,15,15,6,12,5,10,7,10,10,4,13,11,12,6,6,7,0]),((5,3),[14,9,15,11,8,14,2,5,3,14,8,8,4,11,7,2,10,11,2,1,3,1,11,11,0,1,15,10,1,15,11,0,0,11,15,14,11,0,1,8,1,7,14,0,11,7,4,14,2,2,15,6,13,3,2,13,10,9,12,10,15,15,12,8,3,13,13,7,1,0]),((23,1),[3,2,13,13,10,4,7,7,6,6,10,3,3,1,12,11,0,3,12,15,9,0,6,0,4,14,5,7,12,4,1,11,2,3,15,15,11,6,15,10,1,11,7,3,10,2,4,8,10,3,6,13,4,15,4,12,11,5,9,11,6,15,4,1,12,10,10,9,3,0]),((5701,1),[3,4,8,8,12,4,12,13,12,3,0,12,10,15,2,14,12,14,4,6,6,8,10,8,1,4,3,3,10,10,15,8,8,2,15,0,10,9,9,4,8,5,1,1,11,7,14,8,3,11,3,8,8,10,4,12,15,10,15,8,1,8,11,13,0,3,1,0]),((3411721,1),[1,6,7,9,1,3,2,9,1,9,4,13,7,6,6,0,6,5,1,5,5,9,6,15,9,0,8,7,5,11,9,10,2,7,4,11,1,6,14,14,11,4,8,11,14,7,8,14,15,6,15,7,11,15,10,2,3,11,7,0,2,4,1,12,13,0]),((18632456228623,1),[4,5,0,9,8,7,13,13,2,5,10,5,3,10,15,9,3,14,10,8,9,4,14,12,3,2,14,1,4,15,2,11,7,3,0,15,5,5,15,9,13,7,4,6,5,10,10,6,12,13,5,13,9,2,2,3,9,7,11,0]),((59172164645028610815834244303800378546656478925516031549,1),[1,14,4,12,10,11,11,15,0,14,3,3,6,9,14,8,1,7,13,9,8,8,5,9,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,2),(5,3),(23,1),(5701,1),(3411721,1),(18632456228623,1),(59172164645028610815834244303800378546656478925516031549,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 5701)
    · exact prime_3411721
    · exact prime_18632456228623
    · exact prime_59172164645028610815834244303800378546656478925516031549
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 : Nat.Prime 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 := by
  apply hex_certificate (g := 2) [2,2,3,11,7,12,13,3,1,4,3,11,8,14,9,11,2,8,3,11,15,10,5,15,14,8,15,10,2,1,12,15,8,3,13,13,5,3,3,12,11,2,15,1,5,10,11,11,9,7,6,7,11,0,7,12,9,13,4,15,11,10,11,11,5,4,5,14,1,14,15,6,2,13,11,11,6,3,12,12] [((2,2),[1,1,1,13,11,14,6,9,8,10,1,13,12,7,4,13,9,4,1,13,15,13,2,15,15,4,7,13,1,0,14,7,12,1,14,14,10,9,9,14,5,9,7,8,10,13,5,13,12,11,11,3,13,8,3,14,4,14,10,7,13,13,5,13,10,10,2,15,0,15,7,11,1,6,13,13,11,1,14,6]),((3,2),[11,6,9,2,9,9,11,11,1,6,9,2,15,8,9,0,13,6,9,5,3,7,5,4,13,10,8,11,5,14,15,13,6,9,15,1,11,11,14,14,6,5,0,7,3,9,3,13,13,2,2,9,0,2,9,8,9,12,5,3,14,3,14,7,1,7,4,11,4,15,12,11,9,14,9,2,1,4,4]),((3583,1),[2,7,2,2,3,5,10,11,14,12,8,11,13,1,8,9,6,14,10,7,14,0,15,13,10,14,10,10,5,7,6,1,1,13,10,3,10,1,10,12,5,8,13,1,0,8,14,9,4,15,15,12,3,7,2,4,10,4,1,13,11,2,15,5,2,8,12,9,14,8,10,9,15,7,4,3,4]),((11249177,1),[3,3,0,14,0,4,1,14,0,0,9,0,1,12,9,9,8,2,1,8,14,4,5,8,15,1,0,9,3,4,13,9,9,8,1,13,1,10,3,7,2,13,13,0,7,10,13,14,6,7,9,5,6,9,8,6,2,2,7,9,10,12,13,12,9,10,13,10,13,1,8,3,10,12]),((2973952464167943375245794685394763,1),[3,11,12,4,6,3,8,11,7,6,0,1,0,4,15,10,9,11,4,0,5,3,11,7,6,7,11,14,13,6,6,8,1,9,12,0,12,1,0,5,0,1,7,13,6,2,9,12,6,15,14,4]),((66189877376416536910469571972801055096366238040551,1),[12,1,8,0,6,13,1,11,14,10,8,6,12,0,0,9,15,7,6,3,13,0,1,9,8,9,0,10,6,14,5,14,4,8,9,12,5,4])] (by decide +kernel)
  · change ∀ t ∈ ([(2,2),(3,2),(3583,1),(11249177,1),(2973952464167943375245794685394763,1),(66189877376416536910469571972801055096366238040551,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 3583)
    · exact prime_11249177
    · exact prime_2973952464167943375245794685394763
    · exact prime_66189877376416536910469571972801055096366238040551
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 : Nat.Prime 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 := by
  apply hex_certificate (g := 10) [13,10,13,15,6,14,3,12,7,13,13,1,15,14,5,0,13,12,12,14,13,13,12,8,8,3,14,7,14,12,7,15,13,14,8,12,13,0,3,14,10,4,15,0,12,13,0,11,14,12,11,13,5,1,4,7,15,11,1,10,11,13,8,8,9,4,5,5,8,2,2,2,0,3,0,1,5,14,13,9,6,15,1,11,1,5,2,14,4,9,4,0] [((2,6),[6,13,6,15,11,7,1,14,3,14,14,8,15,15,2,8,6,14,6,7,6,14,14,4,4,1,15,3,15,6,3,15,14,15,4,6,6,8,1,15,5,2,7,8,6,6,8,5,15,6,5,14,10,8,10,3,15,13,8,13,5,14,12,4,4,10,2,10,12,1,1,1,0,1,8,0,10,15,6,12,11,7,8,13,8,10,9,7,2,4,10,0]),((3,1),[4,8,15,5,2,4,11,14,13,4,9,11,5,4,12,5,9,14,14,15,9,15,4,2,13,6,10,2,10,4,2,10,9,15,8,4,4,5,6,10,3,6,15,10,14,15,0,3,15,9,9,4,7,0,6,13,5,3,11,3,9,4,8,2,13,12,1,12,8,0,11,6,0,1,0,0,7,4,15,3,2,5,0,9,0,7,0,15,6,13,12,0]),((7,1),[1,15,4,4,7,13,7,6,5,11,1,13,15,15,12,2,6,8,10,15,13,6,8,10,5,11,15,12,8,15,7,15,15,11,3,8,11,0,0,8,15,2,15,13,13,4,2,6,4,6,6,4,3,0,2,14,13,10,11,10,10,13,5,12,10,7,7,9,14,14,0,4,13,11,13,11,9,15,13,5,14,11,4,13,0,3,0,6,9,12,12,0]),((13,1),[1,0,13,6,1,12,2,12,0,9,10,13,11,1,1,9,14,9,9,9,12,2,4,10,8,0,4,12,14,10,12,14,12,2,5,9,9,9,13,13,6,15,2,6,3,7,2,8,4,13,4,9,10,3,12,10,7,5,12,6,15,10,14,3,1,15,1,10,4,5,1,6,4,15,0,0,1,10,15,13,0,8,8,11,14,13,14,15,13,14,4,0]),((79,1),[2,12,5,4,2,3,4,9,13,2,3,1,0,2,14,6,4,0,2,9,14,5,10,0,8,2,6,9,4,13,1,0,2,13,1,2,12,12,3,3,9,2,13,2,12,11,8,13,12,1,12,5,2,0,10,10,1,15,6,9,13,15,1,8,6,11,13,0,8,2,0,13,5,14,9,5,5,7,4,2,11,8,8,7,1,10,15,9,2,12,0]),((1303841543,1),[2,13,0,15,12,6,6,3,14,10,5,6,1,5,12,12,0,5,8,10,5,3,10,8,5,8,3,1,10,2,9,9,10,5,5,8,4,11,1,13,9,10,9,12,14,12,10,11,8,7,6,1,2,1,11,5,4,9,2,3,7,15,9,1,10,15,2,2,9,5,4,9,9,6,5,10,15,7,7,3,4,13,12,12,0]),((285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789,1),[6,6,4,12,11,14,10,8,0,10,14,4,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,6),(3,1),(7,1),(13,1),(79,1),(1303841543,1),(285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 79)
    · exact prime_1303841543
    · exact prime_285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by
  apply hex_certificate (g := 59) [1,0,0,0,15,15,15,15,15,14,15,15,15,0,0,0,0,0,1,0,0,0,15,15,15,15,15,14,15,15,15,0,0,0,0,0,1,0,0,0,15,15,15,15,15,14,15,15,14,15,15,15,0,0,0,0,0,1,0,0,0,15,15,15,15,15,14,15,15,15,0,0,0,0,0,1,0,0,0,15,15,15,15,15,14,15,15,15,0,0,0,0,0,1,0,0,0] [((2,12),[8,0,0,7,15,15,15,15,15,7,15,15,8,0,0,0,0,0,8,0,0,7,15,15,15,15,15,7,15,15,8,0,0,0,0,0,8,0,0,7,15,15,15,15,15,7,15,15,7,15,15,8,0,0,0,0,0,8,0,0,7,15,15,15,15,15,7,15,15,8,0,0,0,0,0,8,0,0,7,15,15,15,15,15,7,15,15,8,0,0,0,0,0,8,0,0]),((3,2),[5,5,5,10,10,10,10,10,10,5,5,5,0,0,0,0,0,0,5,5,5,10,10,10,10,10,10,5,5,5,0,0,0,0,0,0,5,5,5,10,10,10,10,10,10,5,5,4,15,15,15,10,10,10,10,10,11,0,0,0,5,5,5,5,5,4,15,15,15,10,10,10,10,10,11,0,0,0,5,5,5,5,5,4,15,15,15,10,10,10,10,10,11,0,0,0]),((5,1),[3,3,3,6,6,6,6,6,6,3,3,3,0,0,0,0,0,0,3,3,3,6,6,6,6,6,6,3,3,3,0,0,0,0,0,0,3,3,3,6,6,6,6,6,6,3,3,2,15,15,15,12,12,12,12,12,13,0,0,0,3,3,3,3,3,2,15,15,15,12,12,12,12,12,13,0,0,0,3,3,3,3,3,2,15,15,15,12,12,12,12,12,13,0,0,0]),((7,1),[2,4,9,4,9,2,4,9,2,2,4,9,0,0,0,0,0,0,2,4,9,4,9,2,4,9,2,2,4,9,0,0,0,0,0,0,2,4,9,4,9,2,4,9,2,2,4,8,15,15,15,13,11,6,13,11,7,0,0,0,2,4,9,2,4,8,15,15,15,13,11,6,13,11,7,0,0,0,2,4,9,2,4,8,15,15,15,13,11,6,13,11,7,0,0,0]),((13,1),[1,3,11,2,7,6,2,7,6,1,3,11,0,0,0,0,0,0,1,3,11,2,7,6,2,7,6,1,3,11,0,0,0,0,0,0,1,3,11,2,7,6,2,7,6,1,3,10,15,15,15,14,12,4,14,12,5,0,0,0,1,3,11,1,3,10,15,15,15,14,12,4,14,12,5,0,0,0,1,3,11,1,3,10,15,15,15,14,12,4,14,12,5,0,0,0]),((17,1),[15,0,15,15,15,15,15,15,15,0,15,0,0,0,0,0,0,0,15,0,15,15,15,15,15,15,15,0,15,0,0,0,0,0,0,0,15,0,15,15,15,15,15,15,15,0,14,15,15,15,15,0,15,0,15,1,0,0,0,0,15,0,15,0,14,15,15,15,15,0,15,0,15,1,0,0,0,0,15,0,15,0,14,15,15,15,15,0,15,0,15,1,0,0,0]),((97,1),[2,10,3,12,11,3,7,6,12,0,10,8,11,14,0,5,4,7,6,12,3,7,6,12,3,4,12,5,15,0,0,0,0,0,0,0,2,10,3,12,11,3,7,6,12,0,10,8,11,14,0,2,10,3,10,1,0,0,0,0,2,10,3,10,0,15,10,11,8,9,3,12,11,3,7,9,6,7,1,7,12,0,10,8,11,14,0,2,10,3,10,1,0,0,0]),((193,1),[1,5,3,10,5,12,13,9,8,7,4,11,8,5,15,8,0,10,11,1,11,15,0,1,5,3,8,15,4,0,14,9,7,3,6,6,3,7,11,7,0,11,15,0,1,3,14,5,6,3,7,10,0,7,15,5,6,4,12,15,0,1,5,3,9,0,7,15,5,4,14,4,2,5,2,5,2,3,14,5,7,8,11,4,4,15,9,4,8,15,4,1,0,0,0]),((241,1),[1,0,15,15,15,15,15,15,15,14,15,0,0,0,0,0,0,0,1,0,15,15,15,15,15,15,15,14,15,0,0,0,0,0,0,0,1,0,15,15,15,15,15,15,15,14,14,15,15,15,15,14,15,0,1,1,0,0,0,0,1,0,15,14,14,15,15,15,15,14,15,0,1,1,0,0,0,0,1,0,15,14,14,15,15,15,15,14,15,0,1,1,0,0,0]),((257,1),[15,15,1,0,14,15,1,0,13,15,1,15,14,0,1,15,14,1,1,14,15,1,0,14,15,0,15,15,0,0,0,0,0,0,0,0,15,15,1,0,14,15,1,0,13,15,1,15,14,0,0,15,15,0,1,0,0,0,0,0,15,15,0,0,15,14,0,1,14,14,1,1,14,14,2,1,13,15,2,0,13,15,1,15,14,0,0,15,15,0,1,0,0,0]),((641,1),[6,6,4,3,14,4,13,7,10,3,5,7,13,12,13,10,13,12,0,14,6,7,0,9,15,11,15,11,3,4,11,7,11,6,8,4,3,1,8,12,2,14,5,3,13,8,0,15,9,3,5,8,4,3,1,8,6,3,0,11,15,11,3,5,1,13,8,13,12,0,14,6,0,10,6,8,10,3,5,8,4,3,1,7,15,6,6,3,13,8,1,0,0,0]),((673,1),[6,1,6,7,1,5,10,14,9,2,13,3,14,0,0,12,2,12,8,1,5,10,14,9,8,14,9,15,0,0,0,0,0,0,0,0,6,1,6,7,1,5,10,14,9,2,13,3,14,0,0,6,1,6,1,0,0,0,0,0,6,1,6,0,15,15,3,13,3,7,14,10,11,2,12,14,2,11,11,14,9,2,13,3,14,0,0,6,1,6,1,0,0,0]),((65537,1),[1,0,0,0,14,15,15,15,0,15,0,0,14,0,15,15,1,15,1,0,14,1,14,15,1,14,0,15,14,1,14,0,1,14,1,15,15,1,14,1,0,14,1,14,15,0,14,0,15,15,1,14,0,0,14,2,0,0,1,14,0,15,14,1,15,0,0,14,0,14,15,1,15,1,0,15,0,15,0,0,15,0,15,14,15,15,0,0,0,1,0,0,0]),((6700417,1),[2,8,1,2,8,0,15,15,13,5,6,12,5,6,15,0,2,10,11,11,11,11,9,0,13,5,4,1,12,3,4,7,1,10,11,14,6,4,12,11,6,6,4,1,9,8,11,3,7,1,10,11,14,6,4,12,9,0,13,5,4,1,12,3,6,15,0,2,10,11,11,11,9,0,15,15,13,5,6,12,7,15,0,0,0,2,8,1,0,0,0]),((22253377,1),[12,1,0,12,13,1,0,12,0,3,14,14,7,1,14,2,6,14,11,5,0,8,14,2,9,10,2,1,8,0,7,13,14,6,5,13,2,6,14,11,5,0,8,14,1,13,9,2,0,11,15,7,13,14,6,5,13,14,7,14,12,1,1,8,14,1,13,9,1,4,11,0,3,2,14,3,2,14,15,3,15,12,1,0,0,12,1,0,0,0]),((1983342450029,1),[8,13,15,4,4,3,5,2,15,8,6,3,10,2,1,8,12,8,10,5,8,14,11,1,8,3,10,2,3,1,1,12,3,9,10,15,15,15,15,15,15,15,15,15,15,15,15,15,7,2,0,11,11,12,10,13,0,7,9,12,5,13,14,7,3,7,5,10,7,1,4,14,7,12,5,13,12,14,14,3,12,6,5,0,0,0]),((18446744069414584321,1),[1,0,0,1,0,0,0,0,0,15,0,0,14,15,15,15,15,15,0,15,15,0,15,15,15,0,0,14,0,0,14,15,15,0,15,14,1,15,15,1,0,0,15,0,1,14,0,0,15,15,15,0,15,14,1,0,0,0,0,0,15,0,0,14,15,15,15,15,15,0,15,15,0,0,0,0,0,1,0,0,0]),((59105668059197932127,1),[4,15,14,10,10,1,2,10,9,10,7,0,11,12,15,10,10,13,15,8,0,3,15,14,0,2,6,6,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,11,0,1,5,5,14,13,5,6,5,8,15,4,3,0,5,5,2,0,7,15,12,0,1,15,13,9,9,15,0,0,0]),((13076104954312123998277,1),[5,12,7,9,12,2,8,1,9,13,3,14,13,14,2,3,8,9,13,9,7,8,7,12,13,7,2,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,10,3,8,6,3,13,7,14,6,2,12,1,2,1,13,12,7,6,2,6,8,7,8,3,2,8,13,0,0,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,12),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(257,1),(641,1),(673,1),(65537,1),(6700417,1),(22253377,1),(1983342450029,1),(18446744069414584321,1),(59105668059197932127,1),(13076104954312123998277,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 97)
    · exact (by norm_num : Nat.Prime 193)
    · exact (by norm_num : Nat.Prime 241)
    · exact (by norm_num : Nat.Prime 257)
    · exact (by norm_num : Nat.Prime 641)
    · exact (by norm_num : Nat.Prime 673)
    · exact prime_65537
    · exact prime_6700417
    · exact prime_22253377
    · exact prime_1983342450029
    · exact prime_18446744069414584321
    · exact prime_59105668059197932127
    · exact prime_13076104954312123998277
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 : Nat.Prime 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 := by
  apply hex_certificate (g := 59) [15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0] [((2,4),[7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8]),((3,1),[5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0]),((5,4),[3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]),((11,1),[1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0,1,5,14,7,5,11,11,8,13,0]),((31,1),[7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0,0,7,12,5,11,5,3,1,1,0]),((41,1),[5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0,0,5,14,0,6,9,12,7,7,0]),((101,1),[2,6,2,11,3,12,15,11,1,4,6,13,2,3,10,2,5,13,14,14,6,8,1,1,14,4,4,4,9,5,11,1,9,3,2,8,11,4,1,12,0,7,12,0,12,8,6,3,0,0,2,6,2,11,3,12,15,11,1,4,6,13,2,3,10,2,5,13,14,14,6,8,1,1,14,4,4,4,9,5,11,1,9,3,2,8,11,4,1,12,0,7,12,0,12,8,6,3,0,0,2,6,2,11,3,12,15,11,1,4,6,13,2,3,10,2,5,13,14,14,6,8,1,1,14,4,4,4,9,5,11,1,9,3,2,8,11,4,1,12,0,7,12,0,12,8,6,3,0,0,2,6,2,11,3,12,15,11,1,4,6,13,2,3,10,2,5,13,14,14,6,8,1,1,14,4,4,4,9,5,11,1,9,3,2,8,11,4,1,12,0,7,12,0,12,8,6,3,0,0,2,6,2,11,3,12,15,11,1,4,6,13,2,3,10,2,5,13,14,14,6,8,1,1,14,4,4,4,9,5,11,1,9,3,2,8,11,4,1,12,0,7,12,0,12,8,6,3,0]),((251,1),[15,5,11,13,10,5,2,10,12,6,13,3,1,0,4,2,3,12,1,13,8,4,8,7,9,6,14,3,6,1,13,10,3,3,15,4,11,8,8,11,10,11,4,9,5,15,13,0,0,0,15,5,11,13,10,5,2,10,12,6,13,3,1,0,4,2,3,12,1,13,8,4,8,7,9,6,14,3,6,1,13,10,3,3,15,4,11,8,8,11,10,11,4,9,5,15,13,0,0,0,15,5,11,13,10,5,2,10,12,6,13,3,1,0,4,2,3,12,1,13,8,4,8,7,9,6,14,3,6,1,13,10,3,3,15,4,11,8,8,11,10,11,4,9,5,15,13,0,0,0,15,5,11,13,10,5,2,10,12,6,13,3,1,0,4,2,3,12,1,13,8,4,8,7,9,6,14,3,6,1,13,10,3,3,15,4,11,8,8,11,10,11,4,9,5,15,13,0,0,0,15,5,11,13,10,5,2,10,12,6,13,3,1,0,4,2,3,12,1,13,8,4,8,7,9,6,14,3,6,1,13,10,3,3,15,4,11,8,8,11,10,11,4,9,5,15,13,0]),((401,1),[9,9,13,1,5,11,14,4,8,2,13,5,13,3,14,9,9,14,4,9,6,0,15,15,15,6,6,2,14,10,4,1,11,7,13,2,10,2,12,1,6,6,1,11,6,9,15,0,0,0,9,9,13,1,5,11,14,4,8,2,13,5,13,3,14,9,9,14,4,9,6,0,15,15,15,6,6,2,14,10,4,1,11,7,13,2,10,2,12,1,6,6,1,11,6,9,15,0,0,0,9,9,13,1,5,11,14,4,8,2,13,5,13,3,14,9,9,14,4,9,6,0,15,15,15,6,6,2,14,10,4,1,11,7,13,2,10,2,12,1,6,6,1,11,6,9,15,0,0,0,9,9,13,1,5,11,14,4,8,2,13,5,13,3,14,9,9,14,4,9,6,0,15,15,15,6,6,2,14,10,4,1,11,7,13,2,10,2,12,1,6,6,1,11,6,9,15,0,0,0,9,9,13,1,5,11,14,4,8,2,13,5,13,3,14,9,9,14,4,9,6,0,15,15,15,6,6,2,14,10,4,1,11,7,13,2,10,2,12,1,6,6,1,11,6,9,15,0]),((601,1),[6,6,10,1,6,9,9,12,11,10,1,14,3,7,12,6,7,8,8,5,4,12,10,5,10,12,0,15,11,12,3,15,7,1,4,7,8,9,2,2,0,13,2,13,15,10,7,0,0,0,6,6,10,1,6,9,9,12,11,10,1,14,3,7,12,6,7,8,8,5,4,12,10,5,10,12,0,15,11,12,3,15,7,1,4,7,8,9,2,2,0,13,2,13,15,10,7,0,0,0,6,6,10,1,6,9,9,12,11,10,1,14,3,7,12,6,7,8,8,5,4,12,10,5,10,12,0,15,11,12,3,15,7,1,4,7,8,9,2,2,0,13,2,13,15,10,7,0,0,0,6,6,10,1,6,9,9,12,11,10,1,14,3,7,12,6,7,8,8,5,4,12,10,5,10,12,0,15,11,12,3,15,7,1,4,7,8,9,2,2,0,13,2,13,15,10,7,0,0,0,6,6,10,1,6,9,9,12,11,10,1,14,3,7,12,6,7,8,8,5,4,12,10,5,10,12,0,15,11,12,3,15,7,1,4,7,8,9,2,2,0,13,2,13,15,10,7,0]),((1801,1),[2,2,3,15,8,7,9,8,10,7,4,11,5,3,13,11,2,13,3,1,7,5,1,14,2,0,4,2,1,6,9,7,10,8,9,2,13,3,5,11,13,0,15,1,3,5,7,0,0,0,2,2,3,15,8,7,9,8,10,7,4,11,5,3,13,11,2,13,3,1,7,5,1,14,2,0,4,2,1,6,9,7,10,8,9,2,13,3,5,11,13,0,15,1,3,5,7,0,0,0,2,2,3,15,8,7,9,8,10,7,4,11,5,3,13,11,2,13,3,1,7,5,1,14,2,0,4,2,1,6,9,7,10,8,9,2,13,3,5,11,13,0,15,1,3,5,7,0,0,0,2,2,3,15,8,7,9,8,10,7,4,11,5,3,13,11,2,13,3,1,7,5,1,14,2,0,4,2,1,6,9,7,10,8,9,2,13,3,5,11,13,0,15,1,3,5,7,0,0,0,2,2,3,15,8,7,9,8,10,7,4,11,5,3,13,11,2,13,3,1,7,5,1,14,2,0,4,2,1,6,9,7,10,8,9,2,13,3,5,11,13,0,15,1,3,5,7,0]),((4001,1),[15,6,10,9,7,15,5,4,15,9,7,10,3,6,9,5,0,5,12,3,2,7,10,12,8,1,2,15,15,13,14,4,6,13,3,9,7,6,1,14,4,4,10,8,9,10,0,3,6,5,1,9,3,6,10,5,6,7,0,4,9,12,5,1,1,2,4,13,9,13,12,9,12,15,2,15,1,8,9,2,13,8,13,8,7,6,2,14,10,5,14,10,0,14,10,7,15,6,3,6,13,6,8,10,12,8,15,10,3,14,12,5,10,6,7,13,7,9,15,5,0,15,15,15,15,0,9,5,6,8,0,10,11,0,6,8,5,12,9,6,10,15,10,3,12,13,8,5,3,7,14,13,0,0,2,1,11,9,2,12,6,8,9,14,1,11,11,5,7,6,5,15,12,9,10,14,6,12,9,5,10,9,8,15,11,6,3,10,14,14,13,11,2,6,2,3,6,3,0,13,0,14,7,6,13,2,7,2,7,8,9,13,1,5,10,1,5,15,1,5,8,0,9,12,9,2,9,7,5,3,7,0,5,12,1,3,10,5,9,8,2,8,6,0,10,15,0]),((4051,1),[15,3,9,14,1,13,10,4,4,15,0,15,4,11,15,6,9,6,7,8,2,2,13,2,14,2,0,12,11,4,10,13,1,7,12,3,12,7,9,2,3,12,3,10,5,5,0,0,0,0,15,3,9,14,1,13,10,4,4,15,0,15,4,11,15,6,9,6,7,8,2,2,13,2,14,2,0,12,11,4,10,13,1,7,12,3,12,7,9,2,3,12,3,10,5,5,0,0,0,0,15,3,9,14,1,13,10,4,4,15,0,15,4,11,15,6,9,6,7,8,2,2,13,2,14,2,0,12,11,4,10,13,1,7,12,3,12,7,9,2,3,12,3,10,5,5,0,0,0,0,15,3,9,14,1,13,10,4,4,15,0,15,4,11,15,6,9,6,7,8,2,2,13,2,14,2,0,12,11,4,10,13,1,7,12,3,12,7,9,2,3,12,3,10,5,5,0,0,0,0,15,3,9,14,1,13,10,4,4,15,0,15,4,11,15,6,9,6,7,8,2,2,13,2,14,2,0,12,11,4,10,13,1,7,12,3,12,7,9,2,3,12,3,10,5,5,0]),((7001,1),[8,12,15,7,0,1,12,1,14,0,4,12,9,11,11,12,13,4,7,13,0,5,10,2,2,2,15,14,15,10,7,1,10,15,11,13,4,4,13,1,13,11,0,8,10,1,11,12,0,6,8,12,2,9,1,0,14,5,4,15,0,14,14,11,13,1,4,14,9,14,9,6,15,11,14,8,1,15,13,9,14,15,12,13,10,6,8,6,4,15,5,0,7,2,10,3,1,15,11,13,13,10,9,8,4,12,14,6,10,0,0,13,6,12,0,4,12,10,13,5,11,11,4,11,5,4,1,10,11,11,6,7,6,9,5,0,1,5,0,7,1,8,9,3,1,11,10,5,6,13,7,11,3,10,15,2,6,6,4,7,1,15,9,8,6,8,15,11,13,5,6,7,0,11,11,4,0,13,13,12,5,9,10,0,3,12,3,10,0,8,6,0,3,5,3,4,11,11,0,9,12,13,4,8,14,10,4,8,2,5,11,3,11,0,4,0,5,2,7,5,7,13,4,7,2,8,15,4,13,0,1,9,11,5,4,12,2,2,0,11,9,7,15,8,10,7,0]),((8101,1),[7,9,13,2,14,8,3,12,14,5,10,5,8,7,3,0,14,11,9,6,6,12,3,12,4,3,13,9,6,10,12,0,0,10,9,6,9,4,10,15,4,10,15,5,10,3,0,0,0,0,7,9,13,2,14,8,3,12,14,5,10,5,8,7,3,0,14,11,9,6,6,12,3,12,4,3,13,9,6,10,12,0,0,10,9,6,9,4,10,15,4,10,15,5,10,3,0,0,0,0,7,9,13,2,14,8,3,12,14,5,10,5,8,7,3,0,14,11,9,6,6,12,3,12,4,3,13,9,6,10,12,0,0,10,9,6,9,4,10,15,4,10,15,5,10,3,0,0,0,0,7,9,13,2,14,8,3,12,14,5,10,5,8,7,3,0,14,11,9,6,6,12,3,12,4,3,13,9,6,10,12,0,0,10,9,6,9,4,10,15,4,10,15,5,10,3,0,0,0,0,7,9,13,2,14,8,3,12,14,5,10,5,8,7,3,0,14,11,9,6,6,12,3,12,4,3,13,9,6,10,12,0,0,10,9,6,9,4,10,15,4,10,15,5,10,3,0]),((28001,1),[2,3,3,14,11,7,14,2,5,14,9,13,13,8,10,9,0,4,11,12,8,2,10,8,0,12,10,5,0,8,4,8,9,14,10,1,15,1,3,2,14,3,4,11,0,1,7,15,15,10,4,9,5,5,3,0,12,13,10,9,6,9,6,0,9,9,11,11,7,0,13,1,12,1,15,3,3,15,2,8,3,10,4,8,11,15,6,6,4,0,2,7,5,7,4,1,12,0,14,13,1,12,11,0,9,6,10,9,0,9,6,10,13,7,1,4,1,13,3,5,15,15,0,15,1,1,4,2,15,10,8,13,3,4,15,8,14,12,9,9,9,15,5,10,13,7,3,9,8,15,13,9,5,15,9,3,9,8,15,9,2,14,2,2,3,13,4,3,11,15,2,7,0,14,11,3,10,4,6,2,1,11,14,9,10,5,10,5,1,8,10,10,12,6,1,12,2,11,2,14,4,3,0,1,9,2,11,3,9,11,0,5,7,3,1,1,8,4,8,3,2,11,1,13,14,0,13,10,1,8,7,9,9,15,10,5,11,12,8,0,5,0,14,2,6,15,0]),((61681,1),[15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0,0,0,0,0,15,15,15,15,15,0]),((96001,1),[10,4,7,11,1,5,7,10,1,9,9,3,5,8,15,15,0,10,3,3,13,0,11,7,11,9,2,7,11,14,5,1,5,15,5,0,15,1,6,8,7,2,5,14,8,11,10,7,8,5,15,15,9,10,3,14,5,10,9,6,9,6,6,13,7,7,13,1,3,8,1,0,3,1,12,0,5,6,13,4,0,9,10,2,6,8,10,8,4,12,10,7,0,2,3,14,12,2,5,10,3,12,7,9,15,14,15,3,10,12,11,5,1,6,11,0,0,6,15,15,15,0,15,0,15,11,3,8,10,2,4,8,9,2,8,10,2,6,8,0,14,1,9,4,2,13,15,12,6,12,8,3,6,12,13,6,0,6,14,6,0,0,0,7,7,8,1,6,13,9,10,11,6,9,5,0,14,10,9,4,13,6,9,10,5,10,5,7,12,8,6,14,0,4,7,1,15,4,0,12,15,6,5,14,3,1,8,11,1,7,7,11,7,5,11,11,6,1,1,4,13,13,1,6,9,4,11,8,9,0,14,0,2,11,11,12,4,2,5,11,15,1,6,0,15,0]),((268501,1),[3,10,12,15,2,5,12,3,0,15,0,15,0,0,5,11,4,5,9,14,4,11,4,11,4,14,15,8,3,13,10,7,7,12,3,12,3,11,5,0,15,15,10,5,3,0,0,0,0,0,3,10,12,15,2,5,12,3,0,15,0,15,0,0,5,11,4,5,9,14,4,11,4,11,4,14,15,8,3,13,10,7,7,12,3,12,3,11,5,0,15,15,10,5,3,0,0,0,0,0,3,10,12,15,2,5,12,3,0,15,0,15,0,0,5,11,4,5,9,14,4,11,4,11,4,14,15,8,3,13,10,7,7,12,3,12,3,11,5,0,15,15,10,5,3,0,0,0,0,0,3,10,12,15,2,5,12,3,0,15,0,15,0,0,5,11,4,5,9,14,4,11,4,11,4,14,15,8,3,13,10,7,7,12,3,12,3,11,5,0,15,15,10,5,3,0,0,0,0,0,3,10,12,15,2,5,12,3,0,15,0,15,0,0,5,11,4,5,9,14,4,11,4,11,4,14,15,8,3,13,10,7,7,12,3,12,3,11,5,0,15,15,10,5,3,0]),((340801,1),[2,14,5,5,3,13,3,8,6,14,5,3,10,7,1,5,4,1,11,0,15,15,15,15,15,13,1,10,10,12,2,12,7,9,1,10,12,5,8,14,10,11,14,4,15,0,0,0,0,0,2,14,5,5,3,13,3,8,6,14,5,3,10,7,1,5,4,1,11,0,15,15,15,15,15,13,1,10,10,12,2,12,7,9,1,10,12,5,8,14,10,11,14,4,15,0,0,0,0,0,2,14,5,5,3,13,3,8,6,14,5,3,10,7,1,5,4,1,11,0,15,15,15,15,15,13,1,10,10,12,2,12,7,9,1,10,12,5,8,14,10,11,14,4,15,0,0,0,0,0,2,14,5,5,3,13,3,8,6,14,5,3,10,7,1,5,4,1,11,0,15,15,15,15,15,13,1,10,10,12,2,12,7,9,1,10,12,5,8,14,10,11,14,4,15,0,0,0,0,0,2,14,5,5,3,13,3,8,6,14,5,3,10,7,1,5,4,1,11,0,15,15,15,15,15,13,1,10,10,12,2,12,7,9,1,10,12,5,8,14,10,11,14,4,15,0]),((1074001,1),[14,11,3,12,12,2,1,12,4,11,3,0,7,8,6,2,10,12,14,15,5,12,6,9,6,1,1,2,13,1,1,4,0,2,10,11,2,0,9,5,0,2,0,2,2,9,6,5,13,9,2,13,8,11,10,10,3,0,13,5,3,2,9,0,12,1,4,8,2,15,12,11,12,2,3,7,11,1,1,15,1,0,1,0,4,10,12,15,9,1,13,15,8,7,5,15,11,3,7,6,0,10,0,13,2,12,8,10,10,5,9,2,8,15,14,0,11,10,0,15,15,15,15,15,15,1,4,12,3,3,13,14,3,11,4,12,15,8,7,9,13,5,3,1,0,10,3,9,6,9,14,14,13,2,14,14,11,15,13,5,4,13,15,6,10,15,13,15,13,13,6,9,10,2,6,13,2,7,4,5,5,12,15,2,10,12,13,6,15,3,14,11,7,13,0,3,4,3,13,12,8,4,14,14,0,14,15,14,15,11,5,3,0,6,14,2,0,7,8,10,0,4,12,8,9,15,5,15,2,13,3,7,5,5,10,6,13,7,0,1,15,4,5,15,0]),((2020001,1),[7,13,1,2,6,0,10,4,0,14,8,8,3,4,12,13,8,2,4,12,2,15,14,13,7,8,7,6,9,1,5,15,14,6,1,9,8,11,14,0,0,2,13,4,1,12,0,5,12,1,13,0,10,2,5,2,11,4,4,13,15,13,5,6,15,10,11,9,0,13,7,4,6,7,5,6,0,12,10,6,15,0,4,12,6,0,4,4,11,12,13,4,11,10,0,5,12,7,1,2,2,2,0,6,5,9,3,2,5,2,9,15,0,5,8,12,12,5,0,15,15,15,15,15,15,8,2,14,13,9,15,5,11,15,1,7,7,12,11,3,2,7,13,11,3,13,0,1,2,8,7,8,9,6,14,10,0,1,9,14,6,7,4,1,15,15,13,2,11,14,3,15,10,3,14,2,15,5,13,10,13,4,11,11,2,0,2,10,9,0,5,4,6,15,2,8,11,9,8,10,9,15,3,5,9,0,15,11,3,9,15,11,11,4,3,2,11,4,5,15,10,3,8,14,13,13,13,15,9,10,6,12,13,10,13,6,0,15,10,7,3,3,10,15,0]),((2787601,1),[5,10,10,1,11,9,13,10,9,0,12,3,7,14,14,14,9,14,0,15,15,15,15,15,15,10,5,5,14,4,6,2,5,6,15,3,12,8,1,1,1,6,1,15,0,0,0,0,0,0,5,10,10,1,11,9,13,10,9,0,12,3,7,14,14,14,9,14,0,15,15,15,15,15,15,10,5,5,14,4,6,2,5,6,15,3,12,8,1,1,1,6,1,15,0,0,0,0,0,0,5,10,10,1,11,9,13,10,9,0,12,3,7,14,14,14,9,14,0,15,15,15,15,15,15,10,5,5,14,4,6,2,5,6,15,3,12,8,1,1,1,6,1,15,0,0,0,0,0,0,5,10,10,1,11,9,13,10,9,0,12,3,7,14,14,14,9,14,0,15,15,15,15,15,15,10,5,5,14,4,6,2,5,6,15,3,12,8,1,1,1,6,1,15,0,0,0,0,0,0,5,10,10,1,11,9,13,10,9,0,12,3,7,14,14,14,9,14,0,15,15,15,15,15,15,10,5,5,14,4,6,2,5,6,15,3,12,8,1,1,1,6,1,15,0]),((3775501,1),[4,2,14,10,11,15,6,0,10,3,11,5,6,8,3,2,15,10,2,12,15,15,11,3,7,3,8,4,11,9,8,12,5,10,5,0,6,0,8,7,6,14,9,12,3,2,9,1,1,15,11,0,13,10,10,1,0,3,12,3,12,3,11,3,0,9,1,3,14,11,9,10,13,6,6,9,11,7,0,5,3,8,8,3,13,6,14,6,14,2,9,5,6,0,10,13,2,15,10,11,10,1,14,8,1,12,11,7,1,15,7,11,13,7,8,13,1,11,8,2,13,2,13,2,13,7,0,1,7,14,12,8,13,13,0,14,2,9,5,6,0,2,7,5,10,2,12,14,0,10,0,11,1,14,6,11,9,8,7,7,13,8,13,11,4,9,11,12,9,5,15,11,14,4,12,13,14,0,7,12,14,3,0,15,0,15,0,14,0,3,6,4,1,1,8,12,8,0,3,9,6,14,4,3,2,6,5,11,1,0,4,1,4,0,15,12,2,8,13,13,10,5,12,13,8,12,15,1,5,4,9,14,4,4,12,10,9,0,4,11,10,4,8,11,0]),((22624001,1),[11,2,10,12,8,15,5,6,6,12,15,0,9,0,9,2,2,2,13,12,4,11,4,12,5,11,7,3,0,2,13,15,15,15,13,10,15,8,8,0,14,3,4,4,11,8,3,12,14,9,13,6,12,10,7,12,5,13,1,2,14,4,3,0,1,13,7,7,12,7,10,12,9,3,11,9,14,6,5,8,1,9,5,0,4,1,11,14,5,5,2,13,14,13,15,15,11,9,8,15,4,4,9,7,1,12,5,9,15,10,6,15,2,5,2,9,15,0,15,15,15,15,15,15,15,4,13,5,3,7,0,10,9,9,3,0,15,6,15,6,13,13,13,2,3,11,4,11,3,10,4,8,12,15,13,2,0,0,0,2,5,0,7,7,15,1,12,11,11,4,7,12,3,1,6,2,9,3,5,8,3,10,2,14,13,1,11,12,15,14,2,8,8,3,8,5,3,6,12,4,6,1,9,10,7,14,6,10,15,11,14,4,1,10,10,13,2,1,2,0,0,4,6,7,0,11,11,6,8,14,3,10,6,0,5,9,0,13,10,13,6,0,15,0]),((229668251,1),[1,1,9,9,12,7,8,6,7,9,14,9,8,14,6,11,11,8,11,10,9,13,6,13,11,12,3,12,3,12,3,11,10,15,6,14,0,0,0,8,6,12,14,15,12,8,13,14,7,6,6,7,5,0,12,14,5,10,5,10,5,10,5,14,12,0,12,12,3,11,15,8,13,4,11,13,15,5,4,8,8,9,0,1,11,5,12,9,6,9,6,9,6,9,4,6,3,5,13,10,5,12,7,5,9,6,4,12,9,1,15,7,15,4,2,14,8,13,15,0,15,0,15,0,15,2,0,10,8,13,6,9,5,8,8,15,8,9,13,7,10,12,7,12,9,10,12,7,12,12,11,4,11,4,11,4,10,11,14,7,13,0,15,1,7,7,11,15,14,13,7,14,13,8,5,7,6,5,15,13,13,6,9,6,9,6,9,6,13,12,15,13,11,4,11,0,7,14,3,12,13,0,4,5,7,9,8,1,0,12,4,13,8,7,8,7,8,7,8,5,5,4,4,14,9,6,11,8,4,10,5,5,11,10,1,0,7,0,3,3,13,9,13,0]),((3173389601,1),[1,4,6,1,8,15,6,15,4,1,4,10,2,9,1,13,0,15,15,15,15,15,15,15,15,14,11,9,14,7,0,9,0,11,14,11,5,13,6,14,2,15,0,0,0,0,0,0,0,0,1,4,6,1,8,15,6,15,4,1,4,10,2,9,1,13,0,15,15,15,15,15,15,15,15,14,11,9,14,7,0,9,0,11,14,11,5,13,6,14,2,15,0,0,0,0,0,0,0,0,1,4,6,1,8,15,6,15,4,1,4,10,2,9,1,13,0,15,15,15,15,15,15,15,15,14,11,9,14,7,0,9,0,11,14,11,5,13,6,14,2,15,0,0,0,0,0,0,0,0,1,4,6,1,8,15,6,15,4,1,4,10,2,9,1,13,0,15,15,15,15,15,15,15,15,14,11,9,14,7,0,9,0,11,14,11,5,13,6,14,2,15,0,0,0,0,0,0,0,0,1,4,6,1,8,15,6,15,4,1,4,10,2,9,1,13,0,15,15,15,15,15,15,15,15,14,11,9,14,7,0,9,0,11,14,11,5,13,6,14,2,15,0]),((269089806001,1),[3,13,8,7,14,12,6,1,9,9,9,14,6,7,10,4,15,9,6,15,13,9,14,1,14,1,14,1,14,1,14,3,12,14,2,1,4,4,14,14,10,14,13,5,1,15,0,9,10,13,6,0,11,0,15,0,15,0,15,0,15,1,0,0,5,2,14,12,0,9,5,7,5,8,8,10,13,10,2,15,4,12,14,7,6,9,6,9,6,9,6,9,6,9,14,4,7,9,4,2,2,12,9,12,10,6,3,8,11,3,5,12,4,9,1,13,2,13,2,13,2,13,2,13,3,1,0,5,10,11,15,3,4,6,12,7,1,3,10,7,7,12,12,4,2,10,12,11,4,11,4,11,4,11,4,11,6,10,0,15,4,1,7,12,1,8,1,10,7,15,1,13,12,8,0,3,3,8,3,12,3,12,3,12,3,12,3,13,3,2,5,11,14,13,12,2,10,2,11,5,13,10,13,0,2,1,15,11,10,3,12,3,12,3,12,3,12,3,12,11,7,4,12,1,4,15,15,6,15,7,9,0,11,8,6,2,15,1,11,15,0]),((1481124532001,1),[11,2,13,12,12,12,4,10,14,12,13,14,10,7,0,13,7,9,15,1,10,0,13,7,15,1,5,4,15,4,10,9,1,13,11,15,4,2,1,7,3,14,0,12,2,14,8,13,10,11,4,12,1,7,0,15,13,2,0,3,2,10,4,7,0,0,1,11,2,3,11,4,14,0,6,14,12,0,6,11,9,0,10,11,12,2,10,11,11,11,7,13,2,7,0,8,10,15,11,11,14,4,4,4,0,9,6,1,8,9,15,7,13,0,15,15,15,15,15,15,15,15,15,15,15,4,13,2,3,3,3,11,5,1,3,2,1,5,8,15,2,8,6,0,14,5,15,2,8,0,14,10,11,0,11,5,6,14,2,4,0,11,13,14,8,12,1,15,3,13,1,7,2,5,4,11,3,14,8,15,0,2,13,15,12,13,5,11,8,15,15,14,4,13,12,4,11,1,15,9,1,3,15,9,4,6,15,5,4,3,13,5,4,4,4,8,2,13,8,15,7,5,0,4,4,1,11,11,11,15,6,9,14,7,6,0,8,2,15,0]),((4710883168879506001,1),[3,10,15,7,8,7,15,7,13,15,8,7,4,0,9,13,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,7,7,13,6,1,14,5,6,4,10,1,13,15,10,10,9,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,14,1,9,0,11,4,13,0,12,10,11,4,10,2,15,10,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,11,2,2,11,4,12,2,11,15,11,4,10,11,13,7,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,11,3,7,0,0,0,7,0,5,7,15,15,11,9,1,6,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,15,15,5,13,10,5,13,13,13,1,10,5,8,2,3,0,11,4,11,4,11,4,11,4,11,4,11,4,11,4,11,5,10,0,9,2,13,4,9,4,3,2,13,1,11,7,2,11,4,11,4,11,4,11,4,11,4,11,4,11,4,11,5,2,10,10,3,12,4,10,4,7,3,12,3,3,5,15,0]),((47970133603445383501,1),[5,12,10,7,2,15,11,1,12,15,6,9,6,5,12,9,13,8,10,14,8,12,8,4,0,13,10,5,11,4,2,1,0,3,5,7,9,11,10,12,9,9,6,9,4,12,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,6,1,4,14,10,12,8,12,0,4,9,14,1,15,0,6,0,2,4,12,13,5,5,7,7,5,0,15,0,11,7,0,3,7,10,2,9,1,8,13,5,2,1,14,2,5,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,6,0,2,4,12,13,5,5,7,7,5,0,15,0,11,6,15,7,14,5,4,3,2,2,9,11,3,4,11,5,9,12,6,10,8,15,13,4,1,5,2,3,15,0,14,15,2,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,0,6,15,4,5,2,3,1,10,10,4,3,12,4,10,11,10,7,15,2,7,10,15,13,1,10,11,4,11,1,1,5,13,13,4,8,3,7,3,2,15,7,12,3,12,11,0]),((94291866932171243501,1),[2,15,2,2,14,11,13,9,5,9,4,12,14,1,1,7,5,3,2,2,4,5,15,11,15,11,12,10,1,10,15,2,6,10,0,8,4,15,11,11,11,11,5,7,15,9,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,9,9,13,12,14,10,10,15,4,15,5,2,6,13,5,15,13,0,13,13,1,4,2,6,10,6,11,3,1,14,14,9,0,11,2,3,9,1,11,6,11,6,12,15,10,7,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,15,2,14,6,10,15,9,13,1,13,1,0,10,4,13,11,1,6,14,6,0,9,11,15,11,15,8,13,13,14,11,6,2,13,12,12,1,3,7,15,7,15,1,11,11,13,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,5,13,10,0,10,14,7,3,1,3,1,6,3,1,2,3,9,4,10,0,13,7,14,10,6,10,7,6,14,2,10,12,12,14,14,7,5,5,7,10,7,10,9,3,6,11,0]),((5519485418336288303251,1),[12,14,2,5,0,9,8,5,3,0,10,2,10,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,6,11,12,0,4,14,1,0,3,10,8,1,7,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,15,7,4,13,0,6,2,5,0,15,14,12,6,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,13,7,2,12,4,15,12,0,4,10,13,12,9,11,4,11,4,11,4,11,4,11,4,11,4,11,4,11,4,11,4,12,1,9,7,0,5,4,13,0,7,11,14,13,15,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,2,0,7,5,0,2,12,4,14,15,3,6,3,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,4,2,9,8,5,1,7,0,5,11,3,7,11,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,8,11,14,1,0,4,7,4,15,15,9,1,5,0]),((8877945148742945001146041439025147034098690503591013177336356694416517527310181938001,1),[3,4,11,9,0,0,9,3,9,8,3,7,1,1,0,0,1,14,5,6,9,6,13,4,6,8,14,7,8,1,14,11,1,11,6,5,5,2,15,1,14,3,12,7,4,11,4,15,2,8,3,11,10,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,12,11,4,6,15,15,6,12,6,7,12,8,14,14,15,15,14,1,10,9,6,9,2,11,9,7,1,8,7,14,1,4,14,4,9,10,10,13,0,14,1,12,3,8,11,4,11,0,13,7,12,4,5,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,4),(11,1),(31,1),(41,1),(101,1),(251,1),(401,1),(601,1),(1801,1),(4001,1),(4051,1),(7001,1),(8101,1),(28001,1),(61681,1),(96001,1),(268501,1),(340801,1),(1074001,1),(2020001,1),(2787601,1),(3775501,1),(22624001,1),(229668251,1),(3173389601,1),(269089806001,1),(1481124532001,1),(4710883168879506001,1),(47970133603445383501,1),(94291866932171243501,1),(5519485418336288303251,1),(8877945148742945001146041439025147034098690503591013177336356694416517527310181938001,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 41)
    · exact (by norm_num : Nat.Prime 101)
    · exact (by norm_num : Nat.Prime 251)
    · exact (by norm_num : Nat.Prime 401)
    · exact (by norm_num : Nat.Prime 601)
    · exact (by norm_num : Nat.Prime 1801)
    · exact (by norm_num : Nat.Prime 4001)
    · exact (by norm_num : Nat.Prime 4051)
    · exact (by norm_num : Nat.Prime 7001)
    · exact (by norm_num : Nat.Prime 8101)
    · exact prime_28001
    · exact prime_61681
    · exact prime_96001
    · exact prime_268501
    · exact prime_340801
    · exact prime_1074001
    · exact prime_2020001
    · exact prime_2787601
    · exact prime_3775501
    · exact prime_22624001
    · exact prime_229668251
    · exact prime_3173389601
    · exact prime_269089806001
    · exact prime_1481124532001
    · exact prime_4710883168879506001
    · exact prime_47970133603445383501
    · exact prime_94291866932171243501
    · exact prime_5519485418336288303251
    · exact prime_8877945148742945001146041439025147034098690503591013177336356694416517527310181938001
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 : Nat.Prime 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 := by
  apply hex_certificate (g := 11) [15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0] [((2,4),[7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8]),((3,3),[5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0]),((5,1),[3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]),((7,1),[2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0,2,2,6,11,9,0]),((13,1),[1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0,1,2,8,8,11,0]),((17,1),[14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0,0,14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0,0,14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0,0,14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0,0,14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0,0,14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0,0,14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0,0,14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0,0,14,2,12,4,10,6,8,8,6,10,4,12,2,14,0,15,15,1,13,3,11,5,9,7,7,9,5,11,3,13,1,15,0]),((19,1),[12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0,0,12,10,14,5,13,8,5,15,1,11,11,13,6,12,9,5,0]),((37,1),[6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0,0,6,8,3,0,13,6,14,4,11,11,3,7,12,2,2,3,0]),((73,1),[3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0,0,3,4,12,15,1,12,4,2,13,6,1,15,12,4,9,7,0]),((103,1),[2,5,6,13,8,1,6,3,9,0,4,13,3,1,13,10,13,13,5,9,9,15,3,6,13,3,6,8,8,8,13,8,6,1,1,4,0,7,9,10,3,14,4,8,3,9,4,15,10,14,2,0,7,4,15,6,3,4,5,7,2,2,15,1,3,11,12,11,15,3,11,8,1,1,8,11,5,4,10,6,10,11,10,4,2,15,5,14,9,7,12,2,0,2,10,1,11,3,1,9,0,0,2,5,6,13,8,1,6,3,9,0,4,13,3,1,13,10,13,13,5,9,9,15,3,6,13,3,6,8,8,8,13,8,6,1,1,4,0,7,9,10,3,14,4,8,3,9,4,15,10,14,2,0,7,4,15,6,3,4,5,7,2,2,15,1,3,11,12,11,15,3,11,8,1,1,8,11,5,4,10,6,10,11,10,4,2,15,5,14,9,7,12,2,0,2,10,1,11,3,1,9,0,0,2,5,6,13,8,1,6,3,9,0,4,13,3,1,13,10,13,13,5,9,9,15,3,6,13,3,6,8,8,8,13,8,6,1,1,4,0,7,9,10,3,14,4,8,3,9,4,15,10,14,2,0,7,4,15,6,3,4,5,7,2,2,15,1,3,11,12,11,15,3,11,8,1,1,8,11,5,4,10,6,10,11,10,4,2,15,5,14,9,7,12,2,0,2,10,1,11,3,1,9,0]),((109,1),[2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0,0,2,3,5,14,1,5,4,6,9,8,12,12,7,7,14,11,0]),((137,1),[1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0,0,1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0,0,1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0,0,1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0,0,1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0,0,1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0,0,1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0,0,1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0,0,1,12,2,3,9,13,1,2,12,11,12,9,14,11,8,14,1,15,14,0,5,7,14,15,4,10,13,10,11,12,13,7,0]),((241,1),[15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0,0,0,15,15,15,0]),((307,1),[12,8,14,10,4,5,2,9,10,5,0,14,15,5,15,1,12,6,6,9,13,10,6,13,3,0,5,0,13,6,4,1,13,3,12,1,6,9,0,4,15,4,4,6,13,4,9,6,14,1,14,14,7,0,8,6,3,4,7,12,3,2,13,1,4,0,15,14,4,8,7,15,8,8,11,4,14,6,14,15,4,5,15,15,1,13,15,8,7,2,3,1,2,6,4,15,2,11,5,0,0,0,12,8,14,10,4,5,2,9,10,5,0,14,15,5,15,1,12,6,6,9,13,10,6,13,3,0,5,0,13,6,4,1,13,3,12,1,6,9,0,4,15,4,4,6,13,4,9,6,14,1,14,14,7,0,8,6,3,4,7,12,3,2,13,1,4,0,15,14,4,8,7,15,8,8,11,4,14,6,14,15,4,5,15,15,1,13,15,8,7,2,3,1,2,6,4,15,2,11,5,0,0,0,12,8,14,10,4,5,2,9,10,5,0,14,15,5,15,1,12,6,6,9,13,10,6,13,3,0,5,0,13,6,4,1,13,3,12,1,6,9,0,4,15,4,4,6,13,4,9,6,14,1,14,14,7,0,8,6,3,4,7,12,3,2,13,1,4,0,15,14,4,8,7,15,8,8,11,4,14,6,14,15,4,5,15,15,1,13,15,8,7,2,3,1,2,6,4,15,2,11,5,0]),((409,1),[9,6,12,15,2,4,4,4,3,0,2,8,10,5,13,4,12,6,6,0,15,10,15,4,11,2,5,9,7,8,2,3,10,3,15,4,1,2,1,13,6,1,9,11,3,0,12,8,14,1,14,11,4,14,13,4,2,6,2,4,14,4,6,12,3,15,2,14,4,7,15,1,9,1,2,13,0,7,7,9,6,4,1,12,2,1,2,3,0,3,11,7,15,11,9,4,14,14,7,0,0,0,9,6,12,15,2,4,4,4,3,0,2,8,10,5,13,4,12,6,6,0,15,10,15,4,11,2,5,9,7,8,2,3,10,3,15,4,1,2,1,13,6,1,9,11,3,0,12,8,14,1,14,11,4,14,13,4,2,6,2,4,14,4,6,12,3,15,2,14,4,7,15,1,9,1,2,13,0,7,7,9,6,4,1,12,2,1,2,3,0,3,11,7,15,11,9,4,14,14,7,0,0,0,9,6,12,15,2,4,4,4,3,0,2,8,10,5,13,4,12,6,6,0,15,10,15,4,11,2,5,9,7,8,2,3,10,3,15,4,1,2,1,13,6,1,9,11,3,0,12,8,14,1,14,11,4,14,13,4,2,6,2,4,14,4,6,12,3,15,2,14,4,7,15,1,9,1,2,13,0,7,7,9,6,4,1,12,2,1,2,3,0,3,11,7,15,11,9,4,14,14,7,0]),((433,1),[8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0,0,0,8,14,7,3,4,0,15,15,15,7,1,8,12,11,15,0]),((613,1),[6,4,9,15,1,6,8,6,13,13,11,11,1,1,8,3,15,1,5,11,13,9,15,8,14,0,3,12,8,7,11,3,8,13,2,1,6,2,8,8,8,9,5,15,3,1,4,1,1,15,11,6,14,4,6,9,10,2,0,2,14,6,1,5,4,6,2,2,10,3,4,3,10,1,2,13,1,4,0,5,6,7,8,11,7,5,11,14,6,8,12,12,3,0,13,6,3,6,10,14,15,5,1,14,0,11,4,0,4,9,14,4,13,4,8,11,0,10,13,5,6,0,13,12,14,5,3,15,7,4,1,2,12,4,10,12,7,3,10,7,13,11,10,4,8,4,5,12,4,4,14,1,14,8,2,11,13,3,4,10,4,15,11,13,9,2,15,10,2,0,15,7,9,15,8,1,6,15,14,5,10,10,5,13,1,10,11,3,15,8,0,10,6,10,7,7,13,4,15,5,15,3,13,13,5,0,2,8,7,12,0,2,1,0,4,3,3,6,4,4,0,12,1,6,1,11,15,4,11,3,2,2,3,8,5,10,9,9,3,13,12,8,6,14,10,4,14,15,4,5,4,12,13,1,3,3,12,2,9,5,14,6,8,0,2,15,2,10,9,2,8,15,3,7,14,15,11,0,3,5,13,9,2,3,0,14,2,12,10,9,1,12,5,15,9,12,2,10,2,7,10,6,3,0]),((919,1),[4,3,1,14,1,1,8,8,7,10,13,4,8,7,1,6,4,4,12,9,15,1,3,8,4,0,14,3,9,1,15,3,7,2,12,0,7,8,9,10,0,7,8,1,3,12,11,5,14,2,11,12,0,3,9,10,13,13,7,1,1,4,9,8,14,10,4,1,7,2,3,1,13,8,11,4,12,5,7,12,3,9,1,6,13,3,6,9,13,6,7,10,4,5,14,7,3,1,0,2,12,4,14,13,9,9,3,1,9,1,6,4,13,2,13,11,3,6,9,5,0,3,14,2,2,13,6,3,11,5,9,11,6,12,1,0,15,9,13,10,14,15,4,5,1,1,4,1,2,10,14,1,14,6,1,3,12,2,15,10,6,9,8,15,2,10,5,3,4,6,2,14,8,0,15,5,6,5,15,0,1,11,0,1,1,9,0,13,14,9,6,11,8,2,5,9,15,5,10,13,4,0,0,13,10,2,1,11,8,15,11,8,15,3,2,11,7,0,8,5,15,9,0,4,15,15,6,13,2,14,3,9,10,5,7,3,4,15,1,8,7,15,4,9,8,6,4,0,5,4,15,2,0,14,3,0,11,11,7,4,15,10,15,8,2,15,0,15,9,5,4,11,3,2,2,0,0,4,11,8,1,13,3,11,9,8,10,2,15,1,7,15,9,0,13,6,3,2,15,5,15,4,9,0]),((953,1),[4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0,0,0,4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0,0,0,4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0,0,0,4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0,0,0,4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0,0,0,4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0,0,0,4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0,0,0,4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0,0,0,4,0,11,9,1,1,2,13,1,12,15,14,14,8,14,1,14,5,14,13,7,2,15,4,11,3,11,1,13,0,7,0]),((2143,1),[1,12,12,8,5,3,4,1,7,4,13,2,13,6,6,11,13,13,3,11,0,1,6,13,2,13,10,0,4,14,7,10,3,3,0,0,7,8,8,6,13,12,10,2,1,9,3,2,14,1,14,3,10,14,6,7,1,5,15,9,2,15,0,15,4,8,9,15,11,5,9,1,15,8,11,4,11,11,14,6,12,9,8,5,1,1,14,9,6,10,4,15,10,12,0,3,7,5,1,0,0,0,1,12,12,8,5,3,4,1,7,4,13,2,13,6,6,11,13,13,3,11,0,1,6,13,2,13,10,0,4,14,7,10,3,3,0,0,7,8,8,6,13,12,10,2,1,9,3,2,14,1,14,3,10,14,6,7,1,5,15,9,2,15,0,15,4,8,9,15,11,5,9,1,15,8,11,4,11,11,14,6,12,9,8,5,1,1,14,9,6,10,4,15,10,12,0,3,7,5,1,0,0,0,1,12,12,8,5,3,4,1,7,4,13,2,13,6,6,11,13,13,3,11,0,1,6,13,2,13,10,0,4,14,7,10,3,3,0,0,7,8,8,6,13,12,10,2,1,9,3,2,14,1,14,3,10,14,6,7,1,5,15,9,2,15,0,15,4,8,9,15,11,5,9,1,15,8,11,4,11,11,14,6,12,9,8,5,1,1,14,9,6,10,4,15,10,12,0,3,7,5,1,0]),((2857,1),[1,5,9,6,14,3,8,0,2,1,0,15,0,12,5,12,3,2,9,15,0,10,14,13,2,13,8,3,8,8,11,11,2,13,11,1,6,9,5,14,9,13,15,7,10,9,5,8,14,1,14,3,3,11,5,0,1,9,14,3,15,2,13,2,10,7,10,5,0,11,13,2,9,0,11,4,11,10,1,10,6,13,9,4,11,12,15,8,7,7,12,11,12,1,5,12,7,7,7,0,0,0,1,5,9,6,14,3,8,0,2,1,0,15,0,12,5,12,3,2,9,15,0,10,14,13,2,13,8,3,8,8,11,11,2,13,11,1,6,9,5,14,9,13,15,7,10,9,5,8,14,1,14,3,3,11,5,0,1,9,14,3,15,2,13,2,10,7,10,5,0,11,13,2,9,0,11,4,11,10,1,10,6,13,9,4,11,12,15,8,7,7,12,11,12,1,5,12,7,7,7,0,0,0,1,5,9,6,14,3,8,0,2,1,0,15,0,12,5,12,3,2,9,15,0,10,14,13,2,13,8,3,8,8,11,11,2,13,11,1,6,9,5,14,9,13,15,7,10,9,5,8,14,1,14,3,3,11,5,0,1,9,14,3,15,2,13,2,10,7,10,5,0,11,13,2,9,0,11,4,11,10,1,10,6,13,9,4,11,12,15,8,7,7,12,11,12,1,5,12,7,7,7,0]),((3061,1),[1,4,2,6,8,12,11,15,12,3,13,12,15,3,15,3,11,3,7,8,9,7,15,4,11,4,6,4,1,10,8,1,11,5,10,5,4,0,14,4,14,5,14,6,13,2,5,4,14,1,14,3,2,4,4,10,10,13,13,14,1,15,11,1,2,1,1,13,1,9,6,11,6,1,2,13,2,8,2,3,8,9,15,13,3,12,3,5,15,0,3,0,4,0,4,15,0,7,3,0,0,0,1,4,2,6,8,12,11,15,12,3,13,12,15,3,15,3,11,3,7,8,9,7,15,4,11,4,6,4,1,10,8,1,11,5,10,5,4,0,14,4,14,5,14,6,13,2,5,4,14,1,14,3,2,4,4,10,10,13,13,14,1,15,11,1,2,1,1,13,1,9,6,11,6,1,2,13,2,8,2,3,8,9,15,13,3,12,3,5,15,0,3,0,4,0,4,15,0,7,3,0,0,0,1,4,2,6,8,12,11,15,12,3,13,12,15,3,15,3,11,3,7,8,9,7,15,4,11,4,6,4,1,10,8,1,11,5,10,5,4,0,14,4,14,5,14,6,13,2,5,4,14,1,14,3,2,4,4,10,10,13,13,14,1,15,11,1,2,1,1,13,1,9,6,11,6,1,2,13,2,8,2,3,8,9,15,13,3,12,3,5,15,0,3,0,4,0,4,15,0,7,3,0]),((6529,1),[9,7,2,7,13,6,13,15,1,0,15,0,13,14,0,11,15,6,1,5,0,14,13,2,13,5,2,15,7,2,2,14,4,15,1,6,9,6,4,11,0,2,10,11,2,7,0,14,1,14,2,7,9,0,9,11,8,12,0,15,2,13,2,11,15,14,13,13,7,15,6,15,0,11,4,11,7,1,1,5,4,1,0,3,0,15,8,7,8,2,12,14,4,8,13,0,8,15,0,0,0,0,9,7,2,7,13,6,13,15,1,0,15,0,13,14,0,11,15,6,1,5,0,14,13,2,13,5,2,15,7,2,2,14,4,15,1,6,9,6,4,11,0,2,10,11,2,7,0,14,1,14,2,7,9,0,9,11,8,12,0,15,2,13,2,11,15,14,13,13,7,15,6,15,0,11,4,11,7,1,1,5,4,1,0,3,0,15,8,7,8,2,12,14,4,8,13,0,8,15,0,0,0,0,9,7,2,7,13,6,13,15,1,0,15,0,13,14,0,11,15,6,1,5,0,14,13,2,13,5,2,15,7,2,2,14,4,15,1,6,9,6,4,11,0,2,10,11,2,7,0,14,1,14,2,7,9,0,9,11,8,12,0,15,2,13,2,11,15,14,13,13,7,15,6,15,0,11,4,11,7,1,1,5,4,1,0,3,0,15,8,7,8,2,12,14,4,8,13,0,8,15,0]),((8161,1),[7,8,14,13,9,14,10,10,2,13,5,4,6,2,3,7,9,14,5,9,13,15,8,9,0,5,3,5,8,4,5,0,10,6,9,9,13,13,8,7,1,3,5,3,3,1,0,15,15,15,15,8,7,1,2,6,1,5,5,13,2,10,11,9,13,12,8,6,1,10,6,2,0,7,6,15,10,12,10,7,11,10,15,5,9,6,6,2,2,7,8,14,12,10,12,12,14,15,0,0,0,0,7,8,14,13,9,14,10,10,2,13,5,4,6,2,3,7,9,14,5,9,13,15,8,9,0,5,3,5,8,4,5,0,10,6,9,9,13,13,8,7,1,3,5,3,3,1,0,15,15,15,15,8,7,1,2,6,1,5,5,13,2,10,11,9,13,12,8,6,1,10,6,2,0,7,6,15,10,12,10,7,11,10,15,5,9,6,6,2,2,7,8,14,12,10,12,12,14,15,0,0,0,0,7,8,14,13,9,14,10,10,2,13,5,4,6,2,3,7,9,14,5,9,13,15,8,9,0,5,3,5,8,4,5,0,10,6,9,9,13,13,8,7,1,3,5,3,3,1,0,15,15,15,15,8,7,1,2,6,1,5,5,13,2,10,11,9,13,12,8,6,1,10,6,2,0,7,6,15,10,12,10,7,11,10,15,5,9,6,6,2,2,7,8,14,12,10,12,12,14,15,0]),((11119,1),[5,8,12,1,14,13,15,9,4,13,2,13,3,8,4,5,6,10,14,12,5,6,13,2,13,4,3,5,13,10,8,10,11,8,0,7,8,7,11,3,14,8,7,14,8,4,2,14,1,14,2,3,10,10,3,12,15,13,11,2,15,0,15,1,10,2,7,4,12,12,14,3,8,11,4,11,6,1,7,11,12,6,12,9,9,14,9,6,9,9,5,12,10,6,0,6,6,1,0,0,0,0,5,8,12,1,14,13,15,9,4,13,2,13,3,8,4,5,6,10,14,12,5,6,13,2,13,4,3,5,13,10,8,10,11,8,0,7,8,7,11,3,14,8,7,14,8,4,2,14,1,14,2,3,10,10,3,12,15,13,11,2,15,0,15,1,10,2,7,4,12,12,14,3,8,11,4,11,6,1,7,11,12,6,12,9,9,14,9,6,9,9,5,12,10,6,0,6,6,1,0,0,0,0,5,8,12,1,14,13,15,9,4,13,2,13,3,8,4,5,6,10,14,12,5,6,13,2,13,4,3,5,13,10,8,10,11,8,0,7,8,7,11,3,14,8,7,14,8,4,2,14,1,14,2,3,10,10,3,12,15,13,11,2,15,0,15,1,10,2,7,4,12,12,14,3,8,11,4,11,6,1,7,11,12,6,12,9,9,14,9,6,9,9,5,12,10,6,0,6,6,1,0]),((13669,1),[4,8,3,3,1,2,14,1,2,2,15,2,13,0,15,4,8,0,7,5,11,15,4,11,4,10,2,10,7,14,15,15,12,6,11,15,8,0,0,7,7,9,4,9,7,4,4,14,1,14,2,2,10,1,4,15,4,12,3,0,4,13,4,11,2,13,6,6,2,5,7,10,1,2,13,2,12,0,12,6,0,14,1,10,8,10,1,6,1,14,9,5,11,2,11,5,6,3,0,0,0,0,4,8,3,3,1,2,14,1,2,2,15,2,13,0,15,4,8,0,7,5,11,15,4,11,4,10,2,10,7,14,15,15,12,6,11,15,8,0,0,7,7,9,4,9,7,4,4,14,1,14,2,2,10,1,4,15,4,12,3,0,4,13,4,11,2,13,6,6,2,5,7,10,1,2,13,2,12,0,12,6,0,14,1,10,8,10,1,6,1,14,9,5,11,2,11,5,6,3,0,0,0,0,4,8,3,3,1,2,14,1,2,2,15,2,13,0,15,4,8,0,7,5,11,15,4,11,4,10,2,10,7,14,15,15,12,6,11,15,8,0,0,7,7,9,4,9,7,4,4,14,1,14,2,2,10,1,4,15,4,12,3,0,4,13,4,11,2,13,6,6,2,5,7,10,1,2,13,2,12,0,12,6,0,14,1,10,8,10,1,6,1,14,9,5,11,2,11,5,6,3,0]),((26317,1),[2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0,0,0,0,2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0,0,0,0,2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0,0,0,0,2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0,0,0,0,2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0,0,0,0,2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0,0,0,0,2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0,0,0,0,2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0,0,0,0,2,5,8,0,1,2,13,2,12,9,7,2,12,14,1,14,2,0,7,6,1,15,4,11,4,10,11,5,4,11,0]),((38737,1),[1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0,0,0,0,1,9,7,10,0,15,15,15,15,14,6,8,5,15,0]),((43691,1),[1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0,0,0,0,1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0,0,0,0,1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0,0,0,0,1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0,0,0,0,1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0,0,0,0,1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0,0,0,0,1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0,0,0,0,1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0,0,0,0,1,6,9,6,8,11,4,11,5,0,15,0,14,14,1,14,1,15,8,7,8,6,13,2,13,3,2,13,2,13,0]),((123931,1),[7,15,6,9,8,5,11,7,15,10,15,14,10,9,4,12,11,13,4,6,5,5,15,6,6,9,12,2,8,8,2,8,8,1,6,9,6,9,2,9,11,4,10,6,8,13,6,11,14,10,1,4,12,3,0,10,12,6,3,14,6,14,3,4,8,8,2,5,5,5,2,8,11,4,11,4,13,4,8,15,1,6,2,2,11,3,7,4,5,15,0,7,14,4,0,6,4,10,3,2,4,15,2,5,5,6,11,14,13,5,0,15,0,14,15,15,2,1,13,14,5,8,0,15,10,15,3,9,14,5,7,7,6,6,4,4,5,0,4,1,13,6,11,14,0,9,15,14,14,1,14,1,14,9,13,8,7,10,3,13,6,1,9,1,12,12,7,6,10,13,11,6,4,7,4,1,4,8,7,14,0,10,6,4,6,9,15,8,7,8,7,4,7,13,2,12,4,10,11,8,10,0,8,3,2,14,1,2,8,14,4,5,12,8,12,5,2,10,6,4,3,7,3,4,6,13,2,13,2,15,2,10,13,3,4,4,0,13,1,9,2,7,13,2,6,0,2,2,4,6,8,5,0,6,13,4,3,7,4,13,12,15,3,2,13,2,13,1,13,3,15,15,12,7,6,2,13,12,13,5,8,0,3,9,5,8,4,6,2,6,14,5,15,15,4,13,12,2,8,1,13,0]),((131071,1),[7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0,0,0,0,0,7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0,0,0,0,0,7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0,0,0,0,0,7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0,0,0,0,0,7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0,0,0,0,0,7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0,0,0,0,0,7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0,0,0,0,0,7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0,0,0,0,0,7,8,7,8,11,4,11,4,13,2,13,2,14,1,14,1,14,9,6,9,6,13,2,13,2,15,0,15,1,0]),((354689,1),[2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0,0,0,0,0,2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0,0,0,0,0,2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0,0,0,0,0,2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0,0,0,0,0,2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0,0,0,0,0,2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0,0,0,0,0,2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0,0,0,0,0,2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0,0,0,0,0,2,12,8,4,12,14,10,6,13,15,7,0,15,15,15,15,15,13,3,7,11,3,1,5,9,2,0,8,15,0]),((2582029,1),[6,1,13,8,15,7,1,7,9,1,3,4,8,14,11,11,3,5,15,3,3,13,11,8,8,12,6,13,13,9,10,9,1,1,5,9,0,4,10,8,9,4,11,2,14,0,11,10,10,5,14,15,5,13,9,10,15,6,9,0,1,4,8,13,7,10,6,3,3,0,1,2,13,2,13,2,11,10,5,12,9,5,0,12,14,14,8,5,10,15,2,4,0,5,5,6,0,3,6,4,10,15,11,7,5,12,6,8,8,14,7,12,9,1,10,8,10,13,10,6,1,10,10,4,2,9,5,6,15,11,6,12,1,5,2,14,12,13,10,15,7,4,3,10,0,6,12,14,1,14,1,14,2,4,3,11,10,13,8,15,9,7,3,1,6,7,0,9,13,1,7,13,5,1,15,9,10,6,14,4,15,11,11,8,10,15,3,3,10,14,6,8,10,7,6,9,4,12,2,9,12,8,7,13,1,3,15,7,12,13,8,7,1,15,6,6,15,5,12,4,5,1,1,15,4,11,4,11,4,9,12,3,14,7,6,14,14,13,0,6,7,9,1,0,5,14,7,3,7,14,5,4,6,9,1,9,9,3,14,4,10,7,0,5,14,7,3,8,10,8,15,8,7,15,12,8,6,0,11,3,8,13,13,4,13,15,7,1,0,10,15,9,1,5,6,1,11,14,8,11,0]),((4260133,1),[3,11,4,13,15,4,14,7,11,8,2,6,12,10,0,2,9,12,15,4,7,3,13,13,10,3,3,12,9,10,8,0,12,5,12,15,7,4,12,15,3,12,8,5,6,5,9,3,3,10,4,13,0,1,4,14,7,8,5,15,7,15,2,10,6,0,8,12,0,10,1,2,13,2,13,2,12,3,15,15,5,5,9,8,14,4,12,9,2,0,5,2,2,11,9,5,11,5,13,11,6,10,0,3,10,12,3,2,10,1,5,14,15,5,9,15,0,3,11,1,7,9,6,14,0,4,3,15,9,2,7,15,3,4,11,10,15,3,0,8,3,10,10,15,13,0,4,14,1,14,1,14,2,1,13,2,15,13,6,12,9,9,10,0,8,10,11,14,4,7,14,13,6,5,5,11,15,8,5,1,14,7,12,6,2,10,7,11,1,5,6,11,1,1,14,6,7,4,7,7,5,1,12,2,14,14,3,3,0,5,10,4,1,6,1,0,12,4,2,6,13,14,11,15,4,11,4,11,4,10,5,14,1,3,7,7,10,12,6,10,11,0,2,3,4,0,13,7,7,9,7,11,13,4,11,14,5,8,14,1,4,8,3,4,0,13,7,8,0,14,5,9,3,5,11,4,15,14,6,2,1,7,4,6,1,1,6,9,12,13,4,14,10,1,12,9,1,11,2,3,0]),((40932193,1),[6,2,12,1,10,13,4,1,4,2,6,3,5,1,15,3,6,2,8,4,2,10,2,4,6,0,0,9,0,7,15,2,0,8,9,8,5,3,12,7,13,7,9,0,15,15,15,15,15,15,15,9,13,3,14,5,2,11,14,11,13,9,12,10,14,0,12,9,13,7,11,13,5,13,11,9,15,15,6,15,8,0,13,15,7,6,7,10,12,3,8,2,8,6,15,0,0,0,0,0,0,0,6,2,12,1,10,13,4,1,4,2,6,3,5,1,15,3,6,2,8,4,2,10,2,4,6,0,0,9,0,7,15,2,0,8,9,8,5,3,12,7,13,7,9,0,15,15,15,15,15,15,15,9,13,3,14,5,2,11,14,11,13,9,12,10,14,0,12,9,13,7,11,13,5,13,11,9,15,15,6,15,8,0,13,15,7,6,7,10,12,3,8,2,8,6,15,0,0,0,0,0,0,0,6,2,12,1,10,13,4,1,4,2,6,3,5,1,15,3,6,2,8,4,2,10,2,4,6,0,0,9,0,7,15,2,0,8,9,8,5,3,12,7,13,7,9,0,15,15,15,15,15,15,15,9,13,3,14,5,2,11,14,11,13,9,12,10,14,0,12,9,13,7,11,13,5,13,11,9,15,15,6,15,8,0,13,15,7,6,7,10,12,3,8,2,8,6,15,0]),((318194713,1),[12,11,4,3,4,8,2,6,11,8,6,1,2,4,9,11,7,0,0,1,12,12,10,12,15,10,9,3,4,13,15,5,3,13,13,0,8,7,0,5,1,11,1,3,12,10,15,6,7,7,10,1,5,12,12,7,1,6,4,15,7,15,12,13,8,14,7,9,1,2,13,2,13,2,13,2,10,0,0,2,0,0,12,9,2,4,11,10,8,9,10,11,15,6,13,2,5,15,10,7,9,4,2,13,15,15,5,5,8,3,5,14,11,1,1,1,8,12,0,13,14,0,1,5,3,4,14,10,7,11,10,1,0,13,3,14,15,2,13,15,6,15,3,4,8,14,1,14,1,14,1,14,2,10,13,2,5,2,10,0,8,9,10,4,3,0,6,7,13,5,1,14,3,10,14,8,14,13,12,7,5,2,15,13,7,1,15,11,2,6,8,14,6,15,12,15,5,10,12,13,8,5,9,8,3,3,14,10,8,15,8,3,1,6,1,10,15,7,0,5,10,15,4,11,4,11,4,11,4,8,1,14,3,14,2,10,11,0,6,9,12,6,11,8,13,13,8,11,4,4,1,8,9,7,6,0,15,14,1,3,7,6,5,4,0,9,2,15,3,6,13,14,15,12,1,15,7,1,6,12,12,5,13,8,2,14,15,2,0,13,4,12,1,5,1,1,6,7,0]),((1326700741,1),[3,0,12,0,1,8,6,0,1,8,6,12,4,2,5,4,3,15,4,11,4,11,4,11,4,10,8,8,4,10,14,9,12,10,14,9,9,10,4,1,15,10,4,14,1,14,1,14,1,14,2,1,2,10,1,15,10,4,1,15,10,4,14,2,4,3,6,2,1,2,13,2,13,2,13,2,12,6,10,2,12,12,11,10,12,12,11,7,12,2,3,13,12,3,0,0,0,0,0,0,0,0,3,0,12,0,1,8,6,0,1,8,6,12,4,2,5,4,3,15,4,11,4,11,4,11,4,10,8,8,4,10,14,9,12,10,14,9,9,10,4,1,15,10,4,14,1,14,1,14,1,14,2,1,2,10,1,15,10,4,1,15,10,4,14,2,4,3,6,2,1,2,13,2,13,2,13,2,12,6,10,2,12,12,11,10,12,12,11,7,12,2,3,13,12,3,0,0,0,0,0,0,0,0,3,0,12,0,1,8,6,0,1,8,6,12,4,2,5,4,3,15,4,11,4,11,4,11,4,10,8,8,4,10,14,9,12,10,14,9,9,10,4,1,15,10,4,14,1,14,1,14,1,14,2,1,2,10,1,15,10,4,1,15,10,4,14,2,4,3,6,2,1,2,13,2,13,2,13,2,12,6,10,2,12,12,11,10,12,12,11,7,12,2,3,13,12,3,0]),((26159806891,1),[2,7,8,14,14,5,3,1,9,8,2,5,11,10,7,13,3,3,3,12,12,9,9,11,4,13,4,8,0,1,6,9,6,9,6,9,6,9,5,5,10,1,15,6,13,0,9,13,5,6,8,12,2,10,12,15,12,11,0,4,9,11,12,2,12,5,6,8,11,4,11,4,11,4,11,4,11,14,9,8,6,14,0,1,1,10,11,14,2,3,5,4,0,1,8,3,14,7,1,11,8,8,0,6,11,5,0,15,0,15,0,15,0,15,0,10,1,13,3,2,6,8,13,12,0,10,5,7,11,15,6,8,10,7,7,5,13,11,10,5,6,6,0,14,14,1,14,1,14,1,14,1,14,4,5,10,13,0,3,4,15,11,6,4,3,13,8,9,11,5,1,5,10,14,7,11,9,6,11,6,6,1,15,8,7,8,7,8,7,8,7,7,3,12,0,1,4,14,14,11,11,7,4,10,10,4,8,14,13,14,9,2,2,11,9,14,0,14,3,8,6,13,2,13,2,13,2,13,2,13,12,11,6,8,12,1,15,3,8,13,12,4,1,7,2,1,15,10,2,0,5,3,9,10,6,2,4,13,3,2,13,2,13,2,13,2,13,2,8,3,11,5,0,8,6,15,10,2,8,7,5,13,13,8,6,12,5,9,3,15,9,12,3,8,4,2,13,0]),((1467129352609,1),[11,4,9,1,9,5,10,9,9,3,3,15,8,8,13,7,8,4,4,11,12,1,3,13,6,12,0,6,12,11,6,0,4,10,6,2,15,13,5,0,15,15,15,15,15,15,15,15,15,15,15,4,11,6,14,6,10,5,6,6,12,12,0,7,7,2,8,7,11,11,4,3,14,12,2,9,3,15,9,3,4,9,15,11,5,9,13,0,2,10,15,0,0,0,0,0,0,0,0,0,0,0,11,4,9,1,9,5,10,9,9,3,3,15,8,8,13,7,8,4,4,11,12,1,3,13,6,12,0,6,12,11,6,0,4,10,6,2,15,13,5,0,15,15,15,15,15,15,15,15,15,15,15,4,11,6,14,6,10,5,6,6,12,12,0,7,7,2,8,7,11,11,4,3,14,12,2,9,3,15,9,3,4,9,15,11,5,9,13,0,2,10,15,0,0,0,0,0,0,0,0,0,0,0,11,4,9,1,9,5,10,9,9,3,3,15,8,8,13,7,8,4,4,11,12,1,3,13,6,12,0,6,12,11,6,0,4,10,6,2,15,13,5,0,15,15,15,15,15,15,15,15,15,15,15,4,11,6,14,6,10,5,6,6,12,12,0,7,7,2,8,7,11,11,4,3,14,12,2,9,3,15,9,3,4,9,15,11,5,9,13,0,2,10,15,0]),((2879347902817,1),[5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0,0,0,0,0,0,0,0,0,0,0,5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0,0,0,0,0,0,0,0,0,0,0,5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0,0,0,0,0,0,0,0,0,0,0,5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0,0,0,0,0,0,0,0,0,0,0,5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0,0,0,0,0,0,0,0,0,0,0,5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0,0,0,0,0,0,0,0,0,0,0,5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0,0,0,0,0,0,0,0,0,0,0,5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0,0,0,0,0,0,0,0,0,0,0,5,12,0,1,9,0,15,15,15,15,15,15,15,15,15,15,15,10,3,15,14,6,15,0]),((27439122228481,1),[9,10,7,9,13,1,15,4,15,13,13,9,4,0,11,8,10,3,10,8,0,9,2,4,8,15,1,6,9,6,9,6,9,6,9,6,9,6,4,9,5,9,10,13,9,12,1,7,10,9,15,6,3,10,4,4,12,2,9,2,0,4,4,15,0,11,4,11,4,11,4,11,4,11,4,11,7,1,14,9,11,15,12,8,8,10,12,1,9,11,7,9,7,4,3,5,4,13,9,4,6,15,1,0,15,0,15,0,15,0,15,0,15,0,13,13,10,1,11,6,11,2,5,1,3,5,12,8,13,9,13,12,7,11,14,15,12,12,5,15,0,14,1,14,1,14,1,14,1,14,1,14,2,7,12,5,11,11,3,13,6,13,15,11,11,2,2,9,10,8,5,8,9,14,11,0,6,7,0,15,8,7,8,7,8,7,8,7,8,7,8,2,11,3,11,8,15,7,13,15,9,8,11,13,8,1,12,2,6,10,4,7,3,14,6,3,0,14,13,2,13,2,13,2,13,2,13,2,13,5,3,12,11,10,1,10,10,6,12,10,3,7,13,5,11,5,6,1,7,2,15,7,6,5,0,15,2,13,2,13,2,13,2,13,2,13,2,11,15,8,3,9,8,9,4,3,3,1,7,10,10,11,11,11,14,5,13,13,1,10,14,4,0,15,0]),((737539985835313,1),[5,11,15,3,14,14,11,8,3,0,5,9,4,2,11,14,8,4,0,14,2,1,11,14,5,5,13,8,6,6,15,14,11,10,11,7,12,0,15,15,15,15,15,15,15,15,15,15,15,15,15,10,4,0,12,1,1,4,7,12,15,10,6,11,13,4,1,7,11,15,1,13,14,4,1,10,10,2,7,9,9,0,1,4,5,4,8,3,15,0,0,0,0,0,0,0,0,0,0,0,0,0,5,11,15,3,14,14,11,8,3,0,5,9,4,2,11,14,8,4,0,14,2,1,11,14,5,5,13,8,6,6,15,14,11,10,11,7,12,0,15,15,15,15,15,15,15,15,15,15,15,15,15,10,4,0,12,1,1,4,7,12,15,10,6,11,13,4,1,7,11,15,1,13,14,4,1,10,10,2,7,9,9,0,1,4,5,4,8,3,15,0,0,0,0,0,0,0,0,0,0,0,0,0,5,11,15,3,14,14,11,8,3,0,5,9,4,2,11,14,8,4,0,14,2,1,11,14,5,5,13,8,6,6,15,14,11,10,11,7,12,0,15,15,15,15,15,15,15,15,15,15,15,15,15,10,4,0,12,1,1,4,7,12,15,10,6,11,13,4,1,7,11,15,1,13,14,4,1,10,10,2,7,9,9,0,1,4,5,4,8,3,15,0]),((12458723489217613,1),[5,7,1,8,8,6,14,4,6,5,12,12,1,12,0,4,8,9,14,11,9,11,12,8,9,3,14,12,0,2,6,7,6,5,14,14,4,4,3,3,13,5,14,11,7,2,3,2,14,6,0,14,0,2,4,4,15,3,1,5,2,0,1,2,13,2,13,2,13,2,13,2,13,2,13,2,11,13,0,12,11,1,1,9,11,9,5,15,12,11,13,1,11,0,5,7,14,11,14,0,10,13,13,7,13,2,3,8,15,9,5,7,4,1,12,5,13,13,5,7,15,6,4,6,1,9,4,15,5,2,4,1,9,6,0,13,8,10,12,14,1,14,1,14,1,14,1,14,1,14,1,14,2,3,8,15,10,6,8,12,6,4,7,10,13,15,13,14,6,6,11,12,13,7,13,10,10,7,5,12,13,14,4,4,9,4,7,13,0,2,6,1,5,11,7,12,13,5,4,1,4,12,7,14,15,14,4,2,6,13,4,15,7,0,1,15,4,11,4,11,4,11,4,11,4,11,4,11,4,9,14,14,14,9,2,15,11,9,11,4,1,10,13,11,3,9,2,3,9,12,13,12,2,8,15,11,9,11,4,1,10,13,11,3,9,2,3,10,7,11,15,3,9,13,8,2,7,15,11,3,1,3,4,2,3,7,7,14,15,6,12,11,0]),((238495197879143209,1),[4,8,12,11,14,14,8,4,1,6,10,3,0,15,3,5,8,10,15,13,11,0,0,1,9,0,3,7,0,14,4,7,8,5,1,15,12,8,7,9,1,2,6,8,3,2,15,12,4,2,7,8,8,11,11,6,7,2,0,15,5,1,2,13,2,13,2,13,2,13,2,13,2,13,2,13,1,10,15,10,3,1,8,12,2,7,8,4,6,9,5,15,12,10,6,13,12,1,2,12,12,9,1,15,6,9,9,11,4,11,14,5,3,11,0,14,14,8,9,3,2,0,6,14,1,12,8,15,0,10,3,15,9,0,10,9,5,8,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,6,6,14,10,0,12,10,2,3,4,12,1,2,13,5,3,10,9,1,11,12,14,1,15,10,14,5,5,2,12,6,5,10,3,3,13,14,6,9,7,3,0,8,6,5,1,1,10,6,0,9,6,10,9,13,4,9,0,2,13,6,15,4,11,4,11,4,11,4,11,4,11,4,11,4,11,3,9,1,8,4,15,10,10,4,5,10,2,8,7,7,13,14,8,8,11,13,15,4,10,14,7,3,13,8,7,11,9,6,10,0,3,5,9,2,13,0,6,11,1,3,14,8,12,3,10,10,13,2,8,5,13,10,14,12,7,7,7,0]),((75582488424179347083438319,1),[3,13,10,9,2,13,2,13,2,13,2,13,2,5,7,8,0,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,10,6,5,12,1,14,1,14,1,14,1,14,1,10,4,3,8,11,4,11,4,11,4,11,4,11,4,11,4,11,4,11,4,11,4,11,4,11,5,10,11,5,9,6,9,6,9,6,9,6,9,4,10,9,4,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,3,4,14,2,5,2,13,2,13,2,13,2,13,1,13,12,2,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,2,1,15,8,11,0,15,0,15,0,15,0,15,0,7,5,9,14,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,8,8,3,13,15,15,15,15,15,15,15,15,15,12,2,5,6,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,3,12,9,7,7,8,7,8,7,8,7,8,7,6,8,11,2,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,1,6,12,4,3,4,11,4,11,4,11,4,11,3,11,14,1,0]),((39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721,1),[15,0,14,1,14,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,14,1,14,0,15,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0,15,1,14,1,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,1,14,1,15,0,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,3),(5,1),(7,1),(13,1),(17,1),(19,1),(37,1),(73,1),(103,1),(109,1),(137,1),(241,1),(307,1),(409,1),(433,1),(613,1),(919,1),(953,1),(2143,1),(2857,1),(3061,1),(6529,1),(8161,1),(11119,1),(13669,1),(26317,1),(38737,1),(43691,1),(123931,1),(131071,1),(354689,1),(2582029,1),(4260133,1),(40932193,1),(318194713,1),(1326700741,1),(26159806891,1),(1467129352609,1),(2879347902817,1),(27439122228481,1),(737539985835313,1),(12458723489217613,1),(238495197879143209,1),(75582488424179347083438319,1),(39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 73)
    · exact (by norm_num : Nat.Prime 103)
    · exact (by norm_num : Nat.Prime 109)
    · exact (by norm_num : Nat.Prime 137)
    · exact (by norm_num : Nat.Prime 241)
    · exact (by norm_num : Nat.Prime 307)
    · exact (by norm_num : Nat.Prime 409)
    · exact (by norm_num : Nat.Prime 433)
    · exact (by norm_num : Nat.Prime 613)
    · exact (by norm_num : Nat.Prime 919)
    · exact (by norm_num : Nat.Prime 953)
    · exact (by norm_num : Nat.Prime 2143)
    · exact (by norm_num : Nat.Prime 2857)
    · exact (by norm_num : Nat.Prime 3061)
    · exact (by norm_num : Nat.Prime 6529)
    · exact (by norm_num : Nat.Prime 8161)
    · exact (by norm_num : Nat.Prime 11119)
    · exact (by norm_num : Nat.Prime 13669)
    · exact prime_26317
    · exact prime_38737
    · exact prime_43691
    · exact prime_123931
    · exact prime_131071
    · exact prime_354689
    · exact prime_2582029
    · exact prime_4260133
    · exact prime_40932193
    · exact prime_318194713
    · exact prime_1326700741
    · exact prime_26159806891
    · exact prime_1467129352609
    · exact prime_2879347902817
    · exact prime_27439122228481
    · exact prime_737539985835313
    · exact prime_12458723489217613
    · exact prime_238495197879143209
    · exact prime_75582488424179347083438319
    · exact prime_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 : Nat.Prime 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 := by
  apply hex_certificate (g := 11) [15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0] [((2,4),[7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8]),((3,1),[5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0]),((5,1),[3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]),((257,1),[15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0,0,0,15,0]),((317,1),[12,2,9,3,11,12,14,12,9,2,1,15,7,2,10,0,10,8,11,12,1,13,13,5,2,6,11,7,4,5,6,7,5,2,5,3,2,1,13,14,13,7,9,2,14,14,2,15,9,9,6,4,1,7,5,15,3,14,15,1,6,10,8,13,4,7,0,4,12,12,4,4,9,8,9,5,5,10,6,6,8,3,9,6,2,9,2,3,7,12,5,1,8,4,6,4,14,6,1,12,3,7,10,12,12,5,12,14,11,0,12,15,7,15,8,12,7,8,4,7,13,3,8,9,3,13,5,3,15,0,9,11,13,0,4,14,4,9,7,1,0,3,2,14,12,10,10,7,1,14,10,3,14,3,11,0,0,0,12,2,9,3,11,12,14,12,9,2,1,15,7,2,10,0,10,8,11,12,1,13,13,5,2,6,11,7,4,5,6,7,5,2,5,3,2,1,13,14,13,7,9,2,14,14,2,15,9,9,6,4,1,7,5,15,3,14,15,1,6,10,8,13,4,7,0,4,12,12,4,4,9,8,9,5,5,10,6,6,8,3,9,6,2,9,2,3,7,12,5,1,8,4,6,4,14,6,1,12,3,7,10,12,12,5,12,14,11,0,12,15,7,15,8,12,7,8,4,7,13,3,8,9,3,13,5,3,15,0,9,11,13,0,4,14,4,9,7,1,0,3,2,14,12,10,10,7,1,14,10,3,14,3,11,0]),((2687,1),[1,6,15,4,8,15,12,3,1,13,5,6,11,1,7,13,2,15,0,15,3,12,15,8,2,14,9,5,4,9,11,12,7,2,0,9,6,13,2,13,8,8,15,15,6,12,3,9,10,2,8,7,15,3,2,1,14,9,6,10,2,1,0,13,14,7,8,2,5,4,1,14,15,5,5,2,14,1,14,3,5,1,2,10,13,14,1,3,11,7,4,12,15,9,11,4,13,2,13,5,11,1,6,4,12,11,3,6,7,13,10,9,0,2,7,8,11,4,11,10,7,1,13,8,10,5,7,12,0,10,6,1,1,4,0,0,7,8,8,3,15,2,12,0,5,10,0,7,2,3,13,1,3,7,1,0,0,0,1,6,15,4,8,15,12,3,1,13,5,6,11,1,7,13,2,15,0,15,3,12,15,8,2,14,9,5,4,9,11,12,7,2,0,9,6,13,2,13,8,8,15,15,6,12,3,9,10,2,8,7,15,3,2,1,14,9,6,10,2,1,0,13,14,7,8,2,5,4,1,14,15,5,5,2,14,1,14,3,5,1,2,10,13,14,1,3,11,7,4,12,15,9,11,4,13,2,13,5,11,1,6,4,12,11,3,6,7,13,10,9,0,2,7,8,11,4,11,10,7,1,13,8,10,5,7,12,0,10,6,1,1,4,0,0,7,8,8,3,15,2,12,0,5,10,0,7,2,3,13,1,3,7,1,0]),((504337,1),[1,15,4,15,1,15,0,4,6,7,2,2,5,1,9,0,7,1,1,9,14,10,7,5,0,0,10,12,0,10,1,2,11,15,8,1,7,5,6,3,8,15,6,0,7,10,1,7,7,15,12,10,2,1,5,5,9,9,14,4,10,12,10,11,11,9,8,1,14,6,7,0,14,0,15,15,15,15,15,14,0,11,0,14,0,15,11,9,8,13,13,10,14,6,15,8,14,14,6,1,5,8,10,15,15,5,3,15,5,14,13,4,0,7,14,8,10,9,12,7,0,9,15,8,5,14,8,8,0,3,5,13,14,10,10,6,6,1,11,5,3,5,4,4,6,7,14,1,9,8,15,1,15,0,0,0,0,0,1,15,4,15,1,15,0,4,6,7,2,2,5,1,9,0,7,1,1,9,14,10,7,5,0,0,10,12,0,10,1,2,11,15,8,1,7,5,6,3,8,15,6,0,7,10,1,7,7,15,12,10,2,1,5,5,9,9,14,4,10,12,10,11,11,9,8,1,14,6,7,0,14,0,15,15,15,15,15,14,0,11,0,14,0,15,11,9,8,13,13,10,14,6,15,8,14,14,6,1,5,8,10,15,15,5,3,15,5,14,13,4,0,7,14,8,10,9,12,7,0,9,15,8,5,14,8,8,0,3,5,13,14,10,10,6,6,1,11,5,3,5,4,4,6,7,14,1,9,8,15,1,15,0]),((994769,1),[15,13,15,9,4,2,8,6,4,6,11,11,12,0,15,13,7,6,8,13,7,14,4,10,2,0,13,9,13,12,14,4,1,11,11,10,15,8,6,2,3,3,7,4,12,4,10,13,5,5,11,2,14,8,13,14,14,10,12,9,5,5,1,13,7,14,0,14,0,11,9,2,0,15,15,15,15,15,15,0,2,0,6,11,13,7,9,11,9,4,4,3,15,0,2,8,9,7,2,8,1,11,5,13,15,2,6,2,3,1,11,14,4,4,5,0,7,9,13,12,12,8,11,3,11,5,2,10,10,4,13,1,7,2,1,1,5,3,6,10,10,14,2,8,1,15,1,15,4,6,13,15,0,0,0,0,0,0,15,13,15,9,4,2,8,6,4,6,11,11,12,0,15,13,7,6,8,13,7,14,4,10,2,0,13,9,13,12,14,4,1,11,11,10,15,8,6,2,3,3,7,4,12,4,10,13,5,5,11,2,14,8,13,14,14,10,12,9,5,5,1,13,7,14,0,14,0,11,9,2,0,15,15,15,15,15,15,0,2,0,6,11,13,7,9,11,9,4,4,3,15,0,2,8,9,7,2,8,1,11,5,13,15,2,6,2,3,1,11,14,4,4,5,0,7,9,13,12,12,8,11,3,11,5,2,10,10,4,13,1,7,2,1,1,5,3,6,10,10,14,2,8,1,15,1,15,4,6,13,15,0]),((202029703,1),[1,4,0,2,3,0,9,3,3,10,8,1,7,10,5,10,5,10,5,10,8,2,5,14,11,11,8,0,12,15,5,13,4,15,0,15,0,15,0,15,5,15,1,7,13,1,5,11,15,9,1,4,15,8,7,8,7,8,7,9,1,8,8,9,15,13,1,2,4,12,8,4,4,11,4,11,4,11,4,12,8,11,6,14,5,4,7,14,15,3,6,2,15,0,15,0,15,0,15,3,7,1,3,7,0,3,5,8,4,1,2,0,3,12,3,12,3,12,4,1,3,12,12,8,6,1,0,10,13,12,9,10,13,2,13,2,13,2,13,12,13,3,14,11,1,12,7,0,1,3,9,0,0,0,0,0,0,0,1,4,0,2,3,0,9,3,3,10,8,1,7,10,5,10,5,10,5,10,8,2,5,14,11,11,8,0,12,15,5,13,4,15,0,15,0,15,0,15,5,15,1,7,13,1,5,11,15,9,1,4,15,8,7,8,7,8,7,9,1,8,8,9,15,13,1,2,4,12,8,4,4,11,4,11,4,11,4,12,8,11,6,14,5,4,7,14,15,3,6,2,15,0,15,0,15,0,15,3,7,1,3,7,0,3,5,8,4,1,2,0,3,12,3,12,3,12,4,1,3,12,12,8,6,1,0,10,13,12,9,10,13,2,13,2,13,2,13,12,13,3,14,11,1,12,7,0,1,3,9,0]),((286297736737,1),[3,9,13,5,2,7,5,10,3,10,8,8,3,0,7,11,7,14,4,14,2,3,8,2,8,3,3,12,14,14,1,1,11,0,4,15,7,4,11,4,2,3,14,0,14,0,15,13,7,8,3,13,7,7,12,15,5,14,12,5,9,14,8,0,14,8,5,12,10,14,7,11,14,12,1,7,2,2,9,4,5,9,12,4,13,6,12,7,0,1,5,5,4,8,1,14,0,14,8,9,14,5,13,3,4,3,12,6,3,11,12,1,15,2,11,5,2,4,7,10,14,14,7,13,10,1,5,7,2,5,1,4,2,5,11,9,9,13,3,15,8,8,14,0,15,4,9,4,12,3,12,3,12,3,12,3,12,3,8,9,14,14,9,12,6,9,8,9,3,11,9,3,4,8,4,5,7,5,10,0,4,1,4,0,8,6,13,5,11,2,1,3,7,4,4,15,0,15,9,15,14,2,14,2,12,6,4,11,8,6,4,11,15,4,6,4,15,14,2,5,4,2,13,11,6,7,1,5,4,7,13,7,10,12,10,1,2,15,6,9,15,14,14,12,15,12,12,2,6,14,7,11,10,5,11,5,3,9,13,13,15,0,7,15,15,13,8,8,0,1,13,1,0,14,9,15,4,8,13,5,4,6,2,2,6,12,9,14,10,15,9,14,0,10,2,6,8,4,3,10,14,2,12,15,2,15,0]),((1113491139767,1),[14,13,14,10,8,14,11,2,12,5,10,5,10,5,10,5,10,5,10,7,8,1,7,10,12,3,0,11,3,0,15,0,15,0,15,0,15,0,15,4,10,8,9,11,2,11,11,12,0,7,8,7,8,7,8,7,8,7,8,14,15,6,13,11,15,13,1,13,11,4,11,4,11,4,11,4,11,4,12,3,9,3,5,13,9,15,14,1,0,15,0,15,0,15,0,15,0,15,2,12,12,12,6,0,14,5,6,7,12,3,12,3,12,3,12,3,12,3,15,15,3,14,6,7,7,0,7,5,2,13,2,13,2,13,2,13,2,13,10,4,2,2,7,4,8,6,9,0,0,0,0,0,0,0,0,0,0,0,14,13,14,10,8,14,11,2,12,5,10,5,10,5,10,5,10,5,10,7,8,1,7,10,12,3,0,11,3,0,15,0,15,0,15,0,15,0,15,4,10,8,9,11,2,11,11,12,0,7,8,7,8,7,8,7,8,7,8,14,15,6,13,11,15,13,1,13,11,4,11,4,11,4,11,4,11,4,12,3,9,3,5,13,9,15,14,1,0,15,0,15,0,15,0,15,0,15,2,12,12,12,6,0,14,5,6,7,12,3,12,3,12,3,12,3,12,3,15,15,3,14,6,7,7,0,7,5,2,13,2,13,2,13,2,13,2,13,10,4,2,2,7,4,8,6,9,0]),((381364611866507317969,1),[11,10,7,8,7,8,7,8,7,7,0,3,8,7,8,7,8,7,8,8,15,12,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,5,8,14,9,6,9,6,9,6,9,12,6,10,5,10,5,10,5,10,5,4,8,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,10,2,3,14,1,14,1,14,1,14,0,6,12,15,0,15,0,15,0,15,2,6,5,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,13,14,15,8,0,0,0,0,0,0,0,5,13,3,12,3,12,3,12,3,11,13,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,10,7,8,7,8,7,8,7,7,0,3,8,7,8,7,8,7,8,8,15,12,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,5,8,14,9,6,9,6,9,6,9,12,6,10,5,10,5,10,5,10,5,4,8,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,10,2,3,14,1,14,1,14,1,14,0,6,12,15,0,15,0,15,0,15,2,6,5,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,13,14,15,8,0,0,0,0,0,0,0,5,13,3,12,3,12,3,12,3,11,13,15,0]),((201487636602438195784363,1),[5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,9,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,7,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,4,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,13,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,10,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,9,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,7,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,15,0,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,4,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,14,1,13,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,10,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,2,13,0]),((604462909806215075725313,1),[1,14,1,14,1,14,1,14,1,14,5,10,5,10,5,10,5,10,5,10,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,1,14,1,14,1,14,1,14,1,13,2,13,2,13,2,13,2,13,2,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,14,1,14,1,14,1,14,1,14,2,1,14,1,14,1,14,1,14,1,14,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,9,14,1,14,1,14,1,14,1,14,0,15,0,15,0,15,0,15,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,14,1,14,1,14,1,14,1,14,5,10,5,10,5,10,5,10,5,10,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,9,6,1,14,1,14,1,14,1,14,1,13,2,13,2,13,2,13,2,13,2,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,14,1,14,1,14,1,14,1,14,2,1,14,1,14,1,14,1,14,1,14,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,10,5,9,14,1,14,1,14,1,14,1,14,0,15,0,15,0,15,0,15,0,15,0]),((471211668918301561515489208246219513333426679953187468148445645729,1),[3,5,13,9,3,10,14,5,13,9,1,10,15,4,1,0,12,12,10,6,6,14,1,1,14,13,10,5,15,9,2,13,7,13,9,5,5,1,0,5,10,15,3,10,2,4,5,12,4,14,4,15,0,1,9,14,11,9,10,9,4,3,6,0,4,14,6,10,12,9,0,5,15,9,2,10,0,2,2,10,11,7,0,0,15,8,4,8,11,10,1,14,10,5,13,7,3,15,1,1,15,8,13,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,12,3,8,13,14,10,8,8,13,13,14,10,10,8,12,15,11,2,15,7,1,13,5,5,11,1,13,6,1,13,12,10,9,6,4,6,2,14,7,2,11,14,1,4,8,9,9,15,6,7,7,5,7,4,12,2,2,5,0,10,1,10,8,0,6,3,7,5,5,8,15,10,11,13,12,10,9,9,12,1,9,9,0,12,12,2,12,11,7,11,0,9,10,5,1,13,14,12,8,4,11,1,12,10,15,0]),((15652605325219818652993083172107461429783643502979960839389487552451781198261880337,1),[7,4,12,15,9,4,5,12,14,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,8,11,3,0,6,11,10,3,1,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,4,12,15,9,4,5,12,14,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,8,11,3,0,6,11,10,3,1,15,0]),((514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977,1),[1,1,9,12,15,13,5,3,1,11,6,15,8,7,6,0,5,12,11,11,5,4,5,4,8,6,3,9,10,6,9,7,1,3,8,3,1,13,9,10,5,2,12,15,15,7,7,14,0,1,5,0,3,10,14,13,11,4,11,14,2,3,0,4,2,9,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,7,8,6,6,13,11,7,11,2,5,5,13,0,8,15,1,1,8,1,11,11,13,2,4,2,3,15,2,3,14,13,1,14,1,6,4,15,5,5,10,13,14,2,5,10,8,8,0,15,10,7,7,2,8,3,13,8,10,12,3,11,10,5,5,7,4,4,15,0])] (by decide +kernel)
  · change ∀ t ∈ ([(2,4),(3,1),(5,1),(257,1),(317,1),(2687,1),(504337,1),(994769,1),(202029703,1),(286297736737,1),(1113491139767,1),(381364611866507317969,1),(201487636602438195784363,1),(604462909806215075725313,1),(471211668918301561515489208246219513333426679953187468148445645729,1),(15652605325219818652993083172107461429783643502979960839389487552451781198261880337,1),(514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977,1)] : List (ℕ × ℕ)), Nat.Prime t.1
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 257)
    · exact (by norm_num : Nat.Prime 317)
    · exact (by norm_num : Nat.Prime 2687)
    · exact prime_504337
    · exact prime_994769
    · exact prime_202029703
    · exact prime_286297736737
    · exact prime_1113491139767
    · exact prime_381364611866507317969
    · exact prime_201487636602438195784363
    · exact prime_604462909806215075725313
    · exact prime_471211668918301561515489208246219513333426679953187468148445645729
    · exact prime_15652605325219818652993083172107461429783643502979960839389487552451781198261880337
    · exact prime_514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977
  · decide +kernel
  · decide +kernel



set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
/-- The next possible prime divisor of the odd part of the exponent is at least 353.
The witnesses divide 2^(4*r)+1 for each odd prime r in the range.
Each certificate forces a second contribution to the simple factor 3,
either directly or along a chain of successors. Candidate factors come from FactorDB and the Cunningham 2+(4k) table at
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt . -/
theorem odd_prime_divisor_lower_353 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    ∀ r : ℕ, r.Prime → r ∣ m → 353 ≤ r := by
  have mo := Nat.odd_iff.mp om
  have ha : padicValNat 2 n % 8 = 4 := by omega
  obtain ⟨seed,_,step,reject⟩ := arithmetic_context h rep ha h7 present
  have lift {r : ℕ} (hd : r ∣ m) : 2^(4*r)+1 ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨u,hu⟩ := hd
    have odd := (Nat.odd_mul.mp (hu ▸ om)).2
    rw [eq,hu, ← Nat.mul_assoc,pow_mul 2 (4*r) u]
    simpa using odd.nat_add_dvd_pow_add_pow (2^(4*r)) 1
  have ban {D : ℕ} (hr : D%3=2)
      (h2 : ¬ 2 ∣ D) (h5 : ¬ 5 ∣ D) (h11 : ¬ 11 ∣ D) (h17 : ¬ 17 ∣ D)
      (all : ∀ q, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ D → q ∣ n) : False := by
    obtain ⟨q,qp,qd,rem⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 D hr
    have q2 : q ≠ 2 := fun e => h2 (e ▸ qd)
    have q17 : q ≠ 17 := fun e => h17 (e ▸ qd)
    exact reject q qp q2 (fun e => h5 (e ▸ qd)) (fun e => h11 (e ▸ qd)) q17
      (all q qp q2 q17 qd) rem
  have negSeed {r D : ℕ} (hd : r ∣ m) (w : D ∣ 2^(4*r)+1)
      (hr : D%3=2) (h2 : ¬2∣D) (h5 : ¬5∣D) (h11 : ¬11∣D) (h17 : ¬17∣D) : False :=
    ban hr h2 h5 h11 h17 (fun _ _ _ _ d => d.trans (w.trans ((lift hd).trans seed)))
  have negChild {p D : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (p17 : p ≠ 17) (pn : p ∣ n)
      (w : D ∣ p+1) (hr : D%3=2) (h2 : ¬2∣D) (h5 : ¬5∣D) (h11 : ¬11∣D) (h17 : ¬17∣D) : False :=
    ban hr h2 h5 h11 h17 (fun q qp q2 q17 d => step q p qp q2 q17 pp p2 p17 pn (d.trans w))
  intro r rp rd
  by_contra! lt
  have small (dv : r ∣ 4849845) : False := by
    have v := Nat.dvd_gcd (rd.trans (eq ▸ dvd_mul_left m 4)) dv
    rw [hc.gcd_eq_one] at v
    exact rp.not_dvd_one v
  have tab : ∀ i : Fin 353, i.val.Prime → ¬ 2 ∣ i.val → (i.val ∣ 4849845 ∨ i.val ∈ ([23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349] : List ℕ)) := by decide +kernel
  have ro := Nat.odd_iff.mp ((Nat.odd_mul.mp (show Odd (r*(m/r)) by rwa [Nat.mul_div_cancel' rd])).1)
  have alt := tab ⟨r,lt⟩ rp (by change ¬ 2 ∣ r; omega)
  change r ∣ 4849845 ∨ r ∈ ([23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349] : List ℕ) at alt
  rcases alt with div | listed
  · exact small div
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have v0 : 291280009243618888211558641 ∣ n := (show 291280009243618888211558641 ∣ 2^(4*23)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 135667172247150443) prime_291280009243618888211558641 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 59393) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 290657) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 20988936657440586486151264256610222593863921 ∣ n := (show 20988936657440586486151264256610222593863921 ∣ 2^(4*37)+1 by decide +kernel).trans ((lift rd).trans seed)
    have v1 := step 11855874553 20988936657440586486151264256610222593863921 prime_11855874553 (by decide) (by decide) prime_20988936657440586486151264256610222593863921 (by decide) (by decide) v0 (by decide)
    have v2 := step 160214521 11855874553 prime_160214521 (by decide) (by decide) prime_11855874553 (by decide) (by decide) v1 (by decide)
    have v3 := step 56533 160214521 prime_56533 (by decide) (by decide) prime_160214521 (by decide) (by decide) v2 (by decide)
    exact negChild (D := 23) prime_56533 (by decide) (by decide) v3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 13121) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 64082150767423457) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 23592342593) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 10920513604018498900801 ∣ n := (show 10920513604018498900801 ∣ 2^(4*53)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 53819) prime_10920513604018498900801 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1889) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 977) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 75041) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2273) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 19602880710043505617 ∣ n := (show 19602880710043505617 ∣ 2^(4*73)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 29) prime_19602880710043505617 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 994769) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 14767689550320172808742174828062347720350769 ∣ n := (show 14767689550320172808742174828062347720350769 ∣ 2^(4*83)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 1362551) prime_14767689550320172808742174828062347720350769 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 ∣ n := (show 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 ∣ 2^(4*89)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 2339) prime_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 25507121) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 4126631533969610752526181761) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 40151873) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 4209809) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 598193) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 9041) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 17664039857) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1271332666556177) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 15164972751718165538717288739219937057169) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 6673 ∣ n := (show 6673 ∣ 2^(4*139)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 47) (by decide +kernel : Nat.Prime 6673) (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 ∣ n := (show 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 ∣ 2^(4*149)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 83) prime_15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2417) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 118528721) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2609) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 670297921 ∣ n := (show 670297921 ∣ 2^(4*167)+1 by decide +kernel).trans ((lift rd).trans seed)
    have v1 := step 643 670297921 (by decide +kernel : Nat.Prime 643) (by decide) (by decide) prime_670297921 (by decide) (by decide) v0 (by decide)
    exact negChild (D := 23) (by decide +kernel : Nat.Prime 643) (by decide) (by decide) v1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 ∣ n := (show 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 ∣ 2^(4*173)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 64763) prime_1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 22562882829685667659941188646849469227356664645922433) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2897) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 264476244523458034906978299417485309897059948654792106081) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 43464340002838801 ∣ n := (show 43464340002838801 ∣ 2^(4*193)+1 by decide +kernel).trans ((lift rd).trans seed)
    have v1 := step 701037741981271 43464340002838801 prime_701037741981271 (by decide) (by decide) prime_43464340002838801 (by decide) (by decide) v0 (by decide)
    exact negChild (D := 977) prime_701037741981271 (by decide) (by decide) v1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 72497) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 8214796852906477415899530941807101361) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 91185761) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1345517777) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 83537) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 9176027840820822557769652003161198049458738352529) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 74561) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 765459043457) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1602657713) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 ∣ n := (show 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 ∣ 2^(4*251)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 1112148436563513470326135543934819) prime_10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 2685107860437307121) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 22625271329336833 ∣ n := (show 22625271329336833 ∣ 2^(4*263)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 626010495527) prime_22625271329336833 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 4037153) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 4337) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 476041121) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 205107521) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 275814838289) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 9377) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 ∣ n := (show 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 ∣ 2^(4*307)+1 by decide +kernel).trans ((lift rd).trans seed)
    have v1 := step 371851 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 prime_371851 (by decide) (by decide) prime_271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 (by decide) (by decide) v0 (by decide)
    exact negChild (D := 7151) prime_371851 (by decide) (by decide) v1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 8778793553) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 5009) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 ∣ n := (show 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 ∣ 2^(4*317)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 1658432609) prime_298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 1085681) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 5114319759089) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact negSeed (D := 38938258001) rd (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v0 : 150769 ∣ n := (show 150769 ∣ 2^(4*349)+1 by decide +kernel).trans ((lift rd).trans seed)
    exact negChild (D := 15077) prime_150769 (by decide) (by decide) v0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem odd_prime_divisor_lower {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    ∀ r : ℕ, r.Prime → r ∣ m → 251 ≤ r := by
  intro r rp rd
  exact (by decide : 251 ≤ 353).trans (odd_prime_divisor_lower_353 h rep eq om hc h7 present r rp rd)

/-- If the quotient of two successive factors is squarefree as part of the
whole seed, its prime factors have the full prime-power order. -/
private lemma component_spacing {r j q U : ℕ} (hr : r.Prime) (ro : Odd r)
    (qp : q.Prime) (qd : q ∣ U)
    (eq : 16^(r^(j+1))+1 = (16^(r^j)+1)*U)
    (sq : Squarefree (16^(r^(j+1))+1)) :
    r^(j+1) ∣ q-1 ∧ 8 ∣ q-1 ∧ orderOf (-(16 : ZMod q)) = r^(j+1) := by
  have rpos := hr.pos
  have qx : q ∣ 16^(r^(j+1))+1 := by rw [eq]; exact qd.mul_left _
  have no : ¬ q ∣ 16^(r^j)+1 := by
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp sq q qp (eq ▸ Nat.mul_dvd_mul h qd)
  have q2 : q ≠ 2 := by
    rintro rfl
    have ev : 2 ∣ 16^(r^(j+1)) := (by decide : 2 ∣ 16).trans (dvd_pow_self _ (by positivity))
    omega
  have : Fact q.Prime := ⟨qp⟩
  let g : ZMod q := -(16 : ZMod q)
  have pow_one (b : ℕ) (bo : Odd b) : g^b = 1 ↔ q ∣ 16^b+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    dsimp [g]
    rw [bo.neg_pow]
    constructor <;> intro h <;> linear_combination -h
  have full := orderOf_dvd_of_pow_eq_one ((pow_one _ ro.pow).mpr qx)
  obtain ⟨i,hi,eqi⟩ := (Nat.dvd_prime_pow hr).mp full
  have oi : i = j+1 := by
    by_contra hn
    have dd : orderOf g ∣ r^j := eqi ▸ Nat.pow_dvd_pow r (by omega)
    obtain ⟨k,hk⟩ := dd
    apply no
    apply (pow_one _ ro.pow).mp
    rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
  have gz : g ≠ 0 := by
    intro h
    have z := (pow_one _ ro.pow).mpr qx
    rw [h, zero_pow (by positivity : r^(j+1) ≠ 0)] at z
    exact zero_ne_one z
  have hcard := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one gz)
  rw [eqi,oi] at hcard
  have ds : q ∣ (2^(r^(j+1)))^(2^2)+1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact qx
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 ds
  exact ⟨hcard,⟨k,by omega⟩,eqi.trans (congrArg (r^·) oi)⟩

/-- Counting possible distinct prime divisors by their spacing bounds their
product. This form takes an upper binary exponent for M as input. -/
private lemma spaced_product {U M b : ℕ} (sq : Squarefree U) (pos : 0 < M)
    (cap : M ≤ 2^b) (large : 2^(3*M) < U)
    (sp : ∀ q ∈ U.primeFactors, 24*M ∣ q-1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ U ∧ 24*M ∣ q-1 ∧ 24*M^2 < (b+2)*q := by
  classical
  let S := U.primeFactors
  have rep (q : ℕ) (hq : q ∈ S) : ∃ k : ℕ, q = k*(24*M)+1 := by
    obtain ⟨k,hk⟩ := sp q hq
    have := (Nat.mem_primeFactors.mp hq).1.two_le
    exact ⟨k,by rw [Nat.mul_comm] at hk; omega⟩
  choose! K hK using rep
  by_contra! none
  have ub (q : ℕ) (hq : q ∈ S) : (b+2)*q ≤ 24*M^2 := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    exact none q qp qd (sp q hq)
  have kpos (q : ℕ) (hq : q ∈ S) : 1 ≤ K q := by
    by_contra! small
    have eq := hK q hq
    rw [show K q = 0 by omega,zero_mul,zero_add] at eq
    have := (Nat.mem_primeFactors.mp hq).1.two_le
    omega
  have limit (q : ℕ) (hq : q ∈ S) : K q ≤ M/(b+2) := by
    have h : (K q*(b+2))*(24*M) ≤ M*(24*M) := calc
      _ = (b+2)*(K q*(24*M)) := by ring
      _ ≤ (b+2)*q := Nat.mul_le_mul_left _ (by have := hK q hq; omega)
      _ ≤ 24*M^2 := ub q hq
      _ = _ := by ring
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_of_mul_le_mul_right h (by positivity))
  have card : S.card ≤ M/(b+2) := by
    have bound := Finset.card_le_card_of_injOn (s := S) (t := Finset.Icc 1 (M/(b+2))) K
      (fun q hq => Finset.mem_Icc.mpr ⟨kpos q hq,limit q hq⟩)
      (fun p hp q hq e => (hK p hp).trans (e ▸ (hK q hq).symm))
    simpa using bound
  have point (q : ℕ) (hq : q ∈ S) : q ≤ 2^(2*b+5) := calc
    q ≤ (b+2)*q := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ 24*M^2 := ub q hq
    _ ≤ 2^5*(2^b)^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap _)
    _ = 2^(2*b+5) := by rw [pow_add 2 (2*b) 5, Nat.mul_comm 2 b, pow_mul 2 b 2]; ring
  have product : U ≤ (2^(2*b+5))^S.card := calc
    U = ∏ q ∈ S, q := (Nat.prod_primeFactors_of_squarefree sq).symm
    _ ≤ ∏ _q ∈ S, 2^(2*b+5) := Finset.prod_le_prod' point
    _ = _ := by simp
  have ex : (2*b+5)*S.card ≤ 3*M := calc
    _ ≤ (3*(b+2))*(M/(b+2)) := Nat.mul_le_mul (by omega) card
    _ = 3*((b+2)*(M/(b+2))) := by ring
    _ ≤ 3*M := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  rw [← pow_mul] at product
  exact (Nat.not_lt_of_ge (product.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ex))) large

/-- Each prime power M dividing the odd part of the 2-adic exponent
has its own cyclotomic factor, with all its primes equal to 1 modulo 24*M.
Squarefreeness makes their product large enough to force the displayed bound. -/
theorem large_prime_of_exponent_prime_power {n m r j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (no17 : ¬17 ∣ padicValNat 2 n)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n)
    (rp : r.Prime) (rb : 25 ≤ r) (div : r^(j+1) ∣ m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      24*r^(j+1) ∣ q-1 ∧ 24*(r^(j+1))^2 < ((r^(j+1)).log2+3)*q ∧ orderOf (-(16 : ZMod q)) = r^(j+1) := by
  let M := r^(j+1)
  let s := r^j
  have rpos := rp.pos
  have spos : 0 < s := by dsimp [s]; positivity
  have Mp : 0 < M := by dsimp [M]; positivity
  have mul : M = s*r := by simp [M,s,pow_succ]
  have rM : r ≤ M := mul ▸ Nat.le_mul_of_pos_left _ spos
  have mo := Nat.odd_iff.mp om
  have ha : padicValNat 2 n % 8 = 4 := by omega
  obtain ⟨seed,_,_,reject⟩ := arithmetic_context h rep ha h7 present
  have sq := seed_squarefree rep seed (by omega) no17
  have ro := rp.odd_of_ne_two (by omega)
  have D : 16^M+1 ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨w,ew⟩ := div
    change m = M*w at ew
    have wo := (Nat.odd_mul.mp (ew ▸ om)).2
    rw [eq,ew, ← Nat.mul_assoc,pow_mul 2 (4*M) w,pow_mul 2 4 M]
    exact_mod_cast (by simpa using wo.nat_add_dvd_pow_add_pow (16^M) 1 : 16^M+1 ∣ (16^M)^w+1)
  have sqX := Squarefree.squarefree_of_dvd D sq
  obtain ⟨U,ue⟩ : 16^s+1 ∣ 16^M+1 := by
    rw [mul,pow_mul]
    simpa using ro.nat_add_dvd_pow_add_pow (16^s) 1
  have ux : U ∣ 16^M+1 := by rw [ue]; exact dvd_mul_left _ _
  have un := ux.trans (D.trans seed)
  have big : 2^(3*M) < U := by
    have r8 : 8*s ≤ M := by rw [mul,Nat.mul_comm s]; exact Nat.mul_le_mul_right s (by omega)
    have ep : 4*s+1 ≤ M := by omega
    have base : 16^s = 2^(4*s) := by rw [pow_mul]; rfl
    have lower : 16^s+1 ≤ 2^M := calc
      _ ≤ 2^(4*s+1) := by rw [base,pow_succ]; have := Nat.two_pow_pos (4*s); omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ep
    by_contra! ub
    have bad := Nat.mul_le_mul lower ub
    rw [← ue, ← pow_add, show M+3*M = 4*M by omega, pow_mul] at bad
    change 16^M+1 ≤ 16^M at bad
    omega
  have cop : Nat.Coprime 24 M := by
    apply Nat.Coprime.pow_right
    exact (rp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide : 0<24) hd; omega)).symm
  have sp (q : ℕ) (hq : q ∈ U.primeFactors) : 24*M ∣ q-1 := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨qm,q8,_⟩ := component_spacing rp ro qp qd ue sqX
    change M ∣ q-1 at qm
    have qpos : 0 < q-1 := by have := qp.two_le; omega
    have lim := Nat.le_of_dvd qpos qm
    have ng := reject q qp (by omega) (by omega) (by omega) (by omega) (qd.trans un)
    have n3 : ¬ 3 ∣ q := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d; omega
    have div3 : 3 ∣ q-1 := by omega
    exact cop.mul_dvd_of_dvd_of_dvd ((by decide : Nat.Coprime 3 8).mul_dvd_of_dvd_of_dvd div3 q8) qm
  obtain ⟨q,qp,qd,spacing,limit⟩ := spaced_product (Squarefree.squarefree_of_dvd ux sqX) Mp
    (Nat.le_of_lt (Nat.lt_log2_self (n := M))) big sp
  exact ⟨q,qp,qd.trans un,qd.trans (ux.trans D),spacing,by simpa only [Nat.add_assoc] using limit,(component_spacing rp ro qp qd ue sqX).2.2⟩

/-- The two divisor-sum terms coming from 2 and 17 are coprime whenever
17 is the sole repeated odd prime and the exponent of 2 is positive. -/
theorem coprime_two_and_seventeen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : 0 < padicValNat 2 n) :
    (2^(padicValNat 2 n)+1).Coprime (17^(n.factorization 17)+1) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra bad
  let g := (2^(padicValNat 2 n)+1).gcd (17^(n.factorization 17)+1)
  let q := g.minFac
  have qp : q.Prime := Nat.minFac_prime bad
  have left := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have right := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  change q ∣ 2^(padicValNat 2 n)+1 at left
  change q ∣ 17^(n.factorization 17)+1 at right
  have hd := (rep 17).mpr rfl
  have e := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp hd.2.2
  have twod := dvd_pow_self 2 ha.ne'
  have q2 : q ≠ 2 := by rintro e; rw [e] at left; omega
  have q17 : q ≠ 17 := by
    intro v; rw [v] at right
    have := dvd_pow_self 17 (by omega : n.factorization 17 ≠ 0)
    omega
  have two := Nat.factorization_def n Nat.prime_two
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩
  have m17 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd.2.2,h.2.ne'⟩
  let f := fun p : ℕ => 1+p^n.factorization p
  have sub : ({2,17} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset m2 (Finset.singleton_subset_iff.mpr m17)
  have dvd := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_pair (by decide : (2:ℕ) ≠ 17),
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at dvd
  have v : q*q ∣ 2*n := (Nat.mul_dvd_mul (show q ∣ f 2 by simpa [f,two,Nat.add_comm] using left)
    (show q ∣ f 17 by simpa [f,Nat.add_comm] using right)).trans dvd
  have cop := (qp.coprime_iff_not_dvd.mpr
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d))).pow_left 2
  have dbl : q^2 ∣ n := cop.dvd_of_dvd_mul_left (by simpa only [pow_two] using v)
  exact q17 ((rep q).mp ⟨qp,q2,dbl⟩)

/-- The odd part m of the 2-adic exponent has no prime divisor below 251.
Each prime power M dividing m forces a prime in the 2 seed which does
not divide the 17 seed. This conclusion works with either 5 or 11 present. -/
theorem exponent_profile {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    ∃ m : ℕ, padicValNat 2 n = 4*m ∧ 1 < m ∧
      (∀ r : ℕ, r.Prime → r ∣ m → 251 ≤ r) ∧
      (∀ r j : ℕ, r.Prime → r^(j+1) ∣ m →
      let M := r^(j+1)
      ∃ q : ℕ, q.Prime ∧ 100000 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      ¬ q ∣ 17^(n.factorization 17)+1 ∧ 24*M ∣ q-1 ∧ 24*M^2 < (M.log2+3)*q ∧ orderOf (-(16 : ZMod q)) = M) := by
  let m := padicValNat 2 n / 4
  have eq : padicValNat 2 n = 4*m := by dsimp [m]; omega
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  have five := (arithmetic_context h rep ha h7 present).2.1
  have lower := odd_prime_divisor_lower h rep eq om hc h7 present
  have no17 : ¬17 ∣ padicValNat 2 n := by
    intro d
    have v := Nat.dvd_gcd d (by decide : 17 ∣ 4849845)
    rw [hc.gcd_eq_one] at v; omega
  have cp := coprime_two_and_seventeen h rep (by omega)
  refine ⟨m,eq,by omega,lower,?_⟩
  intro r j rp div
  let M := r^(j+1)
  have rM : r ≤ M := by
    have p := rp.pos
    dsimp [M]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have rb := lower r rp ((dvd_pow_self r (by omega : j+1 ≠ 0)).trans div)
  obtain ⟨q,qp,qn,qx,spacing,limit,ord⟩ := large_prime_of_exponent_prime_power h rep eq om no17
    h7 present rp (by omega) div
  change 24*M ∣ q-1 at spacing
  change 24*M^2 < (M.log2+3)*q at limit
  have abs : 100000 < q := by
    by_contra! small
    have qpos : 0 < q-1 := by have := qp.two_le; omega
    have sp := Nat.le_of_dvd qpos spacing
    have log : M.log2 ≤ 12 := by
      by_contra! l
      have pp := (Nat.le_log2 (by omega : M ≠ 0)).mp (show 13 ≤ M.log2 by omega)
      norm_num at pp
      omega
    have s2 := Nat.pow_le_pow_left (show 251 ≤ M by omega) 2
    have up := Nat.mul_le_mul (show M.log2+3 ≤ 15 by omega) small
    omega
  exact ⟨q,qp,abs,qn,qx,qp.coprime_iff_not_dvd.mp (cp.coprime_dvd_left qx),spacing,limit,ord⟩

/-- Distinct prime powers in m require distinct large primes, since the
multiplicative order of -16 modulo a given prime has a single value. -/
theorem count_large_seed_primes {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (ha : padicValNat 2 n % 8 = 4)
    (hc : (padicValNat 2 n).Coprime 4849845) (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    (m.divisors.filter IsPrimePow).card ≤
      ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => 100000 < q)).card := by
  classical
  obtain ⟨m',eq',_,_,all⟩ := exponent_profile h rep ha hc h7 present
  have e : m'=m := by omega
  subst m'
  let S := m.divisors.filter IsPrimePow
  let T := (2^(padicValNat 2 n)+1).primeFactors.filter (fun q => 100000 < q)
  have assign (M : ℕ) (hm : M ∈ S) : ∃ q : ℕ, q ∈ T ∧ orderOf (-(16 : ZMod q)) = M := by
    obtain ⟨md,pp⟩ := Finset.mem_filter.mp hm
    obtain ⟨r,k,rp,kp,ek⟩ := (isPrimePow_nat_iff M).mp pp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    obtain ⟨q,qp,big,_,qd,_,_,_,ord⟩ := all r j rp (ek ▸ (Nat.mem_divisors.mp md).1)
    exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qd,by positivity⟩,big⟩,ord.trans ek⟩
  choose! Q hQ using assign
  exact Finset.card_le_card_of_injOn (s := S) (t := T) Q (fun M hm => (hQ M hm).1)
    (fun x hx y hy f => (hQ x hx).2.symm.trans (f ▸ (hQ y hy).2))

/-- Minimum size of the exponent of 2 in the prime and composite cases. -/
theorem exponent_lower_bounds {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    1412 ≤ padicValNat 2 n ∧ (¬ m.Prime → 498436 ≤ padicValNat 2 n) := by
  have om := Nat.odd_iff.mp mo
  have hmin := (arithmetic_context h rep (by omega) h7 present).2.1
  have lower := odd_prime_divisor_lower_353 h rep ea mo hc h7 present
  have rp := Nat.minFac_prime (by omega : m ≠ 1)
  have rd := Nat.minFac_dvd m
  have rb := lower m.minFac rp rd
  have mpos : 0 < m := by omega
  have mb := rb.trans (Nat.le_of_dvd mpos rd)
  refine ⟨by omega,?_⟩
  intro comp
  obtain ⟨t,eq⟩ := rd
  have ne : t ≠ 1 := by intro e; rw [e,mul_one] at eq; exact comp (eq ▸ rp)
  have td : t ∣ m := eq ▸ dvd_mul_left _ _
  have tp := Nat.minFac_prime ne
  have tf := Nat.minFac_dvd t
  have tb := (lower t.minFac tp (tf.trans td)).trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos td mpos) tf)
  have bound : 353*353 ≤ m := eq ▸ Nat.mul_le_mul rb tb
  omega

/-- Halving each successor of primes which are 1 modulo 8 transports
the product of these primes modulo 32 to a product modulo 16. -/
private lemma half_shift_product (S : Finset ℕ) (hs : ∀ q ∈ S, q % 8 = 1) :
    (∏ q ∈ S, q) % 8 = 1 ∧
    ((∏ q ∈ S, q)+1) ≡ 2*(∏ q ∈ S, (q+1)/2) [MOD 32] := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num [Nat.ModEq]
  | insert q T hq ih =>
    obtain ⟨h8,rel⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have q8 := hs q (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hq,Finset.prod_insert hq]
    let P := ∏ t ∈ T, t
    change P%8 = 1 at h8
    have prod8 : (q*P)%8 = 1 := by rw [Nat.mul_mod,q8,h8]
    refine ⟨prod8,?_⟩
    have qi : q = 8*(q/8)+1 := by omega
    have pi : P = 8*(P/8)+1 := by omega
    have dh : (q+1)/2 = 4*(q/8)+1 := by omega
    have ep : q*P+1 = (q+1)/2*(P+1)+32*((q/8)*(P/8)) := by
      rw [dh]; nlinarith only [congrArg₂ (·*·) qi pi,qi,pi,
        congrArg (fun k => (q/8)*k) pi]
    have e : q*P+1 ≡ (q+1)/2*(P+1) [MOD 32] := by
      change (q*P+1)%32 = _
      rw [ep]; simp
    exact (e.trans (rel.mul_left ((q+1)/2))).trans (by
      apply congrArg (fun z : ℕ => z%32); ring)

/-- An odd divisor of a number whose only repeated odd prime is 17 cannot
be 9 modulo 16 if its other factors all come from 5, 13 and 67. -/
private lemma outside_core {D n : ℕ} (dn : D ∣ n) (d9 : D%16=9)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) :
    ∃ s : ℕ, s.Prime ∧ s ∣ D ∧ s ∉ ({2,5,13,17,67} : Finset ℕ) := by
  classical
  let K : Finset ℕ := {5,13,17,67}
  have dz : D ≠ 0 := by omega
  by_contra! no
  have sub : D.primeFactors ⊆ K := by
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    have h := no p pp pd
    have ne : p ≠ 2 := by rintro rfl; omega
    simpa [K,ne] using h
  have prod : D = ∏ p ∈ K, p^D.factorization p := calc
    D = ∏ p ∈ D.primeFactors, p^D.factorization p := Nat.prod_primeFactors_pow_factorization dz
    _ = _ := Finset.prod_subset sub (fun p _ hn => by
      rw [← Nat.support_factorization] at hn
      rw [Finsupp.notMem_support_iff.mp hn,pow_zero])
  have exponent (p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (p17 : p ≠ 17) :
      D.factorization p ≤ 1 := by
    by_contra! large
    exact p17 ((rep p).mp ⟨pp,p2,((pp.pow_dvd_iff_le_factorization dz).mpr large).trans dn⟩)
  have v5 := exponent 5 (by decide) (by decide) (by decide)
  have v13 := exponent 13 (by decide) (by decide) (by decide)
  have v67 := exponent 67 (by decide) (by decide) (by decide)
  have strip17 := (show 17 ≡ 1 [MOD 16] by decide).pow (D.factorization 17)
  have rem : (17^(D.factorization 17))%16 = 1 := by simpa [Nat.ModEq] using strip17
  simp only [K, Finset.prod_insert (by decide : 5 ∉ ({13,17,67} : Finset ℕ)),
    Finset.prod_insert (by decide : 13 ∉ ({17,67} : Finset ℕ)),
    Finset.prod_insert (by decide : 17 ∉ ({67} : Finset ℕ)),Finset.prod_singleton] at prod
  have v := congrArg (fun k => k%16) prod
  change D%16 = _ at v
  rw [d9] at v
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v5 with e5 | e5 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v13 with e13 | e13 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v67 with e67 | e67 <;>
    simp only [e5,e13,e67,pow_zero,pow_one] at v <;>
    simp [Nat.mul_mod,rem] at v

private lemma successor_sources {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    {s q : ℕ} (sp : s.Prime) (s2 : s ≠ 2) (s17 : s ≠ 17)
    (qp : q.Prime) (q2 : q ≠ 2) (q17 : q ≠ 17) (qn : q ∣ n) (edge : s ∣ q+1) :
    s ∣ n ∧ ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1 ∧
    ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 17 → t ∣ n → s ∣ t+1 → q=t := by
  classical
  have pr : Nat.Prime 17 := by decide
  obtain ⟨zn,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr,zn,h.2.ne'⟩) (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have hm (p : ℕ) (hp : p.Prime) (np2 : p ≠ 2) (np17 : p ≠ 17) (pn : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨np2,Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩⟩,
      by simpa using np17⟩
  have qmem := hm q qp q2 q17 qn
  have sx : s ∉ ({17} : Finset ℕ) := by simpa using s17
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc pr).mp (hc.dvd_of_dvd_pow hd))
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨close,_,unique,banTwo,_,_,_,ban17⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  have sm : s ∈ P := close s sp s2 sx q qmem edge
  exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp sm).1).2,
    fun d => banTwo s sp s2 sx d q qmem edge,
    fun d => ban17 s sp s2 sx (by rwa [Nat.add_comm]) q qmem edge,
    fun t tp t2 t17 tn st => unique s sp s2 sx q qmem t (hm t tp t2 t17 tn) edge st⟩

private lemma prime_component {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m) :
    ∃ U : ℕ, 16^r+1 = 17*U ∧ Squarefree U ∧
      ∀ q ∈ U.primeFactors, q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
        67 < q ∧ q%8=1 ∧ orderOf (-(16 : ZMod q)) = r := by
  have rb := odd_prime_divisor_lower h rep ea mo hc h7 (Or.inl h5) r rp rd
  have ro := rp.odd_of_ne_two (by omega)
  have mm := Nat.odd_iff.mp mo
  have ha : padicValNat 2 n % 8 = 4 := by omega
  obtain ⟨seed,_,_,_⟩ := arithmetic_context h rep ha h7 (Or.inl h5)
  have no17 : ¬ 17 ∣ padicValNat 2 n := by
    intro d
    have g := Nat.dvd_gcd d (by decide : 17 ∣ 4849845)
    rw [hc.gcd_eq_one] at g; omega
  have square := seed_squarefree rep seed (by omega) no17
  have dv : 16^r+1 ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨w,ew⟩ := rd
    have wo := (Nat.odd_mul.mp (ew ▸ mo)).2
    rw [ea,ew, ← Nat.mul_assoc,pow_mul 2 (4*r) w,pow_mul 2 4 r]
    simpa using wo.nat_add_dvd_pow_add_pow (16^r) 1
  obtain ⟨U,ue⟩ : 17 ∣ 16^r+1 := by simpa using ro.nat_add_dvd_pow_add_pow 16 1
  have ux : U ∣ 16^r+1 := by rw [ue]; exact dvd_mul_left _ _
  have un := ux.trans (dv.trans seed)
  have sqX := Squarefree.squarefree_of_dvd dv square
  have info (q : ℕ) (hq : q ∈ U.primeFactors) : q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      67 < q ∧ q%8=1 ∧ orderOf (-(16 : ZMod q)) = r := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨ord,q8,exactOrd⟩ := component_spacing (j:=0) rp ro qp qd (by simpa using ue) (by simpa using sqX)
    simp only [Nat.zero_add,pow_one] at ord exactOrd
    have l := Nat.le_of_dvd (show 0 < q-1 by have := qp.two_le; omega) ord
    exact ⟨qp,qd.trans un,qd.trans (ux.trans dv),by omega,by omega,exactOrd⟩
  exact ⟨U,ue,Squarefree.squarefree_of_dvd ux sqX,info⟩

/-- For each prime r in the odd part of the exponent, the factors of
(16^r+1)/17 force another simple prime through q+1. This prime lies
outside both original divisor-sum terms and the small fixed primes. -/
theorem new_prime_from_successor {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (h13 : 13 ∣ n) (rp : r.Prime) (rd : r ∣ m) :
    ∃ q s : ℕ, q.Prime ∧ 67 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      orderOf (-(16 : ZMod q)) = r ∧ s.Prime ∧ s ∣ n ∧ s ∣ q+1 ∧
      s ∉ ({2,3,5,7,13,17,67} : Finset ℕ) ∧
      ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1 := by
  classical
  obtain ⟨U,ue,sqU,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  let S := U.primeFactors
  let D := ∏ q ∈ S, (q+1)/2
  have d9 : D%16=9 := by
    have p := (half_shift_product S (fun q hq => (info q hq).2.2.2.2.1)).2
    have sprod : (∏ q ∈ S, q) = U :=
      Nat.prod_primeFactors_of_squarefree sqU
    rw [sprod] at p
    change (U+1)%32 = (2*D)%32 at p
    have lo := (show 32 ∣ 16^2 by decide).trans (Nat.pow_dvd_pow 16 rp.two_le)
    omega
  let f := fun q : ℕ => 1+q^n.factorization q
  have sub : S ⊆ n.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(info q hq).1,(info q hq).2.1,h.2.ne'⟩
  obtain ⟨_,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  have dsum : D ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ f sub)
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨qp,_,_,bound,rem,_⟩ := info q hq
    dsimp [f]
    rw [simple q (sub hq) (by omega) (by omega),pow_one,Nat.add_comm]
    exact Nat.div_dvd_of_dvd (by omega)
  have dOdd : Odd D := Nat.odd_iff.mpr (by omega)
  obtain ⟨s,sp,sd,out⟩ := outside_core (dOdd.coprime_two_right.dvd_of_dvd_mul_left dsum) d9 rep
  change s ∣ ∏ q ∈ S, (q+1)/2 at sd
  obtain ⟨q,hq,edge⟩ := (Prime.dvd_finsetProd_iff sp.prime _).mp sd
  obtain ⟨qp,qn,qx,bound,rem,ord⟩ := info q hq
  have e : s ∣ q+1 := edge.trans (Nat.div_dvd_of_dvd (by omega))
  have s2 : s ≠ 2 := fun v => out (v ▸ (by decide : 2 ∈ ({2,5,13,17,67} : Finset ℕ)))
  have s17 : s ≠ 17 := fun v => out (v ▸ (by decide : 17 ∈ ({2,5,13,17,67} : Finset ℕ)))
  obtain ⟨sn,not2,not17,only⟩ := successor_sources h rep sp s2 s17 qp (by omega) (by omega) qn e
  have no3 : s ≠ 3 := by
    intro se
    have := only 5 (by decide) (by decide) (by decide) h5 (se ▸ (by decide : 3 ∣ 5+1))
    omega
  have no7 : s ≠ 7 := by
    intro se
    have := only 13 (by decide) (by decide) (by decide) h13 (se ▸ (by decide : 7 ∣ 13+1))
    omega
  have out' : s ∉ ({2,3,5,7,13,17,67} : Finset ℕ) := by
    simpa [no3,no7] using out
  exact ⟨q,s,qp,bound,qn,qx,ord,sp,sn,e,out',not2,not17⟩

/-- Distinct prime divisors of the exponent force distinct additional primes
of n, outside the prime factors of both divisor-sum terms. -/
theorem count_new_successor_primes {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (h13 : 13 ∣ n) :
    m.primeFactors.card ≤ (n.primeFactors.filter (fun s =>
      s ∉ ({2,3,5,7,13,17,67} : Finset ℕ) ∧
      ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1)).card := by
  classical
  let T := n.primeFactors.filter (fun s => s ∉ ({2,3,5,7,13,17,67} : Finset ℕ) ∧
    ¬ s ∣ 2^(padicValNat 2 n)+1 ∧ ¬ s ∣ 17^(n.factorization 17)+1)
  have assign (r : ℕ) (hr : r ∈ m.primeFactors) : ∃ q s : ℕ, s ∈ T ∧
      q.Prime ∧ 67 < q ∧ q ∣ n ∧ orderOf (-(16 : ZMod q)) = r ∧ s ∣ q+1 := by
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨q,s,qp,big,qn,_,ord,sp,sn,edge,out,na,ne⟩ :=
      new_prime_from_successor h rep ea mo hc h7 h5 h13 rp rd
    exact ⟨q,s,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩,out,na,ne⟩,
      qp,big,qn,ord,edge⟩
  choose! Q W hw using assign
  apply Finset.card_le_card_of_injOn (s := m.primeFactors) (t := T) W (fun r hr => (hw r hr).1)
  intro x hx y hy same
  obtain ⟨sx,qpx,bx,nx,ox,ex⟩ := hw x hx
  obtain ⟨_,qpy,by',ny,oy,ey⟩ := hw y hy
  obtain ⟨memb,out,_,_⟩ := Finset.mem_filter.mp sx
  have sp := Nat.prime_of_mem_primeFactors memb
  have s2 : W x ≠ 2 := fun e => out (e ▸ (by decide : 2 ∈ ({2,3,5,7,13,17,67} : Finset ℕ)))
  have s17 : W x ≠ 17 := fun e => out (e ▸ (by decide : 17 ∈ ({2,3,5,7,13,17,67} : Finset ℕ)))
  have only := (successor_sources h rep sp s2 s17 qpx (by omega) (by omega) nx ex).2.2.2
  have eq := only (Q y) qpy (by omega) (by omega) ny (same ▸ ey)
  exact ox.symm.trans (eq ▸ oy)

private lemma collision_residue {p d b r : ℕ} (period : 16^d ≡ 1 [MOD p])
    (hit : p ∣ 16^b+18) (res : r%d = b) : p ∣ 16^r+18 := by
  have power : 16^r ≡ 16^b [MOD p] := calc
    16^r = 16^(d*(r/d)+r%d) := congrArg (fun z => 16^z) (Nat.div_add_mod r d).symm
    _ ≡ 16^b [MOD p] := by
      rw [pow_add,pow_mul,res]
      simpa using (period.pow (r/d)).mul_right (16^b)
  exact (Nat.modEq_zero_iff_dvd.mp ((power.add_right 18).trans (Nat.modEq_zero_iff_dvd.mpr hit)))

/-- A prime divisor of 16^r+18 that would duplicate the contribution of 5
to 3 forces the r-component of 16^m+1 to have at least two distinct primes. -/
theorem two_component_primes_of_collision {n m r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (pp : p.Prime) (big : 5 < p) (p17 : p ≠ 17) (rem : p%3 = 2) (hit : p ∣ 16^r+18) :
    2 ≤ ((16^r+1)/17).primeFactors.card := by
  classical
  obtain ⟨U,ue,sqU,info⟩ := prime_component h rep ea mo hc h7 h5 rp rd
  have pos := Nat.pow_le_pow_right (by decide : 0 < 16) rp.two_le
  norm_num at pos
  have nz : U ≠ 0 := by omega
  have ne : U ≠ 1 := by omega
  have composite : ¬ U.Prime := by
    intro up
    obtain ⟨_,un,_,bound,_,_⟩ := info U (Nat.mem_primeFactors.mpr ⟨up,dvd_rfl,nz⟩)
    have pd : p ∣ 17*(U+1) := by
      convert hit using 1; omega
    have edge := (pp.dvd_mul.mp pd).resolve_left (fun d =>
      p17 ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp d))
    have pn := (successor_sources h rep pp (by omega) p17 up (by omega) (by omega) un edge).1
    have only := (successor_sources h rep (by decide : Nat.Prime 3) (by decide) (by decide)
      (by decide : Nat.Prime 5) (by decide) (by decide) h5 (by decide : 3 ∣ 5+1)).2.2.2
    have eq := only p pp (by omega) p17 pn (by omega)
    omega
  let q := U.minFac
  have qp := Nat.minFac_prime ne
  obtain ⟨v,hv⟩ := Nat.minFac_dvd U
  change U=q*v at hv
  have one : v ≠ 1 := by intro e; rw [e,mul_one] at hv; exact composite (hv ▸ qp)
  have vp := Nat.minFac_prime one
  have vd := Nat.minFac_dvd v
  have vu : v ∣ U := hv ▸ dvd_mul_left _ _
  have distinct : q ≠ v.minFac := by
    intro eq
    apply Nat.squarefree_iff_prime_squarefree.mp sqU q qp
    rw [hv]
    exact Nat.mul_dvd_mul_left q (eq ▸ vd)
  rw [ue,Nat.mul_div_cancel_left _ (by decide : 0 < 17)]
  exact Finset.one_lt_card.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨qp,Nat.minFac_dvd U,nz⟩,
    v.minFac,Nat.mem_primeFactors.mpr ⟨vp,vd.trans vu,nz⟩,distinct⟩

set_option maxRecDepth 3000 in
/-- Eight residue classes where the prime-exponent component must split. -/
theorem two_component_primes_of_residue {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ea : padicValNat 2 n = 4*m) (mo : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (h5 : 5 ∣ n) (rp : r.Prime) (rd : r ∣ m)
    (res : r%5=3 ∨ r%29=18 ∨ r%41=26 ∨ r%53=22 ∨ r%17=2 ∨
      r%89=32 ∨ r%113=108 ∨ r%95=64) : 2 ≤ ((16^r+1)/17).primeFactors.card := by
  have usePeriod (p d b : ℕ) (hp : p.Prime) (big : 5 < p) (ne : p ≠ 17) (rem : p%3=2)
      (period : 16^d ≡ 1 [MOD p]) (hit : p ∣ 16^b+18) (rr : r%d=b) :=
    two_component_primes_of_collision h rep ea mo hc h7 h5 rp rd hp big ne rem
      (collision_residue period hit rr)
  rcases res with e | e | e | e | e | e | e | e
  · exact usePeriod 11 5 3 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 59 29 18 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 83 41 26 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 107 53 22 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 137 17 2 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 179 89 32 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 227 113 108 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e
  · exact usePeriod 761 95 64 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) e

/-- A uniform cap on one suitable witness for each prime power gives an
explicit upper bound on the exponent. Only these selected primes are capped. -/
theorem exponent_bound_of_bounded_witnesses {a m B : ℕ} (eq : a = 4*m)
    (bound : ∀ r j : ℕ, r.Prime → r^(j+1) ∣ m →
      ∃ q : ℕ, 1 < q ∧ q ≤ B ∧ 24*r^(j+1) ∣ q-1) :
    a ∣ 4*(Finset.Icc 1 ((B-1)/24)).lcm id ∧
    a ≤ 4*(Finset.Icc 1 ((B-1)/24)).lcm id := by
  let S := Finset.Icc 1 ((B-1)/24)
  have L : 0 < S.lcm id := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x hx =>
    (show 0 < x from (Finset.mem_Icc.mp hx).1).ne'))
  have d : m ∣ S.lcm id := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r k rp div
    cases k with
    | zero => simp
    | succ j =>
      obtain ⟨q,lo,hi,sp⟩ := bound r j rp div
      have lim := Nat.le_of_dvd (show 0 < q-1 by omega) sp
      have pos := rp.pos
      have mem : r^(j+1) ∈ S := Finset.mem_Icc.mpr ⟨show 0 < r^(j+1) by positivity,by omega⟩
      exact Finset.dvd_lcm (f := id) mem
  have full : a ∣ 4*S.lcm id := eq ▸ Nat.mul_dvd_mul_left 4 d
  exact ⟨full,Nat.le_of_dvd (by positivity) full⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max (4*A) (4*(Finset.Icc 1 ((B-1)/24)).lcm id),?_⟩
  intro n h rep he ha hc h7 h5 h13 gap gap67
  obtain ⟨m,eq,lt,lower,large⟩ := exponent_profile h rep ha hc h7 (Or.inl h5)
  by_cases prime : m.Prime
  · have w := large m 0 prime (by simp)
    simp only [Nat.zero_add,pow_one] at w
    obtain ⟨q,qp,_,hi,sp⟩ := hA n m h rep he ha hc h7 h5 h13 gap gap67 eq prime (lower m prime dvd_rfl) w
    have bound := Nat.le_of_dvd (show 0 < q-1 by have := qp.two_le; omega) sp
    exact (show padicValNat 2 n ≤ 4*A by omega).trans (le_max_left _ _)
  · have rp := Nat.minFac_prime (by omega : m ≠ 1)
    have rd := Nat.minFac_dvd m
    have rb := lower m.minFac rp rd
    obtain ⟨u,hu⟩ := rd
    have ne : u ≠ 1 := by intro e; rw [e,mul_one] at hu; exact prime (hu ▸ rp)
    have up := Nat.minFac_prime ne
    have ud := Nat.minFac_dvd u
    have um : u ∣ m := by rw [hu]; exact dvd_mul_left _ _
    have ub := lower u.minFac up (ud.trans um)
    have pos : 0 < u := Nat.pos_of_dvd_of_pos um (by omega)
    have u251 := ub.trans (Nat.le_of_dvd pos ud)
    have bound : 63001 ≤ m := hu ▸ Nat.mul_le_mul rb u251
    have caps := hB n m h rep he ha hc h7 h5 h13 gap gap67 eq prime bound lower large
    apply (exponent_bound_of_bounded_witnesses (B := B) eq ?_).2.trans (le_max_right _ _)
    intro r j rp div
    obtain ⟨q,qp,_,hi,sp⟩ := caps r j rp div
    exact ⟨q,qp.one_lt,hi,sp⟩

end
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2
