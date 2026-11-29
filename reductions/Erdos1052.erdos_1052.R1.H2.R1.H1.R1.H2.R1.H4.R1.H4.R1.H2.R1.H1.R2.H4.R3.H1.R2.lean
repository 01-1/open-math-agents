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



set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
/-- Every prime divisor of the odd part of the exponent of 2 exceeds 241.
The witnesses divide 2^(4*r)+1 for each odd prime r in the range.
Each certificate forces a second contribution to the simple factor 3,
either directly or along a chain of successors. The numerical candidates come from the Cunningham 2+(4k) table:
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt . -/
theorem odd_prime_divisor_lower {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (eq : padicValNat 2 n = 4*m) (om : Odd m) (hc : (padicValNat 2 n).Coprime 4849845)
    (h7 : 7 ∣ n) (present : 5 ∣ n ∨ 11 ∣ n) :
    ∀ r : ℕ, r.Prime → r ∣ m → 251 ≤ r := by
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
  have tab : ∀ i : Fin 251, i.val.Prime → ¬ 2 ∣ i.val → (i.val ∣ 4849845 ∨ i.val ∈ ([23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241] : List ℕ)) := by decide +kernel
  have ro := Nat.odd_iff.mp ((Nat.odd_mul.mp (show Odd (r*(m/r)) by rwa [Nat.mul_div_cancel' rd])).1)
  have alt := tab ⟨r,lt⟩ rp (by change ¬ 2 ∣ r; omega)
  change r ∣ 4849845 ∨ r ∈ ([23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241] : List ℕ) at alt
  rcases alt with div | listed
  · exact small div
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
