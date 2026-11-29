import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1

/-!
A semiprime obstruction for the doubly-even pure-seed branch.
If both odd shifts consist of disjoint squarefree products of Mersenne
primes, their unique least Mersenne exponent contradicts the seed equation.
A further semiprime profile leaves three uniform bounds as independent hypotheses.
For a=2^s*m with m>1 odd, m is prime, s is odd, and the smaller marked
prime is the Fermat number 2^(2^s)+1; purity also forces 3 not to divide c.
The ambient seed-pair structure and parity implications are from the
parent reduction by @cole-dexter, building on @DPS0340.
Credit: @AlfredMelson
-/

namespace OMATerminalObstruction

private theorem prod_high {e : ℕ} (R : Finset ℕ)
    (high : ∀ x ∈ R, ∃ f : ℕ, e < f ∧ x + 1 = 2^f) :
    ((∏ x ∈ R, x : ℕ) : ZMod (2 * 2^e)) = (-1) ^ R.card := by
  push_cast
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun x hx => ?_
  obtain ⟨f, hef, hxf⟩ := high x hx
  have div : 2 * 2^e ∣ x + 1 := by
    rw [hxf, Nat.mul_comm, ← pow_succ]
    exact Nat.pow_dvd_pow 2 hef
  have hzero := (ZMod.natCast_eq_zero_iff (x+1) (2 * 2^e)).mpr div
  push_cast at hzero
  linear_combination hzero

private theorem routed_minimum_obstruction {a p r : ℕ} (P R : Finset ℕ)
    (p2 : 3 < p) (r2 : 3 < r)
    (pval : 1+p = 2 * ∏ x ∈ P, x) (rval : 1+r = 2 * ∏ x ∈ R, x)
    (Ep : Even P.card) (Er : Even R.card) (m e : ℕ) (hm : m ∈ P)
    (mform : m + 1 = 2^e) (mpos : 0 < m)
    (highP : ∀ x ∈ P.erase m, ∃ f : ℕ, e < f ∧ x + 1 = 2^f)
    (highR : ∀ x ∈ R, ∃ f : ℕ, e < f ∧ x + 1 = 2^f) :
    2^a+1 ≠ p*r := by
  intro hK
  let D := ∏ x ∈ P, x
  let E := ∏ x ∈ R, x
  change 1+p = 2*D at pval
  change 1+r = 2*E at rval
  have mDiv : m ∣ D := Finset.dvd_prod_of_mem (fun x : ℕ => x) hm
  have mLe := Nat.le_of_dvd (show 0 < D by omega) mDiv
  have large : 2^(e+1) < 2^a := by
    rw [pow_succ, ← mform]
    nlinarith [show (4:ℕ)*p ≤ r*p by gcongr; omega]
  have exp : e+1 < a := by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h)) large
  have powerdiv : 2 * 2^e ∣ 2^(a-1) := by
    rw [Nat.mul_comm, ← pow_succ]
    exact Nat.pow_dvd_pow 2 (by omega)
  have ha : 2^a = 2^(a-1)*2 := by
    conv_lhs => rw [show a = (a-1)+1 by omega, pow_succ]
  have ident : 2^(a-1) + D + E = 2*D*E := by
    nlinarith [congrArg (fun x : ℕ => x*(1+r)) pval,
      congrArg (fun x : ℕ => (2*D)*x) rval]
  have hzero : ((2^(a-1) : ℕ) : ZMod (2 * 2^e)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr powerdiv
  have hident := congrArg (fun x : ℕ => (x : ZMod (2 * 2^e))) ident
  push_cast at hident hzero
  have rcast : (E : ZMod (2 * 2^e)) = 1 := (prod_high R highR).trans Er.neg_one_pow
  have hcard : (P.erase m).card + 1 = P.card := Finset.card_erase_add_one hm
  have oddcard : Odd (P.erase m).card := by
    obtain ⟨w, hw⟩ := Ep
    exact ⟨w-1, by omega⟩
  have pcast : (D : ZMod (2 * 2^e)) = -(m : ZMod (2 * 2^e)) := by
    have hi := Finset.prod_erase_mul (s := P) (fun x : ℕ => x) hm
    change _ = D at hi
    rw [← hi, Nat.cast_mul, (prod_high _ highP).trans oddcard.neg_one_pow]
    ring
  rw [hzero, rcast, pcast] at hident
  have hmform : (m : ZMod (2 * 2^e)) + 1 = (2^e : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun x : ℕ => (x : ZMod (2 * 2^e))) mform
  have zero : ((2^e : ℕ) : ZMod (2 * 2^e)) = 0 := by
    linear_combination hident - hmform
  have bad := (ZMod.natCast_eq_zero_iff _ _).mp zero
  have pos : 0 < 2^e := Nat.two_pow_pos _
  have := Nat.le_of_dvd pos bad
  omega

theorem semiprime_terminal_obstruction {a p r : ℕ} (P R : Finset ℕ)
    (p2 : 3 < p) (r2 : 3 < r)
    (pval : 1+p = 2 * ∏ x ∈ P, x) (rval : 1+r = 2 * ∏ x ∈ R, x)
    (Ep : Even P.card) (Er : Even R.card) (dis : Disjoint P R)
    (Pne : P.Nonempty)
    (mers : ∀ x ∈ P ∪ R, ∃ f : ℕ, x + 1 = 2^f)
    (positive : ∀ x ∈ P ∪ R, 0 < x) :
    2^a + 1 ≠ p*r := by
  have ne : (P ∪ R).Nonempty := Pne.mono Finset.subset_union_left
  let m := (P ∪ R).min' ne
  have hm : m ∈ P ∪ R := Finset.min'_mem _ _
  obtain ⟨e, he⟩ := mers m hm
  have high {x : ℕ} (hx : x ∈ P ∪ R) (hn : x ≠ m) :
      ∃ f : ℕ, e < f ∧ x + 1 = 2^f := by
    obtain ⟨f, hf⟩ := mers x hx
    refine ⟨f, ?_, hf⟩
    have hmx : m ≤ x := Finset.min'_le _ _ hx
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  rcases Finset.mem_union.mp hm with hmP | hmR
  · apply routed_minimum_obstruction P R p2 r2 pval rval Ep Er m e hmP he (positive m hm)
    · intro x hx
      obtain ⟨hn, hP⟩ := Finset.mem_erase.mp hx
      exact high (Finset.mem_union_left _ hP) hn
    · intro x hx
      exact high (Finset.mem_union_right _ hx) (fun h => Finset.disjoint_left.mp dis hmP (h ▸ hx))
  · rw [Nat.mul_comm p r]
    apply routed_minimum_obstruction R P r2 p2 rval pval Er Ep m e hmR he (positive m hm)
    · intro x hx
      obtain ⟨hn, hR⟩ := Finset.mem_erase.mp hx
      exact high (Finset.mem_union_right _ hR) hn
    · intro x hx
      exact high (Finset.mem_union_left _ hx) (fun h => Finset.disjoint_left.mp dis (h ▸ hx) hmR)

private theorem terminal_exponents {d : ℕ}
    (ht : ∏ q ∈ d.primeFactors, ordCompl[2] (1+q) = 1)
    {x : ℕ} (hx : x ∈ d.primeFactors) : ∃ f : ℕ, x + 1 = 2^f := by
  have hdvd := Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2] (1+q)) hx
  rw [ht] at hdvd
  have one := Nat.dvd_one.mp hdvd
  have h := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
  rw [one, mul_one] at h
  exact ⟨(1+x).factorization 2, (Nat.add_comm x 1).trans h.symm⟩

theorem squarefree_terminal_obstruction {a p r d f : ℕ}
    (p2 : 3 < p) (r2 : 3 < r) (hd : 1 < d)
    (pval : 1+p = 2*d) (rval : 1+r = 2*f)
    (sq : Squarefree (d*f)) (cop : d.Coprime f)
    (Ep : Even d.primeFactors.card) (Er : Even f.primeFactors.card)
    (Tp : ∏ q ∈ d.primeFactors, ordCompl[2] (1+q) = 1)
    (Tr : ∏ q ∈ f.primeFactors, ordCompl[2] (1+q) = 1) :
    2^a+1 ≠ p*r := by
  have dp := Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (dvd_mul_right d f))
  have df := Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (dvd_mul_left f d))
  apply semiprime_terminal_obstruction d.primeFactors f.primeFactors p2 r2
    (by simpa only [dp] using pval) (by simpa only [df] using rval) Ep Er
    cop.disjoint_primeFactors (Nat.nonempty_primeFactors.mpr hd)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact terminal_exponents Tp hx
    · exact terminal_exponents Tr hx
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Nat.prime_of_mem_primeFactors hx).pos
    · exact (Nat.prime_of_mem_primeFactors hx).pos

end OMATerminalObstruction

namespace OMAEvenIndex

private theorem proper_divisor_of_semiprime {p r f : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hd : f ∣ p*r) (pos : 1 < f) (small : f < p*r) : f=p ∨ f=r := by
  obtain ⟨u,v,hu,hv,h⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime hp).mp hu with h₁ | h₁ <;> rcases (Nat.dvd_prime hr).mp hv with h₂ | h₂ <;>
    simp_all

private theorem odd_factor (x m : ℕ) (hm : Odd m) : x+1 ∣ x^m+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have zero := (ZMod.natCast_eq_zero_iff (x+1) (x+1)).mpr (dvd_refl _)
  push_cast at zero ⊢
  have hneg : (x : ZMod (x+1)) = -1 := by linear_combination zero
  rw [hneg, hm.neg_one_pow]
  exact neg_add_cancel 1

private theorem double_even_exp (k : ℕ) : ∃ j : ℕ, 2^(2*(k+1)) = 6*j+4 := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨4*j+2, ?_⟩
    rw [show 2*(k+1+1) = 2*(k+1)+2 by omega, pow_add, hj]
    ring

private theorem square_divides_shift (s : ℕ) (hs : 0 < s) (he : Even s) :
    3*3 ∣ 2^(2^s-1)+1 := by
  obtain ⟨k, hk⟩ := he
  have sk : s = 2*((k-1)+1) := by omega
  obtain ⟨j,hj⟩ := double_even_exp (k-1)
  rw [← sk] at hj
  have exp : 2^s-1=6*j+3 := by omega
  rw [exp]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_add, pow_mul, show (2:ZMod (3*3))^6 = 1 by decide, one_pow]
  decide

theorem semiprime_even_index_impossible {a s m p r d f : ℕ}
    (shape : a=2^s*m) (hs : 0<s) (he : Even s) (mo : Odd m) (m1 : 1<m)
    (hp : p.Prime) (hr : r.Prime)
    (pval : 1+p=2*d) (rval : 1+r=2*f) (sq : Squarefree (d*f)) :
    2^a+1 ≠ p*r := by
  intro seed
  let F := 2^(2^s)+1
  have Fdiv : F ∣ p*r := by
    rw [← seed, shape, pow_mul]
    exact odd_factor _ _ mo
  have npos := Nat.two_pow_pos s
  have Fsmall : F < p*r := by
    rw [← seed, shape]
    dsimp [F]
    have lt : 2^s < 2^s*m := by nlinarith
    have hlt := Nat.pow_lt_pow_right (by decide : 1<2) lt
    omega
  have Fbig : 1 < F := by dsimp [F]; have := Nat.two_pow_pos (2^s); omega
  have exp : 2^(2^s) = 2^(2^s-1)*2 := by
    conv_lhs => rw [show 2^s = (2^s-1)+1 by omega, pow_succ]
  have hit : 3*3 ∣ 2^(2^s-1)+1 := square_divides_shift s hs he
  have bad := (Nat.squarefree_iff_prime_squarefree.mp sq) 3 Nat.prime_three
  rcases proper_divisor_of_semiprime hp hr Fdiv Fbig Fsmall with eq | eq
  · dsimp [F] at eq
    have left : d = 2^(2^s-1)+1 := by omega
    exact bad (dvd_mul_of_dvd_left (left ▸ hit) f)
  · dsimp [F] at eq
    have right : f = 2^(2^s-1)+1 := by omega
    exact bad (dvd_mul_of_dvd_right (right ▸ hit) d)

private theorem prime_odd_exponent {x m p r : ℕ} (hx : 1 < x) (hm : 1 < m)
    (ho : Odd m) (hp : p.Prime) (hr : r.Prime) (seed : x^m+1 = p*r) :
    m.Prime := by
  by_contra hn
  have hm2 : 2 ≤ m := by omega
  let w := m.minFac
  have hwl : w < m := (Nat.not_prime_iff_minFac_lt hm2).mp hn
  have hwp : w.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t,ht⟩ := Nat.minFac_dvd m
  change m = w*t at ht
  have how := (Nat.odd_mul.mp (ht ▸ ho)).1
  have hot := (Nat.odd_mul.mp (ht ▸ ho)).2
  let G := x^w+1
  have Gdiv : G ∣ p*r := by
    rw [← seed, ht, pow_mul]
    exact odd_factor _ _ hot
  have Gbig : 1 < G := by dsimp [G]; have hpos : 0 < x^w := Nat.pow_pos (by omega); omega
  have Gsmall : G < p*r := by
    rw [← seed]
    dsimp [G]
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right hx hwl) 1
  have Gprime : G.Prime := by
    rcases proper_divisor_of_semiprime hp hr Gdiv Gbig Gsmall with h | h
    · exact h ▸ hp
    · exact h ▸ hr
  have Fdiv : x+1 ∣ G := odd_factor x w how
  have smaller : x+1 < G := by
    dsimp [G]
    have hl := Nat.pow_lt_pow_right hx hwp.one_lt
    simpa using hl
  rcases (Nat.dvd_prime Gprime).mp Fdiv with h | h <;> omega

theorem semiprime_exponent_alternatives {a s m p r d f : ℕ}
    (shape : a=2^s*m) (hs : 0<s) (mo : Odd m) (hp : p.Prime) (hr : r.Prime)
    (pval : 1+p=2*d) (rval : 1+r=2*f) (sq : Squarefree (d*f))
    (seed : 2^a+1 = p*r) :
    m=1 ∨ (m.Prime ∧ Odd s ∧ (2^(2^s)+1=p ∨ 2^(2^s)+1=r)) := by
  by_cases h : m=1
  · exact Or.inl h
  have m1 : 1<m := by have := mo.pos; omega
  have seed2 : (2^(2^s))^m+1=p*r := by simpa only [shape, pow_mul] using seed
  have xgt : 1 < 2^(2^s) := Nat.one_lt_two_pow (by positivity)
  have mp := prime_odd_exponent xgt m1 mo hp hr seed2
  have so : Odd s := Nat.not_even_iff_odd.mp (fun he =>
    semiprime_even_index_impossible shape hs he mo m1 hp hr pval rval sq seed)
  have FD : 2^(2^s)+1 ∣ p*r := seed2 ▸ odd_factor (2^(2^s)) m mo
  have Fl : 2^(2^s)+1 < p*r := by
    rw [← seed2]
    have powlt := Nat.pow_lt_pow_right xgt m1
    simpa using powlt
  exact Or.inr ⟨mp, so, proper_divisor_of_semiprime hp hr FD (by omega) Fl⟩

theorem semiprime_exact_smaller_root {a s m p r d f c : ℕ}
    (shape : a=2^s*m) (hs : 0<s) (mo : Odd m) (m1 : 1<m)
    (hp : p.Prime) (hr : r.Prime) (pval : 1+p=2*d) (rval : 1+r=2*f)
    (sq : Squarefree (d*f)) (seed : 2^a+1 = p*r)
    (cp : (1+p).Coprime c) (cr : (1+r).Coprime c) :
    m.Prime ∧ Odd s ∧ min p r = 2^(2^s)+1 ∧ ¬3∣c := by
  obtain one | ⟨mpr,so,factors⟩ := semiprime_exponent_alternatives shape hs mo hp hr pval rval sq seed
  · omega
  let x := 2^(2^s)
  have xgt : 2 < x := by
    dsimp [x]
    have n2 : 1 < 2^s := Nat.one_lt_two_pow hs.ne'
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) n2
  have m3 : 3 ≤ m := by obtain ⟨j,hj⟩ := mo; omega
  have seed2 : x^m+1=p*r := by simpa only [x,shape,pow_mul] using seed
  have big : (x+1)^2 < p*r := by
    rw [← seed2]
    have bound := Nat.pow_le_pow_right (by omega : 0<x) m3
    have pol : (x+1)^2 < x^3+1 := by
      have hbig := Nat.mul_lt_mul_of_pos_left xgt (show 0<x*x by positivity)
      have hle := Nat.mul_le_mul_left x xgt.le
      nlinarith
    omega
  have xx : (x : ZMod 3) = 1 := by
    obtain ⟨t,rt⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    dsimp [x]
    rw [rt,pow_succ,Nat.mul_comm (2^t) 2,pow_mul]
    push_cast
    rw [show (4 : ZMod 3)=1 by decide, one_pow]
  have div : 3 ∣ 1+(x+1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast; rw [xx]; decide
  change x+1=p ∨ x+1=r at factors
  rcases factors with h | h
  · have lt : p<r := by
      by_contra! h'
      have hj := Nat.mul_le_mul_left p h'
      nlinarith
    refine ⟨mpr,so,(min_eq_left lt.le).trans h.symm, ?_⟩
    intro hc
    have contradiction := Nat.dvd_gcd (h ▸ div) hc
    rw [cp] at contradiction
    exact (by decide : ¬3 ∣ 1) contradiction
  · have lt : r<p := by
      by_contra! h'
      have hj := Nat.mul_le_mul_right r h'
      nlinarith
    refine ⟨mpr,so,(min_eq_right lt.le).trans h.symm, ?_⟩
    intro hc
    have contradiction := Nat.dvd_gcd (h ▸ div) hc
    rw [cr] at contradiction
    exact (by decide : ¬3 ∣ 1) contradiction

theorem semiprime_registered_profile {a p r c : ℕ}
    (ha : 0<a) (h4 : 4 ∣ a) (hp : p.Prime) (hr : r.Prime)
    (ph : 1+p=2*ordCompl[2] (1+p)) (rh : 1+r=2*ordCompl[2] (1+r))
    (sq : Squarefree (ordCompl[2] (1+p) * ordCompl[2] (1+r)))
    (seed : 2^a+1 = p*r) (cp : (1+p).Coprime c) (cr : (1+r).Coprime c) :
    ordCompl[2] a=1 ∨ ((ordCompl[2] a).Prime ∧ Odd (a.factorization 2) ∧
      min p r = 2^(2^a.factorization 2)+1 ∧ ¬3∣c) := by
  by_cases one : ordCompl[2] a=1
  · exact Or.inl one
  have ho : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (even_iff_two_dvd.mp he)
  have hs := Nat.prime_two.factorization_pos_of_dvd ha.ne' ((by decide : 2∣4).trans h4)
  exact Or.inr (semiprime_exact_smaller_root (Nat.ordProj_mul_ordCompl_eq_self a 2).symm hs ho
    (by have := ho.pos; omega) hp hr ph rh sq seed cp cr)

end OMAEvenIndex

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H3_R1

/-- The seed has a nontrivial cofactor after removing the two marked primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ∣ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1 →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + r) - 1 →
      Nat.Coprime (1 + p) (2 ^ (2 ^ a.factorization 2) + 1) →
      Nat.Coprime (1 + r) (2 ^ (2 ^ a.factorization 2) + 1) →
      (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + p)).primeFactors.card) →
      (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + r)).primeFactors.card) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      p * r < 2 ^ a + 1 →
      min p r ≤ B

/-- The exponent is a power of two and the semiprime seed has a non-Mersenne child. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ∣ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1 →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + r) - 1 →
      Nat.Coprime (1 + p) (2 ^ (2 ^ a.factorization 2) + 1) →
      Nat.Coprime (1 + r) (2 ^ (2 ^ a.factorization 2) + 1) →
      (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + p)).primeFactors.card) →
      (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + r)).primeFactors.card) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      p * r = 2 ^ a + 1 →
      ((∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q)) ≠ 1 ∨
        (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q)) ≠ 1) →
      ordCompl[2] a = 1 → min p r ≤ B

/-- In the mixed semiprime case, bound the odd index of the smaller Fermat prime. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ∣ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1 →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + r) - 1 →
      Nat.Coprime (1 + p) (2 ^ (2 ^ a.factorization 2) + 1) →
      Nat.Coprime (1 + r) (2 ^ (2 ^ a.factorization 2) + 1) →
      (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + p)).primeFactors.card) →
      (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + r)).primeFactors.card) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      p * r = 2 ^ a + 1 →
      ((∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q)) ≠ 1 ∨
        (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q)) ≠ 1) →
      1 < ordCompl[2] a → (ordCompl[2] a).Prime → Odd (a.factorization 2) →
      ¬3 ∣ c → min p r = 2 ^ (2 ^ a.factorization 2) + 1 → a.factorization 2 ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1.H3 := by
  intro hproper_bound hpure_power_bound hindex_bound c hc hpow
  obtain ⟨B₁, hB₁⟩ := hproper_bound c hc hpow
  obtain ⟨B₂, hB₂⟩ := hpure_power_bound c hc hpow
  obtain ⟨I, hI⟩ := hindex_bound c hc hpow
  let F := 2 ^ (2 ^ I) + 1
  refine ⟨max B₁ (max B₂ F), ?_⟩
  intro a S b u ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
    hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord hp_half hr_half
    hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
  by_cases hproper : p * r < 2 ^ a + 1
  · exact (hB₁ a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3
        hdp hdr hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord
        hp_half hr_half hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
        hproper).trans (le_max_left B₁ (max B₂ F))
  · have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hpr
    have hequal : p * r = 2 ^ a + 1 := by omega
    have hnonterminal :
        (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q)) ≠ 1 ∨
          (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q)) ≠ 1 := by
      by_cases htp : (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q)) = 1
      · by_cases htr : (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q)) = 1
        · exact (OMATerminalObstruction.squarefree_terminal_obstruction (a := a)
            hp3 hr3 hdp hp_half hr_half hsq hcop_dr (hmers_p htp) (hmers_r htr)
            htp htr hequal.symm).elim
        · exact Or.inr htr
      · exact Or.inl htp
    have hprofile := OMAEvenIndex.semiprime_registered_profile (by omega : 0<a) ha4
      hp hr hp_half hr_half hsq hequal.symm hcop_pc hcop_rc
    rcases hprofile with hpower | ⟨hprime, hs, hmin, hthree⟩
    · have hbound := hB₂ a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3
        hdp hdr hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord
        hp_half hr_half hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
        hequal hnonterminal hpower
      exact hbound.trans ((le_max_left B₂ F).trans (le_max_right B₁ (max B₂ F)))
    · have hindex := hI a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3
        hdp hdr hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord
        hp_half hr_half hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
        hequal hnonterminal hprime.one_lt hprime hs hthree hmin
      have hbound : min p r ≤ F := by
        rw [hmin]
        exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2)
          (Nat.pow_le_pow_right (by decide : 0<2) hindex)) 1
      exact hbound.trans ((le_max_right B₂ F).trans (le_max_right B₁ (max B₂ F)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H3_R1
