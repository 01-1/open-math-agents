import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1

/-!
A semiprime obstruction for the doubly-even pure-seed branch.
If both odd shifts consist of disjoint squarefree products of Mersenne
primes, their unique least Mersenne exponent contradicts the seed equation.
The two remaining uniform bounds are left as independent hypotheses.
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

/-- The two marked primes exhaust the seed, and at least one has a non-Mersenne shift prime. -/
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
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1.H3 := by
  intro hproper_bound hsemiprime_bound c hc hpow
  obtain ⟨B₁, hB₁⟩ := hproper_bound c hc hpow
  obtain ⟨B₂, hB₂⟩ := hsemiprime_bound c hc hpow
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
    hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord hp_half hr_half
    hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
  by_cases hproper : p * r < 2 ^ a + 1
  · exact (hB₁ a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3
        hdp hdr hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord
        hp_half hr_half hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
        hproper).trans (le_max_left B₁ B₂)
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
    exact (hB₂ a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3
        hdp hdr hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord
        hp_half hr_half hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
        hequal hnonterminal).trans (le_max_right B₁ B₂)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H3_R1
