import OMAStatements.S_oeis_a086469

/-!
# Murthy's smallest prime-signature divisors

Amarnath Murthy asked in the [OEIS A086469 entry](https://oeis.org/A086469)
whether 18 is the only n whose smallest divisors of each signature sum to 2n.
Every other solution would require two distinct repeated prime factors and
a smaller exponent on the least prime factor than on another prime.
Replacing a prime power in a divisor by the same power of a smaller prime
preserves its signature. Squarefree signatures are indexed by their cardinality,
giving an upper bound at most three halves of the integer. The remaining family
twice a power of three is settled by four explicit signature minima.
-/


namespace Murthy
open OMA.S_oeis_a086469
open scoped BigOperators
open Finset

theorem sig_primeLayer {p r e : ℕ} (hp : p.Prime) (hr : r ≠ 0) (he : e ≠ 0)
    (hpr : ¬p ∣ r) :
    primeSignature (p^e*r) = e ::ₘ primeSignature r := by
  classical
  have hno : p ∉ r.factorization.support := by
    rw [Finsupp.mem_support_iff]
    exact fun h => h (Nat.factorization_eq_zero_of_not_dvd hpr)
  unfold primeSignature
  rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hr, hp.factorization_pow,
    Finsupp.support_add_eq_union, Finsupp.support_single _ he, Finset.singleton_union,
    ← Finset.cons_eq_insert _ _ hno]
  simp only [Finset.cons_val, Multiset.map_cons, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hpr, add_zero]
  congr 1
  apply Multiset.map_congr rfl
  intro u hu
  have hne : p ≠ u := by
    intro heq
    exact hno (heq ▸ hu)
  simp [Finsupp.single_eq_of_ne hne.symm]


theorem rep_mem {n : ℕ} {s : Multiset ℕ} (hs : s ∈ n.divisors.image primeSignature) :
    (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ∈ n.divisors ∧ primeSignature ((fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s) = s := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hs
  exact Nat.sInf_mem (Set.nonempty_of_mem (show d ∈ {m : ℕ | m ∈ n.divisors ∧ primeSignature m = primeSignature d} from ⟨hd,rfl⟩))

theorem rep_le {n d : ℕ} (hd : d ∈ n.divisors) : (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n (primeSignature d) ≤ d :=
  Nat.sInf_le ⟨hd,rfl⟩

end Murthy

namespace Murthy
open OMA.S_oeis_a086469

theorem minFac_dvd_rep {n : ℕ} (hn : 1 < n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → n.factorization q ≤ n.factorization n.minFac)
    {s : Multiset ℕ} (hs : s ∈ n.divisors.image primeSignature) (hs1 : s ≠ primeSignature 1) :
    n.minFac ∣ (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s := by
  classical
  let d := (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s
  obtain ⟨hmem,hsig⟩ := rep_mem hs
  have hdn : d ∣ n := (Nat.mem_divisors.mp hmem).1
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hmem).ne'
  have hd1 : d ≠ 1 := by intro h; exact hs1 (hsig.symm.trans (congrArg primeSignature h))
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime hd1
  have qd : q ∣ d := Nat.minFac_dvd d
  have qn : q ∣ n := qd.trans hdn
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  by_contra hpd
  change ¬ p ∣ d at hpd
  have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le qn) (by
    intro H; apply hpd; simpa [H] using qd)
  obtain ⟨e,r,hqr,hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0 q hq.ne_one
  have hr : r ≠ 0 := by rintro rfl; simp_all
  have he : e ≠ 0 := by rintro rfl; simp_all
  have rd : r ∣ d := hd ▸ dvd_mul_left _ _
  have qpow : q^e ∣ n := (hd ▸ dvd_mul_right _ _ : q^e ∣ d).trans hdn
  have ep : e ≤ n.factorization p := ((hq.pow_dvd_iff_le_factorization (by omega)).mp qpow).trans
    (hmax q hq qn)
  have pr : ¬p ∣ r := fun z => hpd (z.trans rd)
  have pdvd : p^e*r ∣ n :=
    ((hp.coprime_iff_not_dvd.mpr pr).pow_left e).mul_dvd_of_dvd_of_dvd
      ((hp.pow_dvd_iff_le_factorization (by omega)).mpr ep) (rd.trans hdn)
  have eqsig : primeSignature (p^e*r) = s := by
    rw [sig_primeLayer hp hr he pr, ←sig_primeLayer hq hr he hqr, ←hd]
    exact hsig
  have bound := rep_le (Nat.mem_divisors.mpr ⟨pdvd, by omega⟩)
  rw [eqsig] at bound
  change d ≤ p^e*r at bound
  exact (not_lt_of_ge bound) (hd ▸ Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hpq he) (Nat.pos_of_ne_zero hr))

theorem minFac_no_solution {n : ℕ} (hn : 1 < n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → n.factorization q ≤ n.factorization n.minFac) :
    psigma n ≠ 2*n := by
  classical
  let s := primeSignature 1
  have hm : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hmem : s ∈ n.divisors.image primeSignature := Finset.mem_image_of_mem _ hm
  have h1 : (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s = 1 := by
    have hu := rep_le hm
    have hl := Nat.pos_of_mem_divisors (rep_mem hmem).1
    change (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ≤ 1 at hu
    omega
  intro H
  change ∑ t ∈ n.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n t = 2*n at H
  have hrem : n.minFac ∣ ∑ t ∈ (n.divisors.image primeSignature).erase s, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n t := by
    apply Finset.dvd_sum
    intro t ht
    exact minFac_dvd_rep hn hmax (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1
  have hu := Finset.sum_erase_add (n.divisors.image primeSignature) ((fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n) hmem
  rw [h1,H] at hu
  have hfull : n.minFac ∣ 2*n := (Nat.minFac_dvd n).trans (dvd_mul_left _ _)
  have hsub := Nat.dvd_sub hfull hrem
  have he : 2*n - (∑ t ∈ (n.divisors.image primeSignature).erase s, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n t) = 1 := by omega
  rw [he] at hsub
  exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one hsub
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

private theorem sig_ext {p e r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hpr : ¬ p ∣ r) :
    primeSignature (p^e*r) = (fun (v : ℕ × Multiset ℕ) => if v.1=0 then v.2 else v.1 ::ₘ v.2) (e,primeSignature r) := by
  by_cases h : e=0
  · simp [h]
  · simp [h,sig_primeLayer hp hr h hpr]

theorem psigma_mul_upper {p M : ℕ} (b : ℕ) (hm : M ≠ 0) (hp : p.Prime) (hpc : ¬p ∣ M) :
    psigma (p^b*M) ≤ (∑ j ∈ Finset.range (b+1), p^j) * psigma M := by
  classical
  let A := (Finset.range (b+1)) ×ˢ (M.divisors.image primeSignature)
  let N := p^b*M
  have npos : N ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm
  have subset : N.divisors.image primeSignature ⊆ A.image (fun (v : ℕ × Multiset ℕ) => if v.1=0 then v.2 else v.1 ::ₘ v.2) := by
    intro s hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨u,r,hu,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hz).1
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    have h0 : r ≠ 0 := by rintro rfl; simp_all
    have notp : ¬p ∣ r := fun h => hpc (h.trans hr)
    apply mem_image.mpr
    refine ⟨(j,primeSignature r), Finset.mem_product.mpr ⟨mem_range.mpr (by omega), ?_⟩,
      (sig_ext hp h0 notp).symm⟩
    exact mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨hr,hm⟩)
  change ∑ s ∈ N.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N s ≤ _
  calc
    _ ≤ ∑ s ∈ A.image (fun (v : ℕ × Multiset ℕ) => if v.1=0 then v.2 else v.1 ::ₘ v.2), (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N s := sum_le_sum_of_subset_of_nonneg subset (by simp)
    _ ≤ ∑ z ∈ A, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N ((fun (v : ℕ × Multiset ℕ) => if v.1=0 then v.2 else v.1 ::ₘ v.2) z) := sum_image_le_of_nonneg (by simp)
    _ ≤ ∑ z ∈ A, p^z.1 * (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) M z.2 := by
      apply sum_le_sum
      rintro ⟨j,s⟩ h
      obtain ⟨hj,hs⟩ := mem_product.mp h
      have hle : j ≤ b := by simpa using hj
      obtain ⟨hr,hsg⟩ := rep_mem hs
      have rd := (Nat.mem_divisors.mp hr).1
      have hpr : ¬ p ∣ (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) M s := fun v => hpc (v.trans rd)
      have hrpos := (Nat.pos_of_mem_divisors hr).ne'
      have hsig := sig_ext (e:=j) hp hrpos hpr
      rw [hsg] at hsig
      rw [←hsig]
      exact rep_le (Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow p hle) rd,npos⟩)
    _ = _ := by
      rw [show A = (range (b+1)) ×ˢ (M.divisors.image primeSignature) by rfl, sum_product]
      simp only [← Finset.mul_sum, Finset.sum_mul]
      rfl
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

theorem sig_squarefree {n : ℕ} (hn : Squarefree n) :
    primeSignature n = Multiset.replicate n.primeFactors.card 1 := by
  unfold primeSignature
  rw [Nat.support_factorization]
  change _ = Multiset.replicate n.primeFactors.val.card 1
  rw [←Multiset.map_const]
  apply Multiset.map_congr rfl
  intro p hp
  exact Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem square_sig_mem {M j : ℕ} (hm : Squarefree M) (hj : j ≤ M.primeFactors.card) :
    Multiset.replicate j 1 ∈ M.divisors.image primeSignature := by
  obtain ⟨s,hs,hj'⟩ := Finset.exists_subset_card_eq hj
  let t := ∏ p ∈ s, p
  have hd : t ∣ M := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs).trans
    (Nat.prod_primeFactors_dvd M)
  apply Finset.mem_image.mpr
  refine ⟨t, Nat.mem_divisors.mpr ⟨hd,hm.ne_zero⟩, ?_⟩
  have hpf : t.primeFactors = s := Nat.primeFactors_prod fun p hp =>
    Nat.prime_of_mem_primeFactors (hs hp)
  rw [sig_squarefree (hm.squarefree_of_dvd hd), hpf, hj']

theorem rep_le_of_dvd {M n : ℕ} (h : M ∣ n) (hn : n ≠ 0) {s : Multiset ℕ}
    (hs : s ∈ M.divisors.image primeSignature) : (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ≤ (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) M s := by
  obtain ⟨hr,he⟩ := rep_mem hs
  have hd := (Nat.mem_divisors.mp hr).1.trans h
  simpa only [he] using rep_le (Nat.mem_divisors.mpr ⟨hd,hn⟩)

theorem square_add_prime {M p : ℕ} (hq : p.Prime) (hs : Squarefree (p*M)) :
    psigma (p*M) ≤ p*M + psigma M := by
  classical
  let n := p*M
  have hmn : M ∣ n := dvd_mul_left _ _
  have hm := hs.squarefree_of_dvd hmn
  let sigS := M.divisors.image primeSignature
  let t := primeSignature n
  have hcard : n.primeFactors.card ≤ M.primeFactors.card+1 := by
    dsimp [n]
    rw [Nat.primeFactors_mul hq.ne_zero hm.ne_zero, hq.primeFactors, singleton_union]
    exact card_insert_le _ _
  have sub : n.divisors.image primeSignature ⊆ insert t sigS := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    have hdn := (Nat.mem_divisors.mp hd).1
    have hkd := card_le_card (Nat.primeFactors_mono hdn hs.ne_zero)
    have he := sig_squarefree (hs.squarefree_of_dvd hdn)
    by_cases h : d.primeFactors.card ≤ M.primeFactors.card
    · exact mem_insert_of_mem (he ▸ square_sig_mem hm h)
    · have heq : d.primeFactors.card = n.primeFactors.card := by omega
      exact mem_insert.mpr (Or.inl (he.trans (heq ▸ sig_squarefree hs).symm))
  change ∑ s ∈ n.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ≤ _
  calc
    _ ≤ ∑ s ∈ insert t sigS, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s := sum_le_sum_of_subset_of_nonneg sub (by simp)
    _ ≤ (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n t + ∑ s ∈ sigS, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s := by
      by_cases h : t ∈ sigS <;> simp [h,Finset.sum_insert]
    _ ≤ p*M + psigma M := by
      apply Nat.add_le_add
      · exact rep_le (Nat.mem_divisors.mpr ⟨dvd_rfl,hs.ne_zero⟩)
      · exact sum_le_sum fun i h => rep_le_of_dvd hmn hs.ne_zero h

end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

theorem psigma_le_divisors (n : ℕ) : psigma n ≤ ∑ d ∈ n.divisors, d := by
  classical
  change ∑ s ∈ n.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) n s ≤ _
  exact (sum_image_le_of_nonneg (by simp)).trans (sum_le_sum fun d h => rep_le h)

theorem squarefree_odd_prime {n : ℕ} (hs : Squarefree n) (hn : 2 < n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n := by
  by_contra! h
  have sub : n.primeFactors ⊆ ({2} : Finset ℕ) := by
    intro p hp
    apply Finset.mem_singleton.mpr
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hp2 := pp.two_le
    by_contra hne
    exact h p pp (by omega) hd
  have hc := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub
  rw [Nat.prod_primeFactors_of_squarefree hs] at hc
  have : n ∣ 2 := by simpa using hc
  have := Nat.le_of_dvd (by decide : 0<2) this
  omega

theorem squarefree_ratio (n : ℕ) (hn : Squarefree n) : 2 * psigma n ≤ 3*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2
    · have hb := psigma_le_divisors n
      have hs : 2*(∑ d ∈ n.divisors,d) ≤ 3*n := by interval_cases n <;> decide
      omega
    obtain ⟨p,hp,hp3,M,rfl⟩ := squarefree_odd_prime hn (by omega)
    have hm := hn.squarefree_of_dvd (dvd_mul_left M p)
    have hp0 := hp.two_le
    have hM := Nat.pos_of_ne_zero hm.ne_zero
    have hlt : M < p*M := by nlinarith
    have hr := ih M hlt hm
    have hu := square_add_prime hp hn
    nlinarith

theorem squarefree_large_ratio {n p : ℕ} (hn : Squarefree n) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : p ∣ n) : 10 * psigma n ≤ 13*n := by
  obtain ⟨M,rfl⟩ := hd
  have hm := hn.squarefree_of_dvd (dvd_mul_left M p)
  have hs := squarefree_ratio M hm
  have hu := square_add_prime hp hn
  nlinarith
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

private theorem sig_one : primeSignature 1 = 0 := by simp [primeSignature]
private theorem sig_two : primeSignature 2 = (1 ::ₘ 0) := by
  have he := sig_primeLayer (p:=2) (e:=1) (r:=1) Nat.prime_two (by decide) (by decide) (by decide)
  simpa [sig_one] using he

private theorem stats {k c : ℕ} (hc : c=1 ∨ c=2) :
    (primeSignature (3^k*c)).card = (if k=0 then 0 else 1) + (if c=2 then 1 else 0) ∧
    (primeSignature (3^k*c)).sum = k + (if c=2 then 1 else 0) := by
  rcases hc with rfl|rfl <;> by_cases h : k=0
  all_goals first
    | subst k; simp [sig_one,sig_two]
    | rw [sig_primeLayer Nat.prime_three (by decide) h (by decide)]; simp [sig_one,sig_two,h]

private theorem rep_three {b j c : ℕ} (hj : 2≤j) (hb : j≤b) (hc : c=1 ∨ c=2) :
    (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) (3^b*2) (primeSignature (3^j*c)) = 3^j*c := by
  have hcdiv : c ∣ 2 := (Nat.dvd_prime Nat.prime_two).mpr hc
  have hd : 3^j*c ∈ (3^b*2).divisors :=
    Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow 3 hb) hcdiv,by positivity⟩
  obtain ⟨hr,heq⟩ := rep_mem (Finset.mem_image_of_mem primeSignature hd)
  obtain ⟨u,v,hu,hv,H⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hr).1
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hu
  rw [H] at heq ⊢
  have hv12 := (Nat.dvd_prime Nat.prime_two).mp hv
  have hcard := congrArg Multiset.card heq
  have hsum := congrArg Multiset.sum heq
  rw [(stats hv12).1,(stats hc).1] at hcard
  rw [(stats hv12).2,(stats hc).2] at hsum
  have hj0 : j ≠ 0 := by omega
  rcases hc with rfl|rfl <;> rcases hv12 with rfl|rfl <;> by_cases h : k=0 <;>
    simp_all <;> omega

theorem three_large (k : ℕ) : psigma (3^(k+3)*2) ≠ 2*(3^(k+3)*2) := by
  classical
  let N := 3^(k+3)*2
  let T := 3^(k+2)
  let D : Finset ℕ := {1,T,2*T,3*T,6*T}
  have hT : 2≤T := by dsimp [T]; exact le_trans (by decide : 2≤3^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have NN : N = 6*T := by dsimp [N,T]; ring
  have h0 : N ≠ 0 := by rw [NN]; omega
  have h1 : (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N (primeSignature 1) = 1 := by
    have hd := Nat.one_mem_divisors.mpr h0
    have lo := Nat.pos_of_mem_divisors (rep_mem (Finset.mem_image_of_mem primeSignature hd)).1
    have hi := rep_le hd
    omega
  have H : ∀ d ∈ D, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N (primeSignature d) = d := by
    intro d hd
    simp only [D,mem_insert, mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact h1
    · simpa [N,T] using rep_three (b:=k+3) (j:=k+2) (c:=1) (by omega) (by omega) (Or.inl rfl)
    · simpa [N,T,mul_comm] using rep_three (b:=k+3) (j:=k+2) (c:=2) (by omega) (by omega) (Or.inr rfl)
    · have z : 3*T = 3^(k+3) := by dsimp [T]; ring
      simpa [z,N] using rep_three (b:=k+3) (j:=k+3) (c:=1) (by omega) (by omega) (Or.inl rfl)
    · have z : 6*T = 3^(k+3)*2 := NN.symm
      simpa [z,N] using rep_three (b:=k+3) (j:=k+3) (c:=2) (by omega) (by omega) (Or.inr rfl)
  have sub : D.image primeSignature ⊆ N.divisors.image primeSignature := by
    apply image_subset_image
    intro d hd
    rw [Nat.mem_divisors]
    refine ⟨?_,h0⟩
    simp only [D,mem_insert,mem_singleton] at hd
    rw [NN]
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact dvd_mul_left _ _
    · exact ⟨3,by ring⟩
    · exact ⟨2,by ring⟩
    · exact dvd_rfl
  have Hsum : (∑ d ∈ D,d) ≤ psigma N := by
    change _ ≤ ∑ s ∈ N.divisors.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N s
    calc
      _ = ∑ d ∈ D,(fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N (primeSignature d) := sum_congr rfl fun d hd => (H d hd).symm
      _ = ∑ s ∈ D.image primeSignature, (fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N s := by
        rw [Finset.sum_image]
        intro i hi j hj h
        exact (H i hi).symm.trans ((congrArg ((fun (n : ℕ) (s : Multiset ℕ) => sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}) N) h).trans (H j hj))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by simp)
  have HD : ∑ d ∈ D,d = 1+12*T := by
    simp [D,Finset.sum_insert,show 1≠T by omega,show 1≠2*T by omega,
      show 1≠3*T by omega,show 1≠6*T by omega,show T≠2*T by omega,
      show T≠3*T by omega,show T≠6*T by omega,show 2*T≠3*T by omega,
      show 2*T≠6*T by omega,show 3*T≠6*T by omega] <;> omega
  change psigma N ≠ 2*N
  rw [HD] at Hsum
  omega
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset

private theorem geom_nat (p b : ℕ) (hp : 1≤p) :
    (p-1)*(∑ j ∈ range (b+1),p^j) + 1 = p^(b+1) := by
  have h : p = (p-1)+1 := by omega
  induction b with
  | zero => simp; omega
  | succ b ih => rw [sum_range_succ,pow_succ p (b+1)]; nlinarith [congrArg (fun z => p^(b+1)*z) h]

private theorem power_ratio {p M b : ℕ} (hm : M≠0) (hp : p.Prime) (hpc : ¬p∣M)
    (h : psigma (p^b*M) = 2*(p^b*M)) : 2*M*(p-1) < p*psigma M := by
  let S := ∑ j ∈ range (b+1), p^j
  have hu := psigma_mul_upper b hm hp hpc
  rw [h] at hu
  change 2*(p^b*M) ≤ S*psigma M at hu
  have hg : (p-1)*S+1 = p^(b+1) := geom_nat p b hp.one_le
  have pp := hp.two_le
  have hb : 0 < p^b := pow_pos hp.pos _
  have hmpos : 0 < M := by omega
  have hf : 0 < psigma M := by
    by_contra! hf
    have z : psigma M = 0 := by omega
    rw [z,mul_zero] at hu
    exact (not_lt_of_ge hu) (by positivity)
  have lhs : p^b * (2*M*(p-1)) ≤ (p-1)*S*psigma M := by
    calc
      _ = (p-1)*(2*(p^b*M)) := by ring
      _ ≤ (p-1)*(S*psigma M) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  have rhs : (p-1)*S*psigma M < p^b*(p*psigma M) := by
    have z := congrArg (fun v : ℕ => v * psigma M) hg
    rw [pow_succ] at z
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left (lhs.trans_lt rhs)

private theorem even_max {b M : ℕ} (hb : 2 ≤ b) (hs : Squarefree M) (hm : ¬2∣M) :
    psigma (2^b*M) ≠ 2*(2^b*M) := by
  have hn : 1 < 2^b*M := by
    have pp := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have hmpos := Nat.pos_of_ne_zero hs.ne_zero
    nlinarith
  apply minFac_no_solution hn
  have hd : 2 ∣ 2^b*M := ((pow_dvd_pow 2 (show 1≤b by omega)) : 2^1 ∣ 2^b) |>.trans (dvd_mul_right _ _) |> (by simp : 2^1 ∣ 2^b*M → 2 ∣ 2^b*M)
  have he := (Nat.minFac_eq_two_iff _).mpr hd
  intro q hq _
  rw [he]
  by_cases hh : q=2
  · simp [hh]
  · rw [Nat.factorization_mul (by positivity) hs.ne_zero, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne hh,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm,add_zero,zero_add]
    exact le_trans (hs.natFactorization_le_one q) (by omega)

theorem one_repeated {p M b : ℕ} (hp : p.Prime) (hm : Squarefree M) (hpc : ¬p∣M)
    (hb : 2≤b) (h : psigma (p^b*M) = 2*(p^b*M)) : p^b*M = 18 := by
  have hratio := power_ratio hm.ne_zero hp hpc h
  have hbasic := squarefree_ratio M hm
  have hmpos := Nat.pos_of_ne_zero hm.ne_zero
  have hp2 := hp.two_le
  by_cases hg : 5 ≤ p
  · have hmul := Nat.mul_le_mul_left p hbasic
    have hp' : p = p-1+1 := by omega
    have hh := Nat.mul_le_mul_right M hg
    nlinarith
  · interval_cases p
    · exact False.elim (even_max hb hm hpc h)
    · by_cases hM : 2<M
      · obtain ⟨r,hr,hr3,hrM⟩ := squarefree_odd_prime hm hM
        have hr5 : 5≤r := by
          by_contra! hc
          interval_cases r <;> norm_num at hr <;> contradiction
        have hz := squarefree_large_ratio hm hr hr5 hrM
        norm_num at hratio
        omega
      · interval_cases M
        · norm_num at hratio hbasic
          omega
        · obtain ⟨k,hk⟩ : ∃ k, b=k+2 := ⟨b-2,by omega⟩
          subst b
          cases k with
          | zero => decide
          | succ t => exact False.elim (three_large t h)
    · norm_num at hp
end Murthy

namespace OMA.R_oeis_a086469_R1
open OMA.S_oeis_a086469

/-- When the smallest prime occurs just once, any remaining counterexample
must have two distinct primes whose squares divide the integer. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n.factorization n.minFac = 1 →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n) →
    psigma n ≠ 2*n

/-- When the smallest prime is repeated, any remaining counterexample
must have a prime factor of strictly greater multiplicity. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 2 ≤ n.factorization n.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) →
    psigma n ≠ 2*n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086469.main := by
  intro remSingle remRepeated n hn h
  have non1 : n ≠ 1 := by
    rintro rfl
    have hb := Murthy.psigma_le_divisors 1
    rw [h] at hb
    contradiction
  have hn1 : 1<n := by omega
  have hmore : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r := by
    by_contra! bad
    exact Murthy.minFac_no_solution hn1 bad h
  by_cases two : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n
  · have pos := (Nat.minFac_prime non1).factorization_pos_of_dvd (by omega : n≠0) (Nat.minFac_dvd n)
    by_cases first : n.factorization n.minFac = 1
    · exact False.elim (remSingle n hn1 first two h)
    · exact False.elim (remRepeated n hn1 (by omega) hmore h)
  have hns : ¬ Squarefree n := by
    intro hs
    obtain ⟨r,hr,hd,lt⟩ := hmore
    have hp := Nat.minFac_prime non1
    have := Nat.factorization_eq_one_of_squarefree hs hp (Nat.minFac_dvd n)
    have := hs.natFactorization_le_one r
    omega
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p,hp0,hp2⟩ := hns
  have hp : p.Prime := hp0
  obtain ⟨b,M,hpc,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) p hp.ne_one
  have hM0 : M ≠ 0 := by rintro rfl; simp_all
  have hb : 2≤b := by
    have hq : p^2 ∣ n := by simpa [pow_two] using hp2
    have hf := (hp.pow_dvd_iff_le_factorization (by omega : n≠0)).mp hq
    rwa [he,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hM0,hp.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hpc, add_zero] at hf
  have hsM : Squarefree M := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hsq
    have hrp : p ≠ r := by
      rintro rfl
      exact hpc ((dvd_mul_right _ _).trans hsq)
    exact two ⟨p,r,hp,hr,hrp,hp2,hsq.trans (he ▸ dvd_mul_left _ _)⟩
  rw [he] at h ⊢
  exact Murthy.one_repeated hp hsM hpc hb h
end OMA.R_oeis_a086469_R1
