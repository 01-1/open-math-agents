import OMAStatements.S_oeis_a053001

-- Credit: @anuragbhatnagar

namespace OMA.R_oeis_a053001_R3

open Finset ArithmeticFunction

/-!
Use a Richert logarithmic weight on integers having no prime factor below
the eighth root of the upper square. Subtract a penalty for each prime
factor below the three-eighths power, counting multiplicity. Four or more
prime factors make the weight nonpositive. The only positive composite
terms to bound are thus semiprimes and products of three primes.

H1 falls within the published finite computation of Sorenson and Webster.
For H2 the dimension-one lower sieve at level close to the square root
gives 4 log 3 before subtraction. The upper sieve on prime multiples
costs at most 2 log 3. Hence the lower constant 109/50 holds eventually;
an effective proof from the stated threshold is still needed. The two
upper estimates H3 and H4 are on individual intervals. Their long-interval
normalized means are less than 1.55 and 0.57 respectively.
-/

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → N < 10^12 →
    ∃ p : ℕ, p.Prime ∧ N^2 < p ∧ p < (N+1)^2

def H2 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N →
    let X : ℕ := (N+1)^2
    let L := Real.log (X:ℝ)
    let K := (Ioo (N^2) X).filter (fun k => ∀ p ∈ k.primeFactorsList, X < p^8)
    let W (k : ℕ) := L - (k.primeFactorsList.map (fun p : ℕ => max (3*L/4 - 2*Real.log p) 0)).sum
    109*(2*(N:ℝ))/50 ≤ ∑ k ∈ K, W k

def H3 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N →
    let X : ℕ := (N+1)^2
    let L := Real.log (X:ℝ)
    let K := (Ioo (N^2) X).filter (fun k => ∀ p ∈ k.primeFactorsList, X < p^8)
    let W (k : ℕ) := L - (k.primeFactorsList.map (fun p : ℕ => max (3*L/4 - 2*Real.log p) 0)).sum
    (∑ k ∈ K.filter (fun k => k.primeFactorsList.length = 2), max (W k) 0) ≤ 8*(2*(N:ℝ))/5

def H4 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N →
    let X : ℕ := (N+1)^2
    let L := Real.log (X:ℝ)
    let K := (Ioo (N^2) X).filter (fun k => ∀ p ∈ k.primeFactorsList, X < p^8)
    let W (k : ℕ) := L - (k.primeFactorsList.map (fun p : ℕ => max (3*L/4 - 2*Real.log p) 0)).sum
    (∑ k ∈ K.filter (fun k => k.primeFactorsList.length = 3), max (W k) 0) ≤ 57*(2*(N:ℝ))/100

theorem list_penalty (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) (L : ℝ) :
    (l.length : ℝ)*(3*L/4) - 2*Real.log ((l.prod : ℕ):ℝ) ≤
      (l.map (fun p : ℕ => max (3*L/4 - 2*Real.log p) 0)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht : ∀ q ∈ l, 0 < q := fun q h => hl q (by simp [h])
    have prodpos : 0 < l.prod := List.prod_pos ht
    simp only [List.length_cons,List.prod_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul,Real.log_mul (by exact_mod_cast hp.ne' : (p:ℝ)≠0) (by exact_mod_cast prodpos.ne' : (l.prod:ℝ)≠0)]
    linarith only [ih ht,le_max_left (3*L/4-2*Real.log (p:ℝ)) 0]

theorem nonpos_of_four {k X : ℕ} (hk : 0 < k) (hx : k ≤ X)
    (h : 4 ≤ k.primeFactorsList.length) :
    Real.log X - (k.primeFactorsList.map (fun p : ℕ =>
      max (3*Real.log X/4-2*Real.log p) 0)).sum ≤ 0 := by
  have pen := list_penalty k.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos) (Real.log X)
  rw [Nat.prod_primeFactorsList hk.ne'] at pen
  have hlog := Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hx : (k:ℝ) ≤ X)
  have hlen : (4:ℝ) ≤ k.primeFactorsList.length := by exact_mod_cast h
  have prod := mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 3*Real.log (X:ℝ)/4)
  linarith only [pen,hlog,prod]

theorem large_interval (h2 : H2) (h3 : H3) (h4 : H4) {N : ℕ} (hN : 10^12 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ N^2 < p ∧ p < (N+1)^2 := by
  classical
  by_contra hn
  let X : ℕ := (N+1)^2
  let L := Real.log (X:ℝ)
  let K := (Ioo (N^2) X).filter (fun k => ∀ p ∈ k.primeFactorsList, X < p^8)
  let W (k : ℕ) := L - (k.primeFactorsList.map (fun p : ℕ => max (3*L/4-2*Real.log p) 0)).sum
  have lower : 109*(2*(N:ℝ))/50 ≤ ∑ k ∈ K, W k := h2 N hN
  have upper₂ : (∑ k ∈ K.filter (fun k => k.primeFactorsList.length=2), max (W k) 0) ≤
      8*(2*(N:ℝ))/5 := h3 N hN
  have upper₃ : (∑ k ∈ K.filter (fun k => k.primeFactorsList.length=3), max (W k) 0) ≤
      57*(2*(N:ℝ))/100 := h4 N hN
  have bound : (∑ k ∈ K, W k) ≤
      (∑ k ∈ K.filter (fun k => k.primeFactorsList.length=2), max (W k) 0) +
       ∑ k ∈ K.filter (fun k => k.primeFactorsList.length=3), max (W k) 0 := by
    rw [sum_filter (s:=K) (p:=fun k => k.primeFactorsList.length=2),
      sum_filter (s:=K) (p:=fun k => k.primeFactorsList.length=3),←sum_add_distrib]
    apply sum_le_sum
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Ioo.mp (mem_filter.mp hk).1
    have hkp : 1 < k := by
      have one : 1 ≤ N^2 := Nat.one_le_pow 2 N (by omega)
      omega
    have nh : ¬k.Prime := fun pp => hn ⟨k,pp,lo,hi⟩
    have pos : 0 < k.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr hkp
    have ne : k.primeFactorsList.length ≠ 1 := fun he => nh (cardFactors_eq_one_iff_prime.mp he)
    by_cases two : k.primeFactorsList.length = 2
    · simp [two]
    by_cases three : k.primeFactorsList.length = 3
    · simp [three]
    simp only [if_neg two,if_neg three,add_zero]
    exact nonpos_of_four (by omega) hi.le (by omega)
  have np : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  linarith only [lower,upper₂,upper₃,bound,np]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a053001.main := by
  intro h1 h2 h3 h4 n hn
  let N := n-1
  have hs : N+1=n := by dsimp [N]; omega
  obtain ⟨p,hp,hl,hu⟩ : ∃ p : ℕ, p.Prime ∧ N^2 < p ∧ p < (N+1)^2 := by
    by_cases small : N < 10^12
    · exact h1 N (by dsimp [N]; omega) small
    · exact large_interval h2 h3 h4 (le_of_not_gt small)
  rw [hs] at hu
  let P : Set ℕ := {q | q.Prime ∧ q < n^2}
  have bounded : BddAbove P := ⟨n^2, fun _ h => le_of_lt h.2⟩
  exact hl.trans_le (le_csSup bounded (show p ∈ P from ⟨hp,hu⟩))

end OMA.R_oeis_a053001_R3
