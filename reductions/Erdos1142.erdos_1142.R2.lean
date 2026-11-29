import FormalConjectures.ErdosProblems.«1142»
import Mathlib
/-! An exact finite-sieve criterion for Erdős 1142.

At prime cutoff B, inspect every required positive shift n−2^k. Reject it
when it has a prime divisor at most B distinct from the shift itself.
Candidates have at least six ones in binary; a separate period-36 proof
excludes all larger solutions of lower weight. The theorem below proves the
CRT hypothesis H1: arbitrarily large odd multiples of every chosen odd prime
can simultaneously end in six binary ones. In particular no fixed prime
cutoff can suffice to exclude all candidates.

The remaining condition H2 is boundedness, for each lower search bound, of
the least surviving candidate as B increases. A cutoff equal to the alleged
upper search bound decides primality of every tested shift. -/
namespace OMA.R_Erdos1142_erdos_1142_R2
open Erdos1142 Finset

/-- Any finite collection of odd prime obstructions can be avoided arbitrarily
far out, with the last six binary digits all equal to one. -/
def H1 : Prop := ∀ L B : ℕ, ∃ n ≥ L, n ≡ 63 [MOD 64] ∧
  ∀ p : ℕ, p.Prime → p≠2 → p≤B → p ∣ n

/-- For each starting point the least surviving candidate stays bounded as
the prime-divisor cutoff grows. The candidate tests all required shifts;
a prime divisor equal to the entire difference is expressly permitted. -/
def H2 : Prop := ∀ L : ℕ, ∃ U : ℕ, ∀ B : ℕ,
  sInf {n : ℕ | L≤n ∧ 6≤n.bitIndices.length ∧
    ∀ k p : ℕ, 0<k → 2^k<n → p.Prime → p≤B → p ∣ n-2^k → n-2^k=p} ≤ U

theorem finite_sieve_unbounded : H1 := by
  intro L B
  let I := (range (B+1)).filter fun p : ℕ => p.Prime ∧ p≠2
  let Q := ∏ p ∈ I, p
  have qpos : 0<Q := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have co2 : Nat.Coprime 2 Q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have ph := (mem_filter.mp hp).2
    exact (Nat.coprime_primes Nat.prime_two ph.1).mpr (Ne.symm ph.2)
  have co : Nat.Coprime 64 Q := by
    change Nat.Coprime (2^6) Q
    exact co2.pow_left _
  obtain ⟨r,hr,hq⟩ := Nat.chineseRemainder co 63 0
  let z := 64*Q*L+r
  have zl : L≤z := by
    dsimp [z]
    have one : 1≤64*Q := by omega
    have le := Nat.mul_le_mul_right L one
    omega
  have z64 : z ≡ r [MOD 64] := by
    symm
    apply (Nat.modEq_iff_dvd' (show r≤z by dsimp [z]; omega)).mpr
    dsimp [z]
    simpa only [Nat.add_sub_cancel] using dvd_mul_of_dvd_left (dvd_mul_right 64 Q) L
  have zQ : Q ∣ z := by
    have rd := Nat.modEq_zero_iff_dvd.mp hq
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left Q 64) L) rd
  refine ⟨z,zl,z64.trans hr,?_⟩
  intro p pp p2 pB
  exact (dvd_prod_of_mem id (show p∈I from mem_filter.mpr ⟨mem_range.mpr (by omega),pp,p2⟩)).trans zQ

private theorem many_digits {n : ℕ} (h : n ≡ 63 [MOD 64]) : 6≤n.bitIndices.length := by
  have rem : n%64=63 := h
  have nn : n=64*(n/64)+63 := by omega
  let a := n/64
  have eq : n=2*(2*(2*(2*(2*(2*a+1)+1)+1)+1)+1)+1 := by
    calc n=64*a+63 := nn
         _ = _ := by ring
  rw [eq]
  simp only [Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
  omega

private theorem many_digits_ne_one {n k : ℕ} (six : 6≤n.bitIndices.length) (hk : 0<k)
    (ht : 2^k<n) : n-2^k≠1 := by
  intro no
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have eq : n=2*2^i+1 := by rw [pow_succ,Nat.mul_comm] at ht no; omega
  rw [eq,Nat.bitIndices_two_mul_add_one,Nat.bitIndices_two_pow] at six
  simp at six

theorem main : H1 → H2 → type_of% @Erdos1142.erdos_1142 := by
  intro h₁ h₂
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro K
  let L := max (K+1) 3
  obtain ⟨U,hU⟩ := h₂ L
  let A := {n : ℕ | L≤n ∧ 6≤n.bitIndices.length ∧
    ∀ k p : ℕ, 0<k → 2^k<n → p.Prime → p≤U → p ∣ n-2^k → n-2^k=p}
  have ne : A.Nonempty := by
    obtain ⟨n,hn,mod,primes⟩ := h₁ L U
    refine ⟨n,hn,many_digits mod,?_⟩
    intro k p hk ht hp pU dvd
    have congr : 2^k ≡ n [MOD p] := (Nat.modEq_iff_dvd' ht.le).mpr dvd
    have odd : n ≡ 63 [MOD 2] := mod.of_dvd (by decide)
    have peq : p=2 := by
      by_contra p2
      have pn := primes p hp p2 pU
      have dp := Nat.modEq_zero_iff_dvd.mp (congr.trans (Nat.modEq_zero_iff_dvd.mpr pn))
      exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dp))
    subst p
    have ev : 2^k ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
    exact False.elim ((by decide : ¬0≡63 [MOD 2]) (ev.symm.trans (congr.trans odd)))
  let z := sInf A
  have hz : z∈A := Nat.sInf_mem ne
  have upper : z≤U := hU U
  obtain ⟨zl,six,pass⟩ := hz
  have high : K<z := (lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)).trans_le zl
  have z3 : 3≤z := (le_max_right _ _).trans zl
  refine ⟨z,⟨by omega,?_⟩,high⟩
  intro k hk ht
  let w := z-2^k
  have wp : 0<w := Nat.sub_pos_of_lt ht
  have wn : w≠1 := many_digits_ne_one six hk ht
  have prime := Nat.minFac_prime wn
  have le : w.minFac≤U := (Nat.le_of_dvd wp (Nat.minFac_dvd _)).trans ((Nat.sub_le _ _).trans upper)
  have eq := pass k w.minFac hk ht prime le (Nat.minFac_dvd w)
  change w=w.minFac at eq
  change w.Prime
  rw [eq]
  exact prime

end OMA.R_Erdos1142_erdos_1142_R2
