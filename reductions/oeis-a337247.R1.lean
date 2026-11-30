import OMAStatements.S_oeis_a337247

/-!
# Binary parity for A337247

The recurrence from the defining binomial sum represents every term after the
first with an odd denominator. Lucas's theorem determines the parity of its
numerator. Only strict positivity and divisibility at odd primes remain as
formal hypotheses.

Conjecture by Zhi-Wei Sun, https://oeis.org/A337247. Credit: @diptobiswas.
-/

namespace OMA.R_oeis_a337247_R1
open OMA.S_oeis_a337247

private theorem half_central (m : ℕ) :
    Nat.centralBinom (m+1) = 2*(2*m+1).choose m := by
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(m+1)=(m+1+m)+1 by omega,
    Nat.choose_succ_succ]
  have e := Nat.choose_symm_add (a := m+1) (b := m)
  rw [show m+1+m=2*m+1 by omega] at *
  change (2*m+1).choose m + (2*m+1).choose (m+1) = _
  rw [e]
  omega

private theorem half_parity (m : ℕ) :
    (2*m+1).choose m % 2 = 1 ↔ ∃ k : ℕ, m+1=2^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m=0
    · subst m; exact iff_of_true (by decide) ⟨0,rfl⟩
    have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2*m+1) (k := m) (p := 2)
    change _ % 2 = _ % 2 at luc
    rw [show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega] at luc
    by_cases par : m%2=0
    · rw [par] at luc
      have cent : 2 ∣ m.choose (m/2) := by
        have e := Nat.two_dvd_centralBinom_of_one_le (n := m/2) (by omega)
        simpa only [Nat.centralBinom_eq_two_mul_choose,show 2*(m/2)=m by omega] using e
      rw [Nat.choose_zero_right,one_mul,Nat.mod_eq_zero_of_dvd cent] at luc
      rw [luc]
      constructor
      · omega
      · rintro ⟨k,hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k => rw [pow_succ] at hk; omega
    · have par' : m%2=1 := by omega
      rw [par',Nat.choose_self,one_mul] at luc
      have eqm : m=2*(m/2)+1 := by omega
      rw [luc,show m.choose (m/2) = (2*(m/2)+1).choose (m/2) from congrArg (fun t => t.choose (m/2)) eqm,
        ih (m/2) (by omega)]
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨j+1,by rw [pow_succ]; omega⟩
      · rintro ⟨k,hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ j => exact ⟨j,by rw [pow_succ] at hk; omega⟩

private theorem inner_four (n : ℕ) :
    OMA.S_oeis_a337247.inner n ≡ ((n+2*n).choose (2*n) * (2*n).choose n : ℕ) [ZMOD 4] := by
  unfold OMA.S_oeis_a337247.inner
  rw [Finset.sum_range_succ]
  have rest : (4:ℤ) ∣ ∑ j ∈ Finset.range n,
      ((n.choose j * (n+2*j).choose (2*j) * (2*j).choose j : ℕ) : ℤ)*(-20:ℤ)^(n-j) := by
    apply Finset.dvd_sum
    intro j hj
    have e : 1≤n-j := by have := Finset.mem_range.mp hj; omega
    exact dvd_mul_of_dvd_right ((show (4:ℤ) ∣ -20 by decide).trans (dvd_pow_self _ (by omega))) _
  have h := Int.modEq_zero_iff_dvd.mpr rest
  simpa using h.add_right ((((n+2*n).choose (2*n) * (2*n).choose n : ℕ) : ℤ))

theorem inner_half (n : ℕ) (hn : 0<n) :
    ∃ t : ℤ, OMA.S_oeis_a337247.inner n = 2*t ∧ (Odd t ↔ ∃ k : ℕ, n=2^k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let M := (m+1+2*(m+1)).choose (2*(m+1))
  let C := (2*m+1).choose m
  have four := (Int.modEq_iff_dvd.mp (inner_four (m+1)))
  have e := half_central m
  change (2*(m+1)).choose (m+1) = 2*C at e
  change (4:ℤ) ∣ ((M * ((2*(m+1)).choose (m+1)) : ℕ) : ℤ) - OMA.S_oeis_a337247.inner (m+1) at four
  obtain ⟨z,hz⟩ := four
  rw [e] at hz
  push_cast at hz
  refine ⟨(M:ℤ)*C-2*z,by linarith only [hz],?_⟩
  have hc := half_parity m
  change C%2=1 ↔ _ at hc
  constructor
  · intro h
    apply hc.mp
    by_contra! he
    have ev : Even C := Nat.even_iff.mpr (by omega)
    obtain ⟨u,hu⟩ := ev
    rw [hu] at h
    obtain ⟨v,hv⟩ := h
    push_cast at hv
    have impossible : 2*((M:ℤ)*u-z-v)=1 := by linarith only [hv]
    omega
  · rintro ⟨k,hk⟩
    change m+1=2^k at hk
    have cm := hc.mpr ⟨k,hk⟩
    have luc := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := 2) (k := k) (a := 3) (b := 2)
    have mm : M%2=1 := by
      dsimp [M]
      rw [hk,show 2^k+2*2^k=2^k*3 by ring, mul_comm 2 (2^k)]
      exact luc
    obtain ⟨u,hu⟩ := Nat.odd_iff.mpr mm
    obtain ⟨v,hv⟩ := Nat.odd_iff.mpr cm
    refine ⟨2*(u:ℤ)*v+u+v-z,?_⟩
    rw [hu,hv]
    push_cast
    ring

private def term (n k : ℕ) : ℤ :=
  (-1:ℤ)^k*(4*k+1)*160^(n-1-k)*((2*k).choose k : ℤ)*OMA.S_oeis_a337247.inner k

private theorem recurrence (n : ℕ) (hn : 0 < n) :
    2*(2*(n:ℚ)+1)*a (n+1) = 160*n*a n+(-1:ℚ)^n*(4*n+1)*OMA.S_oeis_a337247.inner n := by
  have hs : (∑ k ∈ Finset.range (n+1), term (n+1) k) =
      160*(∑ k ∈ Finset.range n, term n k) +
      (-1:ℤ)^n*(4*n+1)*((2*n).choose n : ℤ)*OMA.S_oeis_a337247.inner n := by
    rw [Finset.sum_range_succ,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      simp only [term,show n+1-1-k=(n-1-k)+1 by omega,pow_succ]
      ring
    · simp [term]
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hs
  push_cast at hq
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (((2*n).choose n : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n≤2*n)).ne'
  have hden := Nat.succ_mul_centralBinom_succ n
  simp only [Nat.centralBinom_eq_two_mul_choose] at hden
  have hd := congrArg (fun z : ℕ => (z:ℚ)) hden
  push_cast at hd
  unfold a
  change 2*(2*(n:ℚ)+1)*((↑(∑ k ∈ Finset.range (n+1), term (n+1) k) : ℚ) /
    (↑(n+1) * ((2*(n+1)).choose (n+1) : ℚ))) =
    160*n*((↑(∑ k ∈ Finset.range n, term n k) : ℚ) /
    (↑n*((2*n).choose n : ℚ))) + _
  push_cast
  rw [hd]
  rw [hq]
  field_simp

theorem odd_representation (n : ℕ) (hn : 1<n) :
    ∃ d : ℕ, Odd d ∧ ∃ z : ℤ, (d:ℚ)*a n = z ∧
      (Odd z ↔ ∃ k : ℕ, n=2^k+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1,by decide,25,?_,iff_of_true (by decide) ⟨0,rfl⟩⟩
    norm_num [a,OMA.S_oeis_a337247.inner,Finset.sum_range_succ,Nat.choose]
  | succ n hn ih =>
    obtain ⟨d,hd,z,hz,_⟩ := ih
    obtain ⟨t,ht,hp⟩ := inner_half n (by omega)
    let u : ℤ := (-1:ℤ)^n*(4*n+1)*d
    have hu : Odd u := by
      dsimp [u]
      apply Odd.mul _ (by exact_mod_cast hd)
      exact Odd.mul ((show Odd (-1:ℤ) by decide).pow) ⟨2*n,by ring⟩
    have hrec := recurrence n (by omega)
    have htq := congrArg (fun i : ℤ => (i:ℚ)) ht
    push_cast at htq
    rw [htq] at hrec
    refine ⟨(2*n+1)*d,Odd.mul (show Odd (2*n+1) from ⟨n,rfl⟩) hd,80*n*z+u*t,?_,?_⟩
    · dsimp [u]
      push_cast
      linear_combination (d:ℚ)/2 * hrec + 80*(n:ℚ)*hz
    · have evenPart : Even (80*(n:ℤ)*z) := ⟨40*n*z,by ring⟩
      simp only [Int.odd_add',evenPart,iff_true,Int.odd_mul,hu,true_and,hp]
      constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by omega⟩

/-- Every rational term with index greater than one is positive. -/
def H1 : Prop := ∀ n : ℕ, 1<n → 0<OMA.S_oeis_a337247.a n

/-- No odd prime divides the reduced denominator. -/
def H2 : Prop := ∀ n : ℕ, 1<n → ∀ p : ℕ, p.Prime → 2<p → ¬ p ∣ (OMA.S_oeis_a337247.a n).den

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337247.main := by
  intro pos noOdd n hn
  obtain ⟨d,hd,z,hz,hpar⟩ := odd_representation n hn
  have hdpos : 0<d := by obtain ⟨k,h⟩ := hd; omega
  have hdq : (d:ℚ)≠0 := by exact_mod_cast hdpos.ne'
  have hrat : a n = (z:ℚ)/d := (eq_div_iff hdq).mpr (by simpa [mul_comm] using hz)
  have hden : (a n).den ∣ d := by
    rw [hrat]
    exact_mod_cast (show ((((z:ℚ)/(d:ℚ)).den : ℕ) : ℤ) ∣ (d:ℤ) by
      simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd z (d:ℤ))
  have unit : (a n).den=1 := by
    by_contra h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
    by_cases two : p=2
    · subst p
      obtain ⟨x,hx⟩ := hd
      obtain ⟨y,hy⟩ := hpd.trans hden
      omega
    · exact noOdd n hn p hp (lt_of_le_of_ne hp.two_le (Ne.symm two)) hpd
  have val := ((Rat.den_eq_one_iff _).mp unit).symm
  have plus := pos n hn
  rw [val] at plus
  have ip : 0<(a n).num := by exact_mod_cast plus
  refine ⟨(a n).num.toNat,by omega,?_,?_⟩
  · exact val.trans (by rw [← Int.cast_natCast,Int.toNat_of_nonneg ip.le])
  · rw [val] at hz
    have eqz : (d:ℤ)*(a n).num=z := by exact_mod_cast hz
    have dh : Odd (d:ℤ) := by exact_mod_cast hd
    simp only [←eqz,Int.odd_mul,dh,true_and] at hpar
    convert hpar using 1
    have lift : Odd ((a n).num.toNat : ℤ) ↔ Odd (a n).num := by rw [Int.toNat_of_nonneg ip.le]
    exact_mod_cast lift

end OMA.R_oeis_a337247_R1
