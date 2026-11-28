import OMAStatements.S_oeis_a195539

open OMA.S_oeis_a195539 (r2 pell)
namespace MSLPellSource
open OMA.S_oeis_a195539 (convPair sourceRatio)

-- Actual continued-fraction complete quotients for 3 + sqrt 8.
theorem cf_period :
    let r := Real.sqrt 8
    (⌊3+r⌋ = (5:ℤ)) ∧ (⌊(3+r-5)⁻¹⌋ = (1:ℤ)) ∧
    (⌊(2+r)⌋ = (4:ℤ)) ∧
    (3+r-5)⁻¹ = (2+r)/4 ∧
    ((2+r)/4-1)⁻¹ = 2+r ∧
    (2+r-4)⁻¹ = (2+r)/4 := by
  dsimp
  have hsq : (Real.sqrt 8)^2 = 8 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  have h2 : 2 < Real.sqrt 8 := by nlinarith
  have h3 : Real.sqrt 8 < 3 := by nlinarith
  have e1 : (3+Real.sqrt 8-5)⁻¹ = (2+Real.sqrt 8)/4 := by
    apply (inv_eq_iff_eq_inv).mpr
    field_simp
    nlinarith
  have e2 : ((2+Real.sqrt 8)/4-1)⁻¹ = 2+Real.sqrt 8 := by
    apply (inv_eq_iff_eq_inv).mpr
    field_simp
    nlinarith
  refine ⟨Int.floor_eq_iff.mpr ?_,?_,Int.floor_eq_iff.mpr ?_, e1,e2,?_⟩
  · constructor <;> norm_num <;> linarith
  · rw [e1]
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith
  · constructor <;> norm_num <;> linarith
  · convert e1 using 1 <;> ring

def pair (p q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (p,q)
  | n+1 => let z := pair p q n; (6*z.1-z.2,z.1)

-- Two convergents at a time, from the CF [5;1,4,1,4,...].
theorem conv_invariants (n : ℕ) :
    let u := (convPair n).1
    let v := (convPair n).2
    4*v.1=5*u.1-u.2 ∧ 4*v.2=u.1-u.2 ∧
    u.1=v.1-v.2 ∧ 5*v.2+u.2=v.1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [convPair]
    dsimp at ih
    obtain ⟨h1,h2,h3,h4⟩ := ih
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith

theorem conv_eq (n : ℕ) :
    convPair n = (pair 5 1 n,pair 6 1 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := conv_invariants n
    rw [ih] at h
    dsimp at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    simp only [convPair,ih,pair]
    congr 2 <;> linarith

theorem pair_pos (p q : ℤ) (hp : q < p) (hq : 0 < q) (n : ℕ) :
    0 < (pair p q n).2 ∧ (pair p q n).2 < (pair p q n).1 := by
  induction n with
  | zero => exact ⟨hq,hp⟩
  | succ n ih =>
    simp only [pair]
    constructor <;> linarith [ih.1,ih.2]

theorem pair_inv (p q : ℤ) (n : ℕ) :
    (pair p q n).1^2 - 6*(pair p q n).1*(pair p q n).2 + (pair p q n).2^2 =
      p^2 - 6*p*q + q^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pair]
    linear_combination ih

theorem odd_pair (n : ℕ) :
    (pair 5 1 n).1 % 2 = 1 ∧ (pair 5 1 n).2 % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [pair]
    omega

def denom (n : ℕ) : ℤ :=
  if n%2=0 then (pair 5 1 (n/2)).1*(pair 5 1 (n/2)).2
  else 2*(pair 6 1 (n/2)).1*(pair 6 1 (n/2)).2

def numer (n : ℕ) : ℤ :=
  if n%2=0 then ((pair 5 1 (n/2)).1^2-(pair 5 1 (n/2)).2^2)/2
  else (pair 6 1 (n/2)).1^2-(pair 6 1 (n/2)).2^2

theorem odd_div (n : ℕ) :
    2*(((pair 5 1 n).1^2-(pair 5 1 n).2^2)/2) =
      (pair 5 1 n).1^2-(pair 5 1 n).2^2 := by
  obtain ⟨h1,h2⟩ := odd_pair n
  have h : ((pair 5 1 n).1^2-(pair 5 1 n).2^2)%2=0 := by
    rw [Int.sub_emod, pow_two, pow_two, Int.mul_emod (pair 5 1 n).1 (pair 5 1 n).1 2, Int.mul_emod (pair 5 1 n).2 (pair 5 1 n).2 2, h1,h2]
    decide
  omega

theorem even_bezout (n : ℕ) :
    let p := (pair 6 1 n).1
    let q := (pair 6 1 n).2
    (p^2-q^2)^2 - 8*(2*p*q)^2 - 6*(2*p*q) = 1 := by
  dsimp
  have h := pair_inv 6 1 n
  norm_num at h
  linear_combination ((pair 6 1 n).1^2 + (pair 6 1 n).2^2 + 6*(pair 6 1 n).1*(pair 6 1 n).2 + 1)*h

theorem odd_bezout4 (n : ℕ) :
    let p := (pair 5 1 n).1
    let q := (pair 5 1 n).2
    let b := (p^2-q^2)/2
    b^2 - 8*(p*q)^2 + 12*(p*q) = 4 := by
  dsimp
  have h := pair_inv 5 1 n
  norm_num at h
  have h2 := odd_div n
  have hh : 4*(((pair 5 1 n).1^2-(pair 5 1 n).2^2)/2)^2 =
      ((pair 5 1 n).1^2-(pair 5 1 n).2^2)^2 := by
    linear_combination (2*(((pair 5 1 n).1^2-(pair 5 1 n).2^2)/2)+(pair 5 1 n).1^2-(pair 5 1 n).2^2)*h2
  have hh2 : 4*(((pair 5 1 n).1^2-(pair 5 1 n).2^2)/2)^2 -
      32*((pair 5 1 n).1*(pair 5 1 n).2)^2 + 48*((pair 5 1 n).1*(pair 5 1 n).2) = 16 := by
    linear_combination hh + ((pair 5 1 n).1^2+(pair 5 1 n).2^2+6*(pair 5 1 n).1*(pair 5 1 n).2-4)*h
  linarith only [hh2]
end MSLPellSource

namespace MSLPellSource
open OMA.S_oeis_a195539 (convPair sourceRatio)
theorem denom_pos (n : ℕ) : 0 < denom n := by
  unfold denom
  split
  · have h := pair_pos 5 1 (by decide) (by decide) (n/2)
    exact mul_pos (by linarith [h.1,h.2]) h.1
  · have h := pair_pos 6 1 (by decide) (by decide) (n/2)
    exact mul_pos (mul_pos (by decide) (by linarith [h.1,h.2])) h.1

theorem coprime (n : ℕ) : Nat.Coprime (numer n).natAbs (denom n).natAbs := by
  change Int.gcd (numer n) (denom n) = 1
  unfold numer denom
  split
  · rename_i hn
    let p := (pair 5 1 (n/2)).1
    let q := (pair 5 1 (n/2)).2
    let b := (p^2-q^2)/2
    let a := p*q
    change Int.gcd b a = 1
    have h4 := odd_bezout4 (n/2)
    change b^2-8*a^2+12*a=4 at h4
    have hp := odd_pair (n/2)
    have ha : a % 2 = 1 := by
      change (p*q)%2=1
      rw [Int.mul_emod]
      change ((pair 5 1 (n/2)).1%2*((pair 5 1 (n/2)).2%2))%2=1
      rw [hp.1,hp.2]
      decide
    have d4 : Int.gcd b a ∣ 4 := by
      apply Int.gcd_dvd_iff.mpr
      refine ⟨b,12-8*a,?_⟩
      change (4:ℤ) = b*b+a*(12-8*a)
      calc
        (4:ℤ) = b^2-8*a^2+12*a := h4.symm
        _ = _ := by ring
    have da : (↑(Int.gcd b a) : ℤ) ∣ a := Int.gcd_dvd_right b a
    have hg : Int.gcd b a = 1 ∨ Int.gcd b a = 2 ∨ Int.gcd b a = 4 := by
      have hb := Nat.le_of_dvd (by decide : 0 < 4) d4
      interval_cases (Int.gcd b a) <;> simp_all
    rcases hg with h|h|h
    · exact h
    · rw [h] at da
      omega
    · rw [h] at da
      omega
  · rename_i hn
    let p := (pair 6 1 (n/2)).1
    let q := (pair 6 1 (n/2)).2
    let b := p^2-q^2
    let a := 2*p*q
    change Int.gcd b a = 1
    have h := even_bezout (n/2)
    change b^2-8*a^2-6*a=1 at h
    apply Nat.dvd_one.mp
    apply Int.gcd_dvd_iff.mpr
    refine ⟨b,-8*a-6,?_⟩
    change (1:ℤ) = b*b+a*(-8*a-6)
    calc
      (1:ℤ) = b^2-8*a^2-6*a := h.symm
      _ = _ := by ring

theorem ratio_eq (n : ℕ) : sourceRatio n = (numer n:ℚ)/(denom n:ℚ) := by
  unfold sourceRatio numer denom
  rw [conv_eq]
  split
  · rename_i h
    have h := odd_div (n/2)
    have hc : (2:ℚ)*((( (pair 5 1 (n/2)).1^2-(pair 5 1 (n/2)).2^2)/2 : ℤ):ℚ) =
        ((pair 5 1 (n/2)).1:ℚ)^2-((pair 5 1 (n/2)).2:ℚ)^2 := by exact_mod_cast h
    push_cast
    rw [←hc]
    rw [mul_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]
  · rename_i h
    push_cast
    ring

theorem source_numer (n : ℕ) : (sourceRatio n).num = numer n := by
  rw [ratio_eq]
  exact Rat.num_div_eq_of_coprime (denom_pos n) (coprime n)

theorem source_denom (n : ℕ) : ((sourceRatio n).den:ℤ) = denom n := by
  rw [ratio_eq]
  exact Rat.den_div_eq_of_coprime (denom_pos n) (coprime n)
end MSLPellSource

namespace MSLPell
def pair (p q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (p,q)
  | n+1 => let z := pair p q n; (6*z.1-z.2,z.1)

def prodSeq (p q : ℚ) (n : ℕ) : ℚ :=
  (pair p q n).1 * (pair p q n).2

def diffSeq (p q : ℚ) (n : ℕ) : ℚ :=
  (pair p q n).1^2 - (pair p q n).2^2

theorem prod_rec (p q : ℚ) (n : ℕ) :
    prodSeq p q (n+3) = 35*prodSeq p q (n+2)-35*prodSeq p q (n+1)+prodSeq p q n := by
  simp only [prodSeq, pair]
  ring

theorem diff_rec (p q : ℚ) (n : ℕ) :
    diffSeq p q (n+2) = 34*diffSeq p q (n+1)-diffSeq p q n := by
  simp only [diffSeq, pair]
  ring

def a (n : ℕ) : ℚ :=
  if n%2=0 then prodSeq 5 1 (n/2) else 2*prodSeq 6 1 (n/2)

def b (n : ℕ) : ℚ :=
  if n%2=0 then diffSeq 5 1 (n/2)/2 else diffSeq 6 1 (n/2)

def r3 (x y z : ℚ) : ℕ → ℚ
  | 0 => x
  | 1 => y
  | 2 => z
  | n+3 => 35*r3 x y z (n+2)-35*r3 x y z (n+1)+r3 x y z n

open OMA.S_oeis_a195539 (r2)

theorem prod_ident (p q c : ℚ) (n : ℕ) :
    c*prodSeq p q n = r3 (c*prodSeq p q 0) (c*prodSeq p q 1) (c*prodSeq p q 2) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n+3 =>
      rw [prod_rec, r3, ←ih (n+2) (by omega), ←ih (n+1) (by omega), ←ih n (by omega)]
      ring

theorem diff_ident (p q c : ℚ) (n : ℕ) :
    c*diffSeq p q n = r2 (c*diffSeq p q 0) (c*diffSeq p q 1) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      rw [diff_rec, r2, ←ih (n+1) (by omega), ←ih n (by omega)]
      ring

theorem a_rec (n : ℕ) :
    a (n+6) = 35*a (n+4)-35*a (n+2)+a n := by
  have h2 : (n+2)%2=n%2 := by omega
  have h4 : (n+4)%2=n%2 := by omega
  have h6 : (n+6)%2=n%2 := by omega
  have d2 : (n+2)/2=n/2+1 := by omega
  have d4 : (n+4)/2=n/2+2 := by omega
  have d6 : (n+6)/2=n/2+3 := by omega
  simp only [a,h2,h4,h6,d2,d4,d6]
  split
  · exact prod_rec 5 1 (n/2)
  · rw [prod_rec]
    ring

theorem b_rec (n : ℕ) :
    b (n+4) = 34*b (n+2)-b n := by
  have h2 : (n+2)%2=n%2 := by omega
  have h4 : (n+4)%2=n%2 := by omega
  have d2 : (n+2)/2=n/2+1 := by omega
  have d4 : (n+4)/2=n/2+2 := by omega
  simp only [b,h2,h4,d2,d4]
  split
  · rw [diff_rec]
    ring
  · exact diff_rec 6 1 (n/2)
end MSLPell

namespace MSLPell

theorem a_odd_bisection (n : ℕ) :
    a (2*n) = r3 1 5 145 (n+1) := by
  have h : (2*n)%2=0 := by omega
  have d : (2*n)/2=n := by omega
  simp only [a,h,if_true,d]
  clear h d
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [prodSeq, diffSeq, pair, r3, r2]
    | 1 => norm_num [prodSeq, diffSeq, pair, r3, r2]
    | 2 => norm_num [prodSeq, diffSeq, pair, r3, r2]
    | n+3 =>
      rw [prod_rec]
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have h2 := ih (n+2) (by omega)
      rw [h0,h1,h2]
      conv_rhs => rw [show n+3+1 = (n+1)+3 by omega, r3]

theorem a_even_bisection (n : ℕ) :
    a (2*n+1) = r3 0 12 420 (n+1) := by
  have h : ¬ (2*n+1)%2=0 := by omega
  have d : (2*n+1)/2=n := by omega
  simp only [a,h,if_false,d]
  clear h d
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [prodSeq, diffSeq, pair, r3, r2]
    | 1 => norm_num [prodSeq, diffSeq, pair, r3, r2]
    | 2 => norm_num [prodSeq, diffSeq, pair, r3, r2]
    | n+3 =>
      have hp := prod_rec 6 1 n
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have h2 := ih (n+2) (by omega)
      conv_rhs => rw [show n+3+1 = (n+1)+3 by omega, r3]
      linear_combination 2*hp + 35*h2 - 35*h1 + h0

open OMA.S_oeis_a195539 (pell)

theorem pell_stride (n : ℕ) :
    pell (n+8) = 34*pell (n+4)-pell n := by
  simp only [pell]
  ring

theorem b_odd_bisection (n : ℕ) :
    b (2*n) = pell (4*n+4) := by
  have h : (2*n)%2=0 := by omega
  have d : (2*n)/2=n := by omega
  simp only [b,h,if_true,d]
  clear h d
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [prodSeq, diffSeq, pair, r3, r2, pell]
    | 1 => norm_num [prodSeq, diffSeq, pair, r3, r2, pell]
    | n+2 =>
      have hp := diff_rec 5 1 n
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have he := pell_stride (4*n+4)
      rw [show 4*n+4+8=4*(n+2)+4 by omega,show 4*n+4+4=4*(n+1)+4 by omega] at he
      linear_combination hp/2 + 34*h1 - h0 - he

theorem b_even_bisection (n : ℕ) :
    b (2*n+1) = r2 1 35 (n+1) := by
  have h : ¬ (2*n+1)%2=0 := by omega
  have d : (2*n+1)/2=n := by omega
  simp only [b,h,if_false,d]
  clear h d
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [prodSeq, diffSeq, pair, r3, r2, pell]
    | 1 => norm_num [prodSeq, diffSeq, pair, r3, r2, pell]
    | n+2 =>
      rw [diff_rec]
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      rw [h0,h1]
      conv_rhs => rw [show n+2+1=(n+1)+2 by omega,r2]

end MSLPell
namespace MSLPellSource
open OMA.S_oeis_a195539 (convPair sourceRatio)
theorem cast_pair (p q : ℤ) (n : ℕ) :
    ((pair p q n).1:ℚ) = (MSLPell.pair (p:ℚ) (q:ℚ) n).1 ∧
    ((pair p q n).2:ℚ) = (MSLPell.pair (p:ℚ) (q:ℚ) n).2 := by
  induction n with
  | zero => simp [pair,MSLPell.pair]
  | succ n ih =>
    simp only [pair,MSLPell.pair,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem a_source (n : ℕ) : ((sourceRatio n).den:ℚ) = MSLPell.a n := by
  have h := source_denom n
  have h' : ((sourceRatio n).den:ℚ) = (denom n:ℚ) := by exact_mod_cast h
  rw [h']
  unfold denom MSLPell.a MSLPell.prodSeq
  split
  · push_cast
    rw [(cast_pair 5 1 (n/2)).1,(cast_pair 5 1 (n/2)).2]
    norm_num
  · push_cast
    rw [(cast_pair 6 1 (n/2)).1,(cast_pair 6 1 (n/2)).2]
    norm_num
    ring

theorem b_source (n : ℕ) : ((sourceRatio n).num:ℚ) = MSLPell.b n := by
  rw [source_numer]
  unfold numer MSLPell.b MSLPell.diffSeq
  split
  · have h := odd_div (n/2)
    have h' : (2:ℚ)*((((pair 5 1 (n/2)).1^2-(pair 5 1 (n/2)).2^2)/2:ℤ):ℚ) =
        ((pair 5 1 (n/2)).1:ℚ)^2-((pair 5 1 (n/2)).2:ℚ)^2 := by exact_mod_cast h
    rw [(cast_pair 5 1 (n/2)).1,(cast_pair 5 1 (n/2)).2] at h'
    norm_num at h'
    linarith
  · push_cast
    rw [(cast_pair 6 1 (n/2)).1,(cast_pair 6 1 (n/2)).2]
    norm_num
end MSLPellSource
open OMA.S_oeis_a195539
theorem OMA.solution : type_of% @OMA.S_oeis_a195539.main := by
  refine ⟨?_,?_,?_⟩
  · intro n
    simp only [a, MSLPellSource.b_source]
    exact MSLPell.b_rec n
  · intro n
    simpa only [a, MSLPellSource.b_source] using MSLPell.b_odd_bisection n
  · intro n
    simpa only [a, MSLPellSource.b_source] using MSLPell.b_even_bisection n
