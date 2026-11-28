import OMAStatements.S_oeis_a195557

namespace MSL195557
attribute [local instance] Classical.propDecidable
open OMA.S_oeis_a195557

def T (z : Pair) : Pair := (4*z.1+3*z.2,3*z.1+2*z.2)
def map (z : Pair × Pair × Pair) : Pair × Pair × Pair :=
  (T z.1,T z.2.1,T z.2.2)
def step (z : Pair × Pair × Pair) : Pair × Pair × Pair :=
  let u := add z.2.1 z.2.2
  let v := add (twice u) z.2.2
  (u,v,add u v)

theorem commute (z : Pair × Pair × Pair) : step (map z) = map (step z) := by
  rcases z with ⟨⟨a,b⟩,⟨⟨c,d⟩,⟨e,f⟩⟩⟩
  ext <;> simp [step,map,T,add,twice] <;> ring

theorem block_shift (n : ℕ) : block (n+1) = map (block n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      block (n+1+1) = step (block (n+1)) := rfl
      _ = step (map (block n)) := by rw [ih]
      _ = map (step (block n)) := commute _
      _ = map (block (n+1)) := rfl

theorem conv_stride (n : ℕ) : conv (n+3) = T (conv n) := by
  have hd : (n+3)/3 = n/3+1 := by omega
  have hm : (n+3)%3 = n%3 := by omega
  unfold conv
  rw [hd,hm,block_shift]
  dsimp [map]
  split_ifs <;> rfl


theorem conv_stride_rec (n : ℕ) :
    (conv (n+6)).1 = 6*(conv (n+3)).1 + (conv n).1 ∧
    (conv (n+6)).2 = 6*(conv (n+3)).2 + (conv n).2 := by
  have h1 := conv_stride (n+3)
  have h0 := conv_stride n
  have hi : n+3+3=n+6 := by omega
  rw [hi,h0] at h1
  rw [h1,h0]
  constructor <;> simp only [T] <;> ring

def difference (n : ℕ) : ℤ := (conv n).1^2-(conv n).2^2

theorem diff_stride_rec (n : ℕ) :
    difference (n+9) =
    37*difference (n+6)+37*difference (n+3)-difference n := by
  let p : ℕ → ℤ := fun k => (conv (n+3*k)).1
  let q : ℕ → ℤ := fun k => (conv (n+3*k)).2
  have hp (k : ℕ) : p (k+2) = 6*p (k+1)+p k := by
    have h := (conv_stride_rec (n+3*k)).1
    change (conv (n+3*(k+2))).1 = 6*(conv (n+3*(k+1))).1+(conv (n+3*k)).1
    convert h using 1 <;> congr 1
  have hq (k : ℕ) : q (k+2) = 6*q (k+1)+q k := by
    have h := (conv_stride_rec (n+3*k)).2
    change (conv (n+3*(k+2))).2 = 6*(conv (n+3*(k+1))).2+(conv (n+3*k)).2
    convert h using 1 <;> congr 1
  have h0p := hp 0
  have h1p := hp 1
  have h0q := hq 0
  have h1q := hq 1
  dsimp [p,q] at h0p h1p h0q h1q
  unfold difference
  rw [h1p,h1q,h0p,h0q]
  ring


/-- Pell-type integral norm flipped by the determinant -1 block matrix. -/
def normForm (z : Pair) : ℤ := 3*z.1^2-2*z.1*z.2-3*z.2^2

theorem normForm_T (z : Pair) : normForm (T z) = -normForm z := by
  rcases z with ⟨p,q⟩
  simp only [normForm,T]
  ring

theorem normForm_stride (n : ℕ) :
    normForm (conv (n+3)) = -normForm (conv n) := by
  rw [conv_stride,normForm_T]


/-- The unimodular three-step transformation preserves primitive pairs. -/
theorem T_isCoprime (p q : ℤ) (h : IsCoprime p q) :
    IsCoprime (4*p+3*q) (3*p+2*q) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  apply Int.gcd_eq_one_iff.mpr
  intro c hcu hcv
  have hh := Int.gcd_eq_one_iff.mp (Int.isCoprime_iff_gcd_eq_one.mp h)
  rcases hcu with ⟨x,hx⟩
  rcases hcv with ⟨y,hy⟩
  apply hh c
  · refine ⟨-2*x+3*y, ?_⟩
    calc
      p = -2*(4*p+3*q)+3*(3*p+2*q) := by ring
      _ = c*(-2*x+3*y) := by rw [hx,hy]; ring
  · refine ⟨3*x-4*y, ?_⟩
    calc
      q = 3*(4*p+3*q)-4*(3*p+2*q) := by ring
      _ = c*(3*x-4*y) := by rw [hx,hy]; ring

theorem conv_coprime (n : ℕ) : IsCoprime (conv n).1 (conv n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 3
    · interval_cases n <;> norm_num [conv,block]
    · have hprev := ih (n-3) (by omega)
      have hstep := conv_stride (n-3)
      have he : n-3+3=n := by omega
      rw [he] at hstep
      rw [hstep]
      exact T_isCoprime _ _ hprev


/-- Primitive convergent pairs give square differences coprime to p*q.
This is the key arithmetic normalization fact for the source rational. -/
theorem diff_coprime_product (p q : ℤ) (h : IsCoprime p q) :
    IsCoprime (p^2-q^2) (p*q) := by
  have hp : IsCoprime (p^2-q^2) p := by
    have hh := (h.symm.pow_left (m:=2)).neg_left
    rw [show p^2-q^2=-(q^2)+p*p by ring]
    exact (IsCoprime.add_mul_left_left_iff).mpr hh
  have hq : IsCoprime (p^2-q^2) q := by
    have hh := h.pow_left (m:=2)
    rw [show p^2-q^2=p^2+q*(-q) by ring]
    exact (IsCoprime.add_mul_left_left_iff).mpr hh
  exact hp.mul_right hq


theorem conv_positive (n : ℕ) : 0 < (conv n).1 ∧ 0 < (conv n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 3
    · interval_cases n <;> norm_num [conv,block]
    · have hprev := ih (n-3) (by omega)
      have hstep := conv_stride (n-3)
      have he : n-3+3=n := by omega
      rw [he] at hstep
      rw [hstep]
      dsimp [T]
      constructor <;> omega


theorem primitive_num_odd (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hc : IsCoprime p q) (hpo : p%2=1) (hqo : q%2=1) :
    (((p:ℚ)^2-(q:ℚ)^2)/(2*(p:ℚ)*(q:ℚ))).num = (p^2-q^2)/2 := by
  have hd : (p^2-q^2)%2=0 := by
    rw [Int.sub_emod,pow_two,pow_two,Int.mul_emod p p 2,Int.mul_emod q q 2,hpo,hqo]
    decide
  have hh : 2*((p^2-q^2)/2)=p^2-q^2 := by omega
  have hc1 := diff_coprime_product p q hc
  have hc2 : IsCoprime (2*((p^2-q^2)/2)) (p*q) := by rw [hh]; exact hc1
  have hc3 := (IsCoprime.mul_left_iff.mp hc2).2
  have hnat : ((p^2-q^2)/2).natAbs.Coprime (p*q).natAbs := by
    change Int.gcd ((p^2-q^2)/2) (p*q)=1
    exact Int.isCoprime_iff_gcd_eq_one.mp hc3
  have hb : 0 < p*q := mul_pos hp hq
  have ratEq : ((p:ℚ)^2-(q:ℚ)^2)/(2*(p:ℚ)*(q:ℚ)) =
      (((p^2-q^2)/2:ℤ):ℚ)/((p*q:ℤ):ℚ) := by
    have hc4 : (2:ℚ)*(((p^2-q^2)/2:ℤ):ℚ) = ((p^2-q^2:ℤ):ℚ) := by exact_mod_cast hh
    have hcast : (↑p:ℚ)^2-(↑q:ℚ)^2 = 2*(((p^2-q^2)/2:ℤ):ℚ) := by
      calc
        (↑p:ℚ)^2-(↑q:ℚ)^2 = ((p^2-q^2:ℤ):ℚ) := by push_cast; ring
        _ = _ := hc4.symm
    rw [hcast]
    push_cast
    ring
  rw [ratEq]
  exact Rat.num_div_eq_of_coprime hb hnat


/-- Opposite-parity primitive pairs have the full square difference as
reduced rational numerator, with no factor of two. -/
theorem primitive_num_mixed (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hc : IsCoprime p q) (hm : p%2 ≠ q%2) :
    (((p:ℚ)^2-(q:ℚ)^2)/(2*(p:ℚ)*(q:ℚ))).num = p^2-q^2 := by
  have hp2 : p^2%2=p%2 := by
    have hh : p%2=0 ∨ p%2=1 := by omega
    rcases hh with hh|hh <;> rw [pow_two,Int.mul_emod,hh] <;> decide
  have hq2 : q^2%2=q%2 := by
    have hh : q%2=0 ∨ q%2=1 := by omega
    rcases hh with hh|hh <;> rw [pow_two,Int.mul_emod,hh] <;> decide
  have ho : (p^2-q^2)%2=1 := by
    rw [Int.sub_emod,hp2,hq2]
    omega
  have hc2 : IsCoprime (p^2-q^2) (2:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change (p^2-q^2).natAbs.Coprime 2
    exact Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr (Int.odd_iff.mpr ho))
  have hpq := diff_coprime_product p q hc
  have hcop : IsCoprime (p^2-q^2) (2*p*q) := by
    rw [show (2:ℤ)*p*q=2*(p*q) by ring]
    exact hc2.mul_right hpq
  have hnat : (p^2-q^2).natAbs.Coprime (2*p*q).natAbs := by
    change Int.gcd (p^2-q^2) (2*p*q)=1
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hb : 0 < 2*p*q := by positivity
  have ratEq : ((p:ℚ)^2-(q:ℚ)^2)/(2*(p:ℚ)*(q:ℚ)) =
      ((p^2-q^2:ℤ):ℚ)/((2*p*q:ℤ):ℚ) := by
    push_cast
    ring
  rw [ratEq]
  exact Rat.num_div_eq_of_coprime hb hnat


/-- A primitive pair cannot have two even coordinates. -/
theorem coprime_not_both_even (p q : ℤ) (h : IsCoprime p q) :
    ¬ (p%2=0 ∧ q%2=0) := by
  rintro ⟨hp,hq⟩
  have hc := Int.gcd_eq_one_iff.mp (Int.isCoprime_iff_gcd_eq_one.mp h)
  have hpd : (2:ℤ) ∣ p := Int.dvd_of_emod_eq_zero hp
  have hqd : (2:ℤ) ∣ q := Int.dvd_of_emod_eq_zero hq
  have hbad := hc 2 hpd hqd
  norm_num at hbad

/-- Source-exact rational numerator with the one possible parity reduction. -/
theorem primitive_num_formula (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hc : IsCoprime p q) :
    (((p:ℚ)^2-(q:ℚ)^2)/(2*(p:ℚ)*(q:ℚ))).num =
    if p%2=1 ∧ q%2=1 then (p^2-q^2)/2 else (p^2-q^2) := by
  by_cases hboth : p%2=1 ∧ q%2=1
  · simp only [if_pos hboth]
    exact primitive_num_odd p q hp hq hc hboth.1 hboth.2
  · simp only [if_neg hboth]
    have hm : p%2 ≠ q%2 := by
      intro heq
      have hpr : p%2=0 ∨ p%2=1 := by omega
      have hqr : q%2=0 ∨ q%2=1 := by omega
      rcases hpr with hpr|hpr <;> rcases hqr with hqr|hqr
      · exact coprime_not_both_even p q hc ⟨hpr,hqr⟩
      · omega
      · omega
      · exact hboth ⟨hpr,hqr⟩
    exact primitive_num_mixed p q hp hq hc hm

def bothOdd (n : ℕ) : Prop := (conv n).1%2=1 ∧ (conv n).2%2=1

theorem a_source_formula (n : ℕ) :
    a n = if bothOdd n then difference n / 2 else difference n := by
  have hp := conv_positive n
  have hc := conv_coprime n
  unfold a difference bothOdd
  dsimp
  split_ifs with h
  · exact primitive_num_odd _ _ hp.1 hp.2 hc h.1 h.2
  · simpa only [if_neg h] using
      (primitive_num_formula (conv n).1 (conv n).2 hp.1 hp.2 hc)


/-- Parity of the two reduced rational coordinates is invariant under three
convergent steps; T swaps their parity and preserves the both-odd class. -/
theorem bothOdd_stride (n : ℕ) : bothOdd (n+3) ↔ bothOdd n := by
  unfold bothOdd
  rw [conv_stride]
  rcases conv n with ⟨p,q⟩
  dsimp [T]
  constructor
  · rintro ⟨hp,hq⟩
    constructor <;> omega
  · rintro ⟨hp,hq⟩
    constructor <;> omega

theorem difference_even_of_bothOdd (n : ℕ) (h : bothOdd n) :
    difference n % 2 = 0 := by
  rcases h with ⟨hp,hq⟩
  unfold difference
  rw [Int.sub_emod,pow_two,pow_two,
      Int.mul_emod (conv n).1 (conv n).1 2,
      Int.mul_emod (conv n).2 (conv n).2 2,hp,hq]
  decide

/-- The complete source-level recurrence for Rat.num, not merely for the
unreduced square difference. This is the first conjunct of A195557.main. -/
theorem source_a_recurrence (n : ℕ) :
    a (n+9) = 37*a (n+6)+37*a (n+3)-a n := by
  have hrec := diff_stride_rec n
  have hn3 : n+3+3=n+6 := by omega
  have hn6 : n+6+3=n+9 := by omega
  by_cases h : bothOdd n
  · have h3 : bothOdd (n+3) := (bothOdd_stride n).mpr h
    have h6 : bothOdd (n+6) := by
      rw [←hn3]
      exact (bothOdd_stride (n+3)).mpr h3
    have h9 : bothOdd (n+9) := by
      rw [←hn6]
      exact (bothOdd_stride (n+6)).mpr h6
    rw [a_source_formula (n+9),a_source_formula (n+6),
        a_source_formula (n+3),a_source_formula n]
    simp only [if_pos h9,if_pos h6,if_pos h3,if_pos h]
    have hm0 := difference_even_of_bothOdd n h
    have hm3 := difference_even_of_bothOdd (n+3) h3
    have hm6 := difference_even_of_bothOdd (n+6) h6
    have hm9 := difference_even_of_bothOdd (n+9) h9
    omega
  · have h3 : ¬bothOdd (n+3) := by
      intro x
      exact h ((bothOdd_stride n).mp x)
    have h6 : ¬bothOdd (n+6) := by
      intro x
      apply h3
      rw [←hn3] at x
      exact (bothOdd_stride (n+3)).mp x
    have h9 : ¬bothOdd (n+9) := by
      intro x
      apply h6
      rw [←hn6] at x
      exact (bothOdd_stride (n+6)).mp x
    rw [a_source_formula (n+9),a_source_formula (n+6),
        a_source_formula (n+3),a_source_formula n]
    simpa only [if_neg h9,if_neg h6,if_neg h3,if_neg h] using hrec


/-- Source-exact initial numerator values needed to determine the generating
function (all computed by Lean from the rational definitions). -/
theorem a_initial :
    a 0 = 0 ∧ a 1 = 5 ∧ a 2 = 7 ∧ a 3 = 12 ∧ a 4 = 155 ∧
    a 5 = 301 ∧ a 6 = 444 ∧ a 7 = 5921 ∧ a 8 = 11395 := by
  norm_num [a,conv,block,add,twice]


open PowerSeries

theorem coeff_source_denominator (n : ℕ) :
    coeff n (((1-37*X^3-37*X^6+X^9) * mk a) : ℤ⟦X⟧) =
      a n - 37*(if 3 ≤ n then a (n-3) else 0) -
      37*(if 6 ≤ n then a (n-6) else 0) +
      (if 9 ≤ n then a (n-9) else 0) := by
  have h : ((1-37*X^3-37*X^6+X^9) * mk a : ℤ⟦X⟧) =
      mk a - (C 37)*(X^3 * mk a) - (C 37)*(X^6 * mk a) + X^9 * mk a := by
    simp only [map_ofNat]
    ring
  rw [h]
  simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',coeff_mk]


/-- Coefficients of the explicitly stated numerator polynomial. -/
def targetCoeff (n : ℕ) : ℤ :=
  if n=1 then 5 else if n=2 then 7 else if n=3 then 12 else
  if n=4 then -30 else if n=5 then 42 else if n=7 then 1 else
  if n=8 then -1 else 0

theorem coeff_source_numerator (n : ℕ) :
    coeff n ((-X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5)) : ℤ⟦X⟧) = targetCoeff n := by
  have heq : ((-X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5)) : ℤ⟦X⟧) =
      -X^8+X^7+42*X^5-30*X^4+12*X^3+7*X^2+5*X := by ring
  rw [heq]
  simp only [map_add,map_sub,map_neg]
  simp only [show (42:ℤ⟦X⟧)=C (42:ℤ) by simp,
    show (30:ℤ⟦X⟧)=C (30:ℤ) by simp,
    show (12:ℤ⟦X⟧)=C (12:ℤ) by simp,
    show (7:ℤ⟦X⟧)=C (7:ℤ) by simp,
    show (5:ℤ⟦X⟧)=C (5:ℤ) by simp,
    coeff_C_mul,coeff_X_pow,coeff_X]
  by_cases h : n < 9
  · interval_cases n <;> norm_num [targetCoeff]
  · have hh1 : n ≠ 1 := by omega
    have hh2 : n ≠ 2 := by omega
    have hh3 : n ≠ 3 := by omega
    have hh4 : n ≠ 4 := by omega
    have hh5 : n ≠ 5 := by omega
    have hh7 : n ≠ 7 := by omega
    have hh8 : n ≠ 8 := by omega
    simp [targetCoeff,hh1,hh2,hh3,hh4,hh5,hh7,hh8]


/-- Complete second conjunct: coefficientwise certified formal power-series
identity for the source-defined reduced rational numerators. -/
theorem source_generating_function :
    ((1-37*X^3-37*X^6+X^9) * mk a : ℤ⟦X⟧) =
      -X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_source_denominator, coeff_source_numerator]
  rcases a_initial with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
  by_cases hl : n < 9
  · interval_cases n <;> norm_num [targetCoeff,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  · have h3le : 3 ≤ n := by omega
    have h6le : 6 ≤ n := by omega
    have h9le : 9 ≤ n := by omega
    simp only [if_pos h3le,if_pos h6le,if_pos h9le]
    have htarget : targetCoeff n = 0 := by
      unfold targetCoeff
      split_ifs <;> omega
    rw [htarget]
    have hre := source_a_recurrence (n-9)
    have hn9 : n-9+9=n := by omega
    have hn6 : n-9+6=n-3 := by omega
    have hn3 : n-9+3=n-6 := by omega
    rw [hn9,hn6,hn3] at hre
    omega

end MSL195557

/-- Complete source-exact theorem. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a195557.main := by
  exact ⟨MSL195557.source_a_recurrence, MSL195557.source_generating_function⟩
