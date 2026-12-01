import OMAStatements.S_mo_326152

/-!
The Jacobi coefficients define nonprincipal real Dirichlet characters.
At square parameters, removing the Euler factors at primes congruent to $3$ modulo $4$
produces unbounded values at $1$.
-/

open OMA.S_mo_326152
open Filter Topology
open scoped ComplexOrder

namespace Mo326152

private lemma coeff_mod (d n : ℕ) : coeff d (n % (4 * d)) = coeff d n := by
  have he : Even (4 * d) := Even.mul_right (by decide : Even (4 : ℕ)) d
  by_cases hn : Odd n
  · rw [coeff, coeff, if_pos (hn.mod_even he), if_pos hn]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
      (jacobiSym.mod_right (-(d : ℤ)) hn).symm
  · have hn' : ¬ Odd (n % (4 * d)) := by
      exact Nat.not_odd_iff_even.mpr ((Nat.not_odd_iff_even.mp hn).mod_even he)
    simp [coeff, hn, hn']

private lemma coeff_mul (d a b : ℕ) : coeff d (a * b) = coeff d a * coeff d b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [coeff, Nat.odd_mul, ha, hb]
  exact jacobiSym.mul_right' _ (by rintro rfl; simp at ha) (by rintro rfl; simp at hb)

private lemma coprime_modulus_iff {d n : ℕ} : n.Coprime (4 * d) ↔ Odd n ∧ n.Coprime d := by
  rw [Nat.coprime_mul_iff_right, show (4 : ℕ) = 2 ^ 2 by decide,
    Nat.coprime_pow_right_iff (by decide : 0 < 2), Nat.coprime_two_right]

private lemma coeff_eq_zero_of_not_coprime {d n : ℕ} (h : ¬ n.Coprime (4 * d)) :
    coeff d n = 0 := by
  by_cases hn : Odd n
  · rw [coeff, if_pos hn]
    refine jacobiSym.eq_zero_iff.mpr ⟨by rintro rfl; simp at hn, ?_⟩
    rw [Int.gcd_eq_natAbs, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    change ¬ d.Coprime n
    exact fun hd ↦ h (coprime_modulus_iff.mpr ⟨hn, hd.symm⟩)
  · simp [coeff, hn]

private noncomputable def character (d : ℕ) [NeZero d] : DirichletCharacter ℂ (4 * d) where
  toFun a := (coeff d a.val : ℂ)
  map_one' := by
    have h : 1 < 4 * d := by
      have := NeZero.pos d
      omega
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt h]
    simp [coeff]
  map_mul' a b := by
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_mul,
      ZMod.val_natCast, coeff_mod, ZMod.val_natCast, coeff_mod, ZMod.val_natCast, coeff_mod,
      coeff_mul, Int.cast_mul]
  map_nonunit' a ha := by
    rw [coeff_eq_zero_of_not_coprime, Int.cast_zero]
    intro h
    apply ha
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val (4 * d)).mpr h

private lemma character_natCast (d : ℕ) [NeZero d] (n : ℕ) :
    character d (n : ZMod (4 * d)) = (coeff d n : ℂ) := by
  change (coeff d ((n : ZMod (4 * d)).val) : ℂ) = _
  rw [ZMod.val_natCast, coeff_mod]

private lemma value_eq (m : ℕ) :
    value m = (DirichletCharacter.LFunction (character (m + 1)) 1).re := rfl

/-- At $n=4d-1$, multiplying the numerator by $4$ preserves the symbol and gives
$-1$ modulo $n$. -/
private lemma character_neg_one (d : ℕ) [NeZero d] :
    character d (-1 : ZMod (4 * d)) = -1 := by
  let n := 4 * d - 1
  have hn_add : n + 1 = 4 * d := by
    have := NeZero.pos d
    dsimp [n]
    omega
  have hn_mod : n % 4 = 3 := by omega
  have hn : Odd n := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hn_mod)
  have hcast : (n : ZMod (4 * d)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one, ← Nat.cast_add, hn_add, ZMod.natCast_self]
  have he : (4 : ℤ) * -(d : ℤ) = -1 - (n : ℤ) := by
    have h : (n : ℤ) + 1 = 4 * d := by exact_mod_cast hn_add
    linarith
  have hj : jacobiSym (4 * -(d : ℤ)) n = jacobiSym (-1) n :=
    jacobiSym.mod_left' (by rw [he, Int.sub_emod_right])
  rw [jacobiSym.mul_left, jacobiSym.at_four hn, one_mul, jacobiSym.at_neg_one hn,
    ZMod.χ₄_nat_three_mod_four hn_mod] at hj
  rw [← hcast, character_natCast, coeff, if_pos hn, hj]
  norm_num

private lemma character_ne_one (d : ℕ) [NeZero d] : character d ≠ 1 := by
  intro h
  have he := character_neg_one d
  rw [h, MulChar.one_apply isUnit_one.neg] at he
  norm_num at he

private lemma coeff_one (n : ℕ) : coeff 1 n = ZMod.χ₄ (n : ZMod 4) := by
  by_cases hn : Odd n
  · simpa only [coeff, if_pos hn, Nat.cast_one] using jacobiSym.at_neg_one hn
  · have he : n % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hn)
    rw [ZMod.χ₄_nat_eq_if_mod_four, if_pos he, coeff, if_neg hn]

private lemma coeff_le_one (d n : ℕ) : (coeff d n : ℝ) ≤ 1 := by
  unfold coeff
  split
  · rcases jacobiSym.trichotomy (-(d : ℤ)) n with h | h | h <;> rw [h] <;> norm_num
  · norm_num

private noncomputable def eulerFactor (x c : ℝ) (p : ℕ) : ℝ :=
  (1 - c * (p : ℝ) ^ (-x))⁻¹

private lemma ofReal_eulerFactor (x c : ℝ) (p : ℕ) :
    (eulerFactor x c p : ℂ) = (1 - (c : ℂ) * (p : ℂ) ^ (-(x : ℂ)))⁻¹ := by
  rw [eulerFactor, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]

private lemma prime_rpow_le_inv {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 1 < x) :
    (p : ℝ) ^ (-x) ≤ (p : ℝ)⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith)

private lemma prime_inv_le_half {p : ℕ} (hp : p.Prime) : (p : ℝ)⁻¹ ≤ 1 / 2 := by
  simpa only [one_div] using
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hp.two_le))

private lemma eulerFactor_pos {x c : ℝ} (hx : 1 < x) (hc : c ≤ 1) {p : ℕ} (hp : p.Prime) :
    0 < eulerFactor x c p := by
  have ht := (prime_rpow_le_inv hp hx).trans (prime_inv_le_half hp)
  have hc' := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg p) (-x))
  exact inv_pos.mpr (by linarith)

private lemma tendsto_character_eulerProduct (d : ℕ) [NeZero d] {x : ℝ} (hx : 1 < x) :
    Tendsto (fun n : ℕ ↦
      ((∏ p ∈ n.primesBelow, eulerFactor x (coeff d p) p : ℝ) : ℂ)) atTop
      (𝓝 (DirichletCharacter.LFunction (character d) (x : ℂ))) := by
  have hx' : 1 < (x : ℂ).re := by simpa only [Complex.ofReal_re] using hx
  rw [DirichletCharacter.LFunction_eq_LSeries _ hx']
  refine ((character d).LSeries_eulerProduct hx').congr fun n ↦ ?_
  simp only [Complex.ofReal_prod, ofReal_eulerFactor, Complex.ofReal_intCast, character_natCast]

private lemma continuous_character_LFunction (d : ℕ) [NeZero d] :
    Continuous (fun x : ℝ ↦ DirichletCharacter.LFunction (character d) (x : ℂ)) :=
  (DirichletCharacter.differentiable_LFunction (character_ne_one d)).continuous.comp
    Complex.continuous_ofReal

/-- The Euler products are nonnegative for real $s > 1$. Continuity gives
nonnegativity at $1$, and nonvanishing gives positivity. -/
private lemma character_LFunction_pos (d : ℕ) [NeZero d] :
    0 < DirichletCharacter.LFunction (character d) 1 := by
  have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have ht : Tendsto (fun x : ℝ ↦ DirichletCharacter.LFunction (character d) (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction (character d) 1)) := by
    rw [← Complex.ofReal_one]
    exact (continuous_character_LFunction d).continuousWithinAt.tendsto
  refine lt_of_le_of_ne (ge_of_tendsto ht ?_)
    (DirichletCharacter.LFunction_apply_one_ne_zero (character_ne_one d)).symm
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  refine ge_of_tendsto (tendsto_character_eulerProduct d hx) (Eventually.of_forall fun n ↦ ?_)
  exact Complex.zero_le_real.mpr (Finset.prod_nonneg fun p hp ↦
    (eulerFactor_pos hx (coeff_le_one d p) (Nat.mem_primesBelow.mp hp).2).le)

private lemma coeff_eq_of_square {d k n : ℕ} (hd : d = k ^ 2) (hc : n.Coprime (4 * d)) :
    coeff d n = coeff 1 n := by
  subst d
  obtain ⟨hn, hk⟩ := coprime_modulus_iff.mp hc
  have hg : (k : ℤ).gcd n = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
    exact ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mp hk).symm
  rw [coeff, coeff, if_pos hn, if_pos hn, Nat.cast_pow, neg_eq_neg_one_mul,
    jacobiSym.mul_left, jacobiSym.sq_one' hg, mul_one]
  norm_num

private lemma character_eq_changeLevel {d k : ℕ} [NeZero d] (hd : d = k ^ 2) :
    character d = DirichletCharacter.changeLevel (dvd_mul_right 4 d) (character 1) := by
  apply MulChar.ext
  intro u
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  let a : ZMod (4 * d) := u
  change character d a = character 1 (ZMod.cast a)
  have hc : a.val.Coprime (4 * d) := (ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit)
  rw [← ZMod.natCast_zmod_val a, ZMod.cast_natCast (dvd_mul_right 4 d), character_natCast,
    character_natCast, coeff_eq_of_square hd hc]

private lemma character_one_natCast (n : ℕ) :
    character 1 (n : ZMod 4) = (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  change character 1 (n : ZMod (4 * 1)) = _
  rw [character_natCast, coeff_one]

/-- Taking $d$ to be the square of a product of primes congruent to $3$ modulo $4$
removes their Euler factors and multiplies $L(1,\chi_4)$ by the product of $1+1/p$. -/
private lemma value_sq_prod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p % 4 = 3) :
    value ((∏ p ∈ S, p) ^ 2 - 1) = value 0 * ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
  let k := ∏ p ∈ S, p
  have hk : 0 < k := Finset.prod_pos fun p hp ↦ (hS p hp).1.pos
  let m := k ^ 2 - 1
  have hm : m + 1 = k ^ 2 := Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos hk 2))
  have hpf : (4 * (m + 1)).primeFactors = insert 2 S := by
    rw [hm, Nat.primeFactors_mul (by decide) (pow_ne_zero _ hk.ne'),
      Nat.primeFactors_pow _ two_ne_zero, show k.primeFactors = S from
        Nat.primeFactors_prod fun p hp ↦ (hS p hp).1,
      show (4 : ℕ).primeFactors = {2} by
        exact Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two, Finset.singleton_union]
  have h2 : (2 : ℕ) ∉ S := by
    intro h
    have := (hS 2 h).2
    omega
  have hprod : ∏ p ∈ S, (1 - character 1 (p : ZMod 4) * (p : ℂ) ^ (-(1 : ℂ))) =
      ((∏ p ∈ S, (1 + (p : ℝ)⁻¹) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [character_one_natCast, ZMod.χ₄_nat_three_mod_four (hS p hp).2, Complex.cpow_neg]
    simp
  have htwo : character 1 ((2 : ℕ) : ZMod 4) = 0 := by
    rw [character_natCast, coeff, if_neg (by decide), Int.cast_zero]
  change value m = _
  rw [value_eq, character_eq_changeLevel hm,
    DirichletCharacter.LFunction_changeLevel _ _ (.inl (character_ne_one 1)), hpf,
    Finset.prod_insert h2, htwo, hprod]
  simp only [zero_mul, sub_zero, one_mul]
  rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  rfl

private lemma inv_one_sub_le_one_add {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ 1 + 2 * t := by
  rw [← one_div, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg ht (show 0 ≤ 1 - 2 * t by linarith)]

private lemma inv_one_sub_le_inv_one_add_mul {t u : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ (1 + t)⁻¹ * (1 + u) ^ 3 := by
  have ht' : 0 ≤ 1 + t := by linarith
  apply (le_inv_mul_iff₀ (by linarith : 0 < 1 + t)).mpr
  calc
    (1 + t) * (1 - t)⁻¹ ≤ (1 + t) * (1 + u) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ((inv_one_sub_le_one_add ht (htu.trans hu)).trans ?_) ht'
      nlinarith [sq_nonneg u]
    _ ≤ (1 + u) ^ 3 := by
      rw [show (1 + u) ^ 3 = (1 + u) * (1 + u) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private lemma eulerFactor_comparison {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 1 < x) :
    eulerFactor x 1 p ≤ eulerFactor x (coeff 1 p) p *
      ((if p = 2 then 2 else 1) * (if p % 4 = 3 then (1 + (p : ℝ)⁻¹) ^ 3 else 1)) := by
  have ht := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) p) (-x)
  have htu := prime_rpow_le_inv hp hx
  have hu := prime_inv_le_half hp
  by_cases htwo : p = 2
  · subst p
    have hcoeff : coeff 1 2 = 0 := by simp [coeff]
    simp only [if_true, show 2 % 4 ≠ 3 by decide, if_false, mul_one, hcoeff,
      Int.cast_zero, eulerFactor, one_mul, zero_mul, sub_zero, inv_one]
    calc
      _ ≤ 1 + 2 * (2 : ℝ) ^ (-x) := inv_one_sub_le_one_add ht (htu.trans hu)
      _ ≤ 1 + 2 * (1 / 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (htu.trans hu) (by norm_num : (0 : ℝ) ≤ 2))
      _ = 2 := by norm_num
  · rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp (hp.odd_of_ne_two htwo)) with hmod | hmod
    · rw [coeff_one, ZMod.χ₄_nat_one_mod_four hmod]
      simp [htwo, hmod]
    · rw [coeff_one, ZMod.χ₄_nat_three_mod_four hmod]
      simpa only [if_neg htwo, if_pos hmod, one_mul, Int.cast_neg, Int.cast_one, eulerFactor,
        neg_one_mul, sub_neg_eq_add] using inv_one_sub_le_inv_one_add_mul ht htu hu

private lemma tendsto_zeta_eulerProduct {x : ℝ} (hx : 1 < x) :
    Tendsto (fun n : ℕ ↦ ∏ p ∈ n.primesBelow, eulerFactor x 1 p) atTop
      (𝓝 (riemannZeta (x : ℂ)).re) := by
  have hx' : 1 < (x : ℂ).re := by simpa only [Complex.ofReal_re] using hx
  refine (Complex.continuous_re.tendsto _ |>.comp (riemannZeta_eulerProduct hx')).congr fun n ↦ ?_
  simpa only [Function.comp_apply, Complex.ofReal_prod, ofReal_eulerFactor,
    Complex.ofReal_one, one_mul] using
    (Complex.ofReal_re (∏ p ∈ n.primesBelow, eulerFactor x 1 p))

private lemma real_zeta_residue :
    Tendsto (fun x : ℝ ↦ (x - 1) * (riemannZeta (x : ℂ)).re) (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_sub_mul_tsum_nat_rpow.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx' : 1 < (x : ℂ).re := by exact hx
  have he : ((∑' n : ℕ, 1 / (n : ℝ) ^ x : ℝ) : ℂ) = riemannZeta (x : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hx']
    simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← he, Complex.ofReal_re]

/-- The ratio of the zeta Euler factor to the character Euler factor is at most $2$
at $2$, at most $(1+1/p)^3$ at primes congruent to $3$ modulo $4$, and $1$ elsewhere. -/
private lemma zeta_re_le_LFunction_mul {B : ℝ}
    (hB : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p % 4 = 3) →
      ∏ p ∈ S, (1 + (p : ℝ)⁻¹) ≤ B) {x : ℝ} (hx : 1 < x) :
    (riemannZeta (x : ℂ)).re ≤ (DirichletCharacter.LFunction (character 1) (x : ℂ)).re *
      (2 * B ^ 3) := by
  have hχ : Tendsto (fun n : ℕ ↦ ∏ p ∈ n.primesBelow, eulerFactor x (coeff 1 p) p) atTop
      (𝓝 (DirichletCharacter.LFunction (character 1) (x : ℂ)).re) :=
    (Complex.continuous_re.tendsto _ |>.comp (tendsto_character_eulerProduct 1 hx)).congr
      fun _ ↦ Complex.ofReal_re _
  refine le_of_tendsto_of_tendsto (tendsto_zeta_eulerProduct hx) (hχ.mul_const (2 * B ^ 3))
    (Eventually.of_forall fun n ↦ ?_)
  let S := n.primesBelow.filter (fun p ↦ p % 4 = 3)
  have hS (p : ℕ) (hp : p ∈ S) : Nat.Prime p ∧ p % 4 = 3 :=
    ⟨(Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  have hbound := hB S hS
  have hpos (p : ℕ) (hp : p ∈ n.primesBelow) : 0 ≤ eulerFactor x (coeff 1 p) p :=
    (eulerFactor_pos hx (coeff_le_one 1 p) (Nat.mem_primesBelow.mp hp).2).le
  have hSnonneg : 0 ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
    exact Finset.prod_nonneg fun p _ ↦ by positivity
  calc
    _ ≤ ∏ p ∈ n.primesBelow, eulerFactor x (coeff 1 p) p *
          ((if p = 2 then 2 else 1) * (if p % 4 = 3 then (1 + (p : ℝ)⁻¹) ^ 3 else 1)) :=
      Finset.prod_le_prod
        (fun p hp ↦ (eulerFactor_pos hx le_rfl (Nat.mem_primesBelow.mp hp).2).le)
        (fun p hp ↦ eulerFactor_comparison (Nat.mem_primesBelow.mp hp).2 hx)
    _ = (∏ p ∈ n.primesBelow, eulerFactor x (coeff 1 p) p) *
          ((if 2 ∈ n.primesBelow then 2 else 1) * (∏ p ∈ S, (1 + (p : ℝ)⁻¹)) ^ 3) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        ← Finset.prod_filter, Finset.prod_pow]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg hpos)
      exact mul_le_mul (by split <;> norm_num) (pow_le_pow_left₀ hSnonneg hbound 3)
        (pow_nonneg hSnonneg _) (by norm_num)

/-- An upper bound for the square-parameter values would bound the ratio
$\zeta(s)/L(s,\chi_4)$ as $s$ tends to $1$ from the right. -/
private lemma not_bddAbove_value : ¬ BddAbove (Set.range value) := by
  rintro ⟨C, hC⟩
  have hbase : 0 < value 0 := (Complex.pos_iff.mp (character_LFunction_pos 1)).1
  let B := C / value 0
  have hB (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p % 4 = 3) :
      ∏ p ∈ S, (1 + (p : ℝ)⁻¹) ≤ B := by
    apply (le_div_iff₀ hbase).mpr
    rw [mul_comm, ← value_sq_prod S hS]
    exact hC (Set.mem_range_self _)
  have hL : Continuous (fun x : ℝ ↦ (DirichletCharacter.LFunction (character 1) (x : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_character_LFunction 1)
  have hc : Continuous (fun x : ℝ ↦ (x - 1) *
      ((DirichletCharacter.LFunction (character 1) (x : ℂ)).re * (2 * B ^ 3))) :=
    (continuous_id.sub continuous_const).mul (hL.mul continuous_const)
  have hzero : Tendsto (fun x : ℝ ↦ (x - 1) *
      ((DirichletCharacter.LFunction (character 1) (x : ℂ)).re * (2 * B ^ 3)))
      (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto real_zeta_residue hzero (by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact mul_le_mul_of_nonneg_left (zeta_re_le_LFunction_mul hB hx) (sub_nonneg.mpr hx.le))
  exact (not_le_of_gt zero_lt_one) hle

end Mo326152

theorem OMA.solution : type_of% @OMA.S_mo_326152.main := by
  refine ⟨Mo326152.not_bddAbove_value, fun m ↦ ?_⟩
  rw [Mo326152.value_eq]
  exact (Complex.pos_iff.mp (Mo326152.character_LFunction_pos (m + 1))).1.le
