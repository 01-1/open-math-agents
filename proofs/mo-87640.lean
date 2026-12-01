import OMAStatements.S_mo_87640

open OMA.S_mo_87640

namespace OMA.P_mo_87640

section OrderedRatFunc

private def pos (x : RatFunc ℚ) : Prop := 0 < x.num.leadingCoeff

private lemma pos_iff_mul (P Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    pos (algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) ↔
      0 < P.leadingCoeff * Q.leadingCoeff := by
  set x := algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q
  have hx : algebraMap (Polynomial ℚ) (RatFunc ℚ) x.num /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) x.denom =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q :=
    RatFunc.num_div_denom x
  have hd : algebraMap (Polynomial ℚ) (RatFunc ℚ) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  have hQ' : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q ≠ 0 :=
    RatFunc.algebraMap_ne_zero hQ
  have heq : x.num * Q = P * x.denom := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, map_mul]
    rw [div_eq_div_iff hd hQ'] at hx
    exact hx
  have hlead := congr_arg Polynomial.leadingCoeff heq
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
    (RatFunc.monic_denom x).leadingCoeff, mul_one] at hlead
  have hQpos : 0 < Q.leadingCoeff ^ 2 :=
    sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  have hmul : P.leadingCoeff * Q.leadingCoeff = x.num.leadingCoeff * Q.leadingCoeff ^ 2 := by
    rw [← hlead]; ring
  rw [hmul, mul_pos_iff_of_pos_right hQpos]
  rfl

private lemma poly_add_leadingCoeff_pos {A B : Polynomial ℚ}
    (hA : 0 < A.leadingCoeff) (hB : 0 < B.leadingCoeff) :
    0 < (A + B).leadingCoeff := by
  rcases lt_trichotomy A.degree B.degree with hlt | heq | hgt
  · rwa [Polynomial.leadingCoeff_add_of_degree_lt hlt]
  · rw [add_comm] at *
    have hne : B.leadingCoeff + A.leadingCoeff ≠ 0 := (add_pos hB hA).ne'
    rw [Polynomial.leadingCoeff_add_of_degree_eq heq.symm hne]
    exact add_pos hB hA
  · rwa [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hgt]

private lemma pos_add {x y : RatFunc ℚ} (hx : pos x) (hy : pos y) : pos (x + y) := by
  have hx1 := RatFunc.num_div_denom x
  have hy1 := RatFunc.num_div_denom y
  set ax := algebraMap (Polynomial ℚ) (RatFunc ℚ) x.num
  set bx := algebraMap (Polynomial ℚ) (RatFunc ℚ) x.denom
  set ay := algebraMap (Polynomial ℚ) (RatFunc ℚ) y.num
  set by_ := algebraMap (Polynomial ℚ) (RatFunc ℚ) y.denom
  have hbx : bx ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  have hby : by_ ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)
  have hxy : x + y = algebraMap (Polynomial ℚ) (RatFunc ℚ) (x.num * y.denom + y.num * x.denom) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (x.denom * y.denom) := by
    conv_lhs => rw [← hx1, ← hy1]
    rw [div_add_div _ _ hbx hby, mul_comm bx ay, ← map_mul, ← map_mul, ← map_add, ← map_mul]
  rw [hxy, pos_iff_mul _ _ (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))]
  have hden : (x.denom * y.denom).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, (RatFunc.monic_denom x).leadingCoeff,
      (RatFunc.monic_denom y).leadingCoeff, mul_one]
  rw [hden, mul_one]
  refine poly_add_leadingCoeff_pos ?_ ?_
  · rw [Polynomial.leadingCoeff_mul, (RatFunc.monic_denom y).leadingCoeff, mul_one]; exact hx
  · rw [Polynomial.leadingCoeff_mul, (RatFunc.monic_denom x).leadingCoeff, mul_one]; exact hy

private lemma pos_mul {x y : RatFunc ℚ} (hx : pos x) (hy : pos y) : pos (x * y) := by
  have hxy : x * y = algebraMap (Polynomial ℚ) (RatFunc ℚ) (x.num * y.num) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (x.denom * y.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
    rw [map_mul, map_mul, div_mul_div_comm]
  rw [hxy, pos_iff_mul _ _ (mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y))]
  have hx0 : 0 < x.num.leadingCoeff := hx
  have hy0 : 0 < y.num.leadingCoeff := hy
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
    (RatFunc.monic_denom x).leadingCoeff, (RatFunc.monic_denom y).leadingCoeff, mul_one, mul_one]
  exact mul_pos hx0 hy0

private lemma pos_ne_zero {x : RatFunc ℚ} (hx : pos x) : x ≠ 0 := by
  intro h0
  rw [h0] at hx
  simp [pos] at hx

private lemma pos_neg_iff {x : RatFunc ℚ} : pos (-x) ↔ x.num.leadingCoeff < 0 := by
  have hx : -x = algebraMap (Polynomial ℚ) (RatFunc ℚ) (-x.num) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) x.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom x]
    rw [map_neg, neg_div]
  rw [hx, pos_iff_mul _ _ (RatFunc.denom_ne_zero x), Polynomial.leadingCoeff_neg,
    (RatFunc.monic_denom x).leadingCoeff, mul_one]
  exact neg_pos

private lemma pos_trichotomy (x : RatFunc ℚ) : x = 0 ∨ pos x ∨ pos (-x) := by
  rcases lt_trichotomy x.num.leadingCoeff 0 with hlt | heq | hgt
  · exact Or.inr (Or.inr (pos_neg_iff.mpr hlt))
  · left
    exact RatFunc.num_eq_zero_iff.mp (Polynomial.leadingCoeff_eq_zero.mp heq)
  · exact Or.inr (Or.inl hgt)

private lemma not_pos_and_neg {x : RatFunc ℚ} (h1 : pos x) (h2 : pos (-x)) : False := by
  rw [pos_neg_iff] at h2
  exact lt_asymm h1 h2

noncomputable scoped instance : LinearOrder (RatFunc ℚ) where
  le x y := x = y ∨ pos (y - x)
  lt x y := pos (y - x)
  le_refl x := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · refine Or.inr ?_
        have hsum : c - a = (b - a) + (c - b) := by ring
        rw [hsum]
        exact pos_add hab hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      rintro (heq | hba)
      · rw [heq, sub_self] at hab
        exact pos_ne_zero hab rfl
      · have hneg : -(b - a) = a - b := by ring
        exact not_pos_and_neg hab (hneg ▸ hba)
    · rintro ⟨rfl | hab, hnot⟩
      · exfalso; exact hnot (Or.inl rfl)
      · exact hab
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exfalso
        have hneg : -(b - a) = a - b := by ring
        exact not_pos_and_neg hab (hneg ▸ hba)
  le_total a b := by
    rcases pos_trichotomy (b - a) with h0 | hpos | hneg
    · exact Or.inl (Or.inl (sub_eq_zero.mp h0).symm)
    · exact Or.inl (Or.inr hpos)
    · right; right
      have hsub : -(b - a) = a - b := by ring
      rwa [hsub] at hneg
  toDecidableLE := Classical.decRel _

scoped instance : IsStrictOrderedRing (RatFunc ℚ) where
  add_le_add_left a b hab c := by
    rcases hab with rfl | hab
    · exact Or.inl rfl
    · right
      change pos ((b + c) - (a + c))
      have : (b + c) - (a + c) = b - a := by ring
      rw [this]; exact hab
  add_le_add_right a b hab c := by
    rcases hab with rfl | hab
    · exact Or.inl rfl
    · right
      change pos ((c + b) - (c + a))
      have : (c + b) - (c + a) = b - a := by ring
      rw [this]; exact hab
  le_of_add_le_add_left a b c h := by
    rcases h with heq | hpos
    · exact Or.inl (add_left_cancel heq)
    · right
      change pos ((a + c) - (a + b)) at hpos
      have : (a + c) - (a + b) = c - b := by ring
      rw [this] at hpos; exact hpos
  le_of_add_le_add_right a b c h := by
    rcases h with heq | hpos
    · exact Or.inl (add_right_cancel heq)
    · right
      change pos ((c + a) - (b + a)) at hpos
      have : (c + a) - (b + a) = c - b := by ring
      rw [this] at hpos; exact hpos
  zero_le_one := by
    right
    rw [sub_zero]
    simp [pos]
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_lt_mul_of_pos_left a ha b c hbc := by
    change pos (a - 0) at ha
    rw [sub_zero] at ha
    change pos (c - b) at hbc
    change pos (a * c - a * b)
    rw [← mul_sub]
    exact pos_mul ha hbc
  mul_lt_mul_of_pos_right c hc a b hab := by
    change pos (c - 0) at hc
    rw [sub_zero] at hc
    change pos (b - a) at hab
    change pos (b * c - a * c)
    rw [← sub_mul]
    exact pos_mul hab hc

private lemma ratFunc_countable : Countable (RatFunc ℚ) := by
  have hpoly : Countable (Polynomial ℚ) := by
    refine Function.Injective.countable (f := fun P : Polynomial ℚ =>
        List.ofFn (fun i : Fin (P.natDegree + 1) => P.coeff i)) ?_
    intro P Q h
    ext n
    by_cases hnP : n ≤ P.natDegree
    · have hlen := congr_arg List.length h
      simp only [List.length_ofFn] at hlen
      have hnQ : n ≤ Q.natDegree := by omega
      have hget := congr_arg (fun l => l[n]?) h
      simp only [List.getElem?_ofFn, hnP, Nat.lt_succ_of_le, ↓reduceDIte,
        hnQ, Option.some.injEq] at hget
      exact hget
    · by_cases hnQ : n ≤ Q.natDegree
      · have hlen := congr_arg List.length h
        simp only [List.length_ofFn] at hlen
        omega
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hnP),
          Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hnQ)]
  refine Function.Injective.countable (f := fun x : RatFunc ℚ => (x.num, x.denom)) ?_
  intro x y h
  dsimp only at h
  rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
  rw [Prod.mk.injEq] at h
  rw [h.1, h.2]

private lemma ratFunc_not_archimedean : ¬ Archimedean (RatFunc ℚ) := by
  intro harch
  obtain ⟨n, hn⟩ := harch.arch RatFunc.X one_pos
  have hlt : (n : RatFunc ℚ) < RatFunc.X := by
    change pos (RatFunc.X - (n : RatFunc ℚ))
    have hnat : (n : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (n : ℚ)) := by
      simp only [map_natCast]
    have heq : RatFunc.X - (n : RatFunc ℚ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X - Polynomial.C (n : ℚ)) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
      rw [RatFunc.X, map_one, div_one, map_sub, hnat]
    rw [heq, pos_iff_mul _ _ one_ne_zero, Polynomial.leadingCoeff_one, mul_one]
    have hdeg : (Polynomial.C (n : ℚ)).degree < (Polynomial.X : Polynomial ℚ).degree := by
      rw [Polynomial.degree_X]
      exact Polynomial.degree_C_le.trans_lt (by decide)
    rw [sub_eq_add_neg, add_comm, ← Polynomial.C_neg,
      Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hdeg),
      Polynomial.leadingCoeff_X]
    exact one_pos
  rw [nsmul_eq_mul, mul_one] at hn
  exact not_le_of_gt hlt hn

private lemma ratFunc_no_sqrt2 : ∀ z : RatFunc ℚ, z ^ 2 ≠ 2 := by
  intro z hz
  have h1 : (algebraMap (Polynomial ℚ) (RatFunc ℚ) z.num) ^ 2 =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (2 * z.denom ^ 2) := by
    have hz1 := RatFunc.num_div_denom z
    have hd : algebraMap (Polynomial ℚ) (RatFunc ℚ) z.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z)
    rw [← hz1, div_pow, div_eq_iff (pow_ne_zero 2 hd)] at hz
    simpa [map_mul, map_pow, map_ofNat, mul_comm] using hz
  have h2 : z.num ^ 2 = Polynomial.C (2 : ℚ) * z.denom ^ 2 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_C]
    simpa [map_mul, map_pow, map_ofNat] using h1
  have hlead := congr_arg Polynomial.leadingCoeff h2
  rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_pow, (RatFunc.monic_denom z).leadingCoeff, one_pow, mul_one] at hlead
  have hirr := irrational_sqrt_two
  rw [Irrational] at hirr
  apply hirr
  refine ⟨|z.num.leadingCoeff|, ?_⟩
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ |z.num.leadingCoeff|)]
  congr 1
  push_cast
  rw [sq_abs]
  exact_mod_cast hlead

end OrderedRatFunc

section CountableAntideriv

private lemma near_add {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u₁ v₁ u₂ v₂ : R}
    (h₁ : Near u₁ v₁) (h₂ : Near u₂ v₂) : Near (u₁ + u₂) (v₁ + v₂) :=
  ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

private lemma near_abs_lt {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u v : R} : Near u v ↔ |u| < v := by
  simp [Near, abs_lt]

private lemma near_div_of_goodTarget {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {z Fi y xi c em : R} (hy : y ≠ xi)
    (h : Near (z - (Fi + (y - xi) * c)) (|y - xi| * em)) :
    Near ((z - Fi) / (y - xi) - c) em := by
  have hd : y - xi ≠ 0 := sub_ne_zero.mpr hy
  have hmul : ((z - Fi) / (y - xi) - c) * (y - xi) = z - (Fi + (y - xi) * c) := by
    field_simp
    ring
  rw [near_abs_lt] at h ⊢
  rw [← hmul, abs_mul, mul_comm |y - xi| em] at h
  have habs : 0 < |y - xi| := abs_pos.mpr hd
  exact lt_of_mul_lt_mul_right h habs.le

private lemma interval_infinite {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} (hab : a < b) : Infinite (Interval a b) := by
  refine Infinite.of_injective (fun n : ℕ => ⟨a + (b - a) / ((n : R) + 2), ?_⟩) ?_
  · have hpos : (0 : R) < b - a := sub_pos.mpr hab
    have hn : (1 : R) < (n : R) + 2 := by
      have : (0 : R) ≤ n := Nat.cast_nonneg n
      linarith
    have hd : (0 : R) < (n : R) + 2 := by linarith
    refine ⟨?_, ?_⟩
    · linarith [div_pos hpos hd]
    · have hlt : (b - a) / ((n : R) + 2) < b - a :=
        div_lt_self hpos hn
      linarith
  · intro m n h
    have h1 : a + (b - a) / ((m : R) + 2) = a + (b - a) / ((n : R) + 2) :=
      congr_arg Subtype.val h
    have h2 : (b - a) / ((m : R) + 2) = (b - a) / ((n : R) + 2) := add_left_cancel h1
    have h3 : ((m : R) + 2) = ((n : R) + 2) := by
      have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have hm : (m : R) + 2 ≠ 0 := by positivity
      have hn : (n : R) + 2 ≠ 0 := by positivity
      exact inv_injective (mul_left_cancel₀ hne (by simpa [div_eq_mul_inv] using h2))
    exact Nat.cast_injective (add_right_cancel h3)

private lemma exists_coinitial_seq (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Countable R] :
    ∃ e : ℕ → R, (∀ m, 0 < e m) ∧ (∀ m₁ m₂, m₁ ≤ m₂ → e m₂ ≤ e m₁) ∧
      (∀ ε : R, 0 < ε → ∃ m, e m ≤ ε) := by
  haveI : Nonempty {ε : R // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat {ε : R // 0 < ε}
  let e : ℕ → R := Nat.rec (s 0).1 (fun m prev => min prev (s (m + 1)).1)
  have he_pos : ∀ m, 0 < e m := by
    intro m
    induction m with
    | zero => exact (s 0).2
    | succ m ih => exact lt_min ih (s (m + 1)).2
  have he_anti : ∀ m₁ m₂, m₁ ≤ m₂ → e m₂ ≤ e m₁ := by
    intro m₁ m₂ h
    induction m₂ with
    | zero =>
      obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero h
      exact le_rfl
    | succ m₂ ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact le_trans (min_le_left _ _) (ih (Nat.lt_succ_iff.mp hlt))
  have he_small : ∀ ε : R, 0 < ε → ∃ m, e m ≤ ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := hs ⟨ε, hε⟩
    refine ⟨m, ?_⟩
    cases m with
    | zero =>
      change (s 0).1 ≤ ε
      rw [hm]
    | succ k =>
      change min (e k) (s (k + 1)).1 ≤ ε
      exact (min_le_right _ _).trans (by rw [hm])
  exact ⟨e, he_pos, he_anti, he_small⟩

private lemma pair_lt_pair_right {i m₁ m₂ : ℕ} (h : m₁ < m₂) : Nat.pair i m₁ < Nat.pair i m₂ := by
  simp only [Nat.pair]
  split_ifs <;> nlinarith

private lemma unpair_fst_le (k : ℕ) : (Nat.unpair k).1 ≤ k := by
  cases k with
  | zero => simp
  | succ k => exact (Nat.unpair_lt (Nat.succ_pos k)).le

private lemma no_eq_two_sq {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hno2 : ∀ z : R, z ^ 2 ≠ 2) {u q : R} (hq : q ≠ 0) : u ^ 2 ≠ 2 * q ^ 2 := by
  intro heq
  apply hno2 (u / q)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hq)]
  exact heq

private lemma abs_lt_two_of_sq_lt {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a q : R} (hq : 0 < q) (h : a ^ 2 < 2 * q ^ 2) : |a| < 2 * q := by
  rw [← abs_of_pos (mul_pos two_pos hq), ← sq_lt_sq]
  have hq2 : 2 * q ^ 2 < (2 * q) ^ 2 := by nlinarith
  exact h.trans hq2

private lemma sq_lt_two_sq_of_bound {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a d q q' : R} (hq : 0 < q) (hd : 2 * q ≤ d) (h6 : 6 * d * q ≤ 2 * q' ^ 2 - d ^ 2)
    (ha0 : 0 ≤ a) (ha : a < d + 2 * q) : a ^ 2 < 2 * q' ^ 2 := by
  have h1 : a ^ 2 < (d + 2 * q) ^ 2 := by nlinarith
  have h2 : (d + 2 * q) ^ 2 ≤ d ^ 2 + 6 * d * q := by nlinarith
  linarith

private lemma goodTarget_step_helper {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {d qn q' xi xi' Fi Fi' fxi fxi' em em' y z : R}
    (hq : 0 < qn) (hdpos : 0 < d) (hd_eq : d = |xi - xi'|)
    (hem : 0 < em) (hem' : 0 < em')
    (hq_d2 : qn ≤ d / 2) (hq_sq : qn ≤ (2 * q' ^ 2 - d ^ 2) / (6 * d))
    (hq_mg : qn ≤ (d * em' - |Fi - (Fi' + (xi - xi') * fxi')|) / (2 * (em + |fxi - fxi'| + em')))
    (hy_ball : (y - xi) ^ 2 < 2 * qn ^ 2) :
    (y - xi') ^ 2 < 2 * q' ^ 2 ∧
      (|z - (Fi + (y - xi) * fxi)| < |y - xi| * em →
        |z - (Fi' + (y - xi') * fxi')| < |y - xi'| * em') := by
  have hyi : |y - xi| < 2 * qn := abs_lt_two_of_sq_lt hq hy_ball
  have hball' : (y - xi') ^ 2 < 2 * q' ^ 2 := by
    rw [← sq_abs (y - xi')]
    have htri : |y - xi'| < d + 2 * qn := by
      calc |y - xi'| = |(y - xi) + (xi - xi')| := by ring_nf
        _ ≤ |y - xi| + |xi - xi'| := abs_add_le _ _
        _ < 2 * qn + d := by rw [← hd_eq]; linarith
        _ = d + 2 * qn := add_comm _ _
    have h6dq : 6 * d * qn ≤ 2 * q' ^ 2 - d ^ 2 := by
      have := mul_le_mul_of_nonneg_left hq_sq (by linarith : 0 ≤ 6 * d)
      rwa [mul_div_cancel₀ _ (by linarith : 6 * d ≠ 0)] at this
    have h2qd : 2 * qn ≤ d := by linarith
    exact sq_lt_two_sq_of_bound hq h2qd h6dq (abs_nonneg _) htri
  refine ⟨hball', fun hy_good => ?_⟩
  set margin := d * em' - |Fi - (Fi' + (xi - xi') * fxi')|
  have hdenom_pos : 0 < 2 * (em + |fxi - fxi'| + em') := by
    have := abs_nonneg (fxi - fxi')
    linarith
  have hmul_mg : 2 * qn * (em + |fxi - fxi'| + em') ≤ margin := by
    have := mul_le_mul_of_nonneg_left hq_mg hdenom_pos.le
    rw [mul_div_cancel₀ _ hdenom_pos.ne'] at this
    linarith
  have hyi_em : |y - xi| * em < 2 * qn * em := mul_lt_mul_of_pos_right hyi hem
  have htri_y : |(y - xi) * (fxi - fxi')| ≤ 2 * qn * |fxi - fxi'| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hyi.le (abs_nonneg _)
  have htri_z : |z - (Fi' + (y - xi') * fxi')| ≤
      |z - (Fi + (y - xi) * fxi)| + |Fi - (Fi' + (xi - xi') * fxi')| +
      |(y - xi) * (fxi - fxi')| := by
    have hid : z - (Fi' + (y - xi') * fxi') =
        (z - (Fi + (y - xi) * fxi)) + (Fi - (Fi' + (xi - xi') * fxi')) +
        (y - xi) * (fxi - fxi') := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hyi'_low : d - 2 * qn < |y - xi'| := by
    have htri : d ≤ |y - xi'| + |y - xi| := by
      calc d = |xi - xi'| := hd_eq
        _ = |(xi - y) + (y - xi')| := by ring_nf
        _ ≤ |xi - y| + |y - xi'| := abs_add_le _ _
        _ = |y - xi'| + |y - xi| := by rw [abs_sub_comm, add_comm]
    linarith
  have hrhs : d * em' - 2 * qn * em' < |y - xi'| * em' := by
    have := mul_lt_mul_of_pos_right hyi'_low hem'
    linarith
  have hFi_def : |Fi - (Fi' + (xi - xi') * fxi')| = d * em' - margin := by
    simp only [margin]; ring
  linarith

private def getF {R : Type*} [Zero R] (l : List (R × R)) (k : ℕ) : R :=
  ((l[k]?).getD (0, 0)).1

private def getQ {R : Type*} [Zero R] (l : List (R × R)) (k : ℕ) : R :=
  ((l[k]?).getD (0, 0)).2

private lemma getF_append_left {R : Type*} [Zero R] {l : List (R × R)} {p : R × R} {k : ℕ}
    (hk : k < l.length) : getF (l ++ [p]) k = getF l k := by
  simp [getF, List.getElem?_append_left hk]

private lemma getQ_append_left {R : Type*} [Zero R] {l : List (R × R)} {p : R × R} {k : ℕ}
    (hk : k < l.length) : getQ (l ++ [p]) k = getQ l k := by
  simp [getQ, List.getElem?_append_left hk]

private lemma getF_append_right {R : Type*} [Zero R] {l : List (R × R)} {p : R × R} :
    getF (l ++ [p]) l.length = p.1 := by
  simp [getF]

private lemma getQ_append_right {R : Type*} [Zero R] {l : List (R × R)} {p : R × R} :
    getQ (l ++ [p]) l.length = p.2 := by
  simp [getQ]

private def InBall {R : Type*} [Ring R] [LinearOrder R] (xv : ℕ → R)
    (i : ℕ) (q y : R) : Prop :=
  (y - xv i) ^ 2 < 2 * q ^ 2

private def GoodTarget {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}
    (x : ℕ ≃ Interval a b) (f : Interval a b → R) (e : ℕ → R)
    (i m : ℕ) (Fi y z : R) : Prop :=
  Near (z - (Fi + (y - (x i : R)) * f (x i))) (|y - (x i : R)| * e m)

private structure Inv {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} (x : ℕ ≃ Interval a b) (f : Interval a b → R) (e : ℕ → R)
    (n : ℕ) (l : List (R × R)) : Prop where
  len : l.length = n
  q_pos : ∀ k < n, 0 < getQ l k
  sep : ∀ k < n, ∀ j ≤ k, j ≠ (Nat.unpair k).1 →
    2 * getQ l k ≤ |(x j : R) - (x (Nat.unpair k).1 : R)|
  good : ∀ r < n, ∀ k < r, InBall (fun t => (x t : R)) (Nat.unpair k).1 (getQ l k) (x r : R) →
    GoodTarget x f e (Nat.unpair k).1 (Nat.unpair k).2 (getF l (Nat.unpair k).1) (x r : R) (getF l r)
  nest : ∀ k₁ < n, ∀ k₂ < n, k₁ < k₂ →
    (∀ y : R, ¬ (InBall (fun t => (x t : R)) (Nat.unpair k₁).1 (getQ l k₁) y ∧
      InBall (fun t => (x t : R)) (Nat.unpair k₂).1 (getQ l k₂) y)) ∨
    (∀ y z : R, InBall (fun t => (x t : R)) (Nat.unpair k₂).1 (getQ l k₂) y →
      InBall (fun t => (x t : R)) (Nat.unpair k₁).1 (getQ l k₁) y ∧
      (GoodTarget x f e (Nat.unpair k₂).1 (Nat.unpair k₂).2 (getF l (Nat.unpair k₂).1) y z →
        GoodTarget x f e (Nat.unpair k₁).1 (Nat.unpair k₁).2 (getF l (Nat.unpair k₁).1) y z))

private noncomputable def chooseF {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} (x : ℕ ≃ Interval a b) (f : Interval a b → R)
    (n : ℕ) (l : List (R × R)) : R := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun k => InBall (fun t => (x t : R)) (Nat.unpair k.1).1 (getQ l k.1) (x n : R))
  exact if hS : S.Nonempty then
    let k₀ := S.max' hS
    let i₀ := (Nat.unpair k₀.1).1
    getF l i₀ + ((x n : R) - (x i₀ : R)) * f (x i₀)
  else 0

private lemma chooseF_good {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} (x : ℕ ≃ Interval a b) (f : Interval a b → R) (e : ℕ → R)
    (he_pos : ∀ m, 0 < e m) {n : ℕ} {l : List (R × R)} (hinv : Inv x f e n l) :
    ∀ k < n, InBall (fun t => (x t : R)) (Nat.unpair k).1 (getQ l k) (x n : R) →
      GoodTarget x f e (Nat.unpair k).1 (Nat.unpair k).2 (getF l (Nat.unpair k).1)
        (x n : R) (chooseF x f n l) := by
  classical
  intro k hk hball
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun t => InBall (fun s => (x s : R)) (Nat.unpair t.1).1 (getQ l t.1) (x n : R))
  have hkS : (⟨k, hk⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hball⟩
  have hS : S.Nonempty := ⟨⟨k, hk⟩, hkS⟩
  have hF : chooseF x f n l =
      getF l (Nat.unpair (S.max' hS).1).1 +
        ((x n : R) - (x (Nat.unpair (S.max' hS).1).1 : R)) * f (x (Nat.unpair (S.max' hS).1).1) := by
    simp [chooseF, S, hS]
  set k₀ : Fin n := S.max' hS
  have hk₀S : k₀ ∈ S := Finset.max'_mem S hS
  have hk₀_ball : InBall (fun s => (x s : R)) (Nat.unpair k₀.1).1 (getQ l k₀.1) (x n : R) :=
    (Finset.mem_filter.mp hk₀S).2
  have hk₀_good : GoodTarget x f e (Nat.unpair k₀.1).1 (Nat.unpair k₀.1).2
      (getF l (Nat.unpair k₀.1).1) (x n : R) (chooseF x f n l) := by
    rw [GoodTarget, hF, sub_self, near_abs_lt, abs_zero]
    have hi₀_lt : (Nat.unpair k₀.1).1 < n := (unpair_fst_le k₀.1).trans_lt k₀.2
    have hne : (x n : R) ≠ (x (Nat.unpair k₀.1).1 : R) := by
      intro heq
      have := x.injective (Subtype.ext heq)
      omega
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (he_pos _)
  have hle : k ≤ k₀.1 := Finset.le_max' S ⟨k, hk⟩ hkS
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · have hk₀ : k₀ = ⟨k, hk⟩ := Fin.ext heq.symm
    rw [hk₀] at hk₀_good
    exact hk₀_good
  · rcases hinv.nest k hk k₀.1 k₀.2 hlt with hdisj | hnest
    · exfalso
      exact hdisj (x n : R) ⟨hball, hk₀_ball⟩
    · exact (hnest (x n : R) (chooseF x f n l) hk₀_ball).2 hk₀_good

private noncomputable def boundK {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} (x : ℕ ≃ Interval a b) (f : Interval a b → R) (e : ℕ → R)
    (n : ℕ) (l : List (R × R)) (Fn : R) (k : Fin n) : R :=
  let i := (Nat.unpair n).1
  let m := (Nat.unpair n).2
  let i' := (Nat.unpair k.1).1
  let m' := (Nat.unpair k.1).2
  let q' := getQ l k.1
  if hi : i' = i then q'
  else
    let d := |(x i : R) - (x i' : R)|
    if hd : 2 * q' ^ 2 < d ^ 2 then (d ^ 2 - 2 * q' ^ 2) / (4 * d)
    else
      let Fi := if i < n then getF l i else Fn
      let Fi' := getF l i'
      let margin := d * e m' - |Fi - (Fi' + ((x i : R) - (x i' : R)) * f (x i'))|
      if hmg : 0 < margin then
        min (d / 2) (min ((2 * q' ^ 2 - d ^ 2) / (6 * d))
          (margin / (2 * (e m + |f (x i) - f (x i')| + e m'))))
      else 1

private noncomputable def chooseQ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} (x : ℕ ≃ Interval a b) (f : Interval a b → R) (e : ℕ → R)
    (n : ℕ) (l : List (R × R)) (Fn : R) : R :=
  let i := (Nat.unpair n).1
  let B1 : Finset R := (Finset.univ : Finset (Fin (n + 1))).image (fun j =>
    if j.1 = i then 1 else |(x j.1 : R) - (x i : R)| / 2)
  let B2 : Finset R := (Finset.univ : Finset (Fin n)).image (boundK x f e n l Fn)
  (insert 1 (B1 ∪ B2)).inf' (Finset.insert_nonempty _ _) id

private lemma chooseQ_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hno2 : ∀ z : R, z ^ 2 ≠ 2) {a b : R} (x : ℕ ≃ Interval a b) (f : Interval a b → R)
    (e : ℕ → R) (he_pos : ∀ m, 0 < e m)
    {n : ℕ} {l : List (R × R)} (Fn : R) (hinv : Inv x f e n l) :
    0 < chooseQ x f e n l Fn := by
  rw [chooseQ, Finset.lt_inf'_iff]
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hr
  rcases hr with rfl | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact one_pos
  · split_ifs with hj
    · exact one_pos
    · apply half_pos
      rw [abs_pos, sub_ne_zero]
      intro heq
      exact hj (x.injective (Subtype.ext heq))
  · dsimp only [boundK]
    split_ifs with hi hd hlt_i hmg hmg2
    · exact hinv.q_pos k.1 k.2
    · apply div_pos (sub_pos.mpr hd)
      have hdpos : 0 < |(x (Nat.unpair n).1 : R) - (x (Nat.unpair k.1).1 : R)| := by
        rw [abs_pos, sub_ne_zero]
        intro heq
        exact hi (x.injective (Subtype.ext heq)).symm
      linarith
    · have hdpos : 0 < |(x (Nat.unpair n).1 : R) - (x (Nat.unpair k.1).1 : R)| := by
        rw [abs_pos, sub_ne_zero]
        intro heq
        exact hi (x.injective (Subtype.ext heq)).symm
      have hne2 : |(x (Nat.unpair n).1 : R) - (x (Nat.unpair k.1).1 : R)| ^ 2 ≠ 2 * (getQ l k.1) ^ 2 :=
        no_eq_two_sq hno2 (hinv.q_pos k.1 k.2).ne'
      have hlt2 : |(x (Nat.unpair n).1 : R) - (x (Nat.unpair k.1).1 : R)| ^ 2 < 2 * (getQ l k.1) ^ 2 :=
        lt_of_le_of_ne (not_lt.mp hd) hne2
      refine lt_min (half_pos hdpos) (lt_min ?_ ?_)
      · exact div_pos (sub_pos.mpr hlt2) (by linarith)
      · refine div_pos hmg ?_
        have := he_pos (Nat.unpair n).2
        have := he_pos (Nat.unpair k.1).2
        have := abs_nonneg (f (x (Nat.unpair n).1) - f (x (Nat.unpair k.1).1))
        linarith
    · exact one_pos
    · have hdpos : 0 < |(x (Nat.unpair n).1 : R) - (x (Nat.unpair k.1).1 : R)| := by
        rw [abs_pos, sub_ne_zero]
        intro heq
        exact hi (x.injective (Subtype.ext heq)).symm
      have hne2 : |(x (Nat.unpair n).1 : R) - (x (Nat.unpair k.1).1 : R)| ^ 2 ≠ 2 * (getQ l k.1) ^ 2 :=
        no_eq_two_sq hno2 (hinv.q_pos k.1 k.2).ne'
      have hlt2 : |(x (Nat.unpair n).1 : R) - (x (Nat.unpair k.1).1 : R)| ^ 2 < 2 * (getQ l k.1) ^ 2 :=
        lt_of_le_of_ne (not_lt.mp hd) hne2
      refine lt_min (half_pos hdpos) (lt_min ?_ ?_)
      · exact div_pos (sub_pos.mpr hlt2) (by linarith)
      · refine div_pos hmg2 ?_
        have := he_pos (Nat.unpair n).2
        have := he_pos (Nat.unpair k.1).2
        have := abs_nonneg (f (x (Nat.unpair n).1) - f (x (Nat.unpair k.1).1))
        linarith
    · exact one_pos

private lemma step_inv {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hno2 : ∀ z : R, z ^ 2 ≠ 2) {a b : R} (x : ℕ ≃ Interval a b) (f : Interval a b → R)
    (e : ℕ → R) (he_pos : ∀ m, 0 < e m) (he_anti : ∀ m₁ m₂, m₁ ≤ m₂ → e m₂ ≤ e m₁)
    {n : ℕ} {l : List (R × R)} (hinv : Inv x f e n l) :
    Inv x f e (n + 1) (l ++ [(chooseF x f n l, chooseQ x f e n l (chooseF x f n l))]) := by
  set Fn := chooseF x f n l
  set qn := chooseQ x f e n l Fn
  set l' := l ++ [(Fn, qn)]
  have hlen : l.length = n := hinv.len
  have hqpos : 0 < qn := chooseQ_pos hno2 x f e he_pos Fn hinv
  have hFgood := chooseF_good x f e he_pos hinv
  have hq_le_sep : ∀ j : Fin (n + 1), j.1 ≠ (Nat.unpair n).1 →
      qn ≤ |(x j.1 : R) - (x (Nat.unpair n).1 : R)| / 2 := by
    intro j hj
    have hmem : |(x j.1 : R) - (x (Nat.unpair n).1 : R)| / 2 ∈
        insert 1 (((Finset.univ : Finset (Fin (n + 1))).image (fun j =>
          if j.1 = (Nat.unpair n).1 then 1 else |(x j.1 : R) - (x (Nat.unpair n).1 : R)| / 2)) ∪
          (Finset.univ : Finset (Fin n)).image (boundK x f e n l Fn)) := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩))
      simp [hj]
    exact Finset.inf'_le id hmem
  have hq_le_K : ∀ k : Fin n, qn ≤ boundK x f e n l Fn k := by
    intro k
    have hmem : boundK x f e n l Fn k ∈
        insert 1 (((Finset.univ : Finset (Fin (n + 1))).image (fun j =>
          if j.1 = (Nat.unpair n).1 then 1 else |(x j.1 : R) - (x (Nat.unpair n).1 : R)| / 2)) ∪
          (Finset.univ : Finset (Fin n)).image (boundK x f e n l Fn)) :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
    exact Finset.inf'_le id hmem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [l', hlen]
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [getQ_append_left (hlen ▸ hk)]
      exact hinv.q_pos k hk
    · rw [← hlen, getQ_append_right]
      exact hqpos
  · intro k hk j hjk hjne
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [getQ_append_left (hlen ▸ hk)]
      exact hinv.sep k hk j hjk hjne
    · have hq_eq : getQ l' k = qn := by
        dsimp only [l']
        rw [← hlen, getQ_append_right]
      rw [hq_eq]
      have hle := hq_le_sep ⟨j, Nat.lt_succ_of_le hjk⟩ hjne
      linarith
  · intro r hr k hkr hball
    have hk_lt : k < n := hkr.trans_le (Nat.lt_succ_iff.mp hr)
    rw [getQ_append_left (hlen ▸ hk_lt)] at hball
    have hi_lt : (Nat.unpair k).1 < n := (unpair_fst_le k).trans_lt hk_lt
    rw [getF_append_left (hlen ▸ hi_lt)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [getF_append_left (hlen ▸ hr)]
      exact hinv.good r hr k hkr hball
    · have hF_eq : getF l' r = Fn := by
        dsimp only [l']
        rw [← hlen, getF_append_right]
      rw [hF_eq]
      exact hFgood k hk_lt hball
  · intro k₁ hk₁ k₂ hk₂ hk₁₂
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk₂ with hk₂ | heq2
    · have hk₁_lt : k₁ < n := hk₁₂.trans hk₂
      have hi₁_lt : (Nat.unpair k₁).1 < n := (unpair_fst_le k₁).trans_lt hk₁_lt
      have hi₂_lt : (Nat.unpair k₂).1 < n := (unpair_fst_le k₂).trans_lt hk₂
      have h1 : getQ l' k₁ = getQ l k₁ := by
        dsimp only [l']; exact getQ_append_left (by omega)
      have h2 : getQ l' k₂ = getQ l k₂ := by
        dsimp only [l']; exact getQ_append_left (by omega)
      have h3 : getF l' (Nat.unpair k₁).1 = getF l (Nat.unpair k₁).1 := by
        dsimp only [l']; exact getF_append_left (by omega)
      have h4 : getF l' (Nat.unpair k₂).1 = getF l (Nat.unpair k₂).1 := by
        dsimp only [l']; exact getF_append_left (by omega)
      simp only [h1, h2, h3, h4]
      exact hinv.nest k₁ hk₁_lt k₂ hk₂ hk₁₂
    · rw [heq2] at hk₁₂ ⊢
      have hk₁_lt : k₁ < n := hk₁₂
      have hi₁_lt : (Nat.unpair k₁).1 < n := (unpair_fst_le k₁).trans_lt hk₁_lt
      have hi₂_le : (Nat.unpair n).1 ≤ n := unpair_fst_le n
      have hq_eq : getQ l' n = qn := by
        dsimp only [l']
        rw [← hlen, getQ_append_right]
      have hq1_eq : getQ l' k₁ = getQ l k₁ := by
        dsimp only [l']; exact getQ_append_left (by omega)
      have hF1_eq : getF l' (Nat.unpair k₁).1 = getF l (Nat.unpair k₁).1 := by
        dsimp only [l']; exact getF_append_left (by omega)
      rw [hq1_eq, hF1_eq, hq_eq]
      have hFi₂ : getF l' (Nat.unpair n).1 =
          if (Nat.unpair n).1 < n then getF l (Nat.unpair n).1 else Fn := by
        rcases Nat.lt_or_eq_of_le hi₂_le with hlt | heq
        · dsimp only [l']
          rw [if_pos hlt, getF_append_left (by omega)]
        · rw [if_neg (by omega), heq]
          dsimp only [l']
          rw [← hlen, getF_append_right]
      rw [hFi₂]
      have hle_b := hq_le_K ⟨k₁, hk₁_lt⟩
      dsimp only [boundK] at hle_b
      set i := (Nat.unpair n).1
      set m := (Nat.unpair n).2
      set i' := (Nat.unpair k₁).1
      set m' := (Nat.unpair k₁).2
      set q' := getQ l k₁
      by_cases hi : i' = i
      · rw [dif_pos hi] at hle_b
        right
        intro y z hy_ball
        have hm_lt : m' < m := by
          by_contra hge
          have hm_le : m ≤ m' := not_lt.mp hge
          rcases Nat.eq_or_lt_of_le hm_le with heqm | hltm
          · have : k₁ = n := by
              rw [← Nat.pair_unpair k₁, ← Nat.pair_unpair n]
              exact congr_arg₂ Nat.pair hi heqm.symm
            omega
          · have hpair : n < k₁ := by
              calc n = Nat.pair i m := (Nat.pair_unpair n).symm
                _ < Nat.pair i m' := pair_lt_pair_right hltm
                _ = Nat.pair i' m' := by rw [hi]
                _ = k₁ := Nat.pair_unpair k₁
            omega
        have he_le : e m ≤ e m' := he_anti m' m hm_lt.le
        have hball' : InBall (fun t => (x t : R)) i' q' y := by
          rw [InBall] at hy_ball ⊢
          rw [hi]
          have hq_sq : qn ^ 2 ≤ q' ^ 2 := by nlinarith [hqpos]
          linarith
        refine ⟨hball', fun hy_good => ?_⟩
        rw [GoodTarget] at hy_good ⊢
        simp only [hi] at hy_good ⊢
        have hFi_eq : (if i < n then getF l i else Fn) = getF l i := by
          have : i < n := hi ▸ hi₁_lt
          simp [this]
        rw [hFi_eq] at hy_good
        rw [near_abs_lt] at hy_good ⊢
        have hmul_le : |y - (x i : R)| * e m ≤ |y - (x i : R)| * e m' :=
          mul_le_mul_of_nonneg_left he_le (abs_nonneg _)
        exact hy_good.trans_le hmul_le
      · rw [dif_neg hi] at hle_b
        set d := |(x i : R) - (x i' : R)|
        have hdpos : 0 < d := by
          rw [abs_pos, sub_ne_zero]
          intro heq
          exact hi (x.injective (Subtype.ext heq)).symm
        by_cases hd : 2 * q' ^ 2 < d ^ 2
        · rw [dif_pos hd] at hle_b
          left
          intro y ⟨hy1, hy2⟩
          rw [InBall] at hy1 hy2
          have hyi : |y - (x i : R)| < 2 * qn := by
            rw [← abs_of_pos (mul_pos two_pos hqpos), ← sq_lt_sq]
            nlinarith [hqpos]
          have h4dq : 4 * d * qn ≤ d ^ 2 - 2 * q' ^ 2 := by
            have := mul_le_mul_of_nonneg_left hle_b (by linarith : 0 ≤ 4 * d)
            have hne : 4 * d ≠ 0 := by linarith
            rwa [mul_div_cancel₀ _ hne] at this
          have h2q_lt_d : 2 * qn < d := by
            have h1 : 4 * d * qn < d ^ 2 := by
              have : 0 < 2 * q' ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero (hinv.q_pos k₁ hk₁_lt).ne')
              linarith
            nlinarith
          have hyi' : d - 2 * qn < |y - (x i' : R)| := by
            have htri : d ≤ |y - (x i' : R)| + |y - (x i : R)| := by
              calc d = |(x i : R) - (x i' : R)| := rfl
                _ = |((x i : R) - y) + (y - (x i' : R))| := by ring_nf
                _ ≤ |(x i : R) - y| + |y - (x i' : R)| := abs_add_le _ _
                _ = |y - (x i' : R)| + |y - (x i : R)| := by rw [abs_sub_comm, add_comm]
            linarith
          have hsq' : (d - 2 * qn) ^ 2 < (y - (x i' : R)) ^ 2 := by
            rw [← sq_abs (y - (x i' : R))]
            have hsubpos : 0 < d - 2 * qn := sub_pos.mpr h2q_lt_d
            nlinarith
          have hlow : 2 * q' ^ 2 ≤ (d - 2 * qn) ^ 2 := by
            have : (d - 2 * qn) ^ 2 = d ^ 2 - 4 * d * qn + 4 * qn ^ 2 := by ring
            nlinarith [sq_nonneg qn]
          linarith
        · rw [dif_neg hd] at hle_b
          have hne2 : d ^ 2 ≠ 2 * q' ^ 2 := no_eq_two_sq hno2 (hinv.q_pos k₁ hk₁_lt).ne'
          have hlt2 : d ^ 2 < 2 * q' ^ 2 := lt_of_le_of_ne (not_lt.mp hd) hne2
          have hki : k₁ < i := by
            by_contra hik
            have hle_k : i ≤ k₁ := not_lt.mp hik
            have hsep := hinv.sep k₁ hk₁_lt i hle_k (Ne.symm hi)
            have : 4 * q' ^ 2 ≤ d ^ 2 := by
              have hqp := hinv.q_pos k₁ hk₁_lt
              nlinarith
            have : 0 < 2 * q' ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero (hinv.q_pos k₁ hk₁_lt).ne')
            linarith
          have hi_ball : InBall (fun t => (x t : R)) i' q' (x i : R) := by
            rw [InBall, ← sq_abs ((x i : R) - (x i' : R))]
            exact hlt2
          have hGood_i : GoodTarget x f e i' m' (getF l i') (x i : R)
              (if i < n then getF l i else Fn) := by
            rcases Nat.lt_or_eq_of_le hi₂_le with hlt | heq
            · simp only [hlt, ↓reduceIte]
              exact hinv.good i hlt k₁ hki hi_ball
            · have hk₁_n : k₁ < n := hk₁_lt
              simp only [heq, lt_self_iff_false, ↓reduceIte]
              have := hFgood k₁ hk₁_n (by simpa [i, heq] using hi_ball)
              simpa [i, heq] using this
          set Fi := if i < n then getF l i else Fn
          set Fi' := getF l i'
          set margin := d * e m' - |Fi - (Fi' + ((x i : R) - (x i' : R)) * f (x i'))|
          have hmg : 0 < margin := by
            rw [GoodTarget, near_abs_lt] at hGood_i
            exact sub_pos.mpr hGood_i
          rw [dif_pos hmg] at hle_b
          have hq_d2 : qn ≤ d / 2 := hle_b.trans (min_le_left _ _)
          have hq_sq : qn ≤ (2 * q' ^ 2 - d ^ 2) / (6 * d) :=
            hle_b.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hq_mg : qn ≤ margin / (2 * (e m + |f (x i) - f (x i')| + e m')) :=
            hle_b.trans ((min_le_right _ _).trans (min_le_right _ _))
          right
          intro y z hy_ball
          have hres := goodTarget_step_helper (z := z) hqpos hdpos rfl (he_pos m) (he_pos m')
            hq_d2 hq_sq hq_mg hy_ball
          refine ⟨hres.1, fun hy_good => ?_⟩
          rw [GoodTarget, near_abs_lt] at hy_good ⊢
          exact hres.2 hy_good

private noncomputable def seqAux {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hno2 : ∀ z : R, z ^ 2 ≠ 2) {a b : R} (x : ℕ ≃ Interval a b) (f : Interval a b → R)
    (e : ℕ → R) (he_pos : ∀ m, 0 < e m) (he_anti : ∀ m₁ m₂, m₁ ≤ m₂ → e m₂ ≤ e m₁) :
    ∀ n : ℕ, {l : List (R × R) // Inv x f e n l}
  | 0 => ⟨[], ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | n + 1 =>
    let p := seqAux hno2 x f e he_pos he_anti n
    ⟨p.1 ++ [(chooseF x f n p.1, chooseQ x f e n p.1 (chooseF x f n p.1))],
      step_inv hno2 x f e he_pos he_anti p.2⟩

private theorem countable_hasAntideriv {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Countable R] (hno2 : ∀ z : R, z ^ 2 ≠ 2) : HasAntiderivProperty R := by
  intro a b hab f _
  have : Infinite (Interval a b) := interval_infinite hab
  have : Encodable (Interval a b) := Encodable.ofCountable _
  have : Denumerable (Interval a b) := Denumerable.ofEncodableOfInfinite _
  let x : ℕ ≃ Interval a b := (Denumerable.eqv (Interval a b)).symm
  obtain ⟨e, he_pos, he_anti, he_small⟩ := exists_coinitial_seq R
  let seq := seqAux hno2 x f e he_pos he_anti
  have hseq_F : ∀ m n, n < m → getF (seq m).1 n = getF (seq (n + 1)).1 n := by
    intro m n hnm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hnm with hlt | rfl
      · have hlen : (seq m).1.length = m := (seq m).2.len
        have hstep : getF (seq (m + 1)).1 n = getF (seq m).1 n := by
          dsimp only [seq, seqAux]
          exact getF_append_left (by change n < (seq m).1.length; omega)
        exact hstep.trans (ih hlt)
      · rfl
  have hseq_Q : ∀ m n, n < m → getQ (seq m).1 n = getQ (seq (n + 1)).1 n := by
    intro m n hnm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hnm with hlt | rfl
      · have hlen : (seq m).1.length = m := (seq m).2.len
        have hstep : getQ (seq (m + 1)).1 n = getQ (seq m).1 n := by
          dsimp only [seq, seqAux]
          exact getQ_append_left (by change n < (seq m).1.length; omega)
        exact hstep.trans (ih hlt)
      · rfl
  let F : Interval a b → R := fun y => getF (seq (x.symm y + 1)).1 (x.symm y)
  refine ⟨F, fun z ε hε => ?_⟩
  obtain ⟨m, hm⟩ := he_small ε hε
  set i := x.symm z
  set k := Nat.pair i m
  have hq_pos : 0 < getQ (seq (k + 1)).1 k := (seq (k + 1)).2.q_pos k (Nat.lt_succ_self k)
  refine ⟨getQ (seq (k + 1)).1 k, hq_pos, fun y hy hnear => ?_⟩
  set r := x.symm y
  have hri : r ≠ i := fun h => hy (x.symm.injective h)
  have hxz : x i = z := x.apply_symm_apply z
  have hxy : x r = y := x.apply_symm_apply y
  have hrk : k < r := by
    by_contra hle
    have hrk_le : r ≤ k := not_lt.mp hle
    have hsep := (seq (k + 1)).2.sep k (Nat.lt_succ_self k) r hrk_le
      (by simpa [k, Nat.unpair_pair] using hri)
    simp only [k, Nat.unpair_pair, hxy, hxz] at hsep
    rw [near_abs_lt] at hnear
    linarith
  have hgood := (seq (r + 1)).2.good r (Nat.lt_succ_self r) k hrk (by
    rw [hseq_Q (r + 1) k (Nat.lt_succ_iff.mpr hrk.le)]
    simp only [InBall, k, Nat.unpair_pair, hxy, hxz]
    rw [near_abs_lt] at hnear
    rw [← sq_abs ((y : R) - (z : R))]
    have hsq : |(y : R) - (z : R)| ^ 2 < (getQ (seq (k + 1)).1 k) ^ 2 := by
      nlinarith [abs_nonneg ((y : R) - (z : R))]
    nlinarith [sq_nonneg (getQ (seq (k + 1)).1 k)])
  have hkp : Nat.unpair k = (i, m) := Nat.unpair_pair i m
  rw [GoodTarget, hkp] at hgood
  dsimp only at hgood
  have hik : i < r + 1 := by
    have : i ≤ k := by
      have := unpair_fst_le k
      simpa [hkp] using this
    omega
  rw [hseq_F (r + 1) i hik] at hgood
  have hFz : F z = getF (seq (i + 1)).1 i := rfl
  have hFy : F y = getF (seq (r + 1)).1 r := rfl
  rw [← hFy, ← hFz, hxz, hxy] at hgood
  have hdiv := near_div_of_goodTarget (Subtype.coe_ne_coe.mpr hy) hgood
  rw [near_abs_lt] at hdiv ⊢
  exact hdiv.trans_le hm

end CountableAntideriv

end OMA.P_mo_87640

open scoped OMA.P_mo_87640 in
theorem OMA.solution : type_of% @OMA.S_mo_87640.main := by
  intro h
  rcases h (RatFunc ℚ) with harch | hno
  · exact OMA.P_mo_87640.ratFunc_not_archimedean harch
  · have : Countable (RatFunc ℚ) := OMA.P_mo_87640.ratFunc_countable
    exact hno (OMA.P_mo_87640.countable_hasAntideriv OMA.P_mo_87640.ratFunc_no_sqrt2)

