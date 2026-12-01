import OMAStatements.S_mo_212117

open Polynomial MvPolynomial

namespace OMA.S_mo_212117

/-! ### Section 1: Generic derivation on a fraction ring -/

section FracDeriv

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem deriv_zero_of_add {d : R → R} (hd_add : ∀ a b, d (a + b) = d a + d b) :
    d 0 = 0 := by
  have h := hd_add 0 0
  rw [add_zero] at h
  linear_combination -h

omit [IsDomain R] in
private theorem deriv_one_of_mul {d : R → R} (hd_mul : ∀ a b, d (a * b) = d a * b + a * d b) :
    d 1 = 0 := by
  have h := hd_mul 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

private noncomputable def fracDeriv (d : R → R)
    (hd_add : ∀ a b, d (a + b) = d a + d b)
    (hd_mul : ∀ a b, d (a * b) = d a * b + a * d b) (x : FractionRing R) :
    FractionRing R :=
  Localization.liftOn x
    (fun (a : R) (b : nonZeroDivisors R) =>
      (algebraMap R (FractionRing R) (d a) * algebraMap R (FractionRing R) b.1 -
        algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (d b.1)) /
      (algebraMap R (FractionRing R) b.1) ^ 2)
    (by
      intro a₁ a₂ b₁ b₂ hrel
      rw [Localization.r_iff_exists] at hrel
      obtain ⟨c, hc⟩ := hrel
      have hc0 : (c : R) ≠ 0 := nonZeroDivisors.ne_zero c.2
      have heq : (b₂ : R) * a₁ = (b₁ : R) * a₂ := mul_left_cancel₀ hc0 hc
      have hdeq : d b₂.1 * a₁ + b₂.1 * d a₁ = d b₁.1 * a₂ + b₁.1 * d a₂ := by
        have h := congrArg d heq
        rwa [hd_mul, hd_mul] at h
      have hb1 : algebraMap R (FractionRing R) b₁.1 ≠ 0 :=
        (map_ne_zero_iff (algebraMap R (FractionRing R))
          (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero b₁.2)
      have hb2 : algebraMap R (FractionRing R) b₂.1 ≠ 0 :=
        (map_ne_zero_iff (algebraMap R (FractionRing R))
          (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero b₂.2)
      have heq' : algebraMap R (FractionRing R) b₂.1 * algebraMap R (FractionRing R) a₁ =
          algebraMap R (FractionRing R) b₁.1 * algebraMap R (FractionRing R) a₂ := by
        simpa only [map_mul] using congrArg (algebraMap R (FractionRing R)) heq
      have hdeq' : algebraMap R (FractionRing R) (d b₂.1) * algebraMap R (FractionRing R) a₁ +
          algebraMap R (FractionRing R) b₂.1 * algebraMap R (FractionRing R) (d a₁) =
          algebraMap R (FractionRing R) (d b₁.1) * algebraMap R (FractionRing R) a₂ +
          algebraMap R (FractionRing R) b₁.1 * algebraMap R (FractionRing R) (d a₂) := by
        simpa only [map_add, map_mul] using congrArg (algebraMap R (FractionRing R)) hdeq
      have _ := hd_add
      rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
      linear_combination
        algebraMap R (FractionRing R) b₁.1 * algebraMap R (FractionRing R) b₂.1 * hdeq' -
        (algebraMap R (FractionRing R) (d b₁.1) * algebraMap R (FractionRing R) b₂.1 +
          algebraMap R (FractionRing R) b₁.1 * algebraMap R (FractionRing R) (d b₂.1)) * heq')

private theorem fracDeriv_mk (d : R → R)
    (hd_add : ∀ a b, d (a + b) = d a + d b)
    (hd_mul : ∀ a b, d (a * b) = d a * b + a * d b)
    (a : R) (b : nonZeroDivisors R) :
    fracDeriv d hd_add hd_mul (Localization.mk a b) =
      (algebraMap R (FractionRing R) (d a) * algebraMap R (FractionRing R) b.1 -
        algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (d b.1)) /
      (algebraMap R (FractionRing R) b.1) ^ 2 :=
  Localization.liftOn_mk _ _ a b

private theorem fracDeriv_algebraMap (d : R → R)
    (hd_add : ∀ a b, d (a + b) = d a + d b)
    (hd_mul : ∀ a b, d (a * b) = d a * b + a * d b) (a : R) :
    fracDeriv d hd_add hd_mul (algebraMap R (FractionRing R) a) =
      algebraMap R (FractionRing R) (d a) := by
  have hmk : algebraMap R (FractionRing R) a = Localization.mk a 1 := rfl
  rw [hmk, fracDeriv_mk]
  simp [deriv_one_of_mul hd_mul]

private theorem fracDeriv_add (d : R → R)
    (hd_add : ∀ a b, d (a + b) = d a + d b)
    (hd_mul : ∀ a b, d (a * b) = d a * b + a * d b)
    (x y : FractionRing R) :
    fracDeriv d hd_add hd_mul (x + y) =
      fracDeriv d hd_add hd_mul x + fracDeriv d hd_add hd_mul y := by
  refine Localization.induction_on₂
    (p := fun x y => fracDeriv d hd_add hd_mul (x + y) =
      fracDeriv d hd_add hd_mul x + fracDeriv d hd_add hd_mul y)
    x y ?_
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Localization.add_mk, fracDeriv_mk, fracDeriv_mk, fracDeriv_mk]
  have hb1 : algebraMap R (FractionRing R) b₁.1 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero b₁.2)
  have hb2 : algebraMap R (FractionRing R) b₂.1 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero b₂.2)
  simp only [Submonoid.coe_mul, hd_add, hd_mul, map_add, map_mul]
  field_simp
  ring

private theorem fracDeriv_mul (d : R → R)
    (hd_add : ∀ a b, d (a + b) = d a + d b)
    (hd_mul : ∀ a b, d (a * b) = d a * b + a * d b)
    (x y : FractionRing R) :
    fracDeriv d hd_add hd_mul (x * y) =
      fracDeriv d hd_add hd_mul x * y + x * fracDeriv d hd_add hd_mul y := by
  refine Localization.induction_on₂
    (p := fun x y => fracDeriv d hd_add hd_mul (x * y) =
      fracDeriv d hd_add hd_mul x * y + x * fracDeriv d hd_add hd_mul y)
    x y ?_
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Localization.mk_mul, fracDeriv_mk, fracDeriv_mk, fracDeriv_mk]
  have hmk1 : Localization.mk a₁ b₁ =
      algebraMap R (FractionRing R) a₁ / algebraMap R (FractionRing R) b₁.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  have hmk2 : Localization.mk a₂ b₂ =
      algebraMap R (FractionRing R) a₂ / algebraMap R (FractionRing R) b₂.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk1, hmk2]
  have hb1 : algebraMap R (FractionRing R) b₁.1 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero b₁.2)
  have hb2 : algebraMap R (FractionRing R) b₂.1 ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.ne_zero b₂.2)
  simp only [Submonoid.coe_mul, hd_mul, map_add, map_mul]
  field_simp
  ring

private theorem fracDeriv_pow (d : R → R)
    (hd_add : ∀ a b, d (a + b) = d a + d b)
    (hd_mul : ∀ a b, d (a * b) = d a * b + a * d b)
    (x : FractionRing R) : ∀ n : ℕ,
    fracDeriv d hd_add hd_mul (x ^ n) =
      (n : FractionRing R) * x ^ (n - 1) * fracDeriv d hd_add hd_mul x
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    have h1 : (1 : FractionRing R) = algebraMap R (FractionRing R) 1 := (map_one _).symm
    rw [h1, fracDeriv_algebraMap, deriv_one_of_mul hd_mul, map_zero]
  | n + 1 => by
    rw [pow_succ, fracDeriv_mul, fracDeriv_pow d hd_add hd_mul x n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

end FracDeriv

/-! ### Section 2: Universal derivation and homogeneity on `MvPolynomial V 𝒦` -/

section UnivDeriv

variable {V 𝒦 : Type*} [DecidableEq V] [Field 𝒦]

private def IsHomog (r : ℕ) (f : MvPolynomial V 𝒦) : Prop :=
  ∀ m ∈ f.support, m.sum (fun _ e => e) = r

omit [DecidableEq V] in
private theorem isHomog_zero (r : ℕ) : IsHomog r (0 : MvPolynomial V 𝒦) := by
  intro m hm
  simp at hm

private theorem isHomog_C (c : 𝒦) : IsHomog 0 (MvPolynomial.C c : MvPolynomial V 𝒦) := by
  intro m hm
  have : m = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hm
    exact hm rfl
  simp [this]

private theorem isHomog_X (v : V) : IsHomog 1 (MvPolynomial.X v : MvPolynomial V 𝒦) := by
  intro m hm
  have : m = Finsupp.single v 1 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, if_neg (Ne.symm hne)] at hm
    exact hm rfl
  simp [this]

private theorem isHomog_monomial (m : V →₀ ℕ) (c : 𝒦) (r : ℕ)
    (hm : m.sum (fun _ e => e) = r) : IsHomog r (MvPolynomial.monomial m c) := by
  intro n hn
  have : n = m := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)] at hn
    exact hn rfl
  rw [this, hm]

private theorem isHomog_add {r : ℕ} {f g : MvPolynomial V 𝒦}
    (hf : IsHomog r f) (hg : IsHomog r g) : IsHomog r (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

omit [DecidableEq V] in
private theorem isHomog_neg {r : ℕ} {f : MvPolynomial V 𝒦}
    (hf : IsHomog r f) : IsHomog r (-f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero] at hm
  exact hf m (MvPolynomial.mem_support_iff.mpr hm)

private theorem isHomog_sub {r : ℕ} {f g : MvPolynomial V 𝒦}
    (hf : IsHomog r f) (hg : IsHomog r g) : IsHomog r (f - g) := by
  rw [sub_eq_add_neg]
  exact isHomog_add hf (isHomog_neg hg)

private theorem isHomog_sum {ι : Type*} {s : Finset ι} {r : ℕ} {f : ι → MvPolynomial V 𝒦}
    (hf : ∀ i ∈ s, IsHomog r (f i)) : IsHomog r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomog_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isHomog_mul {r₁ r₂ : ℕ} {f g : MvPolynomial V 𝒦}
    (hf : IsHomog r₁ f) (hg : IsHomog r₂ g) : IsHomog (r₁ + r₂) (f * g) := by
  intro m hm
  have hmem := MvPolynomial.support_mul f g hm
  rw [Finset.mem_add] at hmem
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hf m₁ hm₁, hg m₂ hm₂]

private theorem isHomog_C_mul {r : ℕ} (c : 𝒦) {f : MvPolynomial V 𝒦}
    (hf : IsHomog r f) : IsHomog r (MvPolynomial.C c * f) := by
  simpa [zero_add] using isHomog_mul (isHomog_C c) hf

private theorem isHomog_pow {r : ℕ} {f : MvPolynomial V 𝒦} (hf : IsHomog r f) :
    ∀ n : ℕ, IsHomog (n * r) (f ^ n)
  | 0 => by simpa using isHomog_C (1 : 𝒦)
  | n + 1 => by
    rw [pow_succ, add_mul, one_mul]
    exact isHomog_mul (isHomog_pow hf n) hf

private theorem isHomog_prod {ι : Type*} {s : Finset ι} {r : ι → ℕ} {f : ι → MvPolynomial V 𝒦}
    (hf : ∀ i ∈ s, IsHomog (r i) (f i)) :
    IsHomog (∑ i ∈ s, r i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_C (1 : 𝒦)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isHomog_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def DMonomial (D_gen : V → MvPolynomial V 𝒦) (m : V →₀ ℕ) :
    MvPolynomial V 𝒦 :=
  ∑ v ∈ m.support,
    MvPolynomial.C (m v : 𝒦) * MvPolynomial.monomial (m - Finsupp.single v 1) 1 * D_gen v

omit [DecidableEq V] in
private theorem DMonomial_zero (D_gen : V → MvPolynomial V 𝒦) :
    DMonomial D_gen 0 = 0 := by
  simp [DMonomial]

omit [DecidableEq V] in
private theorem DMonomial_single (D_gen : V → MvPolynomial V 𝒦) (v : V) :
    DMonomial D_gen (Finsupp.single v 1) = D_gen v := by
  simp [DMonomial]

private theorem DMonomial_add (D_gen : V → MvPolynomial V 𝒦) (m₁ m₂ : V →₀ ℕ) :
    DMonomial D_gen (m₁ + m₂) =
      DMonomial D_gen m₁ * MvPolynomial.monomial m₂ 1 +
      MvPolynomial.monomial m₁ 1 * DMonomial D_gen m₂ := by
  have hsub1 : m₁.support ⊆ (m₁ + m₂).support := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv ⊢
    simp [hv]
  have hsub2 : m₂.support ⊆ (m₁ + m₂).support := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv ⊢
    simp [hv]
  have h1 : DMonomial D_gen m₁ =
      ∑ v ∈ (m₁ + m₂).support,
        MvPolynomial.C (m₁ v : 𝒦) * MvPolynomial.monomial (m₁ - Finsupp.single v 1) 1 * D_gen v := by
    refine Finset.sum_subset hsub1 fun v _ hv => ?_
    rw [Finsupp.notMem_support_iff] at hv
    simp [hv]
  have h2 : DMonomial D_gen m₂ =
      ∑ v ∈ (m₁ + m₂).support,
        MvPolynomial.C (m₂ v : 𝒦) * MvPolynomial.monomial (m₂ - Finsupp.single v 1) 1 * D_gen v := by
    refine Finset.sum_subset hsub2 fun v _ hv => ?_
    rw [Finsupp.notMem_support_iff] at hv
    simp [hv]
  rw [h1, h2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv1 : m₁ v = 0
  · by_cases hv2 : m₂ v = 0
    · simp [hv1, hv2]
    · have hsub : m₁ + m₂ - Finsupp.single v 1 = m₁ + (m₂ - Finsupp.single v 1) := by
        ext w
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs with hvw
        · subst hvw; omega
        · omega
      have hm : MvPolynomial.monomial (m₁ + (m₂ - Finsupp.single v 1)) (1 : 𝒦) =
          MvPolynomial.monomial m₁ 1 * MvPolynomial.monomial (m₂ - Finsupp.single v 1) 1 := by
        rw [MvPolynomial.monomial_mul, mul_one]
      simp only [hv1, Nat.cast_zero, map_zero, zero_mul, zero_add, Finsupp.coe_add, Pi.add_apply,
        hsub, hm]
      ring
  · by_cases hv2 : m₂ v = 0
    · have hsub : m₁ + m₂ - Finsupp.single v 1 = (m₁ - Finsupp.single v 1) + m₂ := by
        ext w
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs with hvw
        · subst hvw; omega
        · omega
      have hm : MvPolynomial.monomial ((m₁ - Finsupp.single v 1) + m₂) (1 : 𝒦) =
          MvPolynomial.monomial (m₁ - Finsupp.single v 1) 1 * MvPolynomial.monomial m₂ 1 := by
        rw [MvPolynomial.monomial_mul, mul_one]
      simp only [hv2, Nat.cast_zero, map_zero, zero_mul, add_zero, Finsupp.coe_add, Pi.add_apply,
        hsub, hm]
      ring
    · have hsub_l : m₁ + m₂ - Finsupp.single v 1 = (m₁ - Finsupp.single v 1) + m₂ := by
        ext w
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs with hvw
        · subst hvw; omega
        · omega
      have hsub_r : m₁ + m₂ - Finsupp.single v 1 = m₁ + (m₂ - Finsupp.single v 1) := by
        ext w
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs with hvw
        · subst hvw; omega
        · omega
      have hm1 : MvPolynomial.monomial (m₁ - Finsupp.single v 1) (1 : 𝒦) *
          MvPolynomial.monomial m₂ 1 =
          MvPolynomial.monomial (m₁ + m₂ - Finsupp.single v 1) 1 := by
        rw [MvPolynomial.monomial_mul, mul_one, ← hsub_l]
      have hm2 : MvPolynomial.monomial m₁ (1 : 𝒦) *
          MvPolynomial.monomial (m₂ - Finsupp.single v 1) 1 =
          MvPolynomial.monomial (m₁ + m₂ - Finsupp.single v 1) 1 := by
        rw [MvPolynomial.monomial_mul, mul_one, ← hsub_r]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, map_add]
      calc (MvPolynomial.C (m₁ v : 𝒦) + MvPolynomial.C (m₂ v : 𝒦)) *
              MvPolynomial.monomial (m₁ + m₂ - Finsupp.single v 1) 1 * D_gen v
          = MvPolynomial.C (m₁ v : 𝒦) *
              (MvPolynomial.monomial (m₁ - Finsupp.single v 1) 1 * MvPolynomial.monomial m₂ 1) *
              D_gen v +
            MvPolynomial.C (m₂ v : 𝒦) *
              (MvPolynomial.monomial m₁ 1 * MvPolynomial.monomial (m₂ - Finsupp.single v 1) 1) *
              D_gen v := by rw [hm1, hm2]; ring
        _ = MvPolynomial.C (m₁ v : 𝒦) * MvPolynomial.monomial (m₁ - Finsupp.single v 1) 1 *
              D_gen v * MvPolynomial.monomial m₂ 1 +
            MvPolynomial.monomial m₁ 1 *
              (MvPolynomial.C (m₂ v : 𝒦) * MvPolynomial.monomial (m₂ - Finsupp.single v 1) 1 *
                D_gen v) := by ring

private noncomputable def univD (dK : 𝒦 → 𝒦) (D_gen : V → MvPolynomial V 𝒦)
    (f : MvPolynomial V 𝒦) : MvPolynomial V 𝒦 :=
  ∑ m ∈ f.support,
    (MvPolynomial.C (dK (f.coeff m)) * MvPolynomial.monomial m 1 +
      MvPolynomial.C (f.coeff m) * DMonomial D_gen m)

private theorem univD_add {dK : 𝒦 → 𝒦} (hdK_add : ∀ a b, dK (a + b) = dK a + dK b)
    (D_gen : V → MvPolynomial V 𝒦) (f g : MvPolynomial V 𝒦) :
    univD dK D_gen (f + g) = univD dK D_gen f + univD dK D_gen g := by
  have hdK0 : dK 0 = 0 := deriv_zero_of_add hdK_add
  let s : Finset (V →₀ ℕ) := f.support ∪ g.support
  have h1 : univD dK D_gen (f + g) =
      ∑ m ∈ s, (MvPolynomial.C (dK ((f + g).coeff m)) * MvPolynomial.monomial m 1 +
        MvPolynomial.C ((f + g).coeff m) * DMonomial D_gen m) := by
    refine Finset.sum_subset MvPolynomial.support_add fun m _ hm => ?_
    rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm, hdK0]
  have h2 : univD dK D_gen f =
      ∑ m ∈ s, (MvPolynomial.C (dK (f.coeff m)) * MvPolynomial.monomial m 1 +
        MvPolynomial.C (f.coeff m) * DMonomial D_gen m) := by
    refine Finset.sum_subset Finset.subset_union_left fun m _ hm => ?_
    rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm, hdK0]
  have h3 : univD dK D_gen g =
      ∑ m ∈ s, (MvPolynomial.C (dK (g.coeff m)) * MvPolynomial.monomial m 1 +
        MvPolynomial.C (g.coeff m) * DMonomial D_gen m) := by
    refine Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_
    rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm, hdK0]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [MvPolynomial.coeff_add, hdK_add, map_add]
  ring

private theorem univD_monomial {dK : 𝒦 → 𝒦} (hdK_add : ∀ a b, dK (a + b) = dK a + dK b)
    (D_gen : V → MvPolynomial V 𝒦) (m : V →₀ ℕ) (c : 𝒦) :
    univD dK D_gen (MvPolynomial.monomial m c) =
      MvPolynomial.C (dK c) * MvPolynomial.monomial m 1 + MvPolynomial.C c * DMonomial D_gen m := by
  have hdK0 : dK 0 = 0 := deriv_zero_of_add hdK_add
  by_cases hc : c = 0
  · subst hc
    simp [univD, hdK0]
  · unfold univD
    have hsupp : (MvPolynomial.monomial m c).support = {m} := by
      ext n
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, Finset.mem_singleton]
      by_cases hmn : m = n
      · subst hmn; simp [hc]
      · simp [hmn, Ne.symm hmn]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

private theorem univD_C {dK : 𝒦 → 𝒦} (hdK_add : ∀ a b, dK (a + b) = dK a + dK b)
    (D_gen : V → MvPolynomial V 𝒦) (c : 𝒦) :
    univD dK D_gen (MvPolynomial.C c) = MvPolynomial.C (dK c) := by
  rw [← MvPolynomial.monomial_zero', univD_monomial hdK_add, DMonomial_zero]
  simp

private theorem univD_X {dK : 𝒦 → 𝒦} (hdK_add : ∀ a b, dK (a + b) = dK a + dK b)
    (hdK_mul : ∀ a b, dK (a * b) = dK a * b + a * dK b)
    (D_gen : V → MvPolynomial V 𝒦) (v : V) :
    univD dK D_gen (MvPolynomial.X v) = D_gen v := by
  rw [MvPolynomial.X, univD_monomial hdK_add, DMonomial_single, deriv_one_of_mul hdK_mul]
  simp

private theorem univD_mul {dK : 𝒦 → 𝒦} (hdK_add : ∀ a b, dK (a + b) = dK a + dK b)
    (hdK_mul : ∀ a b, dK (a * b) = dK a * b + a * dK b)
    (D_gen : V → MvPolynomial V 𝒦) (f g : MvPolynomial V 𝒦) :
    univD dK D_gen (f * g) = univD dK D_gen f * g + f * univD dK D_gen g := by
  induction f using MvPolynomial.induction_on' with
  | monomial m₁ c₁ =>
    induction g using MvPolynomial.induction_on' with
    | monomial m₂ c₂ =>
      rw [MvPolynomial.monomial_mul, univD_monomial hdK_add, univD_monomial hdK_add,
        univD_monomial hdK_add, DMonomial_add, hdK_mul]
      have h1 : MvPolynomial.monomial m₁ c₁ = MvPolynomial.C c₁ * MvPolynomial.monomial m₁ 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have h2 : MvPolynomial.monomial m₂ c₂ = MvPolynomial.C c₂ * MvPolynomial.monomial m₂ 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have h12 : MvPolynomial.monomial (m₁ + m₂) (1 : 𝒦) =
          MvPolynomial.monomial m₁ 1 * MvPolynomial.monomial m₂ 1 := by
        rw [MvPolynomial.monomial_mul, mul_one]
      rw [h1, h2, h12]
      simp only [map_add, map_mul]
      ring
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, univD_add hdK_add, ih₁, ih₂, univD_add hdK_add]
      ring
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, univD_add hdK_add, ih₁, ih₂, univD_add hdK_add]
    ring

private theorem univD_isHomog {dK : 𝒦 → 𝒦} {D_gen : V → MvPolynomial V 𝒦}
    (hgen : ∀ v, IsHomog 1 (D_gen v)) {r : ℕ} {f : MvPolynomial V 𝒦}
    (hf : IsHomog r f) : IsHomog r (univD dK D_gen f) := by
  unfold univD
  refine isHomog_sum fun m hm => ?_
  have hmr : m.sum (fun _ e => e) = r := hf m hm
  refine isHomog_add (isHomog_C_mul _ (isHomog_monomial m 1 r hmr))
    (isHomog_C_mul _ ?_)
  unfold DMonomial
  refine isHomog_sum fun v hv => ?_
  have hmv : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hsub_sum : (m - Finsupp.single v 1).sum (fun _ e => e) = r - 1 := by
    have hsplit : m = (m - Finsupp.single v 1) + Finsupp.single v 1 := by
      ext w
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with hvw
      · subst hvw; omega
      · omega
    have hsum := congrArg (fun u : V →₀ ℕ => u.sum fun _ e => e) hsplit
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hmr,
      Finsupp.sum_single_index rfl] at hsum
    omega
  have hr1 : r - 1 + 1 = r := by
    have hle : m v ≤ m.sum (fun _ e => e) :=
      Finset.single_le_sum (f := fun w => m w) (fun _ _ => Nat.zero_le _) hv
    omega
  have hprod : IsHomog (r - 1 + 1)
      (MvPolynomial.C (m v : 𝒦) * MvPolynomial.monomial (m - Finsupp.single v 1) 1 * D_gen v) :=
    isHomog_mul (isHomog_C_mul _ (isHomog_monomial _ 1 (r - 1) hsub_sum)) (hgen v)
  rwa [hr1] at hprod

private theorem eval₂_univD {R' : Type*} [CommRing R']
    {dK : 𝒦 → 𝒦} (hdK_add : ∀ a b, dK (a + b) = dK a + dK b)
    (hdK_mul : ∀ a b, dK (a * b) = dK a * b + a * dK b)
    {d' : R' → R'} (hd'_add : ∀ a b, d' (a + b) = d' a + d' b)
    (hd'_mul : ∀ a b, d' (a * b) = d' a * b + a * d' b)
    (D_gen : V → MvPolynomial V 𝒦) (ι : 𝒦 →+* R') (val : V → R')
    (hι : ∀ c, d' (ι c) = ι (dK c))
    (hval : ∀ v, d' (val v) = MvPolynomial.eval₂ ι val (D_gen v))
    (f : MvPolynomial V 𝒦) :
    MvPolynomial.eval₂ ι val (univD dK D_gen f) = d' (MvPolynomial.eval₂ ι val f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [univD_C hdK_add, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, hι]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [univD_add hdK_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hd'_add, ih₁, ih₂]
  | mul_X f v ih =>
    rw [univD_mul hdK_add hdK_mul, univD_X hdK_add hdK_mul, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, hd'_mul, ih, hval]

end UnivDeriv

/-! ### Section 3: Dehomogenization and dimension-counting elimination -/

section Dehomog

variable {V 𝒦 : Type*} [Fintype V] [DecidableEq V] [Field 𝒦]

private noncomputable def dehomog (v₀_idx : V) :
    MvPolynomial V 𝒦 →ₐ[𝒦] MvPolynomial {v : V // v ≠ v₀_idx} 𝒦 :=
  MvPolynomial.aeval fun v =>
    if hv : v = v₀_idx then 1 else MvPolynomial.X ⟨v, hv⟩

private theorem dehomog_monomial (v₀_idx : V) (m : V →₀ ℕ) (c : 𝒦) :
    dehomog v₀_idx (MvPolynomial.monomial m c) =
      MvPolynomial.monomial
        (m.comapDomain (Subtype.val : {v : V // v ≠ v₀_idx} → V) Subtype.val_injective.injOn) c := by
  unfold dehomog
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one]
  rw [Finsupp.prod]
  have hprod : (∏ v ∈ m.support, (if hv : v = v₀_idx then (1 : MvPolynomial {v : V // v ≠ v₀_idx} 𝒦)
      else MvPolynomial.X ⟨v, hv⟩) ^ m v) =
      MvPolynomial.monomial
        (m.comapDomain (Subtype.val : {v : V // v ≠ v₀_idx} → V) Subtype.val_injective.injOn) 1 := by
    have h1 : (∏ v ∈ m.support, (if hv : v = v₀_idx then (1 : MvPolynomial {v : V // v ≠ v₀_idx} 𝒦)
        else MvPolynomial.X ⟨v, hv⟩) ^ m v) =
        ∏ v : V, (if hv : v = v₀_idx then (1 : MvPolynomial {v : V // v ≠ v₀_idx} 𝒦)
          else MvPolynomial.X ⟨v, hv⟩) ^ m v := by
      refine Finset.prod_subset (Finset.subset_univ m.support) fun v _ hv => ?_
      rw [Finsupp.notMem_support_iff] at hv
      simp [hv]
    rw [h1]
    have h2 : (∏ v : V, (if hv : v = v₀_idx then (1 : MvPolynomial {v : V // v ≠ v₀_idx} 𝒦)
        else MvPolynomial.X ⟨v, hv⟩) ^ m v) =
        ∏ v : {v : V // v ≠ v₀_idx}, (MvPolynomial.X v) ^ m v.1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V => v = v₀_idx)]
      have hfilt1 : (∏ x ∈ Finset.univ.filter (fun v : V => v = v₀_idx),
          (if hv : x = v₀_idx then (1 : MvPolynomial {v : V // v ≠ v₀_idx} 𝒦)
            else MvPolynomial.X ⟨x, hv⟩) ^ m x) = 1 := by
        refine Finset.prod_eq_one fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx]
      rw [hfilt1, one_mul]
      refine Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
        (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun x hx => ?_)
      have hne : x ≠ v₀_idx := (Finset.mem_filter.mp hx).2
      simp [hne]
    rw [h2]
    let m' : {v : V // v ≠ v₀_idx} →₀ ℕ :=
      m.comapDomain (Subtype.val : {v : V // v ≠ v₀_idx} → V) Subtype.val_injective.injOn
    have hmon : MvPolynomial.monomial m' (1 : 𝒦) =
        ∏ v : {v : V // v ≠ v₀_idx},
          (MvPolynomial.X v : MvPolynomial {v : V // v ≠ v₀_idx} 𝒦) ^ m' v := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ m'.support) fun v _ hv => ?_
      rw [Finsupp.notMem_support_iff] at hv
      simp [hv]
    rw [hmon]
    rfl
  rw [hprod, MvPolynomial.C_mul_monomial, mul_one]

private theorem dehomog_inj_of_isHomog (v₀_idx : V) {r : ℕ} {H : MvPolynomial V 𝒦}
    (hH : IsHomog r H) (h0 : dehomog v₀_idx H = 0) : H = 0 := by
  by_contra hne
  have hsupp : H.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m₀, hm₀⟩ := hsupp
  let restrict : (V →₀ ℕ) → ({v : V // v ≠ v₀_idx} →₀ ℕ) :=
    fun m => m.comapDomain Subtype.val Subtype.val_injective.injOn
  have hinj : ∀ m ∈ H.support, restrict m = restrict m₀ → m = m₀ := by
    intro m hm hreq
    have hne_eq : ∀ v : V, v ≠ v₀_idx → m v = m₀ v := fun v hv => by
      have := DFunLike.congr_fun hreq ⟨v, hv⟩
      simpa [restrict] using this
    have hsum1 : ∑ v : V, m v = r := by
      rw [← hH m hm, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hsum2 : ∑ v : V, m₀ v = r := by
      rw [← hH m₀ hm₀, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hsplit1 : ∑ v : V, m v = m v₀_idx + ∑ v ∈ Finset.univ.erase v₀_idx, m v :=
      (Finset.add_sum_erase Finset.univ (fun v => m v) (Finset.mem_univ v₀_idx)).symm
    have hsplit2 : ∑ v : V, m₀ v = m₀ v₀_idx + ∑ v ∈ Finset.univ.erase v₀_idx, m₀ v :=
      (Finset.add_sum_erase Finset.univ (fun v => m₀ v) (Finset.mem_univ v₀_idx)).symm
    have hrest : ∑ v ∈ Finset.univ.erase v₀_idx, m v = ∑ v ∈ Finset.univ.erase v₀_idx, m₀ v :=
      Finset.sum_congr rfl fun v hv => hne_eq v (Finset.ne_of_mem_erase hv)
    ext v
    by_cases hv : v = v₀_idx
    · subst hv; omega
    · exact hne_eq v hv
  have hcoeff : (dehomog v₀_idx H).coeff (restrict m₀) = H.coeff m₀ := by
    conv_lhs => rw [H.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m₀]
    · rw [dehomog_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro m hm hne'
      rw [dehomog_monomial, MvPolynomial.coeff_monomial, if_neg]
      intro hreq
      exact hne' (hinj m hm hreq)
    · intro hnot; exact absurd hm₀ hnot
  rw [h0, MvPolynomial.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm₀) hcoeff.symm

private theorem dehomog_totalDegree_le (v₀_idx : V) {r : ℕ} {H : MvPolynomial V 𝒦}
    (hH : IsHomog r H) : (dehomog v₀_idx H).totalDegree ≤ r := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  rw [H.as_sum, map_sum] at hm'
  have hmem := MvPolynomial.support_sum hm'
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨m, hm, hm'_in⟩ := hmem
  rw [dehomog_monomial] at hm'_in
  have hm'_eq : m' = m.comapDomain Subtype.val Subtype.val_injective.injOn := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)] at hm'_in
    exact hm'_in rfl
  rw [hm'_eq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hsum : ∑ v : V, m v = r := by
    rw [← hH m hm, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [← hsum]
  calc ∑ v : {v : V // v ≠ v₀_idx}, m v.1
      = ∑ v ∈ Finset.univ.filter (fun v : V => v ≠ v₀_idx), m v := by
        refine (Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun _ _ => rfl)).symm
    _ ≤ ∑ v : V, m v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Any `M` polynomials in `M - 1` variables (`M ≥ 2`) of total degree `≤ M` satisfy a nonzero
polynomial relation over `𝒦`. -/
private theorem exists_poly_relation_of_card_lt {V' : Type*} [Fintype V'] [DecidableEq V']
    {M : ℕ} (hM2 : 2 ≤ M) (hcard : Fintype.card V' = M - 1)
    (h : Fin M → MvPolynomial V' 𝒦) (hh_deg : ∀ r : Fin M, (h r).totalDegree ≤ M) :
    ∃ P_tilde : MvPolynomial (Fin M) 𝒦, P_tilde ≠ 0 ∧ MvPolynomial.aeval h P_tilde = 0 := by
  classical
  let d : ℕ := (M ^ 2 + 1) ^ M
  have hd_pos : 1 ≤ d := Nat.one_le_pow _ _ (by positivity)
  let Q : (Fin M → Fin (d + 1)) → MvPolynomial V' 𝒦 :=
    fun e => ∏ r : Fin M, (h r) ^ (e r : ℕ)
  have hQ_deg : ∀ e : Fin M → Fin (d + 1), (Q e).totalDegree ≤ M ^ 2 * d := by
    intro e
    calc (∏ r : Fin M, (h r) ^ (e r : ℕ)).totalDegree
        ≤ ∑ r : Fin M, ((h r) ^ (e r : ℕ)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ r : Fin M, (e r : ℕ) * (h r).totalDegree :=
          Finset.sum_le_sum fun r _ => MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ _r : Fin M, d * M :=
          Finset.sum_le_sum fun r _ =>
            Nat.mul_le_mul (Nat.lt_succ_iff.mp (e r).2) (hh_deg r)
      _ = M * (d * M) := by simp [Finset.sum_const]
      _ = M ^ 2 * d := by ring
  let gen : (V' → Fin (M ^ 2 * d + 1)) → MvPolynomial V' 𝒦 :=
    fun a => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun v' => (a v' : ℕ))) (1 : 𝒦)
  let W : Submodule 𝒦 (MvPolynomial V' 𝒦) := Submodule.span 𝒦 (Set.range gen)
  have : Module.Finite 𝒦 W := Module.Finite.span_of_finite 𝒦 (Set.finite_range gen)
  have hQ_mem : ∀ e, Q e ∈ W := by
    intro e
    rw [(Q e).as_sum]
    refine Submodule.sum_mem W fun m' hm' => ?_
    have hcoeff : MvPolynomial.monomial m' ((Q e).coeff m') =
        (Q e).coeff m' • MvPolynomial.monomial m' (1 : 𝒦) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hcoeff]
    refine W.smul_mem _ (Submodule.subset_span ?_)
    have hm'_le : ∀ v' : V', m' v' < M ^ 2 * d + 1 := fun v' => by
      by_cases h0 : m' v' = 0
      · omega
      · have hle1 : m' v' ≤ m'.sum (fun _ a => a) :=
          Finset.single_le_sum (f := fun u => m' u) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h0)
        have hle2 : m'.sum (fun _ a => a) ≤ (Q e).totalDegree :=
          Finset.le_sup (f := fun s : V' →₀ ℕ => s.sum fun _ a => a) hm'
        have hle3 : (Q e).totalDegree ≤ M ^ 2 * d := hQ_deg e
        omega
    refine ⟨fun v' => ⟨m' v', hm'_le v'⟩, ?_⟩
    dsimp [gen]
    congr 1
    ext v'
    simp
  have hfinrank_W : Module.finrank 𝒦 W ≤ (M ^ 2 * d + 1) ^ (M - 1) := by
    have h1 : Module.finrank 𝒦 W ≤ (Set.range gen).toFinset.card :=
      finrank_span_le_card (R := 𝒦) (Set.range gen)
    have h2 : (Set.range gen).toFinset.card ≤ Fintype.card (V' → Fin (M ^ 2 * d + 1)) := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    calc Module.finrank 𝒦 W
        ≤ Fintype.card (V' → Fin (M ^ 2 * d + 1)) := h1.trans h2
      _ = (M ^ 2 * d + 1) ^ (M - 1) := by simp [hcard]
  have hcard_lt : Module.finrank 𝒦 W < Fintype.card (Fin M → Fin (d + 1)) := by
    have hcard_E : Fintype.card (Fin M → Fin (d + 1)) = (d + 1) ^ M := by simp
    rw [hcard_E]
    refine hfinrank_W.trans_lt ?_
    have hbase : M ^ 2 * d + 1 ≤ (M ^ 2 + 1) * d := by nlinarith
    have hpow1 : (M ^ 2 * d + 1) ^ (M - 1) ≤ ((M ^ 2 + 1) * d) ^ (M - 1) :=
      Nat.pow_le_pow_left hbase (M - 1)
    have hM1 : M - 1 < M := by omega
    have hpow2 : (M ^ 2 + 1) ^ (M - 1) < (M ^ 2 + 1) ^ M :=
      Nat.pow_lt_pow_right (by nlinarith) hM1
    have hd_pow_pos : 0 < d ^ (M - 1) := by positivity
    have hpow3 : ((M ^ 2 + 1) * d) ^ (M - 1) < d ^ M := by
      rw [mul_pow]
      calc (M ^ 2 + 1) ^ (M - 1) * d ^ (M - 1)
          < (M ^ 2 + 1) ^ M * d ^ (M - 1) := Nat.mul_lt_mul_of_pos_right hpow2 hd_pow_pos
        _ = d * d ^ (M - 1) := rfl
        _ = d ^ (1 + (M - 1)) := by rw [pow_add, pow_one]
        _ = d ^ M := by congr 1; omega
    have hpow4 : d ^ M < (d + 1) ^ M := Nat.pow_lt_pow_left (Nat.lt_succ_self d) (by omega)
    exact (hpow1.trans_lt hpow3).trans hpow4
  have hnot_li : ¬ LinearIndependent 𝒦 (fun e : Fin M → Fin (d + 1) => (⟨Q e, hQ_mem e⟩ : W)) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hsum_W, e₀, he₀⟩ := hnot_li
  have hsum_Q : ∑ e : Fin M → Fin (d + 1), c e • Q e = 0 := by
    have := congrArg Subtype.val hsum_W
    simpa [Submodule.coe_sum, Submodule.coe_smul] using this
  let P_tilde : MvPolynomial (Fin M) 𝒦 :=
    ∑ e : Fin M → Fin (d + 1),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun r => (e r : ℕ))) (c e)
  refine ⟨P_tilde, ?_, ?_⟩
  · intro h0
    have hc0 : P_tilde.coeff (Finsupp.equivFunOnFinite.symm (fun r => (e₀ r : ℕ))) = c e₀ := by
      simp only [P_tilde, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e₀]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro e _ hne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hne
        funext r
        have := congrArg (fun f : Fin M →₀ ℕ => f r) heq
        simpa [Fin.ext_iff] using this
      · intro hnot; exact absurd (Finset.mem_univ e₀) hnot
    rw [h0, MvPolynomial.coeff_zero] at hc0
    exact he₀ hc0.symm
  · simp only [P_tilde, map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    rw [← hsum_Q]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    simp only [Q, Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_univ _) fun r _ hr => ?_
    rw [Finsupp.notMem_support_iff] at hr
    have her : (e r : ℕ) = 0 := by simpa using hr
    simp [her]

/-- Given `g r` homogeneous of degree `r + 1` in `V` (`Fintype.card V = M ≥ 2`), there exists
a nonzero polynomial `P ∈ (k[X])[Y_0, ..., Y_{M-1}]` and `D_P : ℕ` whose cleared-denominator
homogenization vanishes in `MvPolynomial V (FractionRing k[X])`. -/
private theorem exists_cleared_homog_relation {k : Type*} [Field k]
    {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ} (hM2 : 2 ≤ M) (hcardV : Fintype.card V = M)
    (v₀_idx : V) (g : ℕ → MvPolynomial V (FractionRing (Polynomial k)))
    (hg_homog : ∀ r : ℕ, IsHomog (r + 1) (g r)) :
    ∃ (P : MvPolynomial (Fin M) (Polynomial k)) (D_P : ℕ) (S_supp : Finset (Fin M →₀ ℕ)),
      P ≠ 0 ∧
      (P = ∑ α ∈ S_supp, MvPolynomial.monomial α (P.coeff α)) ∧
      (∀ α ∈ S_supp, ∑ r : Fin M, (r.1 + 1) * α r ≤ M * D_P) ∧
      ∑ α ∈ S_supp,
        MvPolynomial.C (algebraMap (Polynomial k) (FractionRing (Polynomial k)) (P.coeff α)) *
          (MvPolynomial.X v₀_idx) ^ (M * D_P - ∑ r : Fin M, (r.1 + 1) * α r) *
          ∏ r : Fin M, (g r.1) ^ (α r) = 0 := by
  classical
  let 𝒦 := FractionRing (Polynomial k)
  let ιK : Polynomial k →+* 𝒦 := algebraMap (Polynomial k) 𝒦
  let v₀ : MvPolynomial V 𝒦 := MvPolynomial.X v₀_idx
  let V' := {v : V // v ≠ v₀_idx}
  let π := dehomog (𝒦 := 𝒦) v₀_idx
  let h : Fin M → MvPolynomial V' 𝒦 := fun r => π (g r.1)
  have hh_deg : ∀ r : Fin M, (h r).totalDegree ≤ M := fun r =>
    (dehomog_totalDegree_le v₀_idx (hg_homog r.1)).trans (Nat.succ_le_of_lt r.2)
  have hcard_V' : Fintype.card V' = M - 1 := by
    have h1 : Fintype.card V' = Fintype.card V - Fintype.card {v : V // v = v₀_idx} :=
      Fintype.card_subtype_compl (fun v : V => v = v₀_idx)
    have h2 : Fintype.card {v : V // v = v₀_idx} = 1 := Fintype.card_unique
    omega
  obtain ⟨P_tilde, hP_tilde_ne, haeval_P_tilde⟩ :=
    exists_poly_relation_of_card_lt hM2 hcard_V' h hh_deg
  let D_P : ℕ := P_tilde.totalDegree
  have hα_le : ∀ α ∈ P_tilde.support, ∑ r : Fin M, (r.1 + 1) * α r ≤ M * D_P := by
    intro α hα
    have hsum_le : ∑ r : Fin M, α r ≤ D_P := by
      have h1 : α.sum (fun _ a => a) ≤ D_P :=
        Finset.le_sup (f := fun s : Fin M →₀ ℕ => s.sum fun _ a => a) hα
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    calc ∑ r : Fin M, (r.1 + 1) * α r
        ≤ ∑ r : Fin M, M * α r :=
          Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (Nat.succ_le_of_lt r.2)
      _ = M * ∑ r : Fin M, α r := (Finset.mul_sum _ _ _).symm
      _ ≤ M * D_P := Nat.mul_le_mul_left M hsum_le
  let H : MvPolynomial V 𝒦 :=
    ∑ α ∈ P_tilde.support,
      MvPolynomial.C (P_tilde.coeff α) *
        v₀ ^ (M * D_P - ∑ r : Fin M, (r.1 + 1) * α r) *
        ∏ r : Fin M, (g r.1) ^ (α r)
  have hH_homog : IsHomog (M * D_P) H := by
    refine isHomog_sum fun α hα => ?_
    have h1 : IsHomog (M * D_P - ∑ r : Fin M, (r.1 + 1) * α r)
        (v₀ ^ (M * D_P - ∑ r : Fin M, (r.1 + 1) * α r)) := by
      simpa [mul_one] using isHomog_pow (isHomog_X v₀_idx)
        (M * D_P - ∑ r : Fin M, (r.1 + 1) * α r)
    have h2 : IsHomog (∑ r : Fin M, α r * (r.1 + 1))
        (∏ r : Fin M, (g r.1) ^ (α r)) :=
      isHomog_prod fun r _ => isHomog_pow (hg_homog r.1) (α r)
    have hsum_eq : (M * D_P - ∑ r : Fin M, (r.1 + 1) * α r) +
        (∑ r : Fin M, α r * (r.1 + 1)) = M * D_P := by
      have hcomm : (∑ r : Fin M, α r * (r.1 + 1)) = ∑ r : Fin M, (r.1 + 1) * α r :=
        Finset.sum_congr rfl fun r _ => Nat.mul_comm _ _
      rw [hcomm]
      exact Nat.sub_add_cancel (hα_le α hα)
    have hprod := isHomog_mul (isHomog_C_mul (P_tilde.coeff α) h1) h2
    rwa [hsum_eq] at hprod
  have hH_zero : H = 0 := by
    refine dehomog_inj_of_isHomog v₀_idx hH_homog ?_
    have hπv₀ : π v₀ = 1 := by
      simp [π, v₀, dehomog]
    have hπH : π H = MvPolynomial.aeval h P_tilde := by
      simp only [H, map_sum, map_mul, map_pow, map_prod, hπv₀, one_pow, mul_one]
      conv_rhs => rw [P_tilde.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod, Algebra.algebraMap_eq_smul_one,
        ← MvPolynomial.C_eq_smul_one]
      have hπC : π (MvPolynomial.C (P_tilde.coeff α)) = MvPolynomial.C (P_tilde.coeff α) := by
        simp [π, dehomog, MvPolynomial.C_eq_smul_one]
      rw [hπC]
      congr 1
      refine (Finset.prod_subset (Finset.subset_univ α.support) fun r _ hr => ?_).symm
      rw [Finsupp.notMem_support_iff] at hr
      simp [hr]
    rw [hπH, haeval_P_tilde]
  have hfrac : ∀ α : Fin M →₀ ℕ,
      ∃ (num : Polynomial k) (den : nonZeroDivisors (Polynomial k)),
        P_tilde.coeff α * ιK den.1 = ιK num := fun α => by
    obtain ⟨⟨num, den⟩, hnd⟩ :=
      IsLocalization.surj (nonZeroDivisors (Polynomial k)) (P_tilde.coeff α)
    exact ⟨num, den, hnd⟩
  choose num den hnd using hfrac
  let c_den : Polynomial k := ∏ α ∈ P_tilde.support, (den α).1
  have hc_den_ne : c_den ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro α _
    exact nonZeroDivisors.ne_zero (den α).2
  let coeffP : (Fin M →₀ ℕ) → Polynomial k := fun α =>
    num α * ∏ β ∈ P_tilde.support.erase α, (den β).1
  have hcoeffP : ∀ α ∈ P_tilde.support, ιK (coeffP α) = ιK c_den * P_tilde.coeff α := fun α hα => by
    have hsplit : c_den = (den α).1 * ∏ β ∈ P_tilde.support.erase α, (den β).1 :=
      (Finset.mul_prod_erase P_tilde.support (fun β => (den β).1) hα).symm
    dsimp [coeffP]
    rw [hsplit, map_mul, map_mul, mul_right_comm, mul_comm (ιK (den α).1), hnd α]
  let P : MvPolynomial (Fin M) (Polynomial k) :=
    ∑ α ∈ P_tilde.support, MvPolynomial.monomial α (coeffP α)
  have hP_coeff : ∀ α ∈ P_tilde.support, P.coeff α = coeffP α := fun α hα => by
    simp only [P, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single α]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro β _ hne
      rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro hnot; exact absurd hα hnot
  have hP_map : MvPolynomial.map ιK P = MvPolynomial.C (ιK c_den) * P_tilde := by
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases hα : α ∈ P_tilde.support
    · rw [hP_coeff α hα, hcoeffP α hα]
    · have hc0 : P_tilde.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      have hP0 : P.coeff α = 0 := by
        simp only [P, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun β hβ => ?_
        rw [MvPolynomial.coeff_monomial, if_neg (fun heq : β = α => hα (heq ▸ hβ))]
      rw [hP0, hc0, map_zero, mul_zero]
  have hP_ne : P ≠ 0 := by
    intro hP0
    rw [hP0, map_zero] at hP_map
    have hcd0 : (MvPolynomial.C (ιK c_den) : MvPolynomial (Fin M) 𝒦) ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.coeff 0) h0
      simp only [MvPolynomial.coeff_C, MvPolynomial.coeff_zero] at this
      exact hc_den_ne ((map_eq_zero_iff ιK (IsFractionRing.injective _ _)).mp this)
    rcases mul_eq_zero.mp hP_map.symm with h1 | h2
    · exact hcd0 h1
    · exact hP_tilde_ne h2
  have hP_sum : P = ∑ α ∈ P_tilde.support, MvPolynomial.monomial α (P.coeff α) := by
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hP_coeff α hα]
  have hH_cleared :
      ∑ α ∈ P_tilde.support,
        MvPolynomial.C (ιK (P.coeff α)) *
          v₀ ^ (M * D_P - ∑ r : Fin M, (r.1 + 1) * α r) *
          ∏ r : Fin M, (g r.1) ^ (α r) = 0 := by
    have hmul0 : MvPolynomial.C (ιK c_den) * H = 0 := by rw [hH_zero, mul_zero]
    rw [← hmul0]
    simp only [H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hP_coeff α hα, hcoeffP α hα, map_mul]
    ring
  exact ⟨P, D_P, P_tilde.support, hP_ne, hP_sum, hα_le, hH_cleared⟩

end Dehomog

/-! ### Section 4: Main theorem proof -/

private theorem coeToPowerSeries_injective {k : Type*} [Field k] :
    Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := k)) := by
  intro p q hpq
  ext n
  have := congrArg (PowerSeries.coeff n) hpq
  simpa using this

private theorem dPS_mul {k : Type*} [Field k] (a b : PowerSeries k) :
    PowerSeries.derivative k (a * b) =
      PowerSeries.derivative k a * b + a * PowerSeries.derivative k b := by
  rw [(PowerSeries.derivative k).leibniz a b, smul_eq_mul, smul_eq_mul]
  ring

private noncomputable def jetDGen {k : Type*} [Field k] {K L : ℕ}
    (p : Fin (K + 1) → Polynomial k) (q : Fin (L + 1) → Polynomial k) :
    (Fin K ⊕ Fin L) → MvPolynomial (Fin K ⊕ Fin L) (FractionRing (Polynomial k)) :=
  let ιK := algebraMap (Polynomial k) (FractionRing (Polynomial k))
  fun v =>
    match v with
    | Sum.inl i =>
      if h : i.1 + 1 < K then MvPolynomial.X (Sum.inl ⟨i.1 + 1, h⟩)
      else MvPolynomial.C (-(ιK (p (Fin.last K)))⁻¹) *
        ∑ j : Fin K, MvPolynomial.C (ιK (p j.castSucc)) * MvPolynomial.X (Sum.inl j)
    | Sum.inr j =>
      if h : j.1 + 1 < L then MvPolynomial.X (Sum.inr ⟨j.1 + 1, h⟩)
      else MvPolynomial.C (-(ιK (q (Fin.last L)))⁻¹) *
        ∑ j' : Fin L, MvPolynomial.C (ιK (q j'.castSucc)) * MvPolynomial.X (Sum.inr j')

private theorem jetDGen_isHomog {k : Type*} [Field k] {K L : ℕ}
    (p : Fin (K + 1) → Polynomial k) (q : Fin (L + 1) → Polynomial k)
    (v : Fin K ⊕ Fin L) : IsHomog 1 (jetDGen p q v) := by
  cases v with
  | inl i =>
    dsimp [jetDGen]
    split_ifs
    · exact isHomog_X _
    · exact isHomog_C_mul _ (isHomog_sum fun j _ => isHomog_C_mul _ (isHomog_X _))
  | inr j =>
    dsimp [jetDGen]
    split_ifs
    · exact isHomog_X _
    · exact isHomog_C_mul _ (isHomog_sum fun j' _ => isHomog_C_mul _ (isHomog_X _))

private noncomputable def dPolyK (k : Type*) [Field k] :
    FractionRing (Polynomial k) → FractionRing (Polynomial k) :=
  fracDeriv Polynomial.derivative
    (fun _ _ => Polynomial.derivative_add) (fun _ _ => Polynomial.derivative_mul)

private noncomputable def univQuot {V 𝒦 : Type*} [Field 𝒦]
    (D : MvPolynomial V 𝒦 → MvPolynomial V 𝒦) (u₀_idx v₀_idx : V) :
    ℕ → MvPolynomial V 𝒦
  | 0 => MvPolynomial.X u₀_idx
  | r + 1 =>
    MvPolynomial.X v₀_idx * D (univQuot D u₀_idx v₀_idx r) -
      MvPolynomial.C ((r + 1 : ℕ) : 𝒦) * univQuot D u₀_idx v₀_idx r * D (MvPolynomial.X v₀_idx)

private theorem univQuot_isHomog {V 𝒦 : Type*} [DecidableEq V] [Field 𝒦]
    {D : MvPolynomial V 𝒦 → MvPolynomial V 𝒦}
    (hD : ∀ {r : ℕ} {f : MvPolynomial V 𝒦}, IsHomog r f → IsHomog r (D f))
    (u₀_idx v₀_idx : V) :
    ∀ r : ℕ, IsHomog (r + 1) (univQuot D u₀_idx v₀_idx r)
  | 0 => isHomog_X u₀_idx
  | r + 1 => by
    dsimp only [univQuot]
    have ih := univQuot_isHomog hD u₀_idx v₀_idx r
    refine isHomog_sub ?_ ?_
    · rw [Nat.add_comm (r + 1) 1]
      exact isHomog_mul (isHomog_X v₀_idx) (hD ih)
    · exact isHomog_mul (isHomog_C_mul _ ih) (hD (isHomog_X v₀_idx))

private noncomputable def dFracPS (k : Type*) [Field k] :
    FractionRing (PowerSeries k) → FractionRing (PowerSeries k) :=
  fracDeriv (PowerSeries.derivative k)
    (fun a b => map_add (PowerSeries.derivative k) a b) dPS_mul

private theorem eval_univQuot {V 𝒦 R' : Type*} [Field 𝒦] [CommRing R']
    (D : MvPolynomial V 𝒦 → MvPolynomial V 𝒦) (d' : R' → R')
    (hd'_mul : ∀ x y, d' (x * y) = d' x * y + x * d' y)
    (hd'_pow : ∀ x (n : ℕ), d' (x ^ n) = (n : R') * x ^ (n - 1) * d' x)
    (ev : MvPolynomial V 𝒦 →+* R') (hev_D : ∀ f, ev (D f) = d' (ev f))
    (u₀_idx v₀_idx : V) (A B F : R')
    (hu₀ : ev (MvPolynomial.X u₀_idx) = A) (hv₀ : ev (MvPolynomial.X v₀_idx) = B)
    (hBF : B * F = A) :
    ∀ r : ℕ, ev (univQuot D u₀_idx v₀_idx r) = B ^ (r + 1) * d'^[r] F
  | 0 => by
    simp only [univQuot, hu₀, Function.iterate_zero, id_eq, zero_add, pow_one, hBF]
  | r + 1 => by
    have ih := eval_univQuot D d' hd'_mul hd'_pow ev hev_D u₀_idx v₀_idx A B F hu₀ hv₀ hBF r
    dsimp only [univQuot]
    have hC : ev (MvPolynomial.C ((r + 1 : ℕ) : 𝒦)) = ((r + 1 : ℕ) : R') := by
      have h1 : (MvPolynomial.C ((r + 1 : ℕ) : 𝒦) : MvPolynomial V 𝒦) = ((r + 1 : ℕ) : MvPolynomial V 𝒦) :=
        map_natCast (MvPolynomial.C : 𝒦 →+* MvPolynomial V 𝒦) (r + 1)
      rw [h1, map_natCast]
    rw [map_sub, map_mul, map_mul, map_mul, hev_D, hev_D, hv₀, ih, hC,
      hd'_mul, hd'_pow B (r + 1), ← Function.iterate_succ_apply' d' r F]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ B (r + 1), pow_succ B r]
    ring

private theorem aeval_map_eq_sum {σ R S : Type*} [Fintype σ] [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : σ → S) (P : MvPolynomial σ R) (S_supp : Finset (σ →₀ ℕ))
    (hP_sum : P = ∑ α ∈ S_supp, MvPolynomial.monomial α (P.coeff α)) :
    MvPolynomial.aeval f (MvPolynomial.map φ P) =
      ∑ α ∈ S_supp, φ (P.coeff α) * ∏ r : σ, (f r) ^ (α r) := by
  conv_lhs => rw [hP_sum]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply, Finsupp.prod]
  congr 1
  exact Finset.prod_subset (Finset.subset_univ α.support) fun r _ hr => by
    rw [Finsupp.notMem_support_iff] at hr
    simp [hr]

private theorem specialize_ade_quotient {k : Type*} [Field k] {K L : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (p : Fin (K + 1) → Polynomial k) (q : Fin (L + 1) → Polynomial k)
    (hpK : p (Fin.last K) ≠ 0) (hqL : q (Fin.last L) ≠ 0)
    (P : MvPolynomial (Fin (K + L)) (Polynomial k)) (D_P : ℕ)
    (S_supp : Finset (Fin (K + L) →₀ ℕ))
    (hP_sum : P = ∑ α ∈ S_supp, MvPolynomial.monomial α (P.coeff α))
    (hα_le : ∀ α ∈ S_supp, ∑ r : Fin (K + L), (r.1 + 1) * α r ≤ (K + L) * D_P)
    (hH_cleared :
      ∑ α ∈ S_supp,
        MvPolynomial.C (algebraMap (Polynomial k) (FractionRing (Polynomial k)) (P.coeff α)) *
          (MvPolynomial.X (Sum.inr ⟨0, hL⟩ : Fin K ⊕ Fin L)) ^
            ((K + L) * D_P - ∑ r : Fin (K + L), (r.1 + 1) * α r) *
          ∏ r : Fin (K + L),
            (univQuot (univD (dPolyK k) (jetDGen p q)) (Sum.inl ⟨0, hK⟩) (Sum.inr ⟨0, hL⟩) r.1) ^
              (α r) = 0)
    (A B : PowerSeries k) (hA : SatisfiesLinearODE p A) (hB : SatisfiesLinearODE q B)
    (hB0 : PowerSeries.constantCoeff B ≠ 0) :
    SatisfiesADE P (quotientSeries A B) := by
  have hdK_add : ∀ a b, dPolyK k (a + b) = dPolyK k a + dPolyK k b := fracDeriv_add _ _ _
  have hdK_mul : ∀ a b, dPolyK k (a * b) = dPolyK k a * b + a * dPolyK k b := fracDeriv_mul _ _ _
  let ιF := algebraMap (PowerSeries k) (FractionRing (PowerSeries k))
  have hιF_inj : Function.Injective ιF := IsFractionRing.injective (PowerSeries k) _
  have hι_inj : Function.Injective (ιF.comp Polynomial.coeToPowerSeries.ringHom) :=
    hιF_inj.comp coeToPowerSeries_injective
  let ι : FractionRing (Polynomial k) →+* FractionRing (PowerSeries k) :=
    IsFractionRing.lift (g := ιF.comp Polynomial.coeToPowerSeries.ringHom) hι_inj
  have hι_alg_hom : ∀ f : Polynomial k,
      ι (algebraMap (Polynomial k) (FractionRing (Polynomial k)) f) =
        ιF (Polynomial.coeToPowerSeries.ringHom f) := fun f =>
    IsFractionRing.lift_algebraMap (g := ιF.comp Polynomial.coeToPowerSeries.ringHom) hι_inj f
  have hι_alg : ∀ f : Polynomial k,
      ι (algebraMap (Polynomial k) (FractionRing (Polynomial k)) f) =
        ιF (f : PowerSeries k) := fun f => by
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using hι_alg_hom f
  have hdF_add : ∀ x y, dFracPS k (x + y) = dFracPS k x + dFracPS k y := fracDeriv_add _ _ _
  have hdF_mul : ∀ x y, dFracPS k (x * y) = dFracPS k x * y + x * dFracPS k y := fracDeriv_mul _ _ _
  have hdF_pow : ∀ x (n : ℕ), dFracPS k (x ^ n) =
      (n : FractionRing (PowerSeries k)) * x ^ (n - 1) * dFracPS k x := fracDeriv_pow _ _ _
  have hdF_alg : ∀ s : PowerSeries k, dFracPS k (ιF s) = ιF (PowerSeries.derivative k s) :=
    fracDeriv_algebraMap _ _ _
  have hdF_iter : ∀ (n : ℕ) (s : PowerSeries k),
      (dFracPS k)^[n] (ιF s) = ιF ((PowerSeries.derivative k)^[n] s) := by
    intro n s
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hdF_alg]
  have hdPS_coe : ∀ r : Polynomial k,
      PowerSeries.derivative k (Polynomial.coeToPowerSeries.ringHom r) =
        Polynomial.coeToPowerSeries.ringHom (Polynomial.derivative r) := fun r => by
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply]
    exact PowerSeries.derivative_coe r
  have hdF_ι : ∀ c : FractionRing (Polynomial k), dFracPS k (ι c) = ι (dPolyK k c) := by
    intro c
    refine Localization.induction_on
      (p := fun x => dFracPS k (ι x) = ι (dPolyK k x)) c ?_
    rintro ⟨a, b⟩
    have hbS : Polynomial.coeToPowerSeries.ringHom b.1 ∈ nonZeroDivisors (PowerSeries k) :=
      mem_nonZeroDivisors_of_ne_zero fun h =>
        nonZeroDivisors.ne_zero b.2 (coeToPowerSeries_injective (h.trans (map_zero _).symm))
    have hmk : ι (Localization.mk a b) =
        Localization.mk (Polynomial.coeToPowerSeries.ringHom a)
          ⟨Polynomial.coeToPowerSeries.ringHom b.1, hbS⟩ := by
      rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, map_div₀, hι_alg_hom, hι_alg_hom,
        Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
    rw [hmk, dFracPS, fracDeriv_mk, dPolyK, fracDeriv_mk]
    simp only [map_div₀, map_sub, map_mul, map_pow, hι_alg_hom, hdPS_coe]
    rfl
  have hB_unit : IsUnit B :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hB0)
  have hB_ne : B ≠ 0 := hB_unit.ne_zero
  have hBF : B * quotientSeries A B = A := by
    dsimp [quotientSeries]
    rw [mul_left_comm, Ring.mul_inverse_cancel B hB_unit, mul_one]
  let val : (Fin K ⊕ Fin L) → FractionRing (PowerSeries k) := fun v =>
    match v with
    | Sum.inl i => ιF ((PowerSeries.derivative k)^[i.1] A)
    | Sum.inr j => ιF ((PowerSeries.derivative k)^[j.1] B)
  let ev : MvPolynomial (Fin K ⊕ Fin L) (FractionRing (Polynomial k)) →+*
      FractionRing (PowerSeries k) := MvPolynomial.eval₂Hom ι val
  have hev_gen : ∀ v : Fin K ⊕ Fin L, dFracPS k (val v) = ev (jetDGen p q v) := by
    rintro (i | j)
    · dsimp [val, jetDGen]
      rw [hdF_alg]
      split_ifs with hi
      · simp only [ev, MvPolynomial.eval₂Hom_X', val]
        rw [Function.iterate_succ_apply']
      · have hiK : i.1 + 1 = K := by omega
        rw [← Function.iterate_succ_apply' (PowerSeries.derivative k) i.1 A, Nat.succ_eq_add_one, hiK]
        have hode : ∑ j : Fin K, ιF (p j.castSucc : PowerSeries k) *
              ιF ((PowerSeries.derivative k)^[j.1] A) +
            ιF (p (Fin.last K) : PowerSeries k) *
              ιF ((PowerSeries.derivative k)^[K] A) = 0 := by
          have h0 := congrArg ιF hA
          rw [map_zero, map_sum, Fin.sum_univ_castSucc] at h0
          simpa only [map_mul, Fin.val_last, Fin.val_castSucc] using h0
        have hpK_ne : ιF (p (Fin.last K) : PowerSeries k) ≠ 0 :=
          (map_ne_zero_iff (ιF.comp Polynomial.coeToPowerSeries.ringHom) hι_inj).mpr hpK
        simp only [ev, map_mul, map_sum, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          map_neg, map_inv₀, hι_alg, val]
        apply mul_left_cancel₀ hpK_ne
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hpK_ne, neg_one_mul]
        linear_combination hode
    · dsimp [val, jetDGen]
      rw [hdF_alg]
      split_ifs with hj
      · simp only [ev, MvPolynomial.eval₂Hom_X', val]
        rw [Function.iterate_succ_apply']
      · have hjL : j.1 + 1 = L := by omega
        rw [← Function.iterate_succ_apply' (PowerSeries.derivative k) j.1 B, Nat.succ_eq_add_one, hjL]
        have hode : ∑ j' : Fin L, ιF (q j'.castSucc : PowerSeries k) *
              ιF ((PowerSeries.derivative k)^[j'.1] B) +
            ιF (q (Fin.last L) : PowerSeries k) *
              ιF ((PowerSeries.derivative k)^[L] B) = 0 := by
          have h0 := congrArg ιF hB
          rw [map_zero, map_sum, Fin.sum_univ_castSucc] at h0
          simpa only [map_mul, Fin.val_last, Fin.val_castSucc] using h0
        have hqL_ne : ιF (q (Fin.last L) : PowerSeries k) ≠ 0 :=
          (map_ne_zero_iff (ιF.comp Polynomial.coeToPowerSeries.ringHom) hι_inj).mpr hqL
        simp only [ev, map_mul, map_sum, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          map_neg, map_inv₀, hι_alg, val]
        apply mul_left_cancel₀ hqL_ne
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hqL_ne, neg_one_mul]
        linear_combination hode
  have hev_D : ∀ f, ev (univD (dPolyK k) (jetDGen p q) f) = dFracPS k (ev f) :=
    eval₂_univD hdK_add hdK_mul hdF_add hdF_mul (jetDGen p q) ι val hdF_ι hev_gen
  have hev_u₀ : ev (MvPolynomial.X (Sum.inl ⟨0, hK⟩)) = ιF A := by simp [ev, val]
  have hev_v₀ : ev (MvPolynomial.X (Sum.inr ⟨0, hL⟩)) = ιF B := by simp [ev, val]
  have hev_g : ∀ r : ℕ,
      ev (univQuot (univD (dPolyK k) (jetDGen p q)) (Sum.inl ⟨0, hK⟩) (Sum.inr ⟨0, hL⟩) r) =
        (ιF B) ^ (r + 1) * ιF ((PowerSeries.derivative k)^[r] (quotientSeries A B)) := fun r => by
    rw [eval_univQuot _ (dFracPS k) hdF_mul hdF_pow ev hev_D _ _ (ιF A) (ιF B)
      (ιF (quotientSeries A B)) hev_u₀ hev_v₀ (by rw [← map_mul, hBF]) r, hdF_iter]
  have hev_zero : (ιF B) ^ ((K + L) * D_P) *
      ιF (MvPolynomial.aeval (fun r : Fin (K + L) =>
        (PowerSeries.derivative k)^[r.1] (quotientSeries A B))
        (MvPolynomial.map Polynomial.coeToPowerSeries.ringHom P)) = 0 := by
    have h0 := congrArg ev hH_cleared
    rw [map_zero, map_sum] at h0
    rw [← h0, aeval_map_eq_sum _ _ P S_supp hP_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α hα
    simp only [map_mul, map_pow, map_prod, hev_v₀, hev_g]
    have hC_ev : ev (MvPolynomial.C (algebraMap (Polynomial k) (FractionRing (Polynomial k)) (P.coeff α))) =
        ιF (Polynomial.coeToPowerSeries.ringHom (P.coeff α)) := by
      simp only [ev, MvPolynomial.eval₂Hom_C]
      exact hι_alg_hom (P.coeff α)
    rw [hC_ev]
    have hprod_split : (∏ r : Fin (K + L),
          ((ιF B) ^ (r.1 + 1) * ιF ((PowerSeries.derivative k)^[r.1] (quotientSeries A B))) ^ (α r)) =
        (ιF B) ^ (∑ r : Fin (K + L), (r.1 + 1) * α r) *
          ∏ r : Fin (K + L), (ιF ((PowerSeries.derivative k)^[r.1] (quotientSeries A B))) ^ (α r) := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [hprod_split]
    have hpow_comb : (ιF B) ^ ((K + L) * D_P - ∑ r : Fin (K + L), (r.1 + 1) * α r) *
        (ιF B) ^ (∑ r : Fin (K + L), (r.1 + 1) * α r) = (ιF B) ^ ((K + L) * D_P) := by
      rw [← pow_add, Nat.sub_add_cancel (hα_le α hα)]
    calc (ιF B) ^ ((K + L) * D_P) *
            (ιF (Polynomial.coeToPowerSeries.ringHom (P.coeff α)) *
              ∏ r : Fin (K + L), ιF ((PowerSeries.derivative k)^[r.1] (quotientSeries A B)) ^ α r)
        = ιF (Polynomial.coeToPowerSeries.ringHom (P.coeff α)) *
            ((ιF B) ^ ((K + L) * D_P - ∑ r : Fin (K + L), (r.1 + 1) * α r) *
              (ιF B) ^ (∑ r : Fin (K + L), (r.1 + 1) * α r)) *
            ∏ r : Fin (K + L), ιF ((PowerSeries.derivative k)^[r.1] (quotientSeries A B)) ^ α r := by
          rw [hpow_comb]; ring
      _ = ιF (Polynomial.coeToPowerSeries.ringHom (P.coeff α)) *
            (ιF B) ^ ((K + L) * D_P - ∑ r : Fin (K + L), (r.1 + 1) * α r) *
            ((ιF B) ^ (∑ r : Fin (K + L), (r.1 + 1) * α r) *
              ∏ r : Fin (K + L), ιF ((PowerSeries.derivative k)^[r.1] (quotientSeries A B)) ^ α r) := by
          ring
  have hBpow_ne : (ιF B) ^ ((K + L) * D_P) ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff ιF hιF_inj).mpr hB_ne)
  have hιF_zero := (mul_eq_zero.mp hev_zero).resolve_left hBpow_ne
  exact (map_eq_zero_iff ιF hιF_inj).mp hιF_zero

private theorem exists_universal_ade_quotient (k : Type*) [Field k] (K L : ℕ)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (p : Fin (K + 1) → Polynomial k) (q : Fin (L + 1) → Polynomial k)
    (hpK : p (Fin.last K) ≠ 0) (hqL : q (Fin.last L) ≠ 0) :
    ∃ P : MvPolynomial (Fin (K + L)) (Polynomial k),
      P ≠ 0 ∧
      ∀ (A B : PowerSeries k),
        SatisfiesLinearODE p A →
        SatisfiesLinearODE q B →
        PowerSeries.constantCoeff B ≠ 0 →
        SatisfiesADE P (quotientSeries A B) := by
  have hM2 : 2 ≤ K + L := by omega
  have hcardV : Fintype.card (Fin K ⊕ Fin L) = K + L := by simp
  let D := univD (dPolyK k) (jetDGen p q)
  have hD_homog : ∀ {r : ℕ} {f : MvPolynomial (Fin K ⊕ Fin L) (FractionRing (Polynomial k))},
      IsHomog r f → IsHomog r (D f) := fun hf => univD_isHomog (jetDGen_isHomog p q) hf
  obtain ⟨P, D_P, S_supp, hP_ne, hP_sum, hα_le, hH_cleared⟩ :=
    exists_cleared_homog_relation hM2 hcardV (Sum.inr ⟨0, hL⟩)
      (univQuot D (Sum.inl ⟨0, hK⟩) (Sum.inr ⟨0, hL⟩))
      (univQuot_isHomog hD_homog (Sum.inl ⟨0, hK⟩) (Sum.inr ⟨0, hL⟩))
  exact ⟨P, hP_ne, fun A B hA hB hB0 =>
    specialize_ade_quotient hK hL p q hpK hqL P D_P S_supp hP_sum hα_le hH_cleared A B hA hB hB0⟩

private theorem quotient_ode_one_one (k : Type*) [Field k]
    (p q : Fin 2 → Polynomial k) (A B : PowerSeries k)
    (hA : SatisfiesLinearODE p A) (hB : SatisfiesLinearODE q B)
    (hB0 : PowerSeries.constantCoeff B ≠ 0) :
    ((p 1 * q 1 : Polynomial k) : PowerSeries k) *
        PowerSeries.derivative k (quotientSeries A B) +
      ((p 0 * q 1 - p 1 * q 0 : Polynomial k) : PowerSeries k) *
        quotientSeries A B = 0 := by
  have hB_unit : IsUnit B :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hB0)
  have hB_ne : B ≠ 0 := hB_unit.ne_zero
  let F := quotientSeries A B
  have hBF : B * F = A := by
    dsimp [F, quotientSeries]
    rw [mul_left_comm, Ring.mul_inverse_cancel B hB_unit, mul_one]
  have hA' : PowerSeries.derivative k A =
      PowerSeries.derivative k B * F + B * PowerSeries.derivative k F := by
    rw [← hBF, (PowerSeries.derivative k).leibniz B F]
    ring
  have hA_eq : (p 0 : PowerSeries k) * A + (p 1 : PowerSeries k) * PowerSeries.derivative k A = 0 := by
    simpa [SatisfiesLinearODE, Fin.sum_univ_two] using hA
  have hB_eq : (q 0 : PowerSeries k) * B + (q 1 : PowerSeries k) * PowerSeries.derivative k B = 0 := by
    simpa [SatisfiesLinearODE, Fin.sum_univ_two] using hB
  have hmul : B * (((p 1 * q 1 : Polynomial k) : PowerSeries k) * PowerSeries.derivative k F +
      ((p 0 * q 1 - p 1 * q 0 : Polynomial k) : PowerSeries k) * F) = 0 := by
    simp only [Polynomial.coe_mul, Polynomial.coe_sub]
    linear_combination (q 1 : PowerSeries k) * hA_eq - (p 1 : PowerSeries k) * F * hB_eq -
      (p 1 : PowerSeries k) * (q 1 : PowerSeries k) * hA' +
      (p 0 : PowerSeries k) * (q 1 : PowerSeries k) * hBF
  exact (mul_eq_zero.mp hmul).resolve_left hB_ne

end OMA.S_mo_212117

theorem OMA.solution : type_of% @OMA.S_mo_212117.main :=
  ⟨OMA.S_mo_212117.exists_universal_ade_quotient, OMA.S_mo_212117.quotient_ode_one_one⟩
