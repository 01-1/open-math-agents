import OMAStatements.S_mo_354588

open OMA.S_mo_354588 Polynomial

private noncomputable def ev02 : ℤ[X] →+* ZMod 2 :=
  (Int.castRingHom (ZMod 2)).comp (Polynomial.evalRingHom 0)

private noncomputable def mod2Poly : ℤ[X] →+* (ZMod 2)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

private noncomputable def MA : Ideal ℤ[X] :=
  RingHom.ker ev02

private noncomputable def PB : Ideal ℤ[X] :=
  RingHom.ker mod2Poly

private instance : MA.IsPrime :=
  RingHom.ker_isPrime ev02

private instance : PB.IsPrime :=
  RingHom.ker_isPrime mod2Poly

private noncomputable def phi : ℤ[X] →+* ℤ[X] :=
  Polynomial.eval₂RingHom Polynomial.C (2 * Polynomial.X)

private lemma phi_coeff (p : ℤ[X]) (n : ℕ) : (phi p).coeff n = 2 ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' generalizing n with
  | add p q hp hq =>
      simp only [map_add, coeff_add, hp, hq]
      ring
  | monomial k a =>
      simp only [phi, coe_eval₂RingHom, eval₂_monomial, eq_intCast]
      rw [mul_pow, show (↑a : ℤ[X]) * (2 ^ k * X ^ k) = C (a * 2 ^ k) * X ^ k by
        simp [mul_assoc], coeff_C_mul_X_pow, coeff_monomial]
      by_cases hkn : k = n
      · subst hkn; simp [mul_comm]
      · simp [hkn, Ne.symm hkn]

private lemma phi_injective : Function.Injective phi := by
  intro p q hpq
  ext n
  have h : (phi p).coeff n = (phi q).coeff n := congrArg (fun r => r.coeff n) hpq
  rw [phi_coeff, phi_coeff] at h
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)) h

private lemma ev02_apply (p : ℤ[X]) : ev02 p = (p.coeff 0 : ZMod 2) := by
  simp only [ev02, RingHom.comp_apply, coe_evalRingHom, coeff_zero_eq_eval_zero]
  rfl

private lemma MA_eq_comap : MA = PB.comap phi := by
  ext p
  simp only [MA, PB, Ideal.mem_comap, RingHom.mem_ker, ev02_apply, mod2Poly, coe_mapRingHom]
  rw [Polynomial.ext_iff]
  constructor
  · intro hp n
    rw [coeff_map, phi_coeff, coeff_zero]
    rcases n with _ | n
    · simpa using hp
    · rw [pow_succ', map_mul, map_mul, show Int.castRingHom (ZMod 2) 2 = 0 by decide]
      simp
  · intro hp
    have h0 := hp 0
    simpa [phi_coeff] using h0

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma counterexample_aux
    (A B : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [IsLocalRing B] [IsIntegrallyClosed B]
    [Algebra ℤ[X] A] [IsLocalization.AtPrime A MA]
    [Algebra ℤ[X] B] [IsLocalization.AtPrime B PB]
    (f : A →+* B) [IsLocalHom f] (hf : Function.Injective f)
    (hf_map : ∀ p : ℤ[X], f (algebraMap ℤ[X] A p) = algebraMap ℤ[X] B (phi p))
    (hdeg : degree (IsLocalRing.ResidueField.map f) ≤ degree (onFrac f hf)) : False := by
  -- Step 1: degree (onFrac f hf) ≤ 1 by surjectivity of onFrac f hf
  let g := onFrac f hf
  have hg_alg : ∀ p : ℤ[X],
      g (algebraMap A (FractionRing A) (algebraMap ℤ[X] A p)) =
        algebraMap B (FractionRing B) (algebraMap ℤ[X] B (phi p)) := by
    intro p
    simp only [g, onFrac, IsFractionRing.lift_algebraMap, RingHom.comp_apply, hf_map]
  have hg_surj : Function.Surjective g := by
    let R := g.range
    have hphi_mem : ∀ p : ℤ[X], algebraMap B (FractionRing B) (algebraMap ℤ[X] B (phi p)) ∈ R := by
      intro p
      exact ⟨_, hg_alg p⟩
    have h2 : algebraMap B (FractionRing B) (algebraMap ℤ[X] B 2) ≠ 0 := by
      intro h0
      have h1 := IsFractionRing.injective B (FractionRing B) (h0.trans (map_zero _).symm)
      have h2 := (IsLocalization.to_map_eq_zero_iff B PB.primeCompl_le_nonZeroDivisors).mp h1
      norm_num at h2
    have hX_mem : algebraMap B (FractionRing B) (algebraMap ℤ[X] B X) ∈ R := by
      have h2X : phi X = 2 * X := by simp [phi]
      have h2X_mem : algebraMap B (FractionRing B) (algebraMap ℤ[X] B (2 * X)) ∈ R :=
        h2X ▸ hphi_mem X
      have h2_mem : algebraMap B (FractionRing B) (algebraMap ℤ[X] B 2) ∈ R := by
        simpa [phi] using hphi_mem 2
      rcases h2X_mem with ⟨u, hu⟩
      rcases h2_mem with ⟨v, hv⟩
      refine ⟨u / v, ?_⟩
      rw [map_div₀, hu, hv, map_mul, map_mul, mul_div_cancel_left₀ _ h2]
    have hpoly_mem : ∀ p : ℤ[X], algebraMap B (FractionRing B) (algebraMap ℤ[X] B p) ∈ R := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          simp only [map_add]
          exact R.add_mem hp hq
      | monomial k a =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
          refine R.mul_mem ?_ (R.pow_mem hX_mem k)
          have hC : phi (C a) = C a := by simp [phi]
          rw [← hC]
          exact hphi_mem (C a)
    have hB_mem : ∀ b : B, algebraMap B (FractionRing B) b ∈ R := by
      intro b
      rcases IsLocalization.exists_mk'_eq PB.primeCompl b with ⟨q, s, rfl⟩
      have hs : algebraMap B (FractionRing B) (algebraMap ℤ[X] B s) ≠ 0 := by
        intro h0
        have h1 := IsFractionRing.injective B (FractionRing B) (h0.trans (map_zero _).symm)
        have h2 := (IsLocalization.to_map_eq_zero_iff B PB.primeCompl_le_nonZeroDivisors).mp h1
        exact s.2 (h2.symm ▸ PB.zero_mem)
      have hbs : algebraMap B (FractionRing B) (IsLocalization.mk' B q s) *
          algebraMap B (FractionRing B) (algebraMap ℤ[X] B s) =
          algebraMap B (FractionRing B) (algebraMap ℤ[X] B q) := by
        rw [← map_mul, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
          IsLocalization.mk'_mul_cancel_left]
      have heq : algebraMap B (FractionRing B) (IsLocalization.mk' B q s) =
          algebraMap B (FractionRing B) (algebraMap ℤ[X] B q) /
            algebraMap B (FractionRing B) (algebraMap ℤ[X] B s) :=
        eq_div_of_mul_eq hs hbs
      rw [heq]
      rcases hpoly_mem q with ⟨uq, huq⟩
      rcases hpoly_mem s with ⟨us, hus⟩
      exact ⟨uq / us, by rw [map_div₀, huq, hus]⟩
    intro v
    obtain ⟨b₁, b₂, -, rfl⟩ := IsFractionRing.div_surjective (A := B) v
    rcases hB_mem b₁ with ⟨u₁, hu₁⟩
    rcases hB_mem b₂ with ⟨u₂, hu₂⟩
    exact ⟨u₁ / u₂, by rw [map_div₀, hu₁, hu₂]⟩
  have hfrac_le : degree (onFrac f hf) ≤ 1 := by
    let _ := (onFrac f hf).toAlgebra
    refine rank_le_one_iff.mpr ⟨1, fun v => ?_⟩
    obtain ⟨r, hr⟩ := hg_surj v
    refine ⟨r, ?_⟩
    change g r * 1 = v
    rw [hr, mul_one]
  have hres_le : degree (IsLocalRing.ResidueField.map f) ≤ 1 := hdeg.trans hfrac_le
  -- Step 2: every element of ResidueField A is 0 or 1
  have hA_cases : ∀ r : IsLocalRing.ResidueField A, r = 0 ∨ r = 1 := by
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    rcases IsLocalization.exists_mk'_eq MA.primeCompl a with ⟨p, s, rfl⟩
    have hs1 : ev02 s.1 = 1 := by
      rcases zmod2_cases (ev02 s.1) with h0 | h1
      · exact absurd h0 s.2
      · exact h1
    rcases zmod2_cases (ev02 p) with hp0 | hp1
    · left
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.mk'_mem_maximal_iff A MA]
      exact hp0
    · right
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue A), ← map_sub,
        IsLocalRing.residue_eq_zero_iff]
      have hsub : IsLocalization.mk' A p s - 1 = IsLocalization.mk' A (p - s.1) s := by
        rw [← IsLocalization.mk'_self A s.2, ← IsLocalization.mk'_sub]
        exact IsLocalization.eq.mpr ⟨1, by simp; ring⟩
      rw [hsub, IsLocalization.AtPrime.mk'_mem_maximal_iff A MA]
      change ev02 (p - s.1) = 0
      rw [map_sub, hp1, hs1, sub_self]
  -- Step 3: derive contradiction in ResidueField B
  let _ := (IsLocalRing.ResidueField.map f).toAlgebra
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hres_le
  obtain ⟨r₁, hr₁⟩ := hv₀ 1
  have hv₀_eq : v₀ = 1 := by
    rcases hA_cases r₁ with rfl | rfl
    · simp at hr₁
    · simpa using hr₁
  let xB : IsLocalRing.ResidueField B := IsLocalRing.residue B (algebraMap ℤ[X] B X)
  obtain ⟨r₂, hr₂⟩ := hv₀ xB
  rw [hv₀_eq] at hr₂
  rcases hA_cases r₂ with rfl | rfl
  · simp only [zero_smul] at hr₂
    have hx0 : xB = 0 := hr₂.symm
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff B PB] at hx0
    have hm : mod2Poly X = 0 := hx0
    simp only [mod2Poly, coe_mapRingHom, Polynomial.map_X] at hm
    exact X_ne_zero hm
  · simp only [one_smul] at hr₂
    have hx1 : xB - 1 = 0 := by rw [← hr₂, sub_self]
    have hx1' : IsLocalRing.residue B (algebraMap ℤ[X] B (X - 1)) = 0 := by
      simpa [xB] using hx1
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff B PB] at hx1'
    have hm : mod2Poly (X - 1) = 0 := hx1'
    simp only [mod2Poly, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      sub_eq_zero] at hm
    have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) hm
    simp [Polynomial.coeff_one] at hcoeff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354588.main) := by
  intro hmain
  let A := Localization.AtPrime MA
  let B := Localization.AtPrime PB
  have : IsDomain A := IsLocalization.isDomain_of_local_atPrime (inferInstance : MA.IsPrime)
  have : IsDomain B := IsLocalization.isDomain_of_local_atPrime (inferInstance : PB.IsPrime)
  have : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization A MA.primeCompl MA.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_isLocalization B PB.primeCompl PB.primeCompl_le_nonZeroDivisors
  let f : A →+* B := Localization.localRingHom MA PB phi MA_eq_comap
  have hf : Function.Injective f := by
    intro x y hxy
    rcases IsLocalization.exists_mk'_eq MA.primeCompl x with ⟨r₁, s₁, rfl⟩
    rcases IsLocalization.exists_mk'_eq MA.primeCompl y with ⟨r₂, s₂, rfl⟩
    change Localization.localRingHom MA PB phi MA_eq_comap (IsLocalization.mk' A r₁ s₁) =
      Localization.localRingHom MA PB phi MA_eq_comap (IsLocalization.mk' A r₂ s₂) at hxy
    rw [Localization.localRingHom_mk', Localization.localRingHom_mk'] at hxy
    obtain ⟨t, ht⟩ := IsLocalization.eq.mp hxy
    dsimp only at ht
    have ht0 : (t : ℤ[X]) ≠ 0 := nonZeroDivisors.ne_zero (PB.primeCompl_le_nonZeroDivisors t.2)
    have ht' := mul_left_cancel₀ ht0 ht
    rw [← map_mul, ← map_mul] at ht'
    have hmul : (s₂ : ℤ[X]) * r₁ = (s₁ : ℤ[X]) * r₂ := phi_injective ht'
    exact IsLocalization.eq.mpr ⟨1, by simp [hmul]⟩
  exact counterexample_aux A B f hf (Localization.localRingHom_to_map MA PB phi MA_eq_comap)
    (hmain A B f hf)
