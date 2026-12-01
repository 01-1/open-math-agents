import OMAStatements.S_oeis_a327297

open OMA.S_oeis_a327297

namespace A327297Proof

open Classical
open scoped Function

private lemma fundamental_cases' {D : ℕ} (hD : IsFundamentalDiscriminant D) :
    (D % 4 = 1 ∧ Squarefree D ∧ 1 < D) ∨
    (4 ∣ D ∧ (D / 4) % 4 = 3 ∧ Squarefree (D / 4)) ∨
    (8 ∣ D ∧ (D / 8) % 2 = 1 ∧ Squarefree (D / 8)) := by
  rcases hD with ⟨h1, ⟨hmod, hsq⟩ | ⟨h4, h2 | h3, hsq⟩⟩
  · exact Or.inl ⟨hmod, hsq, h1⟩
  · have h2dvd : 2 ∣ D / 4 := by omega
    have h8 : 8 ∣ D := by
      obtain ⟨k, rfl⟩ := h4
      obtain ⟨m, hm⟩ := h2dvd
      simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 4)] at hm
      exact ⟨m, by omega⟩
    have hdiv : D / 4 = 2 * (D / 8) := by omega
    have hsq8 : Squarefree (D / 8) := fun x hx => hsq x (hx.trans ⟨2, by rw [mul_comm, ← hdiv]⟩)
    have hodd : (D / 8) % 2 = 1 := by omega
    exact Or.inr (Or.inr ⟨h8, hodd, hsq8⟩)
  · exact Or.inr (Or.inl ⟨h4, h3, hsq⟩)

private lemma b_sq_add_four_a {D : ℕ} (hD : IsFundamentalDiscriminant D) :
    ((D : ℤ) % 4) ^ 2 + 4 * ((D : ℤ) / 4) = (D : ℤ) := by
  rcases fundamental_cases' hD with ⟨h1, _, _⟩ | ⟨h4, _, _⟩ | ⟨h8, _, _⟩
  · have hb : (D : ℤ) % 4 = 1 := by omega
    rw [hb]; omega
  · have hb : (D : ℤ) % 4 = 0 := by omega
    rw [hb]; omega
  · have hb : (D : ℤ) % 4 = 0 := by omega
    rw [hb]; omega

private def toQuadField (D : ℕ) (z : QuadraticAlgebra ℤ ((D : ℤ) / 4) ((D : ℤ) % 4)) :
    QuadraticAlgebra ℚ (D : ℚ) 0 :=
  ⟨(z.re : ℚ) + (((D : ℤ) % 4 : ℤ) : ℚ) / 2 * (z.im : ℚ), (z.im : ℚ) / 2⟩

private lemma toQuadField_isHom {D : ℕ} (hD : IsFundamentalDiscriminant D) :
    ∃ f : QuadraticAlgebra ℤ ((D : ℤ) / 4) ((D : ℤ) % 4) →+* QuadraticAlgebra ℚ (D : ℚ) 0,
      ∀ z, f z = toQuadField D z := by
  have hb : ((((D : ℤ) % 4 : ℤ) : ℚ) ^ 2 + 4 * (((D : ℤ) / 4 : ℤ) : ℚ)) = (D : ℚ) := by
    exact_mod_cast b_sq_add_four_a hD
  refine ⟨{
    toFun := toQuadField D
    map_one' := by
      ext <;> simp [toQuadField, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    map_mul' := fun x y => by
      ext
      · simp only [toQuadField, QuadraticAlgebra.re_mul, Int.cast_add, Int.cast_mul,
          QuadraticAlgebra.im_mul]
        rw [← hb]; ring
      · simp only [toQuadField, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul, Int.cast_add,
          Int.cast_mul]
        ring
    map_zero' := by ext <;> simp [toQuadField]
    map_add' := fun x y => by ext <;> simp [toQuadField] <;> ring
  }, fun _ => rfl⟩

private lemma minpoly_natDegree_eq_two_of_im_ne_zero {D : ℕ}
    [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    {z : QuadraticAlgebra ℚ (D : ℚ) 0} (hz : IsIntegral ℚ z) (him : z.im ≠ 0) :
    minpoly ℚ z =
      Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X +
        Polynomial.C (z.re ^ 2 - (D : ℚ) * z.im ^ 2) := by
  set p : Polynomial ℚ :=
    Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X +
      Polynomial.C (z.re ^ 2 - (D : ℚ) * z.im ^ 2)
  have hp_monic : p.Monic := by
    dsimp [p]
    have hdeg1 : (Polynomial.C (2 * z.re) * Polynomial.X -
        Polynomial.C (z.re ^ 2 - (D : ℚ) * z.im ^ 2)).degree <
        (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
      compute_degree!
    rw [sub_add]
    exact (Polynomial.monic_X_pow 2).sub_of_left hdeg1
  have hp_eval : Polynomial.aeval z p = 0 := by
    dsimp [p]
    have h0 := QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero z
    simpa [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def, Algebra.smul_def,
      QuadraticAlgebra.algebraMap_eq, pow_two, mul_assoc] using h0
  have hdeg_p : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hdvd : minpoly ℚ z ∣ p := minpoly.dvd ℚ z hp_eval
  have hle : (minpoly ℚ z).natDegree ≤ 2 :=
    hdeg_p ▸ Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero
  have hpos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hz
  have hne1 : (minpoly ℚ z).natDegree ≠ 1 := by
    intro h1
    have heq := Polynomial.eq_X_add_C_of_degree_eq_one
      ((Polynomial.degree_eq_iff_natDegree_eq (minpoly.ne_zero hz)).mpr h1)
    have hlc : (minpoly ℚ z).leadingCoeff = 1 := minpoly.monic hz
    have hroot : Polynomial.aeval z (minpoly ℚ z) = 0 := minpoly.aeval ℚ z
    rw [heq, hlc, Polynomial.C_1, one_mul, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C] at hroot
    have him0 : z.im = 0 := by
      have := congr_arg QuadraticAlgebra.im hroot
      simp at this
      exact this
    exact him him0
  have hdeg_min : (minpoly ℚ z).natDegree = 2 := by omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hz) hp_monic hdvd
    (by omega)).symm

private lemma int_dvd_of_rat_sq_mul {D : ℕ} (hsq : Squarefree D) {q : ℚ} {m : ℤ}
    (hq : (D : ℚ) * q ^ 2 = (m : ℚ)) : ∃ k : ℤ, q = (k : ℚ) := by
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq_eq, div_pow] at hq
  have hd0 : (q.den : ℚ) ≠ 0 := by positivity
  have hmul : (D : ℤ) * q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by
    have hq' : ((D : ℤ) * q.num ^ 2 : ℚ) = (m * (q.den : ℤ) ^ 2 : ℚ) := by
      field_simp [hd0] at hq
      push_cast at hq ⊢
      linarith
    exact_mod_cast hq'
  have hdvd : (q.den : ℤ) ^ 2 ∣ (D : ℤ) * q.num ^ 2 := ⟨m, by linarith⟩
  have hcop : IsCoprime (q.num ^ 2) ((q.den : ℤ) ^ 2) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)).pow_left.pow_right
  have hdvdD : (q.den : ℤ) ^ 2 ∣ (D : ℤ) := hcop.symm.dvd_of_dvd_mul_right hdvd
  have hdvdNat : q.den ^ 2 ∣ D := by exact_mod_cast hdvdD
  have hden1 : q.den = 1 := by
    by_contra hne
    have hunit : IsUnit q.den := hsq q.den (by simpa [sq] using hdvdNat)
    exact hne (Nat.isUnit_iff.mp hunit)
  refine ⟨q.num, ?_⟩
  rw [hq_eq, hden1]
  simp

private lemma ringOfIntegers_pid_to_quadAlg {D : ℕ} (hD : IsFundamentalDiscriminant D)
    [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]
    (hPID : letI : NumberField (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨⟩
      IsPrincipalIdealRing (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    IsPrincipalIdealRing (QuadraticAlgebra ℤ ((D : ℤ) / 4) ((D : ℤ) % 4)) := by
  have : NumberField (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨⟩
  obtain ⟨f, hf⟩ := toQuadField_isHom hD
  have hf_int : ∀ z, IsIntegral ℤ (f z) := by
    intro z
    have hz_eq : z ^ 2 - (QuadraticAlgebra.trace z : ℤ) • z +
        algebraMap ℤ _ (QuadraticAlgebra.norm z) = 0 :=
      QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero z
    let p : Polynomial ℤ := Polynomial.X ^ 2 -
      Polynomial.C (QuadraticAlgebra.trace z) * Polynomial.X +
      Polynomial.C (QuadraticAlgebra.norm z)
    refine ⟨p, ?_, ?_⟩
    · dsimp [p]
      have hdeg1 : (Polynomial.C (QuadraticAlgebra.trace z) * Polynomial.X -
          Polynomial.C (QuadraticAlgebra.norm z)).degree <
          (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
        compute_degree!
      rw [sub_add]
      exact (Polynomial.monic_X_pow 2).sub_of_left hdeg1
    · dsimp [p]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hz_eq' := congr_arg f hz_eq
      simp only [map_add, map_sub, map_pow, zsmul_eq_mul, map_zero] at hz_eq'
      simpa [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul] using hz_eq'
  let toO : QuadraticAlgebra ℤ ((D : ℤ) / 4) ((D : ℤ) % 4) →+*
      NumberField.RingOfIntegers (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    { toFun := fun z => ⟨f z, hf_int z⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f x y) }
  have hinj : Function.Injective toO := by
    intro x y hxy
    have h := congr_arg Subtype.val hxy
    change f x = f y at h
    rw [hf, hf] at h
    dsimp [toQuadField] at h
    have him : x.im = y.im := by
      have h1 := congr_arg QuadraticAlgebra.im h
      dsimp at h1
      exact_mod_cast (by linarith : (x.im : ℚ) = (y.im : ℚ))
    have hre : x.re = y.re := by
      have h1 := congr_arg QuadraticAlgebra.re h
      dsimp at h1
      have himq : (x.im : ℚ) = (y.im : ℚ) := by exact_mod_cast him
      rw [himq] at h1
      exact_mod_cast (by linarith : (x.re : ℚ) = (y.re : ℚ))
    ext <;> assumption
  have hsurj : Function.Surjective toO := by
    intro ⟨z, hz⟩
    by_cases him : z.im = 0
    · have hz_eq : z = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) z.re := by
        ext <;> simp [him]
      rw [hz_eq] at hz
      have hq_int : IsIntegral ℤ z.re := by
        rwa [← isIntegral_algebraMap_iff (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)).injective]
      obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
      refine ⟨⟨k, 0⟩, Subtype.ext ?_⟩
      change f ⟨k, 0⟩ = z
      rw [hf]; dsimp [toQuadField]
      ext <;> simp [← hk, him]
    · have hzQ : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
      have hmp := minpoly_natDegree_eq_two_of_im_ne_zero hzQ him
      have hfrac :=
        minpoly.isIntegrallyClosed_eq_field_fractions ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) hz
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at hfrac
      rw [hfrac] at hmp
      have hc1 : (Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ z)).coeff 1 = -(2 * z.re) := by
        rw [hmp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        norm_num
      have hc0 : (Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ z)).coeff 0 =
          z.re ^ 2 - (D : ℚ) * z.im ^ 2 := by
        rw [hmp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        norm_num
      simp only [Polynomial.coeff_map, eq_intCast] at hc1 hc0
      set u : ℤ := -((minpoly ℤ z).coeff 1)
      set m : ℤ := (minpoly ℤ z).coeff 0
      have hu : (u : ℚ) = 2 * z.re := by push_cast [u]; linarith
      have hm : (m : ℚ) = z.re ^ 2 - (D : ℚ) * z.im ^ 2 := hc0
      have hrat : (D : ℚ) * (2 * z.im) ^ 2 = ((u ^ 2 - 4 * m : ℤ) : ℚ) := by
        push_cast; rw [hu, hm]; ring
      rcases fundamental_cases' hD with ⟨h1, hsq, _⟩ | ⟨h4, h3, hsq⟩ | ⟨h8, hodd, hsq8⟩
      · obtain ⟨v, hv⟩ := int_dvd_of_rat_sq_mul hsq hrat
        have huv : u ^ 2 - (D : ℤ) * v ^ 2 = 4 * m := by
          have : ((u ^ 2 - (D : ℤ) * v ^ 2 : ℤ) : ℚ) = ((4 * m : ℤ) : ℚ) := by
            push_cast at hrat ⊢; rw [← hv]; linarith [hrat]
          exact_mod_cast this
        have hpar : (u - v) % 2 = 0 := by
          have hD2 : (D : ℤ) % 2 = 1 := by omega
          have hmod2 : (u ^ 2 - (D : ℤ) * v ^ 2) % 2 = 0 := by omega
          have he : (u ^ 2 - (D : ℤ) * v ^ 2) % 2 =
              ((u % 2) * (u % 2) - (D : ℤ) % 2 * ((v % 2) * (v % 2))) % 2 := by
            simp [sq, Int.sub_emod, Int.mul_emod]
          rw [hmod2, hD2] at he
          rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with ha | ha <;>
            rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with hb | hb <;>
            simp [ha, hb] at he <;> omega
        refine ⟨⟨(u - v) / 2, v⟩, Subtype.ext ?_⟩
        change f ⟨(u - v) / 2, v⟩ = z
        rw [hf]; dsimp [toQuadField]
        have hD4 : (((D : ℤ) % 4 : ℤ) : ℚ) = 1 := by exact_mod_cast (show (D : ℤ) % 4 = 1 by omega)
        have huv2 : (((u - v) / 2 : ℤ) : ℚ) = ((u : ℚ) - (v : ℚ)) / 2 := by
          have : (u - v) = 2 * ((u - v) / 2) := by omega
          have : ((u : ℚ) - (v : ℚ)) = 2 * (((u - v) / 2 : ℤ) : ℚ) := by exact_mod_cast this
          linarith
        ext
        · simp only [hD4, huv2]; linarith [hu, hv]
        · simp only; linarith [hv]
      · set d := D / 4
        have hDd : (D : ℚ) = 4 * (d : ℚ) := by exact_mod_cast (by omega : D = 4 * d)
        have hrat' : (d : ℚ) * (4 * z.im) ^ 2 = ((u ^ 2 - 4 * m : ℤ) : ℚ) := by
          calc (d : ℚ) * (4 * z.im) ^ 2 = (4 * (d : ℚ)) * (2 * z.im) ^ 2 := by ring
            _ = (D : ℚ) * (2 * z.im) ^ 2 := by rw [← hDd]
            _ = ((u ^ 2 - 4 * m : ℤ) : ℚ) := hrat
        obtain ⟨w, hw⟩ := int_dvd_of_rat_sq_mul hsq hrat'
        have huw : u ^ 2 - (d : ℤ) * w ^ 2 = 4 * m := by
          have : ((u ^ 2 - (d : ℤ) * w ^ 2 : ℤ) : ℚ) = ((4 * m : ℤ) : ℚ) := by
            push_cast at hrat' ⊢; rw [← hw]; linarith [hrat']
          exact_mod_cast this
        have hd4 : (d : ℤ) % 4 = 3 := by omega
        have he : (u ^ 2 - (d : ℤ) * w ^ 2) % 4 =
            ((u % 4) * (u % 4) - (d : ℤ) % 4 * ((w % 4) * (w % 4))) % 4 := by
          simp [sq, Int.sub_emod, Int.mul_emod]
        have hmod4 : (u ^ 2 - (d : ℤ) * w ^ 2) % 4 = 0 := by omega
        rw [hmod4, hd4] at he
        have hu0 : 0 ≤ u % 4 ∧ u % 4 < 4 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        have hw0 : 0 ≤ w % 4 ∧ w % 4 < 4 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        have h2uw : 2 ∣ u ∧ 2 ∣ w := by
          have hpar : u % 2 = 0 ∧ w % 2 = 0 := by
            rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3) with ha | ha | ha | ha <;>
              rcases (by omega : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3) with hb | hb | hb | hb <;>
              simp [ha, hb] at he <;> omega
          exact ⟨Int.dvd_of_emod_eq_zero hpar.1, Int.dvd_of_emod_eq_zero hpar.2⟩
        obtain ⟨x, hx⟩ := h2uw.1
        obtain ⟨v, hv⟩ := h2uw.2
        refine ⟨⟨x, v⟩, Subtype.ext ?_⟩
        change f ⟨x, v⟩ = z
        rw [hf]; dsimp [toQuadField]
        have hD4 : (((D : ℤ) % 4 : ℤ) : ℚ) = 0 := by exact_mod_cast (show (D : ℤ) % 4 = 0 by omega)
        have hxq : (x : ℚ) = z.re := by
          have : (u : ℚ) = 2 * (x : ℚ) := by exact_mod_cast hx
          linarith [hu]
        have hvq : (v : ℚ) / 2 = z.im := by
          have : (w : ℚ) = 2 * (v : ℚ) := by exact_mod_cast hv
          linarith [hw]
        ext
        · rw [hD4]; linarith [hxq]
        · exact hvq
      · set m8 := D / 8
        have hDm : (D : ℚ) = 8 * (m8 : ℚ) := by exact_mod_cast (by omega : D = 8 * m8)
        have hsq2m : Squarefree (2 * m8) := by
          have hdiv : D / 4 = 2 * m8 := by omega
          have h2dvd : Squarefree (D / 4) := by
            rcases hD with ⟨_, ⟨h1, _⟩ | ⟨_, _, hsq4⟩⟩
            · omega
            · exact hsq4
          rwa [hdiv] at h2dvd
        have hrat' : ((2 * m8 : ℕ) : ℚ) * (4 * z.im) ^ 2 = ((u ^ 2 - 4 * m : ℤ) : ℚ) := by
          calc ((2 * m8 : ℕ) : ℚ) * (4 * z.im) ^ 2 = (8 * (m8 : ℚ)) * (2 * z.im) ^ 2 := by
                push_cast; ring
            _ = (D : ℚ) * (2 * z.im) ^ 2 := by rw [← hDm]
            _ = ((u ^ 2 - 4 * m : ℤ) : ℚ) := hrat
        obtain ⟨w, hw⟩ := int_dvd_of_rat_sq_mul hsq2m hrat'
        have huw : u ^ 2 - (2 * (m8 : ℤ)) * w ^ 2 = 4 * m := by
          have : ((u ^ 2 - (2 * (m8 : ℤ)) * w ^ 2 : ℤ) : ℚ) = ((4 * m : ℤ) : ℚ) := by
            push_cast at hrat' ⊢; rw [← hw]; linarith [hrat']
          exact_mod_cast this
        have hm2 : (m8 : ℤ) % 2 = 1 := by omega
        have he : (u ^ 2 - (2 * (m8 : ℤ)) * w ^ 2) % 4 =
            ((u % 4) * (u % 4) - (2 * (m8 : ℤ)) % 4 * ((w % 4) * (w % 4))) % 4 := by
          simp [sq, Int.sub_emod, Int.mul_emod]
        have hmod4 : (u ^ 2 - (2 * (m8 : ℤ)) * w ^ 2) % 4 = 0 := by omega
        have h2m4 : (2 * (m8 : ℤ)) % 4 = 2 := by omega
        rw [hmod4, h2m4] at he
        have h2uw : 2 ∣ u ∧ 2 ∣ w := by
          have hpar : u % 2 = 0 ∧ w % 2 = 0 := by
            rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3) with ha | ha | ha | ha <;>
              rcases (by omega : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3) with hb | hb | hb | hb <;>
              simp [ha, hb] at he <;> omega
          exact ⟨Int.dvd_of_emod_eq_zero hpar.1, Int.dvd_of_emod_eq_zero hpar.2⟩
        obtain ⟨x, hx⟩ := h2uw.1
        obtain ⟨v, hv⟩ := h2uw.2
        refine ⟨⟨x, v⟩, Subtype.ext ?_⟩
        change f ⟨x, v⟩ = z
        rw [hf]; dsimp [toQuadField]
        have hD4 : (((D : ℤ) % 4 : ℤ) : ℚ) = 0 := by exact_mod_cast (show (D : ℤ) % 4 = 0 by omega)
        have hxq : (x : ℚ) = z.re := by
          have : (u : ℚ) = 2 * (x : ℚ) := by exact_mod_cast hx
          linarith [hu]
        have hvq : (v : ℚ) / 2 = z.im := by
          have : (w : ℚ) = 2 * (v : ℚ) := by exact_mod_cast hv
          linarith [hw]
        ext
        · rw [hD4]; linarith [hxq]
        · exact hvq
  let e : QuadraticAlgebra ℤ ((D : ℤ) / 4) ((D : ℤ) % 4) ≃+*
      NumberField.RingOfIntegers (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    RingEquiv.ofBijective toO ⟨hinj, hsurj⟩
  exact IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective

private lemma quad_norm_eq_pm_of_pid {D : ℕ} (hD : IsFundamentalDiscriminant D)
    (hPID : IsPrincipalIdealRing (QuadraticAlgebra ℤ ((D : ℤ) / 4) ((D : ℤ) % 4)))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hc : ∃ c : ℤ, (r : ℤ) ∣ c ^ 2 - (D : ℤ)) :
    ∃ x y : ℤ, x ^ 2 - (D : ℤ) * y ^ 2 = 4 * (r : ℤ) ∨
      x ^ 2 - (D : ℤ) * y ^ 2 = -(4 * (r : ℤ)) := by
  set a : ℤ := (D : ℤ) / 4
  set b : ℤ := (D : ℤ) % 4
  have hba : b ^ 2 + 4 * a = (D : ℤ) := b_sq_add_four_a hD
  have hnorm_id : ∀ z : QuadraticAlgebra ℤ a b,
      4 * z.norm = (2 * z.re + b * z.im) ^ 2 - (D : ℤ) * z.im ^ 2 := by
    intro z
    rw [QuadraticAlgebra.norm_def]
    nlinarith [hba]
  have h_alpha : ∃ α₀ : QuadraticAlgebra ℤ a b,
      (r : ℤ) ∣ α₀.norm ∧ α₀.im = 1 := by
    obtain ⟨c₀, hc₀⟩ := hc
    have hr_odd : (r : ℤ) % 2 = 1 := by
      have := hr.eq_two_or_odd.resolve_left hr2
      omega
    have hcop4 : IsCoprime (r : ℤ) 4 := by
      have hcop2 : IsCoprime (r : ℤ) 2 := ⟨1, -(((r : ℤ) - 1) / 2), by omega⟩
      simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hcop2.pow_right (n := 2)
    rcases fundamental_cases' hD with ⟨h1, _, _⟩ | ⟨h4, _, _⟩ | ⟨h8, _, _⟩
    · have hb1 : b = 1 := by dsimp [b]; omega
      set c : ℤ := if c₀ % 2 = 1 then c₀ else c₀ + (r : ℤ)
      have hc_odd : c % 2 = 1 := by
        dsimp [c]
        split_ifs with h
        · exact h
        · omega
      have hcdvd : (r : ℤ) ∣ c ^ 2 - (D : ℤ) := by
        dsimp [c]
        split_ifs
        · exact hc₀
        · obtain ⟨k, hk⟩ := hc₀
          refine ⟨k + 2 * c₀ + (r : ℤ), ?_⟩
          nlinarith
      refine ⟨⟨(c - 1) / 2, 1⟩, ?_, rfl⟩
      have h4n : 4 * (⟨(c - 1) / 2, 1⟩ : QuadraticAlgebra ℤ a b).norm = c ^ 2 - (D : ℤ) := by
        rw [hnorm_id]
        have hc2 : 2 * ((c - 1) / 2) + b * 1 = c := by rw [hb1]; omega
        rw [hc2]
        ring
      exact hcop4.dvd_of_dvd_mul_left (h4n ▸ hcdvd)
    · have hb0 : b = 0 := by dsimp [b]; omega
      have ha4 : 4 * a = (D : ℤ) := by omega
      set c₁ : ℤ := if c₀ % 2 = 0 then c₀ / 2 else (c₀ + (r : ℤ)) / 2
      have h2c : 2 * c₁ = c₀ ∨ 2 * c₁ = c₀ + (r : ℤ) := by
        dsimp [c₁]; split_ifs <;> omega
      have hc1dvd : (r : ℤ) ∣ c₁ ^ 2 - a := by
        have h4dvd : (r : ℤ) ∣ 4 * (c₁ ^ 2 - a) := by
          rcases h2c with h | h
          · rw [show 4 * (c₁ ^ 2 - a) = (2 * c₁) ^ 2 - 4 * a by ring, h, ha4]
            exact hc₀
          · rw [show 4 * (c₁ ^ 2 - a) = (2 * c₁) ^ 2 - 4 * a by ring, h, ha4]
            obtain ⟨k, hk⟩ := hc₀
            exact ⟨k + 2 * c₀ + (r : ℤ), by nlinarith⟩
        exact hcop4.dvd_of_dvd_mul_left h4dvd
      refine ⟨⟨c₁, 1⟩, ?_, rfl⟩
      simpa [QuadraticAlgebra.norm_def, hb0, ← sq] using hc1dvd
    · have hb0 : b = 0 := by dsimp [b]; omega
      have ha4 : 4 * a = (D : ℤ) := by omega
      set c₁ : ℤ := if c₀ % 2 = 0 then c₀ / 2 else (c₀ + (r : ℤ)) / 2
      have h2c : 2 * c₁ = c₀ ∨ 2 * c₁ = c₀ + (r : ℤ) := by
        dsimp [c₁]; split_ifs <;> omega
      have hc1dvd : (r : ℤ) ∣ c₁ ^ 2 - a := by
        have h4dvd : (r : ℤ) ∣ 4 * (c₁ ^ 2 - a) := by
          rcases h2c with h | h
          · rw [show 4 * (c₁ ^ 2 - a) = (2 * c₁) ^ 2 - 4 * a by ring, h, ha4]
            exact hc₀
          · rw [show 4 * (c₁ ^ 2 - a) = (2 * c₁) ^ 2 - 4 * a by ring, h, ha4]
            obtain ⟨k, hk⟩ := hc₀
            exact ⟨k + 2 * c₀ + (r : ℤ), by nlinarith⟩
        exact hcop4.dvd_of_dvd_mul_left h4dvd
      refine ⟨⟨c₁, 1⟩, ?_, rfl⟩
      simpa [QuadraticAlgebra.norm_def, hb0, ← sq] using hc1dvd
  obtain ⟨α₀, hnorm_dvd, him1⟩ := h_alpha
  let I : Ideal (QuadraticAlgebra ℤ a b) := Ideal.span {(r : QuadraticAlgebra ℤ a b), α₀}
  let π : QuadraticAlgebra ℤ a b := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {π} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hr_mem : (r : QuadraticAlgebra ℤ a b) ∈ I := Ideal.subset_span (by simp)
  have hα_mem : α₀ ∈ I := Ideal.subset_span (by simp)
  rw [hI, Ideal.mem_span_singleton] at hr_mem hα_mem
  obtain ⟨γ, hγ⟩ := hr_mem
  obtain ⟨δ, hδ⟩ := hα_mem
  have hnorm_mul : π.norm * γ.norm = (r : ℤ) ^ 2 := by
    have := congr_arg QuadraticAlgebra.norm hγ
    rw [QuadraticAlgebra.norm_natCast, map_mul QuadraticAlgebra.norm] at this
    exact this.symm
  have hnat_dvd : π.norm.natAbs ∣ r ^ 2 := by
    have h := congr_arg Int.natAbs hnorm_mul
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    exact ⟨γ.norm.natAbs, h.symm⟩
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hr).mp hnat_dvd
  have hr_ge2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr.two_le
  have hnot_dvd_α : ¬ ((r : QuadraticAlgebra ℤ a b) ∣ α₀) := by
    intro hdvd
    rw [show (r : QuadraticAlgebra ℤ a b) = algebraMap ℤ _ (r : ℤ) by simp,
      QuadraticAlgebra.algebraMap_dvd_iff, him1] at hdvd
    have := Int.le_of_dvd (by omega) hdvd.2
    omega
  have hnot_dvd_star : ¬ ((r : QuadraticAlgebra ℤ a b) ∣ star α₀) := by
    intro hdvd
    rw [show (r : QuadraticAlgebra ℤ a b) = algebraMap ℤ _ (r : ℤ) by simp,
      QuadraticAlgebra.algebraMap_dvd_iff, QuadraticAlgebra.im_star, him1] at hdvd
    have := Int.le_of_dvd (by omega) (dvd_neg.mp hdvd.2)
    omega
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exfalso
    simp only [pow_zero] at hk
    have hunit_norm : IsUnit π.norm := Int.natAbs_eq_iff.mp hk |>.elim
      (fun h => h ▸ isUnit_one) (fun h => h ▸ isUnit_one.neg)
    have hunit_π : IsUnit π := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr hunit_norm
    have h1_mem : (1 : QuadraticAlgebra ℤ a b) ∈ I := by
      rw [hI, Ideal.mem_span_singleton]
      exact hunit_π.dvd
    rw [Ideal.mem_span_pair] at h1_mem
    obtain ⟨u, v, huv⟩ := h1_mem
    obtain ⟨q, hq⟩ := hnorm_dvd
    have hmul_star : star α₀ = (r : QuadraticAlgebra ℤ a b) *
        (u * star α₀ + v * algebraMap ℤ _ q) := by
      calc star α₀ = 1 * star α₀ := (one_mul _).symm
        _ = (u * (r : QuadraticAlgebra ℤ a b) + v * α₀) * star α₀ := by rw [← huv]
        _ = (r : QuadraticAlgebra ℤ a b) * (u * star α₀) +
              v * (α₀ * star α₀) := by ring
        _ = (r : QuadraticAlgebra ℤ a b) * (u * star α₀) +
              v * algebraMap ℤ _ ((r : ℤ) * q) := by
            rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hq]
        _ = (r : QuadraticAlgebra ℤ a b) * (u * star α₀ + v * algebraMap ℤ _ q) := by
            simp only [map_mul, eq_intCast, Int.cast_natCast]; ring
    exact hnot_dvd_star ⟨_, hmul_star⟩
  · simp only [pow_one] at hk
    refine ⟨2 * π.re + b * π.im, π.im, ?_⟩
    rw [← hnorm_id π]
    rcases Int.natAbs_eq_iff.mp hk with h | h <;> [left; right] <;> linarith
  · exfalso
    have hγ_abs : γ.norm.natAbs = 1 := by
      have h := congr_arg Int.natAbs hnorm_mul
      rw [Int.natAbs_mul, hk, Int.natAbs_pow, Int.natAbs_natCast] at h
      have hr0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne_zero
      nlinarith
    have hunit_γ : IsUnit γ := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      (Int.natAbs_eq_iff.mp hγ_abs |>.elim (fun h => h ▸ isUnit_one) (fun h => h ▸ isUnit_one.neg))
    have hπ_dvd_r : (r : QuadraticAlgebra ℤ a b) ∣ π := by
      obtain ⟨w, hw⟩ := hunit_γ.exists_right_inv
      refine ⟨w, ?_⟩
      calc π = π * (γ * w) := by rw [hw, mul_one]
        _ = (π * γ) * w := (mul_assoc _ _ _).symm
        _ = (r : QuadraticAlgebra ℤ a b) * w := by rw [← hγ]
    exact hnot_dvd_α (hπ_dvd_r.trans ⟨δ, hδ⟩)

private lemma legendre_of_quad_norm {D p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hp2 : p ≠ 2) (hpD : p ∣ D) (hpr : ¬ p ∣ r) {x y : ℤ}
    (hpos : x ^ 2 - (D : ℤ) * y ^ 2 = 4 * (r : ℤ) ∨
      x ^ 2 - (D : ℤ) * y ^ 2 = -(4 * (r : ℤ))) :
    (p % 4 = 1 → legendreSym p r = 1) ∧
    (p % 4 = 3 → (x ^ 2 - (D : ℤ) * y ^ 2 = 4 * (r : ℤ) → legendreSym p r = 1) ∧
      (x ^ 2 - (D : ℤ) * y ^ 2 = -(4 * (r : ℤ)) → legendreSym p r = -1)) := by
  have hr0 : ((r : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hpr
  have hpD0 : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D p).mpr hpD
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left (Fact.out : p.Prime).ne_one)
  have hpos_mod : (x : ZMod p) ^ 2 = 4 * (r : ZMod p) ∨
      (x : ZMod p) ^ 2 = -1 * (4 * (r : ZMod p)) := by
    rcases hpos with h | h
    · left
      have := congr_arg (Int.cast : ℤ → ZMod p) h
      push_cast at this
      rw [hpD0, zero_mul, sub_zero] at this
      exact this
    · right
      have := congr_arg (Int.cast : ℤ → ZMod p) h
      push_cast at this
      rw [hpD0, zero_mul, sub_zero] at this
      linear_combination this
  have hsq_r_of_4r : IsSquare (4 * (r : ZMod p)) → IsSquare (r : ZMod p) := by
    rintro ⟨u, hu⟩
    rw [← sq] at hu
    refine ⟨u * (2 : ZMod p)⁻¹, ?_⟩
    rw [← pow_two, mul_pow, inv_pow, ← hu]
    field_simp [h2nz]
    ring
  refine ⟨fun hp1 => ?_, fun hp3 => ⟨fun h_eq => ?_, fun h_eq => ?_⟩⟩
  · rw [legendreSym.eq_one_iff' p (by exact_mod_cast hr0)]
    rcases hpos_mod with h | h
    · exact hsq_r_of_4r ⟨x, by rw [← pow_two, h]⟩
    · have hneg1 : IsSquare (-1 : ZMod p) :=
        ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      obtain ⟨i, hi⟩ := hneg1
      rw [← sq] at hi
      have hi0 : i ≠ 0 := by
        rintro rfl
        simp at hi
      have h4rsq : IsSquare (4 * (r : ZMod p)) := by
        refine ⟨(x : ZMod p) * i⁻¹, ?_⟩
        rw [← pow_two, mul_pow, inv_pow, h, ← hi]
        field_simp [hi0]
      exact hsq_r_of_4r h4rsq
  · rw [legendreSym.eq_one_iff' p (by exact_mod_cast hr0)]
    have h4r : (x : ZMod p) ^ 2 = 4 * (r : ZMod p) := by
      have := congr_arg (Int.cast : ℤ → ZMod p) h_eq
      push_cast at this
      rw [hpD0, zero_mul, sub_zero] at this
      exact this
    exact hsq_r_of_4r ⟨x, by rw [← pow_two, h4r]⟩
  · rw [legendreSym.eq_neg_one_iff' p]
    intro hsq_r
    have h4r : (x : ZMod p) ^ 2 = -(4 * (r : ZMod p)) := by
      have := congr_arg (Int.cast : ℤ → ZMod p) h_eq
      push_cast at this
      rw [hpD0, zero_mul, sub_zero] at this
      exact this
    obtain ⟨v, hv⟩ := hsq_r
    rw [← sq] at hv
    have h2v0 : (2 * v : ZMod p) ≠ 0 := by
      intro h0
      have hv0 : v = 0 := (mul_eq_zero.mp h0).resolve_left h2nz
      rw [hv0, sq, mul_zero] at hv
      exact hr0 (by exact_mod_cast hv)
    have hneg1 : IsSquare (-1 : ZMod p) := by
      refine ⟨(x : ZMod p) * (2 * v)⁻¹, ?_⟩
      rw [← pow_two, mul_pow, inv_pow, h4r, mul_pow, ← hv]
      have hrp0 : (r : ZMod p) ≠ 0 := by exact_mod_cast hr0
      field_simp [h2v0, hrp0]
      norm_num
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hneg1) hp3

private lemma exists_odd_nonresidue (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ u : ℕ, 0 < u ∧ u < p ∧ u.Coprime p ∧ legendreSym p u = -1 := by
  have hrc : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).substr hp2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hrc
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by simp⟩
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha0 (by
    rw [← ZMod.natCast_zmod_val a, h]; simp))
  have hval_lt : a.val < p := ZMod.val_lt a
  have hcop : a.val.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hval_pos hval_lt)).symm
  refine ⟨a.val, hval_pos, hval_lt, hcop, ?_⟩
  rw [legendreSym.eq_neg_one_iff' p, ZMod.natCast_zmod_val]
  exact ha

private lemma D_primeFactors_decomp {D : ℕ} (hD : IsFundamentalDiscriminant D) :
    ∃ e : ℕ, ((e = 0 ∧ D % 4 = 1) ∨ (e = 2 ∧ 4 ∣ D ∧ (D / 4) % 4 = 3) ∨
      (e = 3 ∧ 8 ∣ D ∧ (D / 8) % 2 = 1)) ∧ D = 2 ^ e * ∏ p ∈ D.primeFactors.erase 2, p := by
  set S : Finset ℕ := D.primeFactors.erase 2
  have hD0 : D ≠ 0 := by linarith [hD.1]
  rcases fundamental_cases' hD with ⟨h1, hsq, _⟩ | ⟨h4, h3, hsq⟩ | ⟨h8, hodd, hsq8⟩
  · refine ⟨0, Or.inl ⟨rfl, h1⟩, ?_⟩
    simp only [pow_zero, one_mul]
    have h2n : 2 ∉ D.primeFactors := by
      simp only [Nat.mem_primeFactors, ne_eq, not_and]
      intro _ hdvd _; omega
    rw [show S = D.primeFactors from Finset.erase_eq_of_notMem h2n]
    exact (Nat.prod_primeFactors_of_squarefree hsq).symm
  · set d := D / 4
    have h4d : 4 * d = D := Nat.mul_div_cancel' h4
    have hd0 : d ≠ 0 := fun h => hD0 (by rw [← h4d, h, mul_zero])
    have hS_eq : S = d.primeFactors := by
      ext p
      simp only [S, Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp2, hp, hpD, _⟩
        refine ⟨hp, ?_, hd0⟩
        have hp4 : Nat.Coprime p 4 := (hp.coprime_iff_not_dvd).mpr fun h => by
          have hdvd2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
          · exact hp.ne_one h1
          · exact hp2 h2
        exact hp4.dvd_of_dvd_mul_left (h4d ▸ hpD)
      · rintro ⟨hp, hpd, _⟩
        have hp2 : p ≠ 2 := fun h => by subst h; omega
        exact ⟨hp2, hp, hpd.trans ⟨4, by rw [mul_comm, h4d]⟩, hD0⟩
    refine ⟨2, Or.inr (Or.inl ⟨rfl, h4, h3⟩), ?_⟩
    rw [hS_eq, Nat.prod_primeFactors_of_squarefree hsq]
    exact h4d.symm
  · set m := D / 8
    have h8m : 8 * m = D := Nat.mul_div_cancel' h8
    have hm0 : m ≠ 0 := fun h => hD0 (by rw [← h8m, h, mul_zero])
    have hS_eq : S = m.primeFactors := by
      ext p
      simp only [S, Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hp2, hp, hpD, _⟩
        refine ⟨hp, ?_, hm0⟩
        have hp8 : Nat.Coprime p 8 := (hp.coprime_iff_not_dvd).mpr fun h => by
          have hdvd2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h)
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
          · exact hp.ne_one h1
          · exact hp2 h2
        exact hp8.dvd_of_dvd_mul_left (h8m ▸ hpD)
      · rintro ⟨hp, hpm, _⟩
        have hp2 : p ≠ 2 := fun h => by subst h; omega
        exact ⟨hp2, hp, hpm.trans ⟨8, by rw [mul_comm, h8m]⟩, hD0⟩
    refine ⟨3, Or.inr (Or.inr ⟨rfl, h8, hodd⟩), ?_⟩
    rw [hS_eq, Nat.prod_primeFactors_of_squarefree hsq8]
    exact h8m.symm

private lemma exists_splitting_prime {D : ℕ} (hD : IsFundamentalDiscriminant D)
    (a8 : ℕ) (ha8 : a8 = 1 ∨ a8 = 5)
    (ap : ℕ → ℕ) (hap : ∀ p ∈ D.primeFactors.erase 2, (ap p).Coprime p)
    (hprod : (∏ p ∈ D.primeFactors.erase 2,
        (if IsSquare ((ap p : ZMod p)) then (1 : ℤ) else -1)) =
      (if 8 ∣ D ∧ a8 = 5 then -1 else 1)) :
    ∃ (r : ℕ) (_ : Fact r.Prime), r ≠ 2 ∧ D < r ∧
      (∀ p ∈ D.primeFactors.erase 2, r ≡ ap p [MOD p]) ∧
      (∃ c : ℤ, (r : ℤ) ∣ c ^ 2 - (D : ℤ)) := by
  set S : Finset ℕ := D.primeFactors.erase 2
  set l : List ℕ := 8 :: S.toList
  have hl_nodup : S.toList.Nodup := Finset.nodup_toList S
  have hl_mem_prime : ∀ p ∈ S.toList, p.Prime ∧ p ≠ 2 := fun p hp => by
    have h := Finset.mem_toList.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h), (Finset.mem_erase.mp h).1⟩
  have hco : l.Pairwise Nat.Coprime := by
    rw [List.pairwise_cons]
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨hp_prime, hp2⟩ := hl_mem_prime p hp
      rw [show (8 : ℕ) = 2 ^ 3 by rfl]
      exact (hp_prime.coprime_iff_not_dvd.mpr fun h => hp2
        ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp_prime.ne_one)).symm.pow_left 3
    · refine hl_nodup.pairwise_of_forall_ne fun p hp q hq hpq => ?_
      exact ((hl_mem_prime p hp).1.coprime_iff_not_dvd).mpr
        (fun h => hpq ((Nat.dvd_prime (hl_mem_prime q hq).1).mp h |>.resolve_left
          (hl_mem_prime p hp).1.ne_one))
  let target : ℕ → ℕ := fun m => if m = 8 then a8 else ap m
  have hco_id : l.Pairwise (Nat.Coprime on id) := hco
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfList target id l hco_id
  have hk_cop : k.Coprime l.prod := by
    rw [Nat.coprime_list_prod_right_iff]
    intro m hm
    have hmod := hk m hm
    rcases List.mem_cons.mp hm with rfl | hmS
    · have hkm : k ≡ a8 [MOD 8] := by simpa [target] using hmod
      have hk8 : k % 8 = a8 := by rw [Nat.ModEq] at hkm; rcases ha8 with rfl | rfl <;> omega
      rw [show (8 : ℕ) = 2 ^ 3 by rfl]
      refine Nat.Coprime.pow_right 3 ?_
      rw [Nat.coprime_two_right, Nat.odd_iff]
      omega
    · have hm8 : m ≠ 8 := fun h => by
        have := (hl_mem_prime m hmS).1
        rw [h] at this; norm_num at this
      have hmS' : m ∈ S := Finset.mem_toList.mp hmS
      have hkm : k ≡ ap m [MOD m] := by simpa [target, hm8] using hmod
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hkm]
      exact hap m hmS'
  have hl_pos : l.prod ≠ 0 := by
    refine List.prod_ne_zero ?_
    intro h0
    rcases List.mem_cons.mp h0 with h | h
    · omega
    · exact (hl_mem_prime 0 h).1.ne_zero rfl
  obtain ⟨r, hrD, hr_prime, hr_mod⟩ := Nat.forall_exists_prime_gt_and_modEq D hl_pos hk_cop
  have : Fact r.Prime := ⟨hr_prime⟩
  have hr_all : ∀ m ∈ l, r ≡ target m [MOD m] := fun m hm => by
    have h2 : r ≡ k [MOD m] := hr_mod.of_dvd (List.dvd_prod hm)
    exact h2.trans (hk m hm)
  have hr8_mod : r % 8 = a8 := by
    have h := hr_all 8 List.mem_cons_self
    simp only [target, ↓reduceIte] at h
    rw [Nat.ModEq] at h
    rcases ha8 with rfl | rfl <;> omega
  have hr2 : r ≠ 2 := by
    rcases ha8 with rfl | rfl <;> omega
  have hr_mod4 : r % 4 = 1 := by
    rcases ha8 with rfl | rfl <;> omega
  have hr_mod_S : ∀ p ∈ S, r ≡ ap p [MOD p] := fun p hp => by
    have hp_l : p ∈ l := List.mem_cons_of_mem _ (Finset.mem_toList.mpr hp)
    have hp8 : p ≠ 8 := fun h => by
      have := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      rw [h] at this; norm_num at this
    simpa [target, hp8] using hr_all p hp_l
  obtain ⟨e, he, hDe⟩ := D_primeFactors_decomp hD
  have hleg_prod : (∏ p ∈ S, legendreSym r p) =
      ∏ p ∈ S, (if IsSquare ((ap p : ZMod p)) then (1 : ℤ) else -1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have : Fact p.Prime := ⟨hp_prime⟩
    rw [← legendreSym.quadratic_reciprocity_one_mod_four hr_mod4 hp2]
    have hmod_int : ((r : ℤ) : ZMod p) = ((ap p : ℤ) : ZMod p) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff r (ap p) p).mpr (hr_mod_S p hp)
    have hap0 : ((ap p : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact hp_prime.ne_one (Nat.eq_one_of_dvd_one ((hap p hp).symm ▸ Nat.dvd_gcd (dvd_refl p) h))
    have hleg_eq : legendreSym p (r : ℤ) = legendreSym p (ap p : ℤ) := by
      simp only [legendreSym, hmod_int]
    rw [hleg_eq]
    by_cases hsq : IsSquare ((ap p : ZMod p))
    · rw [if_pos hsq]
      exact (legendreSym.eq_one_iff' p hap0).mpr hsq
    · rw [if_neg hsq]
      exact (legendreSym.eq_neg_one_iff' p).mpr hsq
  have hleg_2e : legendreSym r ((2 ^ e : ℕ) : ℤ) = (if 8 ∣ D ∧ a8 = 5 then -1 else 1) := by
    have hr2z : ((2 : ℤ) : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast (fun h => hr2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hr_prime.ne_one))
    rcases he with ⟨rfl, h1⟩ | ⟨rfl, h4, h3⟩ | ⟨rfl, h8, hodd⟩
    · have hnot8 : ¬ (8 ∣ D) := by omega
      simp [hnot8]
    · have hnot8 : ¬ (8 ∣ D) := by omega
      simp only [hnot8, false_and, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (2 : ℤ) ^ 2 = 2 * 2 by norm_num, legendreSym.mul, ← sq, legendreSym.sq_one r hr2z]
    · simp only [h8, true_and, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (2 : ℤ) ^ 3 = 2 * (2 * 2) by norm_num, legendreSym.mul, legendreSym.mul,
        ← sq, legendreSym.sq_one r hr2z, mul_one, legendreSym.at_two hr2]
      rcases ha8 with rfl | rfl
      · simp only [show ¬ ((1 : ℕ) = 5) by decide, ↓reduceIte]
        rw [← ZMod.natCast_zmod_val (r : ZMod 8), ZMod.val_natCast, hr8_mod]
        decide
      · simp only [↓reduceIte]
        rw [← ZMod.natCast_zmod_val (r : ZMod 8), ZMod.val_natCast, hr8_mod]
        decide
  have hleg_D : legendreSym r (D : ℤ) = 1 := by
    have hD_int : (D : ℤ) = ((2 ^ e : ℕ) : ℤ) * ∏ p ∈ S, (p : ℤ) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul, hDe]
    rw [hD_int, legendreSym.mul]
    have hprod_hom : legendreSym r (∏ p ∈ S, (p : ℤ)) = ∏ p ∈ S, legendreSym r (p : ℤ) := by
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, legendreSym.mul, ih]
    rw [hprod_hom, hleg_2e, hleg_prod, hprod]
    split_ifs <;> norm_num
  have hDr0 : (D : ZMod r) ≠ 0 := by
    have hD_pos : 0 < D := by linarith [hD.1]
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hD_pos hrD
  have hsqD : IsSquare (D : ZMod r) :=
    (legendreSym.eq_one_iff' r hDr0).mp hleg_D
  obtain ⟨u, hu⟩ := hsqD
  refine ⟨r, inferInstance, hr2, hrD, hr_mod_S, u.val, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hu, sub_self]

private lemma prod_mod_four_of_three {S : Finset ℕ} (hS : ∀ p ∈ S, p % 4 = 3) :
    (∏ p ∈ S, p) % 4 = if S.card % 2 = 0 then 1 else 3 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha3 : a % 4 = 3 := hS a (Finset.mem_insert_self a s)
    have hs3 : ∀ p ∈ s, p % 4 = 3 := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_mod, ha3, ih hs3]
    rcases Nat.mod_two_eq_zero_or_one s.card with h | h <;> simp [h, Nat.add_mod]

private lemma prime_not_dvd_of_dvd_lt {D p r : ℕ} (hD : 1 < D) (hp : p.Prime)
    (hr : r.Prime) (hpD : p ∣ D) (hrD : D < r) : ¬ p ∣ r := by
  intro hpr
  rcases (Nat.dvd_prime hr).mp hpr with h1 | rfl
  · exact hp.ne_one h1
  · have := Nat.le_of_dvd (by omega) hpD
    omega

private lemma prod_sign_two (S : Finset ℕ) (f : ℕ → ℤ) {p q : ℕ}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hf1 : f p = -1) (hf2 : f q = -1) (hrest : ∀ t ∈ S, t ≠ p → t ≠ q → f t = 1) :
    (∏ t ∈ S, f t) = 1 := by
  have hp_nmem : p ∉ S.erase p := Finset.notMem_erase p S
  have hq_mem : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hq_nmem : q ∉ (S.erase p).erase q := Finset.notMem_erase q (S.erase p)
  rw [← Finset.insert_erase hp, Finset.prod_insert hp_nmem,
    ← Finset.insert_erase hq_mem, Finset.prod_insert hq_nmem, hf1, hf2]
  have h1 : (∏ t ∈ (S.erase p).erase q, f t) = 1 :=
    Finset.prod_eq_one fun t ht =>
      hrest t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)
  rw [h1]
  norm_num

lemma main_proof :
    ∀ D : ℕ, IsFundamentalDiscriminant D → ¬ IsPrimePow D →
      ∀ [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)],
      letI : NumberField (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨⟩
      IsPrincipalIdealRing (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (D : ℚ) 0)) →
      ∃ u v : ℕ, D = u * v ∧ IsBrownFactor u ∧ IsBrownFactor v := by
  intro D hD hnotpp _ hPID_O
  have hPID := ringOfIntegers_pid_to_quadAlg hD hPID_O
  set S : Finset ℕ := D.primeFactors.erase 2
  have hS_prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩
  have hS_dvd : ∀ p ∈ S, p ∣ D := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hno1mod4 : ∀ p ∈ S, p % 4 ≠ 1 := by
    intro p hp hp1
    obtain ⟨hp_prime, hp2⟩ := hS_prime p hp
    have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨up, _, _, hup_cop, hup_leg⟩ := exists_odd_nonresidue p hp2
    by_cases hcard1 : S.card = 1
    · obtain ⟨e, he, hDe⟩ := D_primeFactors_decomp hD
      rw [show D.primeFactors.erase 2 = S from rfl] at hDe
      have h8 : 8 ∣ D := by
        have hprod_p : ∏ q ∈ S, q = p := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
          have hqp : p = q := Finset.mem_singleton.mp (hq ▸ hp)
          subst hqp; rw [hq, Finset.prod_singleton]
        rcases he with ⟨rfl, h1⟩ | ⟨rfl, h4, h3⟩ | ⟨rfl, h8, hodd⟩
        · exfalso; apply hnotpp
          have : D = p := by simpa [hprod_p] using hDe
          rw [this]; exact hp_prime.isPrimePow
        · exfalso
          have : D = 4 * p := by simpa [hprod_p] using hDe
          omega
        · exact h8
      let ap : ℕ → ℕ := fun q => if q = p then up else 1
      have hap : ∀ q ∈ S, (ap q).Coprime q := fun q hq => by
        dsimp [ap]; split_ifs with h
        · exact h ▸ hup_cop
        · exact Nat.coprime_one_left q
      have hprod : (∏ q ∈ S, (if IsSquare ((ap q : ZMod q)) then (1 : ℤ) else -1)) =
          (if 8 ∣ D ∧ 5 = 5 then -1 else 1) := by
        obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hcard1
        have hpq0 : p = q0 := Finset.mem_singleton.mp (hq0 ▸ hp)
        rw [← hpq0] at hq0
        rw [hq0, Finset.prod_singleton]
        have hnsq : ¬ IsSquare ((up : ZMod p)) := (legendreSym.eq_neg_one_iff' p).mp hup_leg
        simp [ap, h8, hnsq]
      obtain ⟨r, hrFact, hr2, hrD, hr_mod, hc⟩ := exists_splitting_prime hD 5 (Or.inr rfl) ap hap hprod
      obtain ⟨x, y, hxy⟩ := quad_norm_eq_pm_of_pid hD hPID hrFact.out hr2 hc
      have hpr : ¬ p ∣ r := prime_not_dvd_of_dvd_lt hD.1 hp_prime hrFact.out (hS_dvd p hp) hrD
      have hleg_eq1 := (legendre_of_quad_norm hp2 (hS_dvd p hp) hpr hxy).1 hp1
      have hmod_int : ((r : ℤ) : ZMod p) = ((up : ℤ) : ZMod p) := by
        have hrp : r ≡ up [MOD p] := by simpa [ap] using hr_mod p hp
        exact_mod_cast (ZMod.natCast_eq_natCast_iff r up p).mpr hrp
      have hleg_eq_neg1 : legendreSym p r = -1 := by
        rw [legendreSym, hmod_int]
        exact hup_leg
      omega
    · have hge2 : 2 ≤ S.card := by
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
        omega
      have hne_empty : (S.erase p).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hp]; omega)
      obtain ⟨q, hq_erase⟩ := hne_empty
      have hqp : q ≠ p := (Finset.mem_erase.mp hq_erase).1
      have hq : q ∈ S := (Finset.mem_erase.mp hq_erase).2
      obtain ⟨hq_prime, hq2⟩ := hS_prime q hq
      have : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨uq, _, _, huq_cop, huq_leg⟩ := exists_odd_nonresidue q hq2
      let ap : ℕ → ℕ := fun t => if t = p then up else if t = q then uq else 1
      have hap : ∀ t ∈ S, (ap t).Coprime t := fun t ht => by
        dsimp [ap]; split_ifs with h1 h2
        · exact h1 ▸ hup_cop
        · exact h2 ▸ huq_cop
        · exact Nat.coprime_one_left t
      have hprod : (∏ t ∈ S, (if IsSquare ((ap t : ZMod t)) then (1 : ℤ) else -1)) =
          (if 8 ∣ D ∧ 1 = 5 then -1 else 1) := by
        simp only [show ¬ ((1 : ℕ) = 5) by decide, and_false, ↓reduceIte]
        have hnsq_p : ¬ IsSquare ((up : ZMod p)) := (legendreSym.eq_neg_one_iff' p).mp hup_leg
        have hnsq_q : ¬ IsSquare ((uq : ZMod q)) := (legendreSym.eq_neg_one_iff' q).mp huq_leg
        refine prod_sign_two S (fun t => if IsSquare ((ap t : ZMod t)) then (1 : ℤ) else -1)
          hp hq hqp.symm ?_ ?_ ?_
        · simp [ap, hnsq_p]
        · simp [ap, hqp, hnsq_q]
        · intro t _ htp htq
          have h1 : ap t = 1 := by simp [ap, htp, htq]
          simp [h1, IsSquare.one]
      obtain ⟨r, hrFact, hr2, hrD, hr_mod, hc⟩ := exists_splitting_prime hD 1 (Or.inl rfl) ap hap hprod
      obtain ⟨x, y, hxy⟩ := quad_norm_eq_pm_of_pid hD hPID hrFact.out hr2 hc
      have hpr : ¬ p ∣ r := prime_not_dvd_of_dvd_lt hD.1 hp_prime hrFact.out (hS_dvd p hp) hrD
      have hleg_eq1 := (legendre_of_quad_norm hp2 (hS_dvd p hp) hpr hxy).1 hp1
      have hmod_int : ((r : ℤ) : ZMod p) = ((up : ℤ) : ZMod p) := by
        have hrp : r ≡ up [MOD p] := by simpa [ap] using hr_mod p hp
        exact_mod_cast (ZMod.natCast_eq_natCast_iff r up p).mpr hrp
      have hleg_eq_neg1 : legendreSym p r = -1 := by
        rw [legendreSym, hmod_int]
        exact hup_leg
      omega
  have h3mod4 : ∀ p ∈ S, p % 4 = 3 := fun p hp => by
    obtain ⟨hp_prime, hp2⟩ := hS_prime p hp
    have := hp_prime.eq_two_or_odd.resolve_left hp2
    have := hno1mod4 p hp
    omega
  have hcard_le2 : S.card ≤ 2 := by
    by_contra hgt2
    have hge3 : 3 ≤ S.card := by omega
    obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨p2, hp2_erase⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hp1]; omega : 0 < (S.erase p1).card)
    have hp21 : p2 ≠ p1 := (Finset.mem_erase.mp hp2_erase).1
    have hp2 : p2 ∈ S := (Finset.mem_erase.mp hp2_erase).2
    have hp12 : p1 ≠ p2 := hp21.symm
    have hcard_erase : 0 < ((S.erase p1).erase p2).card := by
      have h1 : (S.erase p1).card = S.card - 1 := Finset.card_erase_of_mem hp1
      have h2 : ((S.erase p1).erase p2).card = (S.erase p1).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp12.symm, hp2⟩)
      omega
    obtain ⟨p3, hp3_mem⟩ := Finset.card_pos.mp hcard_erase
    have hp32 : p3 ≠ p2 := (Finset.mem_erase.mp hp3_mem).1
    have hp31 : p3 ≠ p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3_mem).2).1
    have hp3 : p3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3_mem).2).2
    have : Fact p1.Prime := ⟨(hS_prime p1 hp1).1⟩
    have : Fact p2.Prime := ⟨(hS_prime p2 hp2).1⟩
    have : Fact p3.Prime := ⟨(hS_prime p3 hp3).1⟩
    obtain ⟨u1, _, _, hu1_cop, hu1_leg⟩ := exists_odd_nonresidue p1 (hS_prime p1 hp1).2
    obtain ⟨u2, _, _, hu2_cop, hu2_leg⟩ := exists_odd_nonresidue p2 (hS_prime p2 hp2).2
    let ap : ℕ → ℕ := fun t => if t = p1 then u1 else if t = p2 then u2 else 1
    have hap : ∀ t ∈ S, (ap t).Coprime t := fun t ht => by
      dsimp [ap]; split_ifs with h1 h2
      · exact h1 ▸ hu1_cop
      · exact h2 ▸ hu2_cop
      · exact Nat.coprime_one_left t
    have hprod : (∏ t ∈ S, (if IsSquare ((ap t : ZMod t)) then (1 : ℤ) else -1)) =
        (if 8 ∣ D ∧ 1 = 5 then -1 else 1) := by
      simp only [show ¬ ((1 : ℕ) = 5) by decide, and_false, ↓reduceIte]
      have hnsq1 : ¬ IsSquare ((u1 : ZMod p1)) := (legendreSym.eq_neg_one_iff' p1).mp hu1_leg
      have hnsq2 : ¬ IsSquare ((u2 : ZMod p2)) := (legendreSym.eq_neg_one_iff' p2).mp hu2_leg
      refine prod_sign_two S (fun t => if IsSquare ((ap t : ZMod t)) then (1 : ℤ) else -1)
        hp1 hp2 hp12 ?_ ?_ ?_
      · simp [ap, hnsq1]
      · simp [ap, hp12.symm, hnsq2]
      · intro t _ h1 h2
        have hap1 : ap t = 1 := by simp [ap, h1, h2]
        simp [hap1, IsSquare.one]
    obtain ⟨r, hrFact, hr2, hrD, hr_mod, hc⟩ := exists_splitting_prime hD 1 (Or.inl rfl) ap hap hprod
    obtain ⟨x, y, hxy⟩ := quad_norm_eq_pm_of_pid hD hPID hrFact.out hr2 hc
    have h1r : ¬ p1 ∣ r := prime_not_dvd_of_dvd_lt hD.1 (hS_prime p1 hp1).1 hrFact.out (hS_dvd p1 hp1) hrD
    have h3r : ¬ p3 ∣ r := prime_not_dvd_of_dvd_lt hD.1 (hS_prime p3 hp3).1 hrFact.out (hS_dvd p3 hp3) hrD
    have hleg1 := (legendre_of_quad_norm (hS_prime p1 hp1).2 (hS_dvd p1 hp1) h1r hxy).2 (h3mod4 p1 hp1)
    have hleg3 := (legendre_of_quad_norm (hS_prime p3 hp3).2 (hS_dvd p3 hp3) h3r hxy).2 (h3mod4 p3 hp3)
    have hmod1 : ((r : ℤ) : ZMod p1) = ((u1 : ℤ) : ZMod p1) := by
      have hrp1 : r ≡ u1 [MOD p1] := by simpa [ap] using hr_mod p1 hp1
      exact_mod_cast (ZMod.natCast_eq_natCast_iff r u1 p1).mpr hrp1
    have hmod3 : ((r : ℤ) : ZMod p3) = ((1 : ℤ) : ZMod p3) := by
      have hrp3 : r ≡ 1 [MOD p3] := by simpa [ap, hp31, hp32] using hr_mod p3 hp3
      exact_mod_cast (ZMod.natCast_eq_natCast_iff r 1 p3).mpr hrp3
    have hl1 : legendreSym p1 r = -1 := by
      rw [legendreSym, hmod1]
      exact hu1_leg
    have hl3 : legendreSym p3 r = 1 := by
      rw [legendreSym, hmod3]
      exact legendreSym.at_one p3
    rcases hxy with h | h
    · have := hleg1.1 h; omega
    · have := hleg3.2 h; omega
  obtain ⟨e, he, hDe⟩ := D_primeFactors_decomp hD
  rw [show D.primeFactors.erase 2 = S from rfl] at hDe
  rcases he with ⟨rfl, h1⟩ | ⟨rfl, h4, h3⟩ | ⟨rfl, h8, hodd⟩
  · have hprod_mod : (∏ p ∈ S, p) % 4 = if S.card % 2 = 0 then 1 else 3 :=
      prod_mod_four_of_three h3mod4
    have hD_eq : D = ∏ p ∈ S, p := by simpa using hDe
    have hcard_even : S.card % 2 = 0 := by
      rw [← hD_eq, h1] at hprod_mod
      split_ifs at hprod_mod with h <;> [exact h; omega]
    have hcard2 : S.card = 2 := by
      have hD1 := hD.1
      rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h | h | h
      · exfalso; rw [Finset.card_eq_zero.mp h, Finset.prod_empty] at hD_eq; omega
      · exfalso; rw [h] at hcard_even; omega
      · exact h
    obtain ⟨u, v, huv, hS_eq⟩ := Finset.card_eq_two.mp hcard2
    have hu_mem : u ∈ S := hS_eq ▸ Finset.mem_insert_self u {v}
    have hv_mem : v ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    refine ⟨u, v, ?_, Or.inr (Or.inr ⟨(hS_prime u hu_mem).1, h3mod4 u hu_mem⟩),
      Or.inr (Or.inr ⟨(hS_prime v hv_mem).1, h3mod4 v hv_mem⟩)⟩
    rw [hD_eq, hS_eq, Finset.prod_pair huv]
  · have hprod_mod : (∏ p ∈ S, p) % 4 = if S.card % 2 = 0 then 1 else 3 :=
      prod_mod_four_of_three h3mod4
    have hd_eq : D / 4 = ∏ p ∈ S, p := by
      rw [hDe, show 2 ^ 2 = 4 by rfl, Nat.mul_div_cancel_left _ (by omega : 0 < 4)]
    have hcard_odd : S.card % 2 = 1 := by
      rw [← hd_eq, h3] at hprod_mod
      split_ifs at hprod_mod with h <;> omega
    have hcard1 : S.card = 1 := by omega
    obtain ⟨p, hS_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ S := hS_eq ▸ Finset.mem_singleton_self p
    refine ⟨4, p, ?_, Or.inl rfl, Or.inr (Or.inr ⟨(hS_prime p hp_mem).1, h3mod4 p hp_mem⟩)⟩
    rw [hDe, hS_eq, Finset.prod_singleton]
    norm_num
  · rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
    · exfalso; apply hnotpp
      rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hDe
      rw [hDe, mul_one]
      exact Nat.prime_two.isPrimePow.pow (by omega)
    · obtain ⟨p, hS_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ S := hS_eq ▸ Finset.mem_singleton_self p
      refine ⟨8, p, ?_, Or.inr (Or.inl rfl),
        Or.inr (Or.inr ⟨(hS_prime p hp_mem).1, h3mod4 p hp_mem⟩)⟩
      rw [hDe, hS_eq, Finset.prod_singleton]
      norm_num
    · exfalso
      obtain ⟨p1, p2, hp12, hS_eq⟩ := Finset.card_eq_two.mp h2
      have hp1 : p1 ∈ S := hS_eq ▸ Finset.mem_insert_self p1 {p2}
      have hp2 : p2 ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
      have : Fact p1.Prime := ⟨(hS_prime p1 hp1).1⟩
      have : Fact p2.Prime := ⟨(hS_prime p2 hp2).1⟩
      obtain ⟨u1, _, _, hu1_cop, hu1_leg⟩ := exists_odd_nonresidue p1 (hS_prime p1 hp1).2
      let ap : ℕ → ℕ := fun t => if t = p1 then u1 else 1
      have hap : ∀ t ∈ S, (ap t).Coprime t := fun t ht => by
        dsimp [ap]; split_ifs with h
        · exact h ▸ hu1_cop
        · exact Nat.coprime_one_left t
      have hprod : (∏ t ∈ S, (if IsSquare ((ap t : ZMod t)) then (1 : ℤ) else -1)) =
          (if 8 ∣ D ∧ 5 = 5 then -1 else 1) := by
        rw [hS_eq, Finset.prod_pair hp12]
        have hnsq1 : ¬ IsSquare ((u1 : ZMod p1)) := (legendreSym.eq_neg_one_iff' p1).mp hu1_leg
        simp [ap, hp12.symm, h8, hnsq1]
      obtain ⟨r, hrFact, hr2, hrD, hr_mod, hc⟩ := exists_splitting_prime hD 5 (Or.inr rfl) ap hap hprod
      obtain ⟨x, y, hxy⟩ := quad_norm_eq_pm_of_pid hD hPID hrFact.out hr2 hc
      have h1r : ¬ p1 ∣ r := prime_not_dvd_of_dvd_lt hD.1 (hS_prime p1 hp1).1 hrFact.out (hS_dvd p1 hp1) hrD
      have h2r : ¬ p2 ∣ r := prime_not_dvd_of_dvd_lt hD.1 (hS_prime p2 hp2).1 hrFact.out (hS_dvd p2 hp2) hrD
      have hleg1 := (legendre_of_quad_norm (hS_prime p1 hp1).2 (hS_dvd p1 hp1) h1r hxy).2 (h3mod4 p1 hp1)
      have hleg2 := (legendre_of_quad_norm (hS_prime p2 hp2).2 (hS_dvd p2 hp2) h2r hxy).2 (h3mod4 p2 hp2)
      have hmod1 : ((r : ℤ) : ZMod p1) = ((u1 : ℤ) : ZMod p1) := by
        have hrp1 : r ≡ u1 [MOD p1] := by simpa [ap] using hr_mod p1 hp1
        exact_mod_cast (ZMod.natCast_eq_natCast_iff r u1 p1).mpr hrp1
      have hmod2 : ((r : ℤ) : ZMod p2) = ((1 : ℤ) : ZMod p2) := by
        have hrp2 : r ≡ 1 [MOD p2] := by simpa [ap, hp12.symm] using hr_mod p2 hp2
        exact_mod_cast (ZMod.natCast_eq_natCast_iff r 1 p2).mpr hrp2
      have hl1 : legendreSym p1 r = -1 := by
        rw [legendreSym, hmod1]
        exact hu1_leg
      have hl2 : legendreSym p2 r = 1 := by
        rw [legendreSym, hmod2]
        exact legendreSym.at_one p2
      rcases hxy with h | h
      · have := hleg1.1 h; omega
      · have := hleg2.2 h; omega

end A327297Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a327297.main := A327297Proof.main_proof
