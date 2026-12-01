import OMAStatements.S_mo_231949

namespace OMA.P231949

open Polynomial PowerSeries

section MainProof

variable {R : Type*} [CommRing R]

private lemma mk_coe_eq_aeval (f : PowerSeries R) (g : R[X]) :
    Ideal.Quotient.mk (Ideal.span {f}) (g : PowerSeries R) =
      Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {f}) PowerSeries.X) g := by
  let I : Ideal (PowerSeries R) := Ideal.span {f}
  let xbar : PowerSeries R ⧸ I := Ideal.Quotient.mk I PowerSeries.X
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.coe_monomial]
    have hmon : (PowerSeries.monomial n a : PowerSeries R) = PowerSeries.C a * PowerSeries.X ^ n := by
      ext k
      simp [PowerSeries.coeff_monomial]
    rw [hmon, map_mul, map_pow]
    rfl

private lemma poly_to_quot_surjective (f : PowerSeries R)
    [Module.Finite R (PowerSeries R ⧸ Ideal.span {f})] :
    Function.Surjective
      ((Ideal.Quotient.mk (Ideal.span {f})).comp Polynomial.coeToPowerSeries.ringHom) := by
  classical
  let I : Ideal (PowerSeries R) := Ideal.span {f}
  let M := PowerSeries R ⧸ I
  let toPS : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  let φ : R[X] →+* M := (Ideal.Quotient.mk I).comp toPS
  let _ : Algebra R[X] M := φ.toAlgebra
  let S : Submodule R[X] M :=
    { carrier := Set.range φ
      add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add φ p q⟩
      zero_mem' := ⟨0, map_zero φ⟩
      smul_mem' := by rintro r _ ⟨p, rfl⟩; exact ⟨r * p, map_mul φ r p⟩ }
  let Q := M ⧸ S
  have hQ_fg : (⊤ : Submodule R[X] Q).FG := by
    have hM_fg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
    rcases hM_fg with ⟨s, hs⟩
    refine ⟨s.image (Submodule.mkQ S), ?_⟩
    rw [eq_top_iff]
    have hmem_span : ∀ m : M, Submodule.mkQ S m ∈ Submodule.span R[X] (s.image (Submodule.mkQ S) : Set Q) := by
      intro m
      have hm : m ∈ Submodule.span R (s : Set M) := hs.symm ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        have hsmul : Submodule.mkQ S (a • x) = (Polynomial.C a) • Submodule.mkQ S x := by
          rw [← map_smul]
          congr 1
          have h1 : a • x = algebraMap R M a * x := Algebra.smul_def a x
          have h2 : (Polynomial.C a) • x = φ (Polynomial.C a) * x := rfl
          rw [h1, h2]
          simp only [φ, toPS, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
            Polynomial.coe_C]
          rfl
        rw [hsmul]
        exact Submodule.smul_mem _ _ hx
    intro q _
    rcases Submodule.Quotient.mk_surjective S q with ⟨m, rfl⟩
    exact hmem_span m
  have hQ_le : (⊤ : Submodule R[X] Q) ≤
      (Ideal.span {(Polynomial.X : R[X])}) • (⊤ : Submodule R[X] Q) := by
    intro q _
    rcases Submodule.Quotient.mk_surjective S q with ⟨m, rfl⟩
    rcases Ideal.Quotient.mk_surjective m with ⟨g, rfl⟩
    have hsplit : g = PowerSeries.X * PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) g) +
        PowerSeries.C (PowerSeries.constantCoeff g) := by
      ext n
      cases n with
      | zero => simp
      | succ n => simp
    let g' : PowerSeries R := PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) g)
    have hmk : Submodule.mkQ S (Ideal.Quotient.mk I g) =
        (Polynomial.X : R[X]) • Submodule.mkQ S (Ideal.Quotient.mk I g') := by
      rw [hsplit, map_add, map_add]
      have hconst : Submodule.mkQ S (Ideal.Quotient.mk I (PowerSeries.C (PowerSeries.constantCoeff g))) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨Polynomial.C (PowerSeries.constantCoeff g), ?_⟩
        simp [φ, toPS]
      rw [hconst, add_zero, map_mul]
      have hX : φ Polynomial.X = Ideal.Quotient.mk I PowerSeries.X := by simp [φ, toPS]
      change Submodule.mkQ S (Ideal.Quotient.mk I PowerSeries.X * Ideal.Quotient.mk I g') =
        Submodule.mkQ S (φ Polynomial.X * Ideal.Quotient.mk I g')
      rw [hX]
    change Submodule.mkQ S (Ideal.Quotient.mk I g) ∈ _
    rw [hmk]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  obtain ⟨r, hr1, hr0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(Polynomial.X : R[X])}) (⊤ : Submodule R[X] Q) hQ_fg hQ_le
  have hr_const : PowerSeries.constantCoeff (toPS r) = 1 := by
    rw [Ideal.mem_span_singleton] at hr1
    rcases hr1 with ⟨q, hq⟩
    have h0 : (r - 1).coeff 0 = 0 := by
      rw [hq]
      simp
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one_zero, sub_eq_zero] at h0
    simpa [toPS] using h0
  have hu : IsUnit (toPS r) := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hr_const]; exact isUnit_one)
  rcases hu with ⟨u, hu_eq⟩
  intro m
  rcases Ideal.Quotient.mk_surjective m with ⟨g, rfl⟩
  let m' : M := Ideal.Quotient.mk I (↑u⁻¹ * g)
  have hm' : r • Submodule.mkQ S m' = 0 := hr0 _ Submodule.mem_top
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm'
  have hmul : r • m' = Ideal.Quotient.mk I g := by
    change φ r * m' = Ideal.Quotient.mk I g
    simp only [φ, m', RingHom.comp_apply, ← map_mul, ← hu_eq, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hmul] at hm'
  exact hm'

private lemma poly_factor_X_pow {k : Type*} [Field k] (q : k[X]) (hq : q ≠ 0) :
    ∃ (e : ℕ) (r : k[X]), q = Polynomial.X ^ e * r ∧ r.coeff 0 ≠ 0 := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases h0 : q.coeff 0 = 0
    · have hX : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr h0
      rcases hX with ⟨q', hq'⟩
      have hq'0 : q' ≠ 0 := by
        rintro rfl
        simp at hq'
        exact hq hq'
      have hdeg : q'.natDegree < n := by
        rw [← hn, hq', Polynomial.natDegree_X_mul hq'0]
        omega
      obtain ⟨e, r, hr, hr0⟩ := ih q'.natDegree hdeg q' hq'0 rfl
      refine ⟨e + 1, r, ?_, hr0⟩
      rw [hq', hr, pow_succ', mul_assoc]
    · exact ⟨0, q, by simp, h0⟩

private lemma exists_lift_poly_coeff_zero_one (𝔪 : Ideal R)
    (r : (R ⧸ 𝔪)[X]) (hr0 : r.coeff 0 = 1) :
    ∃ r' : R[X], r'.map (Ideal.Quotient.mk 𝔪) = r ∧ r'.coeff 0 = 1 := by
  let lift : (R ⧸ 𝔪) → R := fun x => (Ideal.Quotient.mk_surjective x).choose
  have hlift : ∀ x, Ideal.Quotient.mk 𝔪 (lift x) = x :=
    fun x => (Ideal.Quotient.mk_surjective x).choose_spec
  let r' : R[X] := Polynomial.C 1 +
    ∑ i ∈ r.support.erase 0, Polynomial.C (lift (r.coeff i)) * Polynomial.X ^ i
  refine ⟨r', ?_, ?_⟩
  · ext n
    simp only [r', Polynomial.map_add, Polynomial.map_C, map_one, Polynomial.map_one,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hn : n = 0
    · subst hn
      rw [Polynomial.coeff_one_zero, hr0]
      have hsum0 : ∑ x ∈ r.support.erase 0,
          (Ideal.Quotient.mk 𝔪) (lift (r.coeff x)) * (if (0 : ℕ) = x then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
        simp [Ne.symm hb0]
      rw [hsum0, add_zero]
    · rw [Polynomial.coeff_one, if_neg hn, zero_add]
      rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte, mul_one, hlift]
      · intro b _ hbn
        simp [Ne.symm hbn]
      · intro hn_not
        have hnot : n ∉ r.support := by
          intro hmem
          exact hn_not (Finset.mem_erase.mpr ⟨hn, hmem⟩)
        rw [Polynomial.notMem_support_iff.mp hnot]
        simp only [↓reduceIte, mul_one]
        exact hlift 0
  · simp only [r', Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hsum0 : ∑ x ∈ r.support.erase 0, lift (r.coeff x) * (if (0 : ℕ) = x then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      simp [Ne.symm hb0]
    rw [hsum0, add_zero]

private lemma exists_poly_mul_unit_coeff_not_mem (f : PowerSeries R)
    [Module.Finite R (PowerSeries R ⧸ Ideal.span {f})]
    (𝔪 : Ideal R) [h𝔪 : 𝔪.IsMaximal] :
    ∃ (w : R[X]) (h : PowerSeries R), (w : PowerSeries R) = f * h ∧ PowerSeries.constantCoeff h ∉ 𝔪 := by
  let I : Ideal (PowerSeries R) := Ideal.span {f}
  let M := PowerSeries R ⧸ I
  let toPS : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  let φ : R[X] →+* M := (Ideal.Quotient.mk I).comp toPS
  have hφ_surj : Function.Surjective φ := poly_to_quot_surjective f
  let xbar : M := Ideal.Quotient.mk I PowerSeries.X
  have : Algebra.IsIntegral R M := Algebra.IsIntegral.of_finite R M
  have hint : IsIntegral R xbar := Algebra.IsIntegral.isIntegral xbar
  rcases hint with ⟨p, hp_monic, hp_eval⟩
  have hφ_eq_aeval : ∀ g : R[X], φ g = Polynomial.aeval xbar g := fun g => mk_coe_eq_aeval f g
  have hp_zero : φ p = 0 := by rw [hφ_eq_aeval, Polynomial.aeval_def, hp_eval]
  -- Quotient M by I_𝔪 = Ideal.map (algebraMap R M) 𝔪
  let I𝔪 : Ideal M := Ideal.map (algebraMap R M) 𝔪
  let ι : (R ⧸ 𝔪) →+* (M ⧸ I𝔪) :=
    Ideal.Quotient.lift 𝔪 ((Ideal.Quotient.mk I𝔪).comp (algebraMap R M)) (fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  let ψ : (R ⧸ 𝔪)[X] →+* (M ⧸ I𝔪) := Polynomial.eval₂RingHom ι (Ideal.Quotient.mk I𝔪 xbar)
  have hψ_map : ∀ g : R[X], ψ (g.map (Ideal.Quotient.mk 𝔪)) = Ideal.Quotient.mk I𝔪 (φ g) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n a =>
      rw [Polynomial.map_monomial, hφ_eq_aeval, Polynomial.aeval_monomial]
      change Polynomial.eval₂ ι (Ideal.Quotient.mk I𝔪 xbar) (Polynomial.monomial n (Ideal.Quotient.mk 𝔪 a)) = _
      rw [Polynomial.eval₂_monomial]
      simp only [ι, Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul, map_pow]
  have hψ_surj : Function.Surjective ψ := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨m, rfl⟩
    rcases hφ_surj m with ⟨g, rfl⟩
    exact ⟨g.map (Ideal.Quotient.mk 𝔪), hψ_map g⟩
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let K : Ideal (R ⧸ 𝔪)[X] := RingHom.ker ψ
  obtain ⟨q, hq_span⟩ := IsPrincipalIdealRing.principal K
  change K = Ideal.span {q} at hq_span
  have hp_mem_K : p.map (Ideal.Quotient.mk 𝔪) ∈ K := by
    rw [RingHom.mem_ker, hψ_map, hp_zero, map_zero]
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, Ideal.span_singleton_zero] at hq_span
    have hp0 : p.map (Ideal.Quotient.mk 𝔪) = 0 := by
      simpa [hq_span] using hp_mem_K
    have hp_m : (p.map (Ideal.Quotient.mk 𝔪)).Monic := hp_monic.map _
    exact hp_m.ne_zero hp0
  obtain ⟨e, r, hq_eq, hr0⟩ := poly_factor_X_pow q hq_ne
  let r₁ : (R ⧸ 𝔪)[X] := Polynomial.C (r.coeff 0)⁻¹ * r
  have hr₁_0 : r₁.coeff 0 = 1 := by
    simp [r₁, inv_mul_cancel₀ hr0]
  obtain ⟨r', hr'_map, hr'_0⟩ := exists_lift_poly_coeff_zero_one 𝔪 r₁ hr₁_0
  have hr'_unit : IsUnit (toPS r') :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [toPS, hr'_0])
  have hψ_r₁_unit : IsUnit (ψ r₁) := by
    rw [← hr'_map, hψ_map]
    exact hr'_unit.map ((Ideal.Quotient.mk I𝔪).comp (Ideal.Quotient.mk I))
  rcases hψ_r₁_unit with ⟨u, hu⟩
  rcases hψ_surj (↑u⁻¹ : M ⧸ I𝔪) with ⟨s, hs⟩
  have hmemK : r₁ * s - 1 ∈ K := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, ← hu, hs, Units.mul_inv, sub_self]
  rw [hq_span, Ideal.mem_span_singleton] at hmemK
  have hr_dvd_1 : r ∣ 1 := by
    have hr_dvd_q : r ∣ q := ⟨Polynomial.X ^ e, by rw [hq_eq, mul_comm]⟩
    have hr_dvd_sub : r ∣ r₁ * s - 1 := dvd_trans hr_dvd_q hmemK
    have hr_dvd_mul : r ∣ r₁ * s :=
      ⟨Polynomial.C (r.coeff 0)⁻¹ * s, by simp [r₁, mul_left_comm, mul_comm]⟩
    have := dvd_sub hr_dvd_mul hr_dvd_sub
    simpa using this
  have hK_eq_Xe : K = Ideal.span {Polynomial.X ^ e} := by
    rw [hq_span, hq_eq]
    exact Ideal.span_singleton_mul_right_unit (isUnit_of_dvd_one hr_dvd_1) _
  -- Show f.coeff i ∈ 𝔪 for all i < e
  have hf_mem : ∀ i < e, PowerSeries.coeff i f ∈ 𝔪 := by
    have hsplit : f = PowerSeries.X ^ e * PowerSeries.mk (fun n => PowerSeries.coeff (n + e) f) +
        toPS (PowerSeries.trunc e f) := by
      ext n
      by_cases hn : n < e
      · simp [toPS, PowerSeries.coeff_X_pow_mul', hn, PowerSeries.coeff_trunc]
      · have hge : e ≤ n := le_of_not_gt hn
        simp [toPS, PowerSeries.coeff_X_pow_mul', hn, hge, PowerSeries.coeff_trunc]
    let π : PowerSeries R →+* (M ⧸ I𝔪) := (Ideal.Quotient.mk I𝔪).comp (Ideal.Quotient.mk I)
    have hπf : π f = 0 := by
      have hf0 : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp [π, hf0]
    have hπXe : π (PowerSeries.X ^ e) = 0 := by
      have hXeK : (Polynomial.X : (R ⧸ 𝔪)[X]) ^ e ∈ K := by
        rw [hK_eq_Xe]
        exact Ideal.subset_span rfl
      have h1 : ψ ((Polynomial.X ^ e : R[X]).map (Ideal.Quotient.mk 𝔪)) = 0 := by
        rw [Polynomial.map_pow, Polynomial.map_X]
        exact RingHom.mem_ker.mp hXeK
      rw [hψ_map] at h1
      simpa [π, φ, toPS] using h1
    have htrunc_K : (PowerSeries.trunc e f).map (Ideal.Quotient.mk 𝔪) ∈ K := by
      rw [RingHom.mem_ker, hψ_map]
      have h2 := congrArg π hsplit
      rw [hπf, map_add, map_mul, hπXe] at h2
      have h3 : (0 : M ⧸ I𝔪) * π (PowerSeries.mk (fun n => PowerSeries.coeff (n + e) f)) = 0 := by
        rw [← map_zero π, ← map_mul, zero_mul, map_zero]
      rw [h3, zero_add] at h2
      exact h2.symm
    rw [hK_eq_Xe, Ideal.mem_span_singleton] at htrunc_K
    rcases htrunc_K with ⟨t, ht⟩
    intro i hi
    have hci : ((PowerSeries.trunc e f).map (Ideal.Quotient.mk 𝔪)).coeff i = 0 := by
      rw [ht, Polynomial.coeff_X_pow_mul']
      simp [hi]
    rw [Polynomial.coeff_map, PowerSeries.coeff_trunc, if_pos hi] at hci
    exact Ideal.Quotient.eq_zero_iff_mem.mp hci
  -- Now let T be the R-submodule of M spanned by 1, xbar, ..., xbar^(e-1)
  let T : Submodule R M := Submodule.span R (Set.range (fun i : Fin e => xbar ^ (i : ℕ)))
  have hQ_le : (⊤ : Submodule R (M ⧸ T)) ≤ 𝔪 • (⊤ : Submodule R (M ⧸ T)) := by
    intro q_elt _
    rcases Submodule.Quotient.mk_surjective T q_elt with ⟨m, rfl⟩
    rcases hψ_surj (Ideal.Quotient.mk I𝔪 m) with ⟨g, hg⟩
    let rg : (R ⧸ 𝔪)[X] := g %ₘ (Polynomial.X ^ e)
    have hrg_mod : ψ rg = Ideal.Quotient.mk I𝔪 m := by
      have hdiv : g = Polynomial.X ^ e * (g /ₘ (Polynomial.X ^ e)) + rg :=
        (Polynomial.modByMonic_add_div g (Polynomial.X ^ e)).symm.trans (add_comm _ _)
      have hXe0 : ψ (Polynomial.X ^ e) = 0 :=
        RingHom.mem_ker.mp (show (Polynomial.X : (R ⧸ 𝔪)[X]) ^ e ∈ K by
          rw [hK_eq_Xe]; exact Ideal.subset_span rfl)
      rw [← hg, hdiv, map_add, map_mul, hXe0]
      have h3 : (0 : M ⧸ I𝔪) * ψ (g /ₘ (Polynomial.X ^ e)) = 0 := by
        rw [← map_zero ψ, ← map_mul, zero_mul, map_zero]
      rw [h3, zero_add]
    let lift : (R ⧸ 𝔪) → R := fun x => (Ideal.Quotient.mk_surjective x).choose
    have hlift : ∀ x, Ideal.Quotient.mk 𝔪 (lift x) = x :=
      fun x => (Ideal.Quotient.mk_surjective x).choose_spec
    let t_poly : R[X] := ∑ i : Fin e, Polynomial.C (lift (rg.coeff i.val)) * Polynomial.X ^ i.val
    have ht_map : t_poly.map (Ideal.Quotient.mk 𝔪) = rg := by
      ext n
      simp only [t_poly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hn : n < e
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp [hlift]
        · intro b _ hbn
          have : b.val ≠ n := fun h => hbn (Fin.ext h)
          simp [Ne.symm this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : rg.coeff n = 0 := by
          by_cases hrg0 : rg = 0
          · simp [hrg0]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hdeg : rg.degree < (Polynomial.X ^ e : (R ⧸ 𝔪)[X]).degree :=
              Polynomial.degree_modByMonic_lt g (Polynomial.monic_X_pow e)
            rw [Polynomial.degree_X_pow] at hdeg
            have hlt : rg.natDegree < e := by
              rw [Polynomial.degree_eq_natDegree hrg0] at hdeg
              exact_mod_cast hdeg
            omega
        rw [h0]
        apply Finset.sum_eq_zero
        intro b _
        have : n ≠ b.val := by omega
        simp [this]
    have ht_mem_T : φ t_poly ∈ T := by
      rw [hφ_eq_aeval]
      simp only [t_poly, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        ← Algebra.smul_def]
      exact Submodule.sum_mem T (fun i _ => Submodule.smul_mem T _ (Submodule.subset_span ⟨i, rfl⟩))
    have hdiff_mem : m - φ t_poly ∈ I𝔪 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hψ_map, ht_map, hrg_mod, sub_self]
    have hI𝔪_le : ∀ z ∈ I𝔪, z ∈ 𝔪 • (⊤ : Submodule R M) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨a, ha, rfl⟩
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul m₁ x _ hx =>
        refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
        · change m₁ * (a • y) ∈ 𝔪 • (⊤ : Submodule R M)
          rw [mul_smul_comm]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        · change m₁ * (x₁ + x₂) ∈ 𝔪 • (⊤ : Submodule R M)
          rw [mul_add]
          exact Submodule.add_mem _ h₁ h₂
    have hdiff_smul := hI𝔪_le _ hdiff_mem
    have hmk_eq : Submodule.mkQ T m = Submodule.mkQ T (m - φ t_poly) := by
      rw [map_sub]
      have : Submodule.mkQ T (φ t_poly) = 0 := (Submodule.Quotient.mk_eq_zero T).mpr ht_mem_T
      rw [this, sub_zero]
    change Submodule.mkQ T m ∈ 𝔪 • (⊤ : Submodule R (M ⧸ T))
    rw [hmk_eq]
    refine Submodule.smul_induction_on hdiff_smul (fun a ha y _ => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
    · rw [map_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
  have hQ_fg : (⊤ : Submodule R (M ⧸ T)).FG := Module.Finite.fg_top
  obtain ⟨s, hs1, hs0⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      𝔪 (⊤ : Submodule R (M ⧸ T)) hQ_fg hQ_le
  have hs_not_mem : s ∉ 𝔪 := by
    intro hs_mem
    have h1 : (1 : R) ∈ 𝔪 := by
      have := 𝔪.sub_mem hs_mem hs1
      simpa using this
    exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one)
  have hsx : s • (xbar ^ e) ∈ T := by
    have h0 := hs0 (Submodule.mkQ T (xbar ^ e)) Submodule.mem_top
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  rw [Submodule.mem_span_range_iff_exists_fun] at hsx
  rcases hsx with ⟨c, hc⟩
  let w : R[X] := Polynomial.C s * Polynomial.X ^ e - ∑ i : Fin e, Polynomial.C (c i) * Polynomial.X ^ i.val
  have hw_zero : φ w = 0 := by
    rw [hφ_eq_aeval]
    simp only [w, map_sub, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_sum,
      ← Algebra.smul_def, hc, sub_self]
  have hw_mem : toPS w ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hw_zero
  rw [Ideal.mem_span_singleton] at hw_mem
  rcases hw_mem with ⟨h, hh⟩
  refine ⟨w, h, hh, ?_⟩
  have hw_ce : PowerSeries.coeff e (toPS w) = s := by
    simp only [toPS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, w,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
      Polynomial.finsetSum_coeff]
    have hsum0 : ∑ x : Fin e, c x * (if e = x.val then (1 : R) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have : e ≠ x.val := ne_of_gt x.isLt
      simp [this]
    rw [hsum0, sub_zero]
  have hprod_ce := PowerSeries.coeff_mul e f h
  have hsum_split : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 h) -
      PowerSeries.coeff e f * PowerSeries.constantCoeff h ∈ 𝔪 := by
    have he_mem : (e, 0) ∈ Finset.HasAntidiagonal.antidiagonal e := by simp
    rw [← Finset.add_sum_erase _ _ he_mem]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, add_sub_cancel_left]
    apply 𝔪.sum_mem
    intro p hp
    have hne : p ≠ (e, 0) := (Finset.mem_erase.mp hp).1
    have hsum_e : p.1 + p.2 = e := by simpa using (Finset.mem_erase.mp hp).2
    have hp1_lt : p.1 < e := by
      by_contra hge
      have h1 : p.1 = e := by omega
      have h2 : p.2 = 0 := by omega
      exact hne (Prod.ext h1 h2)
    exact 𝔪.mul_mem_right _ (hf_mem p.1 hp1_lt)
  rw [← hprod_ce, ← hh, hw_ce] at hsum_split
  intro hh0_mem
  have hprod_mem : PowerSeries.coeff e f * PowerSeries.constantCoeff h ∈ 𝔪 :=
    𝔪.mul_mem_left _ hh0_mem
  have hs_mem : s ∈ 𝔪 := by
    have := 𝔪.add_mem hsum_split hprod_mem
    simpa using this
  exact hs_not_mem hs_mem

end MainProof

end OMA.P231949

open OMA.P231949 Polynomial PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_231949.main := by
  intro R _ f hfin _
  let I : Ideal (PowerSeries R) := Ideal.span {f}
  let M := PowerSeries R ⧸ I
  let xbar : M := Ideal.Quotient.mk I PowerSeries.X
  have : Algebra.IsIntegral R M := Algebra.IsIntegral.of_finite R M
  have hint : IsIntegral R xbar := Algebra.IsIntegral.isIntegral xbar
  rcases hint with ⟨p, hp_monic, hp_eval⟩
  have hp_mem : (p : PowerSeries R) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, mk_coe_eq_aeval, Polynomial.aeval_def, hp_eval]
  rw [Ideal.mem_span_singleton] at hp_mem
  rcases hp_mem with ⟨g, hg⟩
  let H0 : Ideal R :=
    { carrier := { r : R | ∃ (w : R[X]) (h : PowerSeries R),
        (w : PowerSeries R) = f * h ∧ PowerSeries.constantCoeff h = r }
      add_mem' := by
        rintro _ _ ⟨w₁, h₁, hw₁, rfl⟩ ⟨w₂, h₂, hw₂, rfl⟩
        exact ⟨w₁ + w₂, h₁ + h₂, by simp [hw₁, hw₂, mul_add], map_add _ _ _⟩
      zero_mem' := ⟨0, 0, by simp, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨w, h, hw, rfl⟩
        refine ⟨Polynomial.C c * w, PowerSeries.C c * h, ?_, by simp⟩
        rw [Polynomial.coe_mul, Polynomial.coe_C, hw]
        ring }
  have hH0_top : H0 = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal H0 hne
    obtain ⟨w, h, hw, hh0⟩ := exists_poly_mul_unit_coeff_not_mem f 𝔪
    exact hh0 (hle ⟨w, h, hw, rfl⟩)
  have h1_mem : (1 : R) ∈ H0 := hH0_top.symm ▸ Submodule.mem_top
  rcases h1_mem with ⟨w, h, hw, hh0⟩
  let N : ℕ := w.natDegree + 1
  let α : R[X] := Polynomial.X ^ N * p + w
  have hXp_monic : (Polynomial.X ^ N * p).Monic := (Polynomial.monic_X_pow N).mul hp_monic
  have hα_monic : α.Monic := by
    by_cases hsub : Subsingleton R
    · rw [Polynomial.Monic, Polynomial.leadingCoeff]; exact Subsingleton.elim _ _
    · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
      apply hXp_monic.add_of_left
      have hlc : (Polynomial.X ^ N : R[X]).leadingCoeff * p.leadingCoeff ≠ 0 := by
        simp [hp_monic.leadingCoeff]
      have hdeg_Xp : (Polynomial.X ^ N * p).degree = ↑(N + p.natDegree) := by
        rw [Polynomial.degree_mul' hlc, Polynomial.degree_X_pow,
          Polynomial.degree_eq_natDegree hp_monic.ne_zero]
        norm_cast
      rw [hdeg_Xp]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast (show w.natDegree < N + p.natDegree by omega))
  let u : PowerSeries R := PowerSeries.X ^ N * g + h
  have hu_const : PowerSeries.constantCoeff u = 1 := by
    have hN : N ≠ 0 := Nat.succ_ne_zero _
    simp [u, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hN, hh0]
  have hu_unit : IsUnit u :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu_const]; exact isUnit_one)
  have hα_eq : (α : PowerSeries R) = f * u := by
    simp only [α, u, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      hg, hw]
    ring
  refine ⟨α, hα_monic, ?_⟩
  rw [hα_eq]
  exact (Ideal.span_singleton_mul_right_unit hu_unit f).symm
