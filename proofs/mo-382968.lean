import OMAStatements.S_mo_382968

namespace OMA.Mo382968

open CategoryTheory Abelian Module RingTheory.Sequence
open scoped Pointwise

noncomputable section

abbrev R := OMA.S_mo_382968.Iwasawa 2 2
abbrev S := MvPowerSeries (Fin 2) (ZMod 2)
abbrev P1 := MvPowerSeries (Fin 1) (ZMod 2)

lemma two_ne_zero_R : (2 : R) ≠ 0 := by
  intro h
  have h0 : MvPowerSeries.constantCoeff (2 : R) = 0 := by rw [h, map_zero]
  simp only [map_ofNat] at h0
  exact absurd h0 (by norm_num)

lemma two_nonunit_R : ¬ IsUnit (2 : R) := by
  intro h
  have hu : IsUnit (MvPowerSeries.constantCoeff (2 : R)) :=
    MvPowerSeries.isUnit_constantCoeff _ h
  simp only [map_ofNat] at hu
  exact PadicInt.p_nonunit (p := 2) hu

def phi : R →+* S :=
  MvPowerSeries.map (σ := Fin 2) PadicInt.toZMod

lemma ker_phi : RingHom.ker phi = Ideal.span {(2 : R)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    have hcoeff : ∀ n : Fin 2 →₀ ℕ, ∃ c : ℤ_[2], MvPowerSeries.coeff n f = 2 * c := by
      intro n
      have hn : PadicInt.toZMod (MvPowerSeries.coeff n f) = 0 := by
        have := congrArg (MvPowerSeries.coeff n) hf
        simpa [phi, MvPowerSeries.coeff_map] using this
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton] at hn
      exact hn
    choose g hg using hcoeff
    let g' : R := fun n => g n
    refine ⟨g', ?_⟩
    ext n
    have h2g : (2 : R) * g' = g' + g' := two_mul g'
    rw [h2g, map_add]
    change MvPowerSeries.coeff n f = g n + g n
    rw [hg n, two_mul]
  · rintro ⟨g, rfl⟩
    rw [map_mul]
    have h2 : phi (2 : R) = 0 := by
      rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]
      ext n
      change MvPowerSeries.coeff n (1 : S) + MvPowerSeries.coeff n (1 : S) = 0
      classical
      rw [MvPowerSeries.coeff_one]
      split_ifs <;> decide
    rw [h2, zero_mul]

lemma phi_surjective : Function.Surjective phi := by
  intro s
  refine ⟨fun n => ((s n).val : ℤ_[2]), ?_⟩
  ext n
  change PadicInt.toZMod ((s n).val : ℤ_[2]) = s n
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma smul_top_eq_span {T : Type*} [CommRing T] (r : T) :
    (r • (⊤ : Submodule T T)) = Ideal.span {r} := by
  rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]

def quotTwoEquivS : (R ⧸ Ideal.ofList [(2 : R)]) ≃+* S :=
  (Ideal.quotEquivOfEq (by rw [Ideal.ofList_singleton, ker_phi])).trans
    (RingHom.quotientKerEquivOfSurjective phi_surjective)

def quotSMulTwoAddEquivS : QuotSMulTop (2 : R) R ≃+ S :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [smul_top_eq_span, ← Ideal.ofList_singleton])).toAddEquiv.trans
    quotTwoEquivS.toAddEquiv

lemma quotSMulTwoAddEquivS_mk (x : R) :
    quotSMulTwoAddEquivS (Submodule.Quotient.mk x) = phi x :=
  rfl

def psi1 : S →+* P1 :=
  (PowerSeries.constantCoeff (R := P1)).comp (MvPowerSeries.finSuccEquiv (ZMod 2) 1).toRingHom

lemma psi1_X1 : psi1 (MvPowerSeries.X 1) = MvPowerSeries.X 0 := by
  change PowerSeries.constantCoeff
    (MvPowerSeries.finSuccEquiv (ZMod 2) 1 (MvPowerSeries.X (Fin.succ 0))) = _
  rw [MvPowerSeries.finSuccEquiv_X_succ, PowerSeries.constantCoeff_C]

lemma ker_psi1 : RingHom.ker psi1 = Ideal.span {(MvPowerSeries.X 0 : S)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change PowerSeries.constantCoeff (MvPowerSeries.finSuccEquiv (ZMod 2) 1 f) = 0 ↔ _
  rw [← PowerSeries.X_dvd_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(MvPowerSeries.finSuccEquiv (ZMod 2) 1).symm q, ?_⟩
    apply (MvPowerSeries.finSuccEquiv (ZMod 2) 1).injective
    simpa [MvPowerSeries.finSuccEquiv_X_zero] using hq
  · rintro ⟨q, rfl⟩
    rw [map_mul, MvPowerSeries.finSuccEquiv_X_zero]
    exact dvd_mul_right _ _

lemma psi1_surjective : Function.Surjective psi1 := by
  intro p
  refine ⟨(MvPowerSeries.finSuccEquiv (ZMod 2) 1).symm (PowerSeries.C p), ?_⟩
  change PowerSeries.constantCoeff (MvPowerSeries.finSuccEquiv (ZMod 2) 1
    ((MvPowerSeries.finSuccEquiv (ZMod 2) 1).symm (PowerSeries.C p))) = p
  simp

def quotSMulX0EquivP1 : QuotSMulTop (MvPowerSeries.X 0 : S) S ≃+ P1 :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [smul_top_eq_span, ← ker_psi1])).toAddEquiv.trans
    (RingHom.quotientKerEquivOfSurjective psi1_surjective).toAddEquiv

lemma quotSMulX0EquivP1_mk (x : S) :
    quotSMulX0EquivP1 (Submodule.Quotient.mk x) = psi1 x :=
  rfl

def psi2 : P1 →+* ZMod 2 :=
  MvPowerSeries.constantCoeff (σ := Fin 1) (R := ZMod 2)

lemma ker_psi2 : RingHom.ker psi2 = Ideal.span {(MvPowerSeries.X 0 : P1)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, MvPowerSeries.X_dvd_iff]
  constructor
  · intro hf m hm
    have hm0 : m = 0 := Finsupp.ext fun j => by
      rw [Fin.eq_zero j]
      exact hm
    subst hm0
    simpa [psi2] using hf
  · intro h
    simpa [psi2] using h 0 rfl

lemma psi2_surjective : Function.Surjective psi2 := by
  intro z
  exact ⟨MvPowerSeries.C (σ := Fin 1) z, by simp [psi2]⟩

def quotSMulX0P1EquivZMod : QuotSMulTop (MvPowerSeries.X 0 : P1) P1 ≃+ ZMod 2 :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [smul_top_eq_span, ← ker_psi2])).toAddEquiv.trans
    (RingHom.quotientKerEquivOfSurjective psi2_surjective).toAddEquiv

lemma isSMulRegular_of_noZeroDivisors {T : Type*} [Ring T] [NoZeroDivisors T] {r : T}
    (hr : r ≠ 0) : IsSMulRegular T r :=
  IsSMulRegular.of_right_eq_zero_of_smul fun _ hx => (mul_eq_zero.mp hx).resolve_left hr

lemma mv_X_ne_zero {σ T : Type*} [Semiring T] [Nontrivial T] (i : σ) :
    (MvPowerSeries.X i : MvPowerSeries σ T) ≠ 0 := by
  classical
  intro h
  have h0 := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simp at h0

lemma isRegular_P1 : IsRegular P1 [(MvPowerSeries.X 0 : P1)] := by
  refine IsRegular.cons (isSMulRegular_of_noZeroDivisors (mv_X_ne_zero 0)) ?_
  refine ⟨IsWeaklyRegular.nil _ _, fun h => ?_⟩
  rw [Ideal.ofList_nil, Submodule.bot_smul, eq_comm, subsingleton_iff_bot_eq_top] at h
  have hsub : Subsingleton (QuotSMulTop (MvPowerSeries.X 0 : P1) P1) :=
    (Submodule.subsingleton_iff P1).mp h
  exact one_ne_zero (quotSMulX0P1EquivZMod.symm.injective (Subsingleton.elim _ _))

lemma isRegular_S :
    IsRegular S [(MvPowerSeries.X 0 : S), MvPowerSeries.X 1] := by
  refine IsRegular.cons (isSMulRegular_of_noZeroDivisors (mv_X_ne_zero 0)) ?_
  refine (quotSMulX0EquivP1.isRegular_congr ?_).mpr isRegular_P1
  refine List.Forall₂.cons (fun x => ?_) List.Forall₂.nil
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change quotSMulX0EquivP1 (Submodule.Quotient.mk (MvPowerSeries.X 1 * y)) =
    MvPowerSeries.X 0 * quotSMulX0EquivP1 (Submodule.Quotient.mk y)
  rw [quotSMulX0EquivP1_mk, quotSMulX0EquivP1_mk, map_mul, psi1_X1]

lemma isRegular_R_three :
    IsRegular R [(2 : R), MvPowerSeries.X 0, MvPowerSeries.X 1] := by
  refine IsRegular.cons (isSMulRegular_of_noZeroDivisors two_ne_zero_R) ?_
  refine (quotSMulTwoAddEquivS.isRegular_congr ?_).mpr isRegular_S
  refine List.Forall₂.cons (fun x => ?_) (List.Forall₂.cons (fun x => ?_) List.Forall₂.nil)
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change quotSMulTwoAddEquivS (Submodule.Quotient.mk (MvPowerSeries.X 0 * y)) =
      MvPowerSeries.X 0 * quotSMulTwoAddEquivS (Submodule.Quotient.mk y)
    rw [quotSMulTwoAddEquivS_mk, quotSMulTwoAddEquivS_mk, map_mul]
    simp [phi]
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change quotSMulTwoAddEquivS (Submodule.Quotient.mk (MvPowerSeries.X 1 * y)) =
      MvPowerSeries.X 1 * quotSMulTwoAddEquivS (Submodule.Quotient.mk y)
    rw [quotSMulTwoAddEquivS_mk, quotSMulTwoAddEquivS_mk, map_mul]
    simp [phi]

lemma isRegular_R_two : IsRegular R [(2 : R)] := by
  refine IsRegular.cons (isSMulRegular_of_noZeroDivisors two_ne_zero_R) ?_
  refine ⟨IsWeaklyRegular.nil _ _, fun h => ?_⟩
  rw [Ideal.ofList_nil, Submodule.bot_smul, eq_comm, subsingleton_iff_bot_eq_top] at h
  have hsub : Subsingleton (QuotSMulTop (2 : R) R) := (Submodule.subsingleton_iff R).mp h
  have h01 : (1 : S) = 0 := quotSMulTwoAddEquivS.symm.injective (Subsingleton.elim _ _)
  have h01' := congrArg (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ZMod 2)) h01
  simp at h01'

end

end OMA.Mo382968

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382968.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := OMA.Mo382968.R
  let I2 : Ideal R := Ideal.ofList [(2 : R)]
  let I3 : Ideal R := Ideal.ofList [(2 : R), MvPowerSeries.X 0, MvPowerSeries.X 1]
  have hle : (I2 : Submodule R R) ≤ (I3 : Submodule R R) := by
    change Ideal.ofList [(2 : R)] ≤ Ideal.ofList [(2 : R), MvPowerSeries.X 0, MvPowerSeries.X 1]
    rw [Ideal.ofList_singleton, Ideal.ofList_cons]
    exact le_sup_left
  let f : (R ⧸ I2) →ₗ[R] (R ⧸ I3) := Submodule.factor hle
  let S_cx := f.shortComplexKer
  have hS : S_cx.ShortExact := LinearMap.shortExact_shortComplexKer (Submodule.factor_surjective hle)
  have : Module.Finite R (R ⧸ I2) := Module.Finite.quotient R I2
  have hfinA : Module.Finite R S_cx.X₁ := inferInstance
  have htorA : Module.IsTorsion R S_cx.X₁ := by
    intro w
    refine ⟨⟨(2 : R), mem_nonZeroDivisors_of_ne_zero OMA.Mo382968.two_ne_zero_R⟩, ?_⟩
    ext
    rcases w with ⟨q, _⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (2 : R) • Submodule.Quotient.mk x = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right x I2 (Ideal.subset_span (by simp))
  have hspec := hmain 2 2 (by decide) S_cx.X₁ hfinA htorA
  have hno : ¬ (∃ (w : S_cx.X₁) (a b : R),
      w ≠ 0 ∧ IsRelPrime a b ∧ a • w = 0 ∧ b • w = 0) := by
    rintro ⟨w, a, b, hw0, hab, haw, hbw⟩
    have hw_val : (w.val : R ⧸ I2) ≠ 0 := fun h0 => hw0 (Subtype.ext h0)
    have hmul : ∀ r : R, r • w = 0 → (2 : R) ∣ r := by
      intro r hr
      have hr0 : (Ideal.Quotient.mk I2 r) * (w.val : R ⧸ I2) = 0 := congrArg Subtype.val hr
      have hS0 : OMA.Mo382968.quotTwoEquivS (Ideal.Quotient.mk I2 r) *
          OMA.Mo382968.quotTwoEquivS (w.val : R ⧸ I2) = 0 := by
        rw [← map_mul, hr0, map_zero]
      rcases mul_eq_zero.mp hS0 with hrq | hwq
      · have hrq' : Ideal.Quotient.mk I2 r = 0 :=
          OMA.Mo382968.quotTwoEquivS.injective (by simpa using hrq)
        rw [Ideal.Quotient.eq_zero_iff_mem] at hrq'
        dsimp only [I2] at hrq'
        rw [Ideal.ofList_singleton, Ideal.mem_span_singleton] at hrq'
        exact hrq'
      · exfalso
        exact hw_val (OMA.Mo382968.quotTwoEquivS.injective (by simpa using hwq))
    exact OMA.Mo382968.two_nonunit_R (hab (hmul a haw) (hmul b hbw))
  have hpd_gt : 1 < CategoryTheory.projectiveDimension S_cx.X₁ := by
    by_contra hle1
    have hle1' : CategoryTheory.projectiveDimension S_cx.X₁ ≤ (1 : ℕ) := by
      simpa using not_lt.mp hle1
    have hlt2 : CategoryTheory.HasProjectiveDimensionLT S_cx.X₁ 2 :=
      (CategoryTheory.projectiveDimension_le_iff S_cx.X₁ 1).mp hle1'
    have hpdQ : CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ I2)) = (1 : ℕ) := by
      have eQ := (Shrink.linearEquiv.{0} R (R ⧸ I2)).symm.toModuleIso
      rw [CategoryTheory.projectiveDimension_eq_of_iso eQ]
      simpa using ModuleCat.projectiveDimension_quotient_eq_length [(2 : R)]
        OMA.Mo382968.isRegular_R_two
    have hlt3Q : CategoryTheory.HasProjectiveDimensionLT S_cx.X₂ 3 := by
      rw [← CategoryTheory.projectiveDimension_lt_iff]
      change CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ I2)) < ((3 : ℕ) : WithBot ℕ∞)
      rw [hpdQ]
      decide
    have hlt3K : CategoryTheory.HasProjectiveDimensionLT S_cx.X₃ 3 :=
      hS.hasProjectiveDimensionLT_X₃ 2 hlt2 hlt3Q
    have hpdK : CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ I3)) = (3 : ℕ) := by
      have eK := (Shrink.linearEquiv.{0} R (R ⧸ I3)).symm.toModuleIso
      rw [CategoryTheory.projectiveDimension_eq_of_iso eK]
      simpa using ModuleCat.projectiveDimension_quotient_eq_length
        [(2 : R), MvPowerSeries.X 0, MvPowerSeries.X 1] OMA.Mo382968.isRegular_R_three
    rw [← CategoryTheory.projectiveDimension_lt_iff] at hlt3K
    change CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ I3)) < ((3 : ℕ) : WithBot ℕ∞) at hlt3K
    rw [hpdK] at hlt3K
    exact absurd hlt3K (by decide)
  exact hno (hspec.mpr hpd_gt)
