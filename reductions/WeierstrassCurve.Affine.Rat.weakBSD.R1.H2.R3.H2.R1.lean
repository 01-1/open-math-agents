import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1

/- A rational curve acquires a nonzero point of order two over a field of degree one or three. -/
open Classical in
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (hK : NumberField K),
      letI := hK
      let EK := E.baseChange K
      (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) ∧
      ∃ P : EK.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0

/- Finiteness for those base changes that admit a rational two-isogeny. -/
open Classical in
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      {y : (E.baseChange K).tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • y = 0}.Finite

/- Restriction and corestriction compose to multiplication by the extension degree. -/
def H3 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich)
        (cor : (E.baseChange K).tateShafarevich →+ E.tateShafarevich),
        ∀ x, cor (res x) = Module.finrank ℚ K • x

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma kill_at_larger_power {n N : ℕ} {a : A} (h : (2 ^ n : ℕ) • a = 0) (le : n ≤ N) :
    (2 ^ N : ℕ) • a = 0 := by
  rw [← Nat.sub_add_cancel le, pow_add, mul_smul, h, smul_zero]

lemma finite_primary_of_transfer {d : ℕ} (hd : Nat.Coprime d 2)
    (res : A →+ B) (cor : B →+ A) (hcomp : ∀ a, cor (res a) = d • a)
    (hfin : {y : B | ∃ n : ℕ, (2 ^ n : ℕ) • y = 0}.Finite) :
    {x : A | ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}.Finite := by
  let f : {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} →
      {y : B // ∃ n : ℕ, (2 ^ n : ℕ) • y = 0} := fun x =>
    ⟨res x.val, by
      obtain ⟨n, hn⟩ := x.property
      exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩⟩
  have inj : Function.Injective f := by
    intro x y hxy
    have hres : res x.val = res y.val := congrArg Subtype.val hxy
    have hdxy : d • (x.val - y.val) = 0 := by
      rw [nsmul_sub, ← hcomp, ← hcomp, hres, sub_self]
    obtain ⟨n, hn⟩ := x.property
    obtain ⟨m, hm⟩ := y.property
    have hpow : (2 ^ max n m : ℕ) • (x.val - y.val) = 0 := by
      rw [nsmul_sub, kill_at_larger_power hn (le_max_left n m),
        kill_at_larger_power hm (le_max_right n m), sub_self]
    have hone := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdxy)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpow)
    rw [(hd.pow_right (max n m)).gcd_eq_one] at hone
    apply Subtype.ext
    apply sub_eq_zero.mp
    simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hone)
  let : Finite {y : B // ∃ n : ℕ, (2 ^ n : ℕ) • y = 0} := hfin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective f inj)

end

lemma primary_finite (h1 : H1) (h2 : H2) (h3 : H3)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    {x : E.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite := by
  classical
  obtain ⟨K, hK, hd, hp⟩ := h1 E
  letI := hK
  obtain ⟨res, cor, hcomp⟩ := h3 K hd E
  have hcop : Nat.Coprime (Module.finrank ℚ K) 2 := by
    rcases hd with h | h <;> rw [h] <;> decide
  exact finite_primary_of_transfer hcop res cor hcomp (h2 K hd E hp)

-- uses note #511314
open CategoryTheory Limits ContinuousCohomology TopRep

theorem sha_pi_surj (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    Function.Surjective (π E.galoisRepresentation 1) := by
  let K := homogeneousCochains E.galoisRepresentation
  let f := K.toCycles 0 1
  let hc := TopModuleCat.isColimitCoker f
  let hπ := K.homologyIsCokernel 0 1 (by simp)
  let e := IsColimit.coconePointUniqueUpToIso hc hπ
  have he : CategoryStruct.comp (TopModuleCat.cokerπ f) e.hom = K.homologyπ 1 :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc hπ WalkingParallelPair.one
  intro y
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 y
  obtain ⟨z, rfl⟩ := TopModuleCat.cokerπ_surjective f t
  exact ⟨z, (ConcreteCategory.congr_hom he z).symm⟩

theorem local_compact_absG (K : Type*) [Field K] [NumberField K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  change CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  infer_instance

theorem majority_of_finite_primary (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hfin : {x : E.tateShafarevich | ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}.Finite) :
    ∃ (n : ℕ) (S : Finset {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0}),
      Nat.card {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} < 2 * S.card ∧
      ∀ x ∈ S, ∃ z : cocycles E.galoisRepresentation 1,
        π E.galoisRepresentation 1 z = x.val.val ∧
        ¬2 ^ (n + 1) ∣ Nat.card (Set.range (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1)) := by
  classical
  let X := E.galoisRepresentation
  let : CompactSpace (Field.absoluteGaloisGroup ℚ) := local_compact_absG ℚ
  let : DiscreteTopology X.V := ⟨X.hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  let T := {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}
  let : Finite T := hfin.to_subtype
  let z (t : T) := (sha_pi_surj E t.val.val).choose
  let f (t : T) := (((homogeneousCochains X).iCycles 1 (z t)).1 1)
  obtain ⟨B, hB⟩ := Finite.exists_le (fun t : T ↦ Nat.card (Set.range (f t)))
  let U := {x : E.tateShafarevich // (2 ^ (B + 1) : ℕ) • x = 0}
  let embed (x : U) : T := ⟨x.val, B+1, x.property⟩
  have hinj : Function.Injective embed := fun x y he ↦ Subtype.ext (congrArg (fun u : T ↦ (u.val : E.tateShafarevich)) he)
  let : Finite U := Finite.of_injective embed hinj
  let : Fintype U := Fintype.ofFinite U
  let : Nonempty U := ⟨⟨0, smul_zero _⟩⟩
  refine ⟨B, (Finset.univ : Finset U), ?_, ?_⟩
  · change Nat.card U < 2 * (Finset.univ : Finset U).card
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
    have hp := Fintype.card_pos (α := U)
    omega
  · intro x _
    let t := embed x
    refine ⟨z t, (sha_pi_surj E t.val.val).choose_spec, ?_⟩
    have hf : (Set.range (f t)).Finite := (isCompact_range (f t).continuous).finite_of_discrete
    let : Finite (Set.range (f t)) := hf.to_subtype
    let : Nonempty (Set.range (f t)) := ⟨⟨f t 1, Set.mem_range_self _⟩⟩
    have hpos : 0 < Nat.card (Set.range (f t)) := Nat.card_pos
    have hb : Nat.card (Set.range (f t)) < 2 ^ (B + 1) :=
      (hB t).trans_lt (by have h := Nat.lt_two_pow_self (n := B+1); omega)
    exact fun hd ↦ (not_le_of_gt hb) (Nat.le_of_dvd hpos hd)


theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.H2 := by
  intro h1 h2 h3 E _
  exact majority_of_finite_primary E (primary_finite h1 h2 h3 E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1
