import OMAStatements.S_mo_316621

open OMA.S_mo_316621

private theorem unit_eq_neg_one_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (u : Rˣ) : u = -1 ↔ u ≠ 1 ∧ u ^ 2 = 1 := by
  constructor
  · rintro rfl
    constructor
    · intro h
      exact (one_ne_zero : (1 : R) ≠ 0)
        (CharZero.neg_eq_self_iff.mp (congrArg Units.val h : (-1 : R) = 1))
    · apply Units.ext
      change (-1 : R) ^ 2 = 1
      rw [neg_sq, one_pow]
  · rintro ⟨hne, hsq⟩
    have hval : (u : R) ^ 2 = 1 := congrArg Units.val hsq
    rcases sq_eq_one_iff.mp hval with h | h
    · exact (hne (Units.ext h)).elim
    · exact Units.ext h

private theorem degree_eq_one_of_sq_eq_one (k : Multiplicative ℤ) (hk : k ^ 2 = 1) :
    k = 1 := by
  rw [pow_two] at hk
  have h := congrArg Multiplicative.toAdd hk
  change k.toAdd + k.toAdd = 0 at h
  change k.toAdd = 0
  exact add_self_eq_zero.mp h

theorem OMA.solution : type_of% @OMA.S_mo_316621.main := by
  intro p hp rec _
  have hrec : ∀ σ : WeilAbelianization p, rec (-1) = σ ↔ σ ≠ 1 ∧ σ ^ 2 = 1 := by
    intro σ
    obtain ⟨u, rfl⟩ := rec.surjective σ
    have hne : rec u ≠ 1 ↔ u ≠ 1 := by
      rw [← rec.map_one]
      exact not_congr rec.injective.eq_iff
    have hsq : rec u ^ 2 = 1 ↔ u ^ 2 = 1 := by
      rw [← map_pow, ← rec.map_one, rec.injective.eq_iff]
    rw [hne, hsq, rec.injective.eq_iff]
    exact eq_comm.trans (unit_eq_neg_one_iff u)
  have hdegree : ∀ σ : WeilAbelianization p, σ ^ 2 = 1 → geometricDegree p σ = 1 := by
    intro σ hsq
    apply degree_eq_one_of_sq_eq_one
    rw [← map_pow, hsq, map_one]
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    rw [hrec]
    exact ⟨fun ⟨hne, hsq⟩ => ⟨hne, hsq, hdegree σ hsq⟩, fun ⟨hne, hsq, _⟩ => ⟨hne, hsq⟩⟩
  · intro g hg n hn hcop
    have hdeg : g.val.2 = 1 := by
      change geometricDegree p (QuotientGroup.mk g) = 1
      rw [hg]
      exact hdegree _ ((hrec _).mp rfl).2
    have hmem : g.val ∈ weilGroup p := g.property
    unfold weilGroup at hmem
    rw [Subgroup.mem_iInf] at hmem
    have h := hmem ⟨n, NeZero.ne n, hcop⟩
    change modCyclotomic p n g.val.1 =
      zpowersHom _ (ZMod.unitOfCoprime p hcop)⁻¹ g.val.2 at h
    rw [hdeg, map_one] at h
    exact h
  · intro hcoord
    let τ := weilCoordinates p (rec (-1))
    obtain ⟨hne, hsq⟩ := (hrec _).mp rfl
    have hτne : τ ≠ 1 := fun h => hne (hcoord (h.trans (map_one _).symm))
    have hτsq : τ ^ 2 = 1 := by
      dsimp [τ]
      rw [← map_pow, hsq, map_one]
    have hdeg : τ.1 = 1 :=
      degree_eq_one_of_sq_eq_one τ.1 (congrArg Prod.fst hτsq)
    have hcycl : τ.2 = -1 :=
      (unit_eq_neg_one_iff _).2
        ⟨fun h => hτne (Prod.ext hdeg h), congrArg Prod.snd hτsq⟩
    exact Prod.ext hdeg hcycl
