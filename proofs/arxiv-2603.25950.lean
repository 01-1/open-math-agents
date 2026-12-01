import OMAStatements.S_arxiv_2603_25950

namespace OMA.X_arxiv_2603_25950

open OMA.S_arxiv_2603_25950

theorem star_decomp (ρ : Ordinal.{0} → Ordinal.{0}) (K : Finset Ordinal.{0})
    (hK : ∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) (ξ : K) :
    starVec ρ K ξ = Pi.single ξ 1 +
      ∑ η ∈ Finset.univ.filter (fun η : K => (η : Ordinal.{0}) ≠ 0 ∧ ρ η = ξ), Pi.single η 1 := by
  funext θ
  simp only [starVec, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : θ = ξ
  · subst h
    have : ¬ ((θ : Ordinal.{0}) ≠ 0 ∧ ρ θ = θ) := by
      rintro ⟨h0, h1⟩
      have := (hK θ θ.2 h0).1
      rw [h1] at this
      exact lt_irrefl _ this
    simp [this]
  · simp [h]

theorem part1 (ρ : Ordinal.{0} → Ordinal.{0}) (K : Finset Ordinal.{0})
    (hK : ∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) :
    Submodule.span (ZMod 2) (Set.range (starVec ρ K)) = ⊤ := by
  set S := Submodule.span (ZMod 2) (Set.range (starVec ρ K))
  have key : ∀ ξ : K, (Pi.single ξ (1 : ZMod 2) : K → ZMod 2) ∈ S := by
    intro ξ
    induction ξ using WellFoundedGT.induction with
    | _ ξ ih =>
      have h1 : starVec ρ K ξ ∈ S := Submodule.subset_span ⟨ξ, rfl⟩
      have h2 : ∑ η ∈ Finset.univ.filter (fun η : K => (η : Ordinal.{0}) ≠ 0 ∧ ρ η = ξ),
          (Pi.single η (1 : ZMod 2) : K → ZMod 2) ∈ S := by
        apply Submodule.sum_mem
        intro η hη
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
        apply ih
        have := (hK η η.2 hη.1).1
        rw [hη.2] at this
        exact this
      have := S.sub_mem h1 h2
      rw [star_decomp ρ K hK ξ, add_sub_cancel_right] at this
      exact this
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun ξ _ => S.smul_mem _ ?_
  have e : (fun j : K => if ξ = j then (1 : ZMod 2) else 0) = Pi.single ξ 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [e]
  exact key ξ

theorem part3 (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (Q : Type*) [AddTorsor V Q] (X : Type*) (π : Q → X) (hπ : Function.Surjective π)
    (hc : ∀ (q q' : Q) (v : V), π q = π q' → π (v +ᵥ q) = π (v +ᵥ q')) :
    ∃ k : ℕ, Nat.card X = 2 ^ k := by
  classical
  obtain ⟨q0⟩ : Nonempty Q := inferInstance
  have eQ : Nat.card Q = Nat.card V := (Nat.card_congr (Equiv.vaddConst q0)).symm
  haveI : Fintype V := Fintype.ofFinite V
  have hV : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  haveI : Finite Q := Finite.of_equiv V (Equiv.vaddConst q0)
  haveI : Finite X := Finite.of_surjective π hπ
  choose s hs using hπ
  have fib : ∀ x : X, Nat.card {q // π q = x} = Nat.card {q // π q = π q0} := by
    intro x
    let v : V := s x -ᵥ q0
    refine Nat.card_congr ⟨fun q => ⟨(-v) +ᵥ q.1, ?_⟩, fun q => ⟨v +ᵥ q.1, ?_⟩, ?_, ?_⟩
    · have h1 : π q.1 = π (s x) := by rw [q.2, hs]
      rw [hc _ _ _ h1]
      simp [v]
    · have h1 : π q.1 = π q0 := q.2
      rw [hc _ _ _ h1]
      simp [v, hs]
    · intro q; ext; simp
    · intro q; ext; simp
  have hsum : Nat.card Q = Nat.card X * Nat.card {q // π q = π q0} := by
    haveI : Fintype X := Fintype.ofFinite X
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma,
      Finset.sum_congr rfl (fun x _ => fib x), Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
  have hdvd : Nat.card X ∣ 2 ^ Module.finrank (ZMod 2) V := by
    rw [← hV, ← eQ, hsum]
    exact Dvd.intro _ rfl
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hk⟩

end OMA.X_arxiv_2603_25950

open OMA.S_arxiv_2603_25950 OMA.X_arxiv_2603_25950 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_25950.main := by
  refine ⟨fun ρ K hK => part1 ρ K hK, fun G _ _ S _ _ hG hodd => ?_,
    fun V _ _ _ Q _ X π hπ hc => part3 V Q X π hπ hc⟩
  have h2 : ¬ 2 ∣ Nat.card S := by
    rintro ⟨c, hc⟩
    obtain ⟨d, hd⟩ := hodd
    omega
  obtain ⟨s, hs⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card S h2
  exact ⟨s, fun g => hs g⟩
