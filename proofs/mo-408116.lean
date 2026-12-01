import OMAStatements.S_mo_408116

open OMA.S_mo_408116

private lemma numFact_le_of_refine {S : Type} [Finite S] (f₁ f₂ : S → S)
    (h : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y) : numFact f₁ ≤ numFact f₂ := by
  classical
  let Φ : {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₁} →
      {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₂} := fun p =>
    ⟨(fun z => if hz : ∃ x, p.1.2 x = z then f₂ hz.choose else p.1.1 z, p.1.2), by
      ext y
      have hz : ∃ x, p.1.2 x = p.1.2 y := ⟨y, rfl⟩
      simp only [Function.comp_apply, dif_pos hz]
      apply h
      calc f₁ hz.choose = p.1.1 (p.1.2 hz.choose) := (congrFun p.2 hz.choose).symm
        _ = p.1.1 (p.1.2 y) := by rw [hz.choose_spec]
        _ = f₁ y := congrFun p.2 y⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨⟨g₁, k₁⟩, hg₁⟩ ⟨⟨g₂, k₂⟩, hg₂⟩ hp
    simp only [Φ, Subtype.mk.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨hg, rfl⟩
    refine Subtype.ext (Prod.ext (funext fun z => ?_) rfl)
    by_cases hz : ∃ x, k₁ x = z
    · obtain ⟨x, rfl⟩ := hz
      exact (congrFun hg₁ x).trans (congrFun hg₂ x).symm
    · simpa only [dif_neg hz] using congrFun hg z
  exact Nat.card_le_card_of_injective Φ hΦ

theorem OMA.solution : type_of% @OMA.S_mo_408116.main :=
  ⟨fun _ _ f₁ f₂ h => numFact_le_of_refine f₁ f₂ h,
   fun _ _ f c => numFact_le_of_refine f (fun _ => c) fun _ _ _ => rfl⟩
