import OMAStatements.S_mo_430459

namespace OMA.S_mo_430459

open FirstOrder Language BoundedFormula

section Realization

variable {M : Type*}

private theorem skipCandidate {k : ℕ} (xs : Fin k → M) (y z : M) :
    (Fin.snoc (Fin.snoc xs y) z) ∘
      (fun i : Fin (k + 1) => if i.val < k then i.castSucc else i.succ) =
      Fin.snoc xs z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.succ_last]
  · simp [j.isLt]

private theorem skipBound {k : ℕ} (xs : Fin k → M) (B x y : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs B) x) y) ∘
      (fun i : Fin (k + 2) => if i.val < k then i.castSucc else i.succ) =
      Fin.snoc (Fin.snoc xs x) y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.succ_last]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [Fin.succ_castSucc, Fin.succ_last]
    · simp [j.isLt]

variable [memLang.Structure M]

private theorem realizeIsOutput {k : ℕ} {φ : FormulaAt (k + 1)}
    {v : Empty → M} {xs : Fin k → M} {y : M} :
    (isOutput φ).Realize v (Fin.snoc xs y) ↔
      ∀ z : M, φ.Realize v (Fin.snoc xs z) ↔ z = y := by
  simp only [isOutput, realize_all, realize_iff, realize_liftAt_one (Nat.le_succ k),
    skipCandidate, eqAt, realize_bdEqual, slot, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc]

private theorem realizeOneOutput {k : ℕ} {φ : FormulaAt (k + 1)}
    {v : Empty → M} {xs : Fin k → M} :
    (oneOutput φ).Realize v xs ↔ ∃! y : M, φ.Realize v (Fin.snoc xs y) := by
  simp only [oneOutput, realize_ex, realizeIsOutput]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (hy y).2 rfl, fun z hz => (hy z).1 hz⟩
  · rintro ⟨y, hy, hu⟩
    exact ⟨y, fun z => ⟨hu z, fun h => h.symm ▸ hy⟩⟩

private def belongs (x A : M) : Prop :=
  Structure.RelMap memSymbol ![x, A]

private theorem realizeMemAt {k : ℕ} {i j : Fin k} {v : Empty → M} {xs : Fin k → M} :
    (memAt i j).Realize v xs ↔ belongs (xs i) (xs j) := by
  rw [memAt, realize_rel₂]
  rfl

private theorem realizeDomainPremise {n : ℕ} {φ : FormulaAt (n + 3)}
    {v : Empty → M} {xs : Fin (n + 1) → M} :
    (domainPremise φ).Realize v xs ↔
      ∀ x : M, belongs x (xs (Fin.last n)) →
        ∃! y : M, φ.Realize v (Fin.snoc (Fin.snoc xs x) y) := by
  simp only [domainPremise, realize_all, realize_imp, realizeMemAt, Fin.snoc_last,
    Fin.snoc_castSucc, realizeOneOutput]

private theorem realizeBoundingConclusion {n : ℕ} {φ : FormulaAt (n + 3)}
    {v : Empty → M} {xs : Fin (n + 1) → M} :
    (boundingConclusion φ).Realize v xs ↔
      ∃ B : M, ∀ x : M, belongs x (xs (Fin.last n)) →
        ∃ y : M, belongs y B ∧ φ.Realize v (Fin.snoc (Fin.snoc xs x) y) := by
  simp only [boundingConclusion, realize_ex, realize_all, realize_imp, realizeMemAt,
    Fin.snoc_last, Fin.snoc_castSucc, realize_inf, realize_liftAt_one (show n + 1 ≤ n + 3 by omega),
    skipBound]

end Realization

/-- Use the unique output of the given formula when it exists, and the input itself otherwise. -/
private def completed {n : ℕ} (φ : FormulaAt (n + 3)) : FormulaAt (n + 3) :=
  isOutput φ ⊔
    (eqAt (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc ⊓
      ((oneOutput φ).liftAt 1 (n + 2)).not)

section Totalization

variable {M : Type*} [memLang.Structure M]

private theorem realizeCompleted {n : ℕ} {φ : FormulaAt (n + 3)}
    {v : Empty → M} {xs : Fin (n + 2) → M} {y : M} :
    (completed φ).Realize v (Fin.snoc xs y) ↔
      (∀ z : M, φ.Realize v (Fin.snoc xs z) ↔ z = y) ∨
      (y = xs (Fin.last (n + 1)) ∧ ¬ ∃! z : M, φ.Realize v (Fin.snoc xs z)) := by
  simp only [completed, realize_sup, realize_inf, realizeIsOutput, eqAt, realize_bdEqual,
    slot, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, realize_not,
    realize_liftAt_one_self, Fin.snoc_comp_castSucc, realizeOneOutput]

private theorem completedUnique {n : ℕ} (φ : FormulaAt (n + 3))
    (v : Empty → M) (xs : Fin (n + 2) → M) :
    ∃! y : M, (completed φ).Realize v (Fin.snoc xs y) := by
  by_cases h : ∃! y : M, φ.Realize v (Fin.snoc xs y)
  · obtain ⟨y, hy, unique⟩ := h
    refine ⟨y, realizeCompleted.2 (Or.inl fun z => ⟨unique z, fun e => e.symm ▸ hy⟩), ?_⟩
    intro z hz
    rcases realizeCompleted.1 hz with hz | ⟨_, hn⟩
    · exact ((hz y).1 hy).symm
    · exact (hn ⟨y, hy, unique⟩).elim
  · refine ⟨xs (Fin.last (n + 1)), realizeCompleted.2 (Or.inr ⟨rfl, h⟩), ?_⟩
    intro y hy
    rcases realizeCompleted.1 hy with hy | ⟨hy, _⟩
    · exact (h ⟨y, (hy y).2 rfl, fun z hz => (hy z).1 hz⟩).elim
    · exact hy

private theorem replacementOfCompleted {n : ℕ} (φ : FormulaAt (n + 3))
    (h : M ⊨ replacement (completed φ)) : M ⊨ replacement φ := by
  change ((domainPremise (completed φ)).imp (boundingConclusion (completed φ))).alls.Realize
    (default : Empty → M) at h
  change ((domainPremise φ).imp (boundingConclusion φ)).alls.Realize (default : Empty → M)
  simp only [realize_alls, realize_imp, realizeDomainPremise, realizeBoundingConclusion] at h ⊢
  intro xs hφ
  obtain ⟨B, hB⟩ := h xs fun x _ => completedUnique φ default (Fin.snoc xs x)
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨y, hyB, hy⟩ := hB x hx
  refine ⟨y, hyB, ?_⟩
  rcases realizeCompleted.1 hy with hy | ⟨_, hn⟩
  · exact (hy y).2 rfl
  · exact (hn (hφ x hx)).elim

end Totalization

private def globallyFunctional {n : ℕ} (φ : FormulaAt (n + 3)) : memLang.Sentence :=
  (oneOutput φ).alls

/-- Every input in every membership structure has a unique output under the new formula. -/
private theorem completedGloballyFunctional {n : ℕ} (φ : FormulaAt (n + 3))
    (M : Type*) [memLang.Structure M] : M ⊨ globallyFunctional (completed φ) := by
  change (oneOutput (completed φ)).alls.Realize (default : Empty → M)
  simp only [realize_alls, realizeOneOutput]
  exact completedUnique φ default

private theorem functionalOnOfGlobal {n : ℕ} (φ : FormulaAt (n + 3))
    (M : Type*) [memLang.Structure M] (h : M ⊨ globallyFunctional φ) : M ⊨ functionalOn φ := by
  change (oneOutput φ).alls.Realize (default : Empty → M) at h
  change (domainPremise φ).alls.Realize (default : Empty → M)
  simp only [realize_alls, realizeOneOutput] at h
  simp only [realize_alls, realizeDomainPremise]
  exact fun xs x _ => h (Fin.snoc xs x)

/-- The schema restricted to logically valid total functionality, before any set axioms. -/
private def universallyFunctionalReplacement : memLang.Theory :=
  {σ | ∃ (n : ℕ) (φ : FormulaAt (n + 3)),
    ((∅ : memLang.Theory) ⊨ᵇ globallyFunctional φ) ∧ σ = replacement φ}

private theorem universallyFunctionalSubsetAbsolute :
    universallyFunctionalReplacement ⊆ absoluteZFC := by
  rintro σ ⟨n, φ, hφ, rfl⟩ T _ hT
  apply hT n φ
  apply Theory.models_sentence_iff.2
  intro M
  exact functionalOnOfGlobal φ M (hφ.realize_sentence M)

private theorem modelFullReplacement (M : Type*) [memLang.Structure M]
    [M ⊨ universallyFunctionalReplacement] : M ⊨ replacementSchema := by
  constructor
  rintro σ ⟨n, φ, rfl⟩
  apply replacementOfCompleted φ
  apply universallyFunctionalReplacement.realize_sentence_of_mem
  exact ⟨n, completed φ, Theory.models_sentence_iff.2 (fun N => completedGloballyFunctional φ N),
    rfl⟩

private theorem zcSubsetAbsolute : zc ⊆ absoluteZFC := by
  intro σ hσ T hzc _
  exact hzc hσ

private theorem absoluteSubsetZfc : absoluteZFC ⊆ zfc := by
  intro σ hσ
  exact hσ zfc Set.subset_union_left (fun n φ _ => Or.inr ⟨n, φ, rfl⟩)

private theorem sameModels (M : Type*) [memLang.Structure M] :
    M ⊨ absoluteZFC ↔ M ⊨ zfc := by
  constructor
  · intro h
    have : M ⊨ universallyFunctionalReplacement := h.mono universallyFunctionalSubsetAbsolute
    exact (h.mono zcSubsetAbsolute).union (modelFullReplacement M)
  · exact fun h => h.mono absoluteSubsetZfc

end OMA.S_mo_430459

open FirstOrder Language OMA.S_mo_430459

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430459.main) := by
  rintro ⟨M, hM⟩
  exact hM ((sameModels M).1 M.is_model)
