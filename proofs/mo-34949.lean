import OMAStatements.S_mo_34949
import Mathlib

private lemma stepCard {n : ℕ} {a b : Finset (Fin n)} (h : OMA.S_mo_34949.CubeArrow a b) : b.card = a.card + 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  exact Finset.card_insert_of_notMem hi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_34949.main) := by
  intro h
  let s : Fin 3 → Fin 3 := ![0,1,0]
  let t : Fin 3 → Fin 3 := ![1,2,2]
  have inc : ∀ e, s e < t e := by intro e; fin_cases e <;> decide
  have ac : ∀ v, ¬ Relation.TransGen (fun a b => ∃ e, s e = a ∧ t e = b) v v := by
    intro v hp
    have aux : ∀ {a b}, Relation.TransGen (fun x y => ∃ e, s e = x ∧ t e = y) a b → a < b := by
      intro a b p
      induction p with
      | single hab => obtain ⟨e,rfl,rfl⟩ := hab; exact inc e
      | tail _ hab ih => obtain ⟨e,rfl,rfl⟩ := hab; exact lt_trans ih (inc e)
    exact (lt_irrefl v) (aux hp)
  obtain ⟨n,f,_,_,he,_⟩ := h (Fin 3) (Fin 3) (Fin 3) id s t ac
  have h₁ : (f 1).card = (f 0).card + 1 := stepCard (he 0)
  have h₂ : (f 2).card = (f 1).card + 1 := stepCard (he 1)
  have h₃ : (f 2).card = (f 0).card + 1 := stepCard (he 2)
  omega
