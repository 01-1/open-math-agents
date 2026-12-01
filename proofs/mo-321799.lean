import OMAStatements.S_mo_321799
import Mathlib

open OMA.S_mo_321799

private def F (a b z : Bool) : Bool := (a == b) && (a || !z)

private theorem stuck (q : Bool × Bool) (h : step F true (false,false) q) :
    q = (false,false) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b
  · rfl
  · exact False.elim ((by unfold step; decide : ¬ step F true (false,false) (false,true)) h)
  · exact False.elim ((by unfold step; decide : ¬ step F true (false,false) (true,false)) h)
  · exact False.elim ((by unfold step; decide : ¬ step F true (false,false) (true,true)) h)

private theorem stuckPath {q : Bool × Bool}
    (h : Relation.ReflTransGen (step F true) (false,false) q) :
    q = (false,false) := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih] at hs
    exact stuck _ hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321799.main) := by
  intro h
  have hs : ∃ q : Bool × Bool, ∀ z, F q.1 q.2 z = true :=
    ⟨(true,true), by intro z; cases z <;> rfl⟩
  obtain ⟨q, hq, he⟩ := h Bool F true hs (false,false)
  rw [stuckPath hq] at he
  exact (by decide : F false false true ≠ true) (he true)
