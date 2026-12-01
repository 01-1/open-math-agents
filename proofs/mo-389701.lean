import OMAStatements.S_mo_389701
import Mathlib

open OMA.S_mo_389701

private theorem alternative {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    G.Connected ∨ Gᶜ.Connected := by
  classical
  by_contra! h
  have hnot : ¬ ∀ u v, G.Reachable u v := fun H => h.1 ⟨H⟩
  push Not at hnot
  obtain ⟨u,v,huv⟩ := hnot
  have edge {a b : V} (h : ¬ G.Reachable a b) : Gᶜ.Reachable a b := by
    apply SimpleGraph.Adj.reachable
    exact ⟨fun e => h (e ▸ SimpleGraph.Reachable.refl _), fun e => h e.reachable⟩
  have all : ∀ w, Gᶜ.Reachable u w := by
    intro w
    by_cases H : G.Reachable u w
    · exact (edge huv).trans (edge (fun K => huv (H.trans K.symm)))
    · exact edge H
  exact h.2 ⟨fun a b => (all a).symm.trans (all b)⟩

theorem OMA.solution : type_of% @OMA.S_mo_389701.main := by
  classical
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  let A := event (fun G : SimpleGraph (Fin n) => G.Connected)
  let B := event (fun G : SimpleGraph (Fin n) => Gᶜ.Connected)
  have hab : A.card = B.card := by
    apply Finset.card_bij' (fun G _ => Gᶜ) (fun G _ => Gᶜ)
    all_goals simp [A,B,event]
  have hun : A ∪ B = Finset.univ := by
    ext G
    simp [A,B,event,alternative]
  have hinter : event (fun G : SimpleGraph (Fin n) => G.Connected ∧ Gᶜ.Connected) = A ∩ B := by
    ext G
    simp [A,B,event]
  have heq := Finset.card_union_add_card_inter A B
  rw [hun, Finset.card_univ, ← hab] at heq
  have H : (Fintype.card (SimpleGraph (Fin n)) : ℚ) + ((A ∩ B).card : ℚ) = (A.card : ℚ) + A.card := by exact_mod_cast heq
  unfold probability
  rw [hinter]
  change _ = 2 * ((A.card : ℚ) / (Fintype.card (SimpleGraph (Fin n)) : ℚ)) - 1
  have hD : (Fintype.card (SimpleGraph (Fin n)) : ℚ) ≠ 0 := by positivity
  field_simp
  linarith
