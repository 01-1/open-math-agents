import OMAStatements.S_mo_484068
import Mathlib

open OMA.S_mo_484068

theorem OMA.solution : type_of% @OMA.S_mo_484068.main := by
  intro f mono
  have unit : ∀ p, p → hull f p := fun _ hp _ h => h.2 hp
  have liftH : ∀ p q : Prop, (p → q) → hull f p → hull f q :=
    fun _ _ e hp r h => hp r ⟨h.1, fun x => h.2 (e x)⟩
  have closedImp (a r : Prop) (hr : f r → r) : f (a → r) → a → r :=
    fun t ha => hr (mono _ _ (fun k => k ha) t)
  refine ⟨⟨?_, unit, ?_⟩, ?_, ?_⟩
  · intro p q
    constructor
    · intro h
      exact ⟨liftH _ _ And.left h, liftH _ _ And.right h⟩
    · rintro ⟨hp,hq⟩ r ⟨hr, e⟩
      exact hq r ⟨hr, hp (q → r) ⟨closedImp q r hr, fun x y => e ⟨x,y⟩⟩⟩
  · intro p
    exact ⟨fun h r e => h r ⟨e.1, fun hp => hp r e⟩, unit _⟩
  · intro p fp r h
    exact h.1 (mono _ _ h.2 fp)
  · intro j hj above p h
    exact h (j p) ⟨fun t => (hj.2.2 p).mp (above _ t), hj.2.1 p⟩
