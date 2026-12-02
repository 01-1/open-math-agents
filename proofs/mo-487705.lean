import OMAStatements.S_mo_487705
import Mathlib
open OMA.S_mo_487705

private def diff {X Y : Type} {A : Fro X} {B : Fro Y} {f : X → Y} (h : Smooth A B f) (x : X) : Tangent A x → Tangent B (f x) :=
  Quotient.map (push h) (by
    intro c d e p hp
    apply e (p ∘ f)
    exact (A.test_iff _).2 (fun a ha => (B.test_iff p).1 hp _ (h a ha)))

theorem OMA.solution : type_of% @OMA.S_mo_487705.main := by
  refine ⟨@diff, ?_, ?_, ?_⟩
  · intros; rfl
  · intro X A x v
    induction v using Quotient.inductionOn with | _ c => rfl
  · intro X Y Z A B C f g h k x v
    induction v using Quotient.inductionOn with | _ c => rfl
