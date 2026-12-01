import OMAStatements.S_mo_311818
import Mathlib

open OMA.S_mo_311818

theorem OMA.solution : type_of% @OMA.S_mo_311818.main := by
  intro G I _ _ _ n hn Γ b hb
  classical
  let f := fun w : Ket n × Ket n => if w.1.1 = w.2.1 then b w else 0
  let P := b.constr ℂ f
  have act (w) : P (b w) = f w := b.constr_basis ℂ f w
  refine ⟨P, b.ext ?_, ?_, ?_⟩
  · intro w
    change P (P (b w)) = P (b w)
    by_cases h : w.1.1 = w.2.1
    · have fix : P (b w) = b w := by simpa [f, h] using act w
      rw [fix, fix]
    · have kill : P (b w) = 0 := by simpa [f, h] using act w
      simp [kill]
  · intro u v h
    simpa [f, h] using act (u,v)
  · intro u v h
    simpa [f, h] using act (u,v)
