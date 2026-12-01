import OMAStatements.S_mo_416421

open OMA.S_mo_416421

theorem OMA.solution : type_of% @OMA.S_mo_416421.main := by
  intro x y
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [h₂, h₃, p₁, p₂, p₃] <;> ring
