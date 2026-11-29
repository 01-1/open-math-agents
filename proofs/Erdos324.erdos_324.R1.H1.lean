import OMAReductions.R_Erdos324_erdos_324_R1

-- Credit: @Oceanswave
/-! Polynomial synthesis, zero-constant normalization, and swap-symmetry bridge
(`Erdos324.erdos_324.R1.H1`). -/

open scoped Polynomial

theorem OMA.solution : OMA.R_Erdos324_erdos_324_R1.H1 := by
  rintro ⟨d, c, hinj⟩
  let f : ℤ[X] := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)
  have heval : ∀ x : ℤ, f.eval x = ∑ i : Fin d, c i * x ^ (i.1 + 1) := by
    intro x
    simp [f, Polynomial.eval_finsetSum]
  refine ⟨f, ?_⟩
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  have hlt₁ : a₁ < b₁ := h₁
  have hlt₂ : a₂ < b₂ := h₂
  dsimp only at heq
  rw [heval, heval, heval, heval] at heq
  rcases le_total a₁ a₂ with hle | hle
  · obtain ⟨rfl, rfl⟩ := hinj a₁ b₁ a₂ b₂ hlt₁ hlt₂ hle heq
    rfl
  · obtain ⟨rfl, rfl⟩ := hinj a₂ b₂ a₁ b₁ hlt₂ hlt₁ hle heq.symm
    rfl
