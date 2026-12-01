import OMAStatements.S_mo_265674

namespace OMA.X_mo_265674

def stack {p q r : ℕ} (M : Matrix (Fin p) (Fin r) ℝ) (N : Matrix (Fin q) (Fin r) ℝ) :
    Matrix (Fin (p + q + q)) (Fin r) ℝ :=
  Matrix.of (Fin.append (Fin.append (fun k => M k : Fin p → Fin r → ℝ) (fun k => N k))
    (fun k => -N k))

theorem L1 {p q r : ℕ} (M : Matrix (Fin p) (Fin r) ℝ) (N : Matrix (Fin q) (Fin r) ℝ)
    (x : Fin r → ℝ) (i : Fin p) :
    (stack M N).mulVec x (Fin.castAdd q (Fin.castAdd q i)) = M.mulVec x i := by
  simp only [stack, Matrix.mulVec, Matrix.of_apply]
  rw [Fin.append_left, Fin.append_left]

theorem L2 {p q r : ℕ} (M : Matrix (Fin p) (Fin r) ℝ) (N : Matrix (Fin q) (Fin r) ℝ)
    (x : Fin r → ℝ) (i : Fin q) :
    (stack M N).mulVec x (Fin.castAdd q (Fin.natAdd p i)) = N.mulVec x i := by
  simp only [stack, Matrix.mulVec, Matrix.of_apply]
  rw [Fin.append_left, Fin.append_right]

theorem L3 {p q r : ℕ} (M : Matrix (Fin p) (Fin r) ℝ) (N : Matrix (Fin q) (Fin r) ℝ)
    (x : Fin r → ℝ) (i : Fin q) :
    (stack M N).mulVec x (Fin.natAdd (p + q) i) = -(N.mulVec x i) := by
  simp only [stack, Matrix.mulVec, Matrix.of_apply]
  rw [Fin.append_right]
  simp [dotProduct]

end OMA.X_mo_265674

open OMA.X_mo_265674 in
theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  refine ⟨stack A C, stack B D, Fin.append (Fin.append b γ) (-γ), ?_⟩
  ext z
  simp only [OMA.S_mo_265674.feas, Set.mem_setOf_eq, Pi.le_def, funext_iff, Pi.add_apply,
    Fin.forall_fin_add, L1, L2, L3, Fin.append_left, Fin.append_right, Pi.neg_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun j => (h2 j).le⟩, fun j => ?_⟩
    have := h2 j
    linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun j => le_antisymm (h2 j) ?_⟩
    have := h3 j
    linarith
