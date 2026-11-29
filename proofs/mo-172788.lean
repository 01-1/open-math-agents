import OMAStatements.S_mo_172788


open OMA.S_mo_172788

theorem OMA.solution : type_of% @OMA.S_mo_172788.main := by
  intro M φ hφ f g
  apply M.eval_ext
  intro x
  have hX : ∀ (k : M.SmoothFunctions),
      M.X (M.pullback φ k) = M.pullback_vector_inv φ (M.X k) := by
    intro k
    apply M.ω_separating x
    intro v
    have h1 : M.ω x (M.X (M.pullback φ k)) v = M.d (M.pullback φ k) x v :=
      M.hamiltonian (M.pullback φ k) x v
    have h2 : M.d (M.pullback φ k) x v = M.d k (φ x) (M.pullback_vector φ v) :=
      M.pullback_d φ k x v
    have h3 : M.ω (φ x) (M.X k) (M.pullback_vector φ v) =
        M.d k (φ x) (M.pullback_vector φ v) :=
      M.hamiltonian k (φ x) (M.pullback_vector φ v)
    have h4 : M.pullback_vector φ (M.pullback_vector_inv φ (M.X k)) = M.X k :=
      M.pullback_vector_inv_spec φ hφ (M.X k)
    have h5 : M.ω (φ x) (M.X k) (M.pullback_vector φ v) =
        M.ω (φ x) (M.pullback_vector φ (M.pullback_vector_inv φ (M.X k)))
          (M.pullback_vector φ v) := by
      rw [h4]
    have h6 : M.ω (φ x) (M.pullback_vector φ (M.pullback_vector_inv φ (M.X k)))
          (M.pullback_vector φ v) =
        M.ω x (M.pullback_vector_inv φ (M.X k)) v :=
      (M.symplectomorphism_def φ).mp hφ x (M.pullback_vector_inv φ (M.X k)) v
    calc
      M.ω x (M.X (M.pullback φ k)) v = M.d (M.pullback φ k) x v := h1
      _ = M.d k (φ x) (M.pullback_vector φ v) := h2
      _ = M.ω (φ x) (M.X k) (M.pullback_vector φ v) := h3.symm
      _ = M.ω (φ x) (M.pullback_vector φ (M.pullback_vector_inv φ (M.X k)))
            (M.pullback_vector φ v) := h5
      _ = M.ω x (M.pullback_vector_inv φ (M.X k)) v := h6
  calc
    M.eval (M.poissonBracket (M.pullback φ f) (M.pullback φ g)) x
        = M.ω x (M.X (M.pullback φ f)) (M.X (M.pullback φ g)) :=
      M.poissonBracket_def (M.pullback φ f) (M.pullback φ g) x
    _ = M.ω x (M.pullback_vector_inv φ (M.X f))
          (M.pullback_vector_inv φ (M.X g)) := by
      rw [hX f, hX g]
    _ = M.ω (φ x)
          (M.pullback_vector φ (M.pullback_vector_inv φ (M.X f)))
          (M.pullback_vector φ (M.pullback_vector_inv φ (M.X g))) := by
      have hs := (M.symplectomorphism_def φ).mp hφ x
        (M.pullback_vector_inv φ (M.X f)) (M.pullback_vector_inv φ (M.X g))
      exact hs.symm
    _ = M.ω (φ x) (M.X f) (M.X g) := by
      rw [M.pullback_vector_inv_spec φ hφ (M.X f),
        M.pullback_vector_inv_spec φ hφ (M.X g)]
    _ = M.eval (M.poissonBracket f g) (φ x) :=
      (M.poissonBracket_def f g (φ x)).symm
    _ = M.eval (M.pullback φ (M.poissonBracket f g)) x :=
      (M.pullback_eval φ (M.poissonBracket f g) x).symm
