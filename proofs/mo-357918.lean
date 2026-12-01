import OMAStatements.S_mo_357918

theorem OMA.solution : type_of% @OMA.S_mo_357918.main := by
  intro n H hclosed
  let V := Fin n → ℝ
  constructor
  · intro h
    have hswap (x : V) : (x, 0) ∈ H ↔ (0, x) ∈ H := by
      constructor
      · intro hx
        simpa using h 0 (-1) 1 0 (by decide) x 0 hx
      · intro hx
        simpa using h 0 1 (-1) 0 (by decide) 0 x hx
    let K := H.comap (AddMonoidHom.inl V V)
    have hcK : IsClosed (K : Set V) := by
      change IsClosed ((fun x : V => (x, 0)) ⁻¹' (H : Set (V × V)))
      exact hclosed.preimage (continuous_id.prodMk continuous_const)
    refine ⟨K, hcK, ?_⟩
    ext ⟨v,w⟩
    rw [AddSubgroup.mem_prod]
    change (v, w) ∈ H ↔ (v, 0) ∈ H ∧ (w, 0) ∈ H
    constructor
    · intro hp
      have hs₁ : (v, w + v) ∈ H := by
        simpa using h 1 (-1) 0 1 (by decide) v w hp
      have hs₂ : (v + w, w) ∈ H := by
        simpa using h 1 0 (-1) 1 (by decide) v w hp
      have hv : (0, v) ∈ H := by simpa using H.sub_mem hs₁ hp
      have hw : (w, 0) ∈ H := by simpa using H.sub_mem hs₂ hp
      exact ⟨(hswap v).mpr hv, hw⟩
    · rintro ⟨hv, hw⟩
      simpa using H.add_mem hv ((hswap w).mp hw)
  · rintro ⟨K, _, rfl⟩ a b c d _ v w hp
    rw [AddSubgroup.mem_prod] at hp ⊢
    exact ⟨K.sub_mem (K.zsmul_mem hp.1 d) (K.zsmul_mem hp.2 c),
      K.sub_mem (K.zsmul_mem hp.2 a) (K.zsmul_mem hp.1 b)⟩
