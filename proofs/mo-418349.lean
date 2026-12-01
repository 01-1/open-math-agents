import OMAStatements.S_mo_418349
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418349.main := by
  intro K L _ _ _ _ n X hX h
  classical
  choose c hc using h
  have hi : ∃ i, X i ≠ 0 := by
    by_contra! hz
    exact hX (funext hz)
  obtain ⟨i, hi⟩ := hi
  have chart (j) (hj : X j ≠ 0) (σ) : (c σ : L) = σ (X j) / X j :=
    (eq_div_iff hj).mpr (hc σ j).symm
  have criterion (b : Lˣ) : (∀ σ, (c σ : L) = σ (b : L) / b) ↔
      ∃ Y : Fin (n+1) → K, Y ≠ 0 ∧ ∀ j, X j = (b : L) * algebraMap K L (Y j) := by
    constructor
    · intro hb
      have hd (j : Fin (n+1)) : X j / b ∈ Set.range (algebraMap K L) := by
        apply IntermediateField.mem_bot.mp
        rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L)]
        apply (IntermediateField.mem_fixedField_iff _ _).mpr
        intro σ _
        rw [map_div₀, hc σ j, hb]
        field_simp
      choose Y hY using hd
      have hy (j) : X j = (b : L) * algebraMap K L (Y j) := by
        rw [hY j]; field_simp
      refine ⟨Y, ?_, hy⟩
      intro hz
      exact hi (by simpa [hz] using hy i)
    · rintro ⟨Y, _, hy⟩ σ
      rw [chart i hi σ, hy i, map_mul, σ.commutes]
      have hn : algebraMap K L (Y i) ≠ 0 := by
        intro hz; exact hi (by simp [hy i, hz])
      field_simp
  refine ⟨c, hc, ?_, criterion, chart, ?_⟩
  · intro σ τ
    apply mul_right_cancel₀ hi
    rw [← hc, AlgEquiv.trans_apply, hc σ i, map_mul, hc τ i, mul_assoc]
  · let b := Units.mk0 (X i) hi
    exact ⟨b, (criterion b).mp (chart i hi)⟩
