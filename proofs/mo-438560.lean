import OMAStatements.S_mo_438560

open OMA.S_mo_438560

theorem OMA.solution : type_of% @OMA.S_mo_438560.main := by
  constructor
  · intro p hp U h
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hxU, hx⟩ := h 0 1
    obtain ⟨y, hyU, hy⟩ := h 1 1
    by_cases hx₁ : x 1 = 0
    swap
    · refine ⟨x, hxU, fun i => ?_⟩
      fin_cases i
      · exact hx ▸ one_ne_zero
      · exact hx₁
    by_cases hy₀ : y 0 = 0
    swap
    · refine ⟨y, hyU, fun i => ?_⟩
      fin_cases i
      · exact hy₀
      · exact hy ▸ one_ne_zero
    refine ⟨x + y, U.add_mem hxU hyU, fun i => ?_⟩
    fin_cases i
    · change x 0 + y 0 ≠ 0
      simp [hx, hy₀]
    · change x 1 + y 1 ≠ 0
      simp [hx₁, hy]
  constructor
  · intro p hp n U hdim h
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, _, hx⟩ := finrank_eq_one_iff'.1 hdim
    refine ⟨(x : Fin n → ZMod p), x.property, fun i hi => ?_⟩
    obtain ⟨y, hyU, hy⟩ := h i 1
    obtain ⟨c, hc⟩ := hx ⟨y, hyU⟩
    have he := congrArg (fun u : U => (u : Fin n → ZMod p) i) hc
    change c * (x : Fin n → ZMod p) i = y i at he
    rw [hi, mul_zero, hy] at he
    exact zero_ne_one he
  let U := Submodule.span (ZMod 2) ({![1, 1, 0], ![0, 1, 1]} : Set (Fin 3 → ZMod 2))
  have hx : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ U := Submodule.subset_span (by simp)
  have hy : (![0, 1, 1] : Fin 3 → ZMod 2) ∈ U := Submodule.subset_span (by simp)
  change CoordFull U ∧ ∀ x ∈ U, ¬ FullySupported x
  constructor
  · intro i c
    fin_cases i
    · exact ⟨c • ![1, 1, 0], U.smul_mem c hx, by simp⟩
    · exact ⟨c • ![1, 1, 0], U.smul_mem c hx, by simp⟩
    · exact ⟨c • ![0, 1, 1], U.smul_mem c hy, by simp⟩
  let S : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => w 0 + w 1 + w 2
      map_add' := fun u w => by simp only [Pi.add_apply]; ring
      map_smul' := fun c w => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring }
  have hker : U ≤ S.ker := by
    apply Submodule.span_le.mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · change (1 + 1 + 0 : ZMod 2) = 0
      decide
    · change (0 + 1 + 1 : ZMod 2) = 0
      decide
  intro w hw hs
  have hw0 := hker hw
  change w 0 + w 1 + w 2 = 0 at hw0
  have he : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [he _ (hs 0), he _ (hs 1), he _ (hs 2)] at hw0
  exact (by decide : (1 + 1 + 1 : ZMod 2) ≠ 0) hw0
