import OMAStatements.S_mo_361580

namespace OMA.X_mo_361580

open OMA.S_mo_361580

theorem act_apply {G X H : Type*} [Group G] [MulAction G X] [Group H] (g : G) (f : X → H) (x : X) :
    (onFunctions G X H g) f x = f (g⁻¹ • x) := rfl

end OMA.X_mo_361580

open OMA.X_mo_361580 in
theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  constructor
  · intro hφ
    have h1 : ∀ x, φ 1 x = 1 := by
      intro x
      have := hφ 1 1 x
      simp only [mul_one, one_smul] at this
      have : φ 1 x * φ 1 x = φ 1 x * 1 := by rw [mul_one]; exact this.symm
      exact mul_left_cancel this
    refine ⟨{ toFun := fun g => ⟨fun x => φ g (g⁻¹ • x), g⟩
              map_one' := ?_
              map_mul' := ?_ }, fun g => rfl, fun g x => ?_⟩
    · apply SemidirectProduct.ext
      · funext x; simp [h1]
      · rfl
    · intro g k
      apply SemidirectProduct.ext
      · funext x
        rw [SemidirectProduct.mul_left, Pi.mul_apply, act_apply]
        simp only
        rw [mul_inv_rev, mul_smul, hφ g k, smul_inv_smul, ← mul_smul]
      · rfl
    · simp
  · rintro ⟨s, hs1, hs2⟩ g k x
    have e := congrArg (fun z => z.left ((g * k) • x)) (map_mul s g k)
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, act_apply] at e
    rw [hs2, hs1, mul_smul, hs2, inv_smul_smul, hs2] at e
    exact e
