import OMAStatements.S_mo_282245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g hg L _ _ b E d hd hdiv h_left h_right
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := h.2 (b.coord (.inr i))
    have he := h_right x i
    rw [hx] at he
    have hv : b.coord (.inr i) (b (.inr i)) = 1 := by simp [Module.Basis.coord_apply]
    rw [hv] at he
    have hu : IsUnit (d i) := IsUnit.of_mul_eq_one _ he.symm
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h
    · have := hd i; omega
  · intro h
    constructor
    · intro x y e
      apply b.repr.injective
      ext j
      cases j with
      | inl i => simpa [h_right, h] using congrArg (fun f : Module.Dual ℤ L => f (b (.inr i))) e
      | inr i => simpa [h_left, h] using congrArg (fun f : Module.Dual ℤ L => f (b (.inl i))) e
    · intro f
      let c : Fin g ⊕ Fin g → ℤ := Sum.elim (fun i => f (b (.inr i))) (fun i => -f (b (.inl i)))
      refine ⟨b.equivFun.symm c, b.ext ?_⟩
      intro j
      have hc (k) : b.repr (b.equivFun.symm c) k = c k := congrFun (b.equivFun.apply_symm_apply c) k
      cases j with
      | inl i => rw [h_left, hc, h]; simp [c]
      | inr i => rw [h_right, hc, h]; simp [c]
