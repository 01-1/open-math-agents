import OMAStatements.S_mo_118045
import Mathlib
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_118045.main := by
  intro ι R M _ _ _ _ p idem orth diag
  classical
  let e : M ≃ (∀ i, {x : M // p i • x = x}) := {
    toFun := fun x i => ⟨p i • x, by rw [← mul_smul, idem]⟩
    invFun := fun v => ∑ i, (v i).val
    left_inv := fun x => by change ∑ i, p i • x = x; rw [← Finset.sum_smul, diag, one_smul]
    right_inv := fun v => by
      funext i
      apply Subtype.ext
      change p i • (∑ j, (v j).val) = (v i).val
      rw [Finset.smul_sum, Finset.sum_eq_single i]
      · exact (v i).property
      · intro j _ h
        calc
          p i • (v j).val = p i • (p j • (v j).val) := by rw [(v j).property]
          _ = 0 := by rw [← mul_smul, orth i j (Ne.symm h), zero_smul]
      · simp }
  refine ⟨e, fun _ _ => rfl, fun _ => rfl, ?_⟩
  intro H _ cl h i v j hij
  simpa only [v.property] using (h i v.val j).2 hij
