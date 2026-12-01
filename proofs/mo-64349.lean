import OMAStatements.S_mo_64349
import Mathlib
open OMA.S_mo_64349
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_64349.main := by
  intro I J X _ _ _ x y u v hu hv _ _
  dsimp only
  have hm (a : X) : 0 ≤ mass y v a := by
    unfold mass
    exact Finset.sum_nonneg fun j _ => by split <;> simp [hv]
  have hw (i : I) := mul_nonneg (hu i) (hm (x i))
  have hp (a : X) : mass x (fun i => u i * mass y v (x i)) a = mass x u a * mass y v a := by
    simp only [mass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h <;> simp_all
  refine ⟨hp, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mp h
      have hui : 0 < u i := by nlinarith [hu i, hm (x i)]
      have hmi : 0 < mass y v (x i) := by nlinarith [hu i, hm (x i)]
      unfold mass at hmi
      obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => show 0 ≤ (if y j = x i then v j else 0) by split <;> simp [hv])).mp hmi
      split at hj
      next e => exact ⟨i,j,hui,hj,e.symm⟩
      next => linarith
    · rintro ⟨i,j,hi,hj,e⟩
      apply (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mpr
      refine ⟨i, Finset.mem_univ _, mul_pos hi ?_⟩
      unfold mass
      apply (Finset.sum_pos_iff_of_nonneg (fun j _ => by split <;> simp [hv])).mpr
      exact ⟨j, Finset.mem_univ _, by simpa [e] using hj⟩
  · intro hz
    refine ⟨fun i => div_nonneg (hw i) hz.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hz.ne']
    · intro a
      rw [← hp, mass, mass, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
