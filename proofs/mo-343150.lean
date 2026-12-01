import OMAStatements.S_mo_343150

open OMA.S_mo_343150

theorem OMA.solution : type_of% @OMA.S_mo_343150.main := by
  intro M _ _ h
  classical
  obtain ⟨F,hF⟩ := h
  let invOf (u : M) := Classical.epsilon (fun s : M => u * s = 1)
  let T := (F ×ˢ F).image (fun p => invOf p.1 * p.2)
  have hT : (T : Set M) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨s,hs⟩ := hF ![1,g]
    obtain ⟨u,hu,hu'⟩ := hs 0
    obtain ⟨v,hv,hv'⟩ := hs 1
    change 1 = s*u at hu'
    change g = s*v at hv'
    have hsu : u*s = 1 := by
      apply mul_left_cancel (a := s)
      rw [← mul_assoc, ← hu', one_mul, mul_one]
    have hinv : u * invOf u = 1 := Classical.epsilon_spec (p := fun z : M => u*z = 1) ⟨s, hsu⟩
    have heq : invOf u = s := calc
      invOf u = (s*u) * invOf u := by rw [← hu', one_mul]
      _ = s := by rw [mul_assoc, hinv, mul_one]
    change g ∈ T
    apply Finset.mem_image.mpr
    exact ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, by simpa only [heq] using hv'.symm⟩
  exact Set.finite_univ_iff.mp (hT ▸ T.finite_toSet)
