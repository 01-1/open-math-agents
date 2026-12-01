import OMAStatements.S_mo_323127

namespace OMA.X_mo_323127

open OMA.S_mo_323127

noncomputable def U : PMF ℝ := PMF.uniformOfFinset ({1, 2} : Finset ℝ) (Finset.insert_nonempty 1 {2})

noncomputable def law : Parameter → PMF ℝ
  | .coin => U
  | .add p q => (law p).bind (fun x => (law q).map (fun y => x + y))
  | .mul p q => (law p).bind (fun x => (law q).map (fun y => x * y))

theorem inv (p : Parameter) : (law p).support.Finite ∧ (∀ x ∈ (law p).support, 1 ≤ x) ∧
    ∃ x y : ℝ, x ∈ (law p).support ∧ y ∈ (law p).support ∧ x ≠ y := by
  induction p with
  | coin =>
    have hs : (law .coin).support = ({1, 2} : Set ℝ) := by
      show U.support = _
      rw [U, PMF.support_uniformOfFinset]; simp
    rw [hs]
    refine ⟨Set.toFinite _, ?_, 1, 2, Set.mem_insert _ _,
      Set.mem_insert_of_mem _ (Set.mem_singleton 2), by norm_num⟩
    intro x hx
    rcases hx with rfl | rfl <;> norm_num
  | add p q ihp ihq =>
    obtain ⟨fp, pp, x1, x2, h1, h2, hne⟩ := ihp
    obtain ⟨fq, pq, y, -, hy, -, -⟩ := ihq
    simp only [law, PMF.support_bind, PMF.support_map]
    refine ⟨fp.biUnion fun a _ => fq.image _, ?_, x1 + y, x2 + y, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      have := pp a ha; have := pq b hb; linarith
    · simp only [Set.mem_iUnion, Set.mem_image]; exact ⟨x1, h1, y, hy, rfl⟩
    · simp only [Set.mem_iUnion, Set.mem_image]; exact ⟨x2, h2, y, hy, rfl⟩
    · intro h; exact hne (by linarith)
  | mul p q ihp ihq =>
    obtain ⟨fp, pp, x1, x2, h1, h2, hne⟩ := ihp
    obtain ⟨fq, pq, y, -, hy, -, -⟩ := ihq
    simp only [law, PMF.support_bind, PMF.support_map]
    refine ⟨fp.biUnion fun a _ => fq.image _, ?_, x1 * y, x2 * y, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      have := pp a ha; have := pq b hb; nlinarith
    · simp only [Set.mem_iUnion, Set.mem_image]; exact ⟨x1, h1, y, hy, rfl⟩
    · simp only [Set.mem_iUnion, Set.mem_image]; exact ⟨x2, h2, y, hy, rfl⟩
    · intro h
      have hy1 := pq y hy
      exact hne (mul_right_cancel₀ (by linarith) h)

end OMA.X_mo_323127

open OMA.X_mo_323127 in
theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  refine ⟨law, fun p => ⟨(inv p).1, (inv p).2.2⟩, fun p q => rfl, fun p q => rfl⟩
