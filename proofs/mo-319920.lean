import OMAStatements.S_mo_319920
import Mathlib
open OMA.S_mo_319920 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319920.main) := by
  intro h
  have hw : WeakPoint ℝ := by
    constructor
    · infer_instance
    · intro n x
      constructor
      intro a b
      induction a, b using Quotient.inductionOn₂ with
      | h f g =>
        apply Quotient.sound
        change Nonempty (ContinuousMap.HomotopyRel f.val g.val _)
        refine ⟨{ toFun := fun p =>
                    (1 - (p.1 : ℝ)) * f.val p.2 + (p.1 : ℝ) * g.val p.2
                  continuous_toFun := by fun_prop
                  map_zero_left := by simp
                  map_one_left := by simp
                  prop' := ?_ }⟩
        intro t y hy
        change (1 - (t : ℝ)) * f.val y + (t : ℝ) * g.val y = f.val y
        rw [f.property y hy, g.property y hy]
        ring
  have hc := (h ℝ ℕ hw).1
  letI : TopologicalSpace (ℕ → ℝ) := box ℕ ℝ
  letI : PathConnectedSpace (ℕ → ℝ) := hc
  let B : Set (ℕ → ℝ) := {f | ∃ M : ℝ, ∀ i, f i ≤ M}
  have nb (f : ℕ → ℝ) :
      IsOpen {g : ℕ → ℝ | ∀ i, g i ∈ Ioo (f i - 1) (f i + 1)} := by
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨_, fun _ => isOpen_Ioo, rfl⟩
  have loc (s : Set (ℕ → ℝ))
      (hs : ∀ f ∈ s, ∀ g : ℕ → ℝ,
        (∀ i, g i ∈ Ioo (f i - 1) (f i + 1)) → g ∈ s) : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    intro f hf
    apply Filter.mem_of_superset
      ((nb f).mem_nhds (x := f) (fun i => ⟨by linarith, by linarith⟩))
    exact hs f hf
  have hB : IsClopen B := by
    constructor
    · rw [← isOpen_compl_iff]
      apply loc
      intro f hf g hg hb
      obtain ⟨M, hM⟩ := hb
      apply hf
      exact ⟨M + 1, fun i => by linarith [(hg i).1, hM i]⟩
    · apply loc
      intro f hf g hg
      obtain ⟨M, hM⟩ := hf
      exact ⟨M + 1, fun i => by linarith [(hg i).2, hM i]⟩
  have hu := hB.eq_univ (show B.Nonempty from ⟨fun _ => 0, 0, fun _ => le_rfl⟩)
  have hh : (fun i : ℕ => (i : ℝ)) ∈ B := hu.symm ▸ mem_univ _
  obtain ⟨M, hM⟩ := hh
  obtain ⟨i, hi⟩ := exists_nat_gt M
  exact (not_le_of_gt hi) (hM i)
