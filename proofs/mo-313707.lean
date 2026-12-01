import OMAStatements.S_mo_313707
import Mathlib
open OMA.S_mo_313707
theorem OMA.solution : type_of% @OMA.S_mo_313707.main := by
  intro N _ _ p hp
  apply Nonempty.intro
  apply Submodule.quotEquivOfEq
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    refine ⟨Finsupp.single z (p 1), ?_⟩
    simp only [d₂, Finsupp.lsum_single]
    apply Subtype.ext
    apply Prod.ext
    · change z.val.1 • p 1 = p z.val.1
      rw [← p.map_smul, smul_eq_mul, mul_one]
    · change z.val.2 • p 1 = p z.val.2
      rw [← p.map_smul, smul_eq_mul, mul_one]
  · rintro _ ⟨f,rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simpa only [map_add] using (red p).range.add_mem hf hg
    | single z n =>
      obtain ⟨s,rfl⟩ := hp n
      refine ⟨s • z, ?_⟩
      simp only [d₂, Finsupp.lsum_single]
      apply Subtype.ext
      apply Prod.ext
      · change p (s * z.val.1) = z.val.1 • p s
        rw [mul_comm, ← p.map_smul]; rfl
      · change p (s * z.val.2) = z.val.2 • p s
        rw [mul_comm, ← p.map_smul]; rfl
