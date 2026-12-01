import OMAStatements.S_mo_289962

namespace OMA.X_mo_289962

def active (p q : ℤ) : Prop := 0 ≤ q ∧ (p = -q ∨ p = -q + 1)

def cell (p q : ℤ) : Submodule ℚ ℚ :=
  if 0 ≤ q ∧ (p = -q ∨ p = -q + 1) then ⊤ else ⊥

lemma mem_cell (p q : ℤ) (a : ℚ) : a ∈ cell p q ↔ active p q ∨ a = 0 := by
  unfold cell active
  split <;> simp_all

noncomputable def arrow (p q r s : ℤ) (test : Prop) [Decidable test] (ht : test → active r s) :
    cell p q →ₗ[ℚ] cell r s := by
  exact (if test then (cell p q).subtype else 0).codRestrict _ fun x => by
    rw [mem_cell]
    by_cases h : test
    · exact Or.inl (ht h)
    · exact Or.inr (by simp [h])

noncomputable def dh (p q : ℤ) : cell p q →ₗ[ℚ] cell (p + 1) q :=
  arrow p q (p + 1) q (0 ≤ q ∧ p = -q) (by unfold active; omega)

noncomputable def dv (p q : ℤ) : cell p q →ₗ[ℚ] cell p (q + 1) :=
  arrow p q p (q + 1) (0 ≤ q ∧ p = -q) (by unfold active; omega)

lemma coe_arrow (p q r s : ℤ) (test : Prop) [Decidable test] (ht : test → active r s) (x : cell p q) :
    (↑(arrow p q r s test ht x) : ℚ) = if test then (x : ℚ) else 0 := by
  unfold arrow
  by_cases h : test <;> simp [h]

lemma coe_dh (p q : ℤ) (x : cell p q) :
    (↑(dh p q x) : ℚ) = if 0 ≤ q ∧ p = -q then (x : ℚ) else 0 := by
  exact coe_arrow _ _ _ _ _ _ _

lemma coe_dv (p q : ℤ) (x : cell p q) :
    (↑(dv p q x) : ℚ) = if 0 ≤ q ∧ p = -q then (x : ℚ) else 0 := by
  exact coe_arrow _ _ _ _ _ _ _

lemma hexact (p q : ℤ) : Function.Exact (dh p q) (dh (p + 1) q) := by
  intro x
  constructor
  · intro hz
    by_cases hin : 0 ≤ q ∧ p = -q
    · have hmem : (x : ℚ) ∈ cell p q := (mem_cell _ _ _).2 (Or.inl (by
        unfold active
        omega))
      exact ⟨⟨x, hmem⟩, Subtype.ext (by simp [coe_dh, hin])⟩
    · refine ⟨0, ?_⟩
      rw [map_zero]
      apply Subtype.ext
      change (0 : ℚ) = (x : ℚ)
      rcases (mem_cell _ _ _).1 x.property with ha | ha
      · unfold active at ha
        have hout : 0 ≤ q ∧ p + 1 = -q := by omega
        simpa [coe_dh, hout, eq_comm] using congrArg Subtype.val hz
      · exact ha.symm
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    simp only [coe_dh, ZeroMemClass.coe_zero]
    repeat' first | rfl | split
    all_goals omega

lemma vexact (p q : ℤ) (hq : q + 1 ≠ 0) : Function.Exact (dv p q) (dv p (q + 1)) := by
  intro x
  constructor
  · intro hz
    by_cases hin : 0 ≤ q ∧ p = -q
    · have hmem : (x : ℚ) ∈ cell p q := (mem_cell _ _ _).2 (Or.inl (by
        unfold active
        omega))
      exact ⟨⟨x, hmem⟩, Subtype.ext (by simp [coe_dv, hin])⟩
    · refine ⟨0, ?_⟩
      rw [map_zero]
      apply Subtype.ext
      change (0 : ℚ) = (x : ℚ)
      rcases (mem_cell _ _ _).1 x.property with ha | ha
      · unfold active at ha
        have hout : 0 ≤ q + 1 ∧ p = -(q + 1) := by omega
        simpa [coe_dv, hout, eq_comm] using congrArg Subtype.val hz
      · exact ha.symm
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    simp only [coe_dv, ZeroMemClass.coe_zero]
    repeat' first | rfl | split
    all_goals omega

end OMA.X_mo_289962

open OMA.X_mo_289962

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289962.main) := by
  intro h
  have hall := h ℚ (fun p q => cell p q) dh dv
    (fun p q x => by
      apply Subtype.ext
      simp only [coe_dh, ZeroMemClass.coe_zero]
      repeat' first | rfl | split
      all_goals omega)
    (fun p q x => by
      apply Subtype.ext
      simp only [coe_dv, ZeroMemClass.coe_zero]
      repeat' first | rfl | split
      all_goals omega)
    (fun p q x => by
      apply Subtype.ext
      simp only [coe_dh, coe_dv]
      repeat' first | rfl | split
      all_goals omega)
    hexact vexact
  let x : cell ((0 : ℤ) + 1) ((-1 : ℤ) + 1) :=
    ⟨1, (mem_cell _ _ _).2 (Or.inl (by unfold active; omega))⟩
  have hcycle : dv ((0 : ℤ) + 1) ((-1 : ℤ) + 1) x = 0 := by
    apply Subtype.ext
    norm_num [coe_dv]
  have hboundary : ∃ y : cell ((0 : ℤ) + 1 + 1) (-1),
      dh ((0 : ℤ) + 1) ((-1 : ℤ) + 1) x = dv ((0 : ℤ) + 1 + 1) (-1) y := by
    refine ⟨0, ?_⟩
    rw [map_zero]
    apply Subtype.ext
    norm_num [coe_dh]
  obtain ⟨z, w, hz, he⟩ := hall 0 (-1) x hcycle hboundary
  have hz' := congrArg Subtype.val hz
  norm_num [coe_dv] at hz'
  have he' := congrArg Subtype.val he
  norm_num [x, coe_dh, coe_dv, hz'] at he'
