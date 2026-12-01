import OMAStatements.S_mo_66473

namespace OMA.X_mo_66473

open OMA.S_mo_66473

variable {G A : Type*} [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
  [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A]

private theorem mem_row_iff {c x : C2 G A} :
    x ∈ row G A c ↔ ∃ b : G → A, c + d1 G A b = x := by
  simp [row, Finset.mem_image]

private theorem row_shift (c : C2 G A) (b : G → A) :
    row G A (c + d1 G A b) = row G A c := by
  ext x
  simp only [mem_row_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨b + a, by rw [map_add, add_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a - b, by rw [map_sub]; abel⟩

private def toRow (c : (d2 G A).ker) : ↥(rows G A) :=
  ⟨row G A c.val, Finset.mem_image.mpr
    ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩, rfl⟩⟩

private theorem toRow_eq_iff (c d : (d2 G A).ker) :
    toRow c = toRow d ↔ (c : H2 G A) = (d : H2 G A) := by
  rw [← QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_eq_mk']
  constructor
  · intro h
    have hd : d.val ∈ row G A d.val := mem_row_iff.mpr ⟨0, by simp⟩
    change d.val ∈ (toRow d).val at hd
    rw [← congrArg Subtype.val h] at hd
    change d.val ∈ row G A c.val at hd
    obtain ⟨b, hb⟩ := mem_row_iff.mp hd
    exact ⟨cob G A b, ⟨b, rfl⟩, Subtype.ext hb⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact Subtype.ext (row_shift c.val b).symm

private def rowMap : H2 G A → ↥(rows G A) :=
  Quotient.lift toRow fun c d h => (toRow_eq_iff c d).mpr (Quotient.sound h)

private theorem rowMap_bijective : Function.Bijective (rowMap : H2 G A → _) := by
  constructor
  · intro x y
    refine QuotientAddGroup.induction_on x fun c =>
      QuotientAddGroup.induction_on y fun d => ?_
    exact (toRow_eq_iff c d).mp
  · rintro ⟨s, hs⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(⟨c, (Finset.mem_filter.mp hc).2⟩ : (d2 G A).ker), rfl⟩

private theorem row_add (c d : C2 G A) :
    row G A (c + d) = addRows G A (row G A c) (row G A d) := by
  ext x
  simp only [addRows, Finset.mem_biUnion, Finset.mem_image, mem_row_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨c + d1 G A b, ⟨b, rfl⟩, d, ⟨0, by simp⟩, by abel⟩
  · rintro ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨b + a, by rw [map_add]; abel⟩

theorem result :
    ∃ e : H2 G A ≃ ↥(rows G A), ∀ x y : H2 G A,
      (e (x + y)).val = addRows G A (e x).val (e y).val := by
  refine ⟨Equiv.ofBijective rowMap rowMap_bijective, ?_⟩
  intro x y
  refine QuotientAddGroup.induction_on x fun c =>
    QuotientAddGroup.induction_on y fun d => ?_
  exact row_add c.val d.val

end OMA.X_mo_66473

theorem OMA.solution : type_of% @OMA.S_mo_66473.main := by
  intro G A _ _ _ _ _ _ _ _
  exact OMA.X_mo_66473.result
