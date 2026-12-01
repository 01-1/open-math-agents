import OMAStatements.S_mo_414650
import Mathlib

open OMA.S_mo_414650

namespace OMA.RowCount

private abbrev Row (n : ℕ) := {v : Fin n → Fin 3 // v ≠ 0}

private def row {n : ℕ} (A : Good n) (i : Fin n) : Row n :=
  ⟨A.val i, by
    intro h
    apply A.property.2
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have e := congrFun h j
    change A.val i j = 0 at e
    simp [e, val]⟩

private theorem decode_zero {x : Fin 3} (h : val x = 0) : x = 0 := by
  fin_cases x <;> simp [val] at h ⊢

private theorem inj {n : ℕ} (A : Good n) : Function.Injective (row A) := by
  intro i j h
  by_contra ne
  have eq := congrArg Subtype.val h
  change A.val i = A.val j at eq
  have s := A.property.1 i j ne
  rw [eq] at s
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ Finset.univ) => mul_self_nonneg (val (A.val j k)))).mp s
  apply (row A j).property
  funext k
  have hk := hz k (Finset.mem_univ k)
  apply decode_zero
  rcases mul_eq_zero.mp hk with h | h <;> exact h

private noncomputable def rows {n : ℕ} (A : Good n) : {s : Finset (Row n) // s.card = n} := by
  classical
  exact ⟨Finset.univ.image (row A), by simp [Finset.card_image_of_injective _ (inj A)]⟩

private theorem same {n : ℕ} {A B : Good n} (h : rows A = rows B) : Step A B := by
  classical
  have hs := congrArg Subtype.val h
  change Finset.univ.image (row A) = Finset.univ.image (row B) at hs
  have he (i : Fin n) : ∃ k, row A k = row B i := by
    have hm : row B i ∈ Finset.univ.image (row A) := by rw [hs]; simp
    simpa using hm
  choose p hp using he
  have pi : Function.Injective p := by
    intro i j e
    apply inj B
    rw [← hp i, e, hp j]
  refine ⟨Equiv.ofBijective p ⟨pi, Finite.surjective_of_injective pi⟩, Equiv.refl _, fun _ => false, fun _ => false, ?_⟩
  intro i j
  exact (congrFun (congrArg Subtype.val (hp i)) j).symm

end OMA.RowCount

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  classical
  intro n _
  let f (x : Classes n) := RowCount.rows x.out
  have hf : Function.Injective f := by
    intro x y h
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _ (RowCount.same h)
  have hc := Nat.card_le_card_of_injective f hf
  have hr : Fintype.card (RowCount.Row n) = 3^n - 1 := by
    rw [Fintype.card_subtype_compl (fun v : Fin n → Fin 3 => v = 0)]
    simp
  simpa [Nat.card_eq_fintype_card, Fintype.card_finset_len, hr] using hc
