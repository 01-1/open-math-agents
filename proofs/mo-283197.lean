import OMAStatements.S_mo_283197
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open OMA.S_mo_283197
open scoped InnerProductSpace

namespace OMA.S_mo_283197

-- The first four vectors are the coordinate axes. The last two lie in
-- complementary coordinate planes and are distinct from the axes.
private noncomputable def coordinates (i : Fin 6) (k : Fin 4) : ℝ :=
  if i.val < 4 then
    if i.val = k.val then 1 else 0
  else if i.val = 4 then
    if k.val = 0 then 3 / 5 else if k.val = 1 then 4 / 5 else 0
  else
    if k.val = 2 then 3 / 5 else if k.val = 3 then 4 / 5 else 0

private noncomputable def vectors (i : Fin 6) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (coordinates i)

private theorem vectors_inner (i j : Fin 6) :
    ⟪vectors i, vectors j⟫_ℝ =
      coordinates j 0 * coordinates i 0 + coordinates j 1 * coordinates i 1 +
        coordinates j 2 * coordinates i 2 + coordinates j 3 * coordinates i 3 := by
  simp [vectors, PiLp.inner_apply, Fin.sum_univ_four, add_assoc]

private theorem vectors_unit (i : Fin 6) : ‖vectors i‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, vectors_inner]
  fin_cases i <;> norm_num [coordinates, Fin.coe_ofNat_eq_mod]

private def original : SimpleGraph (Fin 6) where
  Adj i j := ⟪vectors i, vectors j⟫_ℝ = 0
  symm := ⟨fun _ _ h => (real_inner_comm _ _).trans h⟩
  loopless := ⟨fun i => by simp [vectors_unit]⟩

private def deleted : SimpleGraph (Fin 6) :=
  original.deleteEdges {s(4, 5)}

private theorem original_representable : HasFaithfulOrthogonalRepresentation 4 original := by
  refine ⟨vectors, vectors_unit, fun _ _ => Iff.rfl, ?_⟩
  have h : ∀ i j : Fin 6, i = j ∨ |⟪vectors i, vectors j⟫_ℝ| ≠ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [vectors_inner, coordinates, Fin.coe_ofNat_eq_mod, Fin.ext_iff]
  exact fun i j hij => (h i j).resolve_left hij

private def anchor (i : Fin 4) : Fin 6 :=
  ⟨i.val, lt_trans i.isLt (by decide)⟩

private theorem anchors_adjacent (i j : Fin 4) (hij : i ≠ j) :
    deleted.Adj (anchor i) (anchor j) := by
  have h : ∀ a b : Fin 4, a = b ∨ deleted.Adj (anchor a) (anchor b) := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [deleted, SimpleGraph.deleteEdges_adj, original, Set.mem_singleton_iff,
        Sym2.eq_iff, Fin.ext_iff, vectors_inner, anchor] <;>
      norm_num [coordinates, Fin.coe_ofNat_eq_mod]
  exact (h i j).resolve_left hij

private theorem adjacent_to_anchor (i : Fin 4) :
    deleted.Adj 4 (anchor i) ∨ deleted.Adj (anchor i) 5 := by
  fin_cases i <;>
    simp only [deleted, SimpleGraph.deleteEdges_adj, original, Set.mem_singleton_iff,
      Sym2.eq_iff, Fin.ext_iff, vectors_inner, anchor] <;>
    norm_num [coordinates, Fin.coe_ofNat_eq_mod]

private theorem deleted_not_representable : ¬ HasFaithfulOrthogonalRepresentation 4 deleted := by
  rintro ⟨v, hunit, hadj, _⟩
  have horth : Orthonormal ℝ (fun i => v (anchor i)) :=
    ⟨fun i => hunit (anchor i),
      fun i j hij => (hadj (anchor i) (anchor j)).mp (anchors_adjacent i j hij)⟩
  let basis := basisOfOrthonormalOfCardEqFinrank horth (by simp)
  let b := basis.toOrthonormalBasis (by simpa only [basis,
    coe_basisOfOrthonormalOfCardEqFinrank] using horth)
  have hb : ⇑b = fun i => v (anchor i) := by simp [b, basis]
  -- Every term in the inner-product expansion in this basis has a zero factor.
  have hzero : ⟪v 4, v 5⟫_ℝ = 0 := by
    rw [← b.sum_inner_mul_inner, hb]
    apply Finset.sum_eq_zero
    intro i _
    rcases adjacent_to_anchor i with h | h
    · rw [(hadj 4 (anchor i)).mp h, zero_mul]
    · rw [(hadj (anchor i) 5).mp h, mul_zero]
  have hedge : deleted.Adj 4 5 := (hadj 4 5).mpr hzero
  simp [deleted] at hedge

end OMA.S_mo_283197

theorem OMA.solution : type_of% @OMA.S_mo_283197.main := by
  intro _evasiveness
  exact ⟨6, 4, original, deleted, SimpleGraph.deleteEdges_le _,
    original_representable, deleted_not_representable⟩
