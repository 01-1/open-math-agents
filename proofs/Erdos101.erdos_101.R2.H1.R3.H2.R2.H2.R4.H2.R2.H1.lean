import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R2
import Mathlib

/-!
# Step `Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H2.R2.H1`: triples with distinct first lines

Hypothesis `H1` of the merged reduction
`reductions/Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H2.R2.lean` (credit @weed1231), whose
`main : H1 → H2 → …R4.H2` feeds this counting fact into `H2`.

Statement. A family `T` of triples of points of `S` that is injective on the first line
`t ↦ line[K, t.1, t.2.1]` has at most `|S| ^ 2` members.

Proof. That line map is injective on `T`, so `T` has as many members as its set of first lines;
every such line is `line[K, x, y]` for a pair `(x, y) ∈ S × S`; and `S × S` has `|S| ^ 2`
members. No geometry is used beyond the fact that the line is a function of the pair.
-/

namespace OMA.RowR2H1

open scoped Classical

theorem triples_le_sq (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : Finset (S × S × S))
    (hinj : (T : Set (S × S × S)).InjOn
      (fun t => line[ℝ, ((t.1 : S) : EuclideanSpace ℝ (Fin 2)),
        ((t.2.1 : S) : EuclideanSpace ℝ (Fin 2))])) :
    T.card ≤ S.card ^ 2 := by
  classical
  set φ : (S × S × S) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun t => line[ℝ, ((t.1 : S) : EuclideanSpace ℝ (Fin 2)),
      ((t.2.1 : S) : EuclideanSpace ℝ (Fin 2))] with hφ
  have hcard : (T.image φ).card = T.card :=
    Finset.card_image_of_injOn (fun a ha b hb h => hinj ha hb h)
  have hle : (T.image φ).card
      ≤ ((S ×ˢ S).image (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
          line[ℝ, p.1, p.2])).card := by
    apply Finset.card_le_card
    intro L hL
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hL
    exact Finset.mem_image.mpr
      ⟨(((t.1 : S) : EuclideanSpace ℝ (Fin 2)), ((t.2.1 : S) : EuclideanSpace ℝ (Fin 2))),
        Finset.mem_product.mpr ⟨(t.1).2, (t.2.1).2⟩, rfl⟩
  have hprod : ((S ×ˢ S).image (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      line[ℝ, p.1, p.2])).card ≤ (S ×ˢ S).card := Finset.card_image_le
  have hsq : (S ×ˢ S).card = S.card ^ 2 := by
    rw [Finset.card_product, pow_two]
  omega

end OMA.RowR2H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R2.H1 :=
  fun S T hinj => OMA.RowR2H1.triples_le_sq S T hinj
