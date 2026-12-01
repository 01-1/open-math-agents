import OMAStatements.S_mo_138682
import Mathlib
namespace OMA.S_mo_138682
open CategoryTheory
universe u v w
variable {J : Type u} [Category.{v} J] {A : J → Type w} [∀ i, CompleteLattice (A i)] {D : ∀ {i j : J}, (i ⟶ j) → sSupHom (A i) (A j)}
private theorem hull_le {t : Set (Sigma A)} {S : Carrier A D} : hull A D t ≤ S ↔ t ⊆ S.val := by
  constructor
  · intro h x hx; apply h; intro T _ ht; exact ht hx
  · intro h x hx; exact hx S.val S.property h
private theorem gen_le {i} {x : A i} {S : Carrier A D} : gen A D i x ≤ S ↔ Sigma.mk i x ∈ S.val := hull_le.trans Set.singleton_subset_iff
private theorem join_le {r : Set (Carrier A D)} {S : Carrier A D} : sSup r ≤ S ↔ ∀ T ∈ r, T ≤ S := by
  rw [show sSup r = hull A D {x | ∃ T ∈ r, x ∈ T.val} from rfl, hull_le]; constructor
  · intro h T ht x hx; exact h ⟨T,ht,hx⟩
  · rintro h x ⟨T,ht,hx⟩; exact h T ht hx
private theorem eq_test {S T : Carrier A D} (h : ∀ U, S ≤ U ↔ T ≤ U) : S = T := le_antisymm ((h T).2 le_rfl) ((h S).1 le_rfl)
end OMA.S_mo_138682
open OMA.S_mo_138682 in
theorem OMA.solution : type_of% @OMA.S_mo_138682.main := by
  intro J cat A inst D filt hid hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r; exact ⟨(join_le.mp le_rfl), fun _ h => join_le.mpr h⟩
  · intro i t; apply eq_test; intro U; simp only [gen_le, join_le, Set.forall_mem_image, U.property.1]
  · intro i j f x; apply eq_test; intro U; simpa only [gen_le] using (U.property.2 i j f x).symm
  · intro B instB g compat
    let val : Sigma A → B := fun x => g x.1 x.2
    let cut (b : B) : Carrier A D := ⟨{x | val x ≤ b}, by
      constructor
      · intro i t; change g i (sSup t) ≤ b ↔ ∀ x ∈ t, g i x ≤ b
        rw [map_sSup]; simp
      · intro i j f x; change g i x ≤ b ↔ g j (D f x) ≤ b; rw [compat]⟩
    let H (S : Carrier A D) := sSup (val '' S.val)
    have adj (S : Carrier A D) (b : B) : H S ≤ b ↔ S ≤ cut b := by
      change sSup (val '' S.val) ≤ b ↔ S.val ⊆ {x | val x ≤ b}
      constructor
      · intro h x hx; exact (le_sSup (Set.mem_image_of_mem val hx)).trans h
      · intro h; apply sSup_le; rintro _ ⟨x, hx, rfl⟩; exact h hx
    let h : sSupHom (Carrier A D) B := ⟨H, by
      intro r; apply le_antisymm
      · apply (adj _ _).2; apply join_le.2; intro T ht; apply (adj _ _).1; exact le_sSup ⟨T,ht,rfl⟩
      · apply sSup_le; rintro _ ⟨T,ht,rfl⟩; apply (adj _ _).2; exact ((join_le.mp le_rfl) T ht).trans ((adj _ _).1 le_rfl)⟩
    have hg (i) (x : A i) : h (gen A D i x) = g i x := by
      change H _ = _; apply le_antisymm
      · exact (adj _ _).2 (gen_le.2 le_rfl)
      · exact gen_le.1 ((adj _ _).1 le_rfl)
    refine ⟨h,hg,?_⟩; intro k hk; ext S
    let tag : Sigma A → Carrier A D := fun x => gen A D x.1 x.2
    have repr : S = sSup (tag '' S.val) := by
      apply eq_test; intro U; rw [join_le]; simp only [Set.forall_mem_image, tag, gen_le]; rfl
    conv_lhs => rw [repr, map_sSup]
    change sSup (k '' (tag '' S.val)) = sSup (val '' S.val)
    rw [Set.image_image]; congr 2; funext x; exact hk _ _
