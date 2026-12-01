import OMAStatements.S_mo_255073
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped OMA.S_mo_255073

namespace OMA.S_mo_255073

private noncomputable def count {X : Type*} (p : X → Prop) : ℤ :=
  Nat.card {x // p x}

private theorem count_nonneg {X : Type*} (p : X → Prop) : 0 ≤ count p :=
  Int.natCast_nonneg _

private theorem count_eq_zero {X : Type*} [Finite X] (p : X → Prop) :
    count p = 0 ↔ ¬ ∃ x, p x := by
  rw [count, Int.natCast_eq_zero, Nat.card_eq_zero]
  simp only [Finite.not_infinite, or_false]
  constructor
  · rintro h ⟨x, hx⟩
    exact h.false ⟨x, hx⟩
  · intro h
    exact ⟨fun x => h ⟨x.1, x.2⟩⟩

private theorem count_by_fibers {X L : Type*} [Finite X] [Fintype L]
    (p : X → Prop) (g : X → L) (s : Finset L) :
    count (fun x => p x ∧ g x ∈ s) = ∑ l ∈ s, count (fun x => p x ∧ g x = l) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let t := Finset.univ.filter p
  have count_filter (q : X → Prop) [DecidablePred q] :
      count (fun x => p x ∧ q x) = ∑ x ∈ t.filter q, (1 : ℤ) := by
    have h : count (fun x => p x ∧ q x) = ↑(t.filter q).card := by
      simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype, t, Finset.filter_filter]
    rw [h, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp
  calc
    _ = ∑ x ∈ t with g x ∈ s, (1 : ℤ) := count_filter _
    _ = ∑ j ∈ s, ∑ x ∈ t with g x = j, (1 : ℤ) :=
      (Finset.sum_fiberwise_eq_sum_filter t s g (fun _ => (1 : ℤ))).symm
    _ = _ := Finset.sum_congr rfl fun j _ => (count_filter (fun x => g x = j)).symm

private theorem count_ge {X L : Type*} [Finite X] [Fintype L] [Preorder L]
    [LocallyFiniteOrderTop L] (g : X → L) (l : L) :
    count (fun x => l ≤ g x) = ∑ j ∈ Ici l, count (fun x => g x = j) := by
  simpa only [true_and, Finset.mem_Ici] using count_by_fibers (fun _ => True) g (Ici l)

private theorem count_le {X L : Type*} [Finite X] [Fintype L] [Preorder L]
    [LocallyFiniteOrderBot L] (p : X → Prop) (g : X → L) (l : L) :
    count (fun x => p x ∧ g x ≤ l) = ∑ j ∈ Iic l, count (fun x => p x ∧ g x = j) := by
  simpa only [Finset.mem_Iic] using count_by_fibers p g (Iic l)

private theorem count_prod {X Y : Type*} (p : X → Prop) (q : Y → Prop) :
    count (fun z : X × Y => p z.1 ∧ q z.2) = count p * count q := by
  let e : {z : X × Y // p z.1 ∧ q z.2} ≃ {x // p x} × {y // q y} :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (Nat.card _ : ℤ) = (Nat.card _ : ℤ) * (Nat.card _ : ℤ)
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul]

private theorem closed_under_iff {X L : Type*} [Finite X] (g : X → L) (op : L → L → L) :
    (∀ ⦃a⦄, a ∈ Set.range g → ∀ ⦃b⦄, b ∈ Set.range g → op a b ∈ Set.range g) ↔
    ∀ l ∉ Set.range g, count (fun z : X × X => op (g z.1) (g z.2) = l) = 0 := by
  constructor
  · intro h l hl
    apply (count_eq_zero _).2
    rintro ⟨⟨x, y⟩, rfl⟩
    exact hl (h ⟨x, rfl⟩ ⟨y, rfl⟩)
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    by_contra hl
    exact (count_eq_zero _).1 (h _ hl) ⟨(x, y), rfl⟩

variable {G : Type*} [Group G]

private theorem tableCount_eq (H J : Subgroup G) :
    tableCount H J = count (fun f : G →* G => H ≤ f.eqLocus (MonoidHom.id G) ∧ f.range ≤ J) := by
  apply congrArg (fun n : ℕ => (n : ℤ))
  apply Nat.card_congr
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨f, hf⟩
    refine ⟨J.subtype.comp f, ?_, ?_⟩
    · intro x hx
      exact hf x hx
    · rintro _ ⟨x, rfl⟩
      exact (f x).2
  · rintro ⟨f, hfix, hRange⟩
    exact ⟨f.codRestrict J (fun x => hRange ⟨x, rfl⟩), fun _ hx => hfix hx⟩
  · intro f
    exact Subtype.ext (MonoidHom.ext fun _ => Subtype.ext rfl)
  · rintro ⟨f, hfix, hRange⟩
    exact Subtype.ext (MonoidHom.ext fun _ => rfl)

variable [Finite G]

private theorem containingCount_eq (H : Subgroup G) :
    containingCount H = count (fun f : G ≃* G => H ≤ fixedSubgroup f) := by
  classical
  let : Finite (G →* G) := Finite.of_injective (fun f : G →* G => (f : G → G))
    DFunLike.coe_injective
  let f : Subgroup G → ℤ := fun J =>
    count (fun k : G →* G => H ≤ k.eqLocus (MonoidHom.id G) ∧ k.range = J)
  have h (J : Subgroup G) : tableCount H J = ∑ K ∈ Iic J, f K := by
    rw [tableCount_eq]
    exact count_le (fun k : G →* G => H ≤ k.eqLocus (MonoidHom.id G)) MonoidHom.range J
  change lowerTransform (tableCount H) ⊤ = _
  rw [lowerTransform, ← IncidenceAlgebra.moebius_inversion_bot f (tableCount H) h]
  apply congrArg (fun n : ℕ => (n : ℤ))
  apply Nat.card_congr
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨k, hfix, hrange⟩
    have hsurj := MonoidHom.range_eq_top.mp hrange
    exact ⟨MulEquiv.ofBijective k ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hfix⟩
  · rintro ⟨k, hfix⟩
    exact ⟨k.toMonoidHom, hfix, MonoidHom.range_eq_top.mpr k.surjective⟩
  · rintro ⟨k, hfix, hRange⟩
    exact Subtype.ext (MonoidHom.ext fun _ => rfl)
  · intro k
    exact Subtype.ext (MulEquiv.ext fun _ => rfl)

private theorem exactCount_eq (H : Subgroup G) :
    exactCount H = count (fun f : G ≃* G => fixedSubgroup f = H) := by
  classical
  apply (IncidenceAlgebra.moebius_inversion_top _ _ ?_ H).symm
  intro J
  rw [containingCount_eq]
  exact count_ge fixedSubgroup J

private theorem containedCount_eq (H : Subgroup G) :
    containedCount H = count (fun f : G ≃* G => fixedSubgroup f ≤ H) := by
  simp only [containedCount, exactCount_eq]
  simpa only [true_and] using (count_le (fun _ => True) fixedSubgroup H).symm

private theorem meetTransform_eq (H : Subgroup G) :
    upperTransform (fun J => containingCount J ^ 2) H =
      count (fun z : (G ≃* G) × (G ≃* G) => fixedSubgroup z.1 ⊓ fixedSubgroup z.2 = H) := by
  classical
  apply (IncidenceAlgebra.moebius_inversion_top _ _ ?_ H).symm
  intro J
  rw [containingCount_eq, pow_two, ← count_prod]
  simpa only [le_inf_iff] using
    count_ge (fun z : (G ≃* G) × (G ≃* G) => fixedSubgroup z.1 ⊓ fixedSubgroup z.2) J

private theorem joinTransform_eq (H : Subgroup G) :
    lowerTransform (fun J => containedCount J ^ 2) H =
      count (fun z : (G ≃* G) × (G ≃* G) => fixedSubgroup z.1 ⊔ fixedSubgroup z.2 = H) := by
  classical
  apply (IncidenceAlgebra.moebius_inversion_bot _ _ ?_ H).symm
  intro J
  rw [containedCount_eq, pow_two, ← count_prod]
  simpa only [true_and, sup_le_iff] using
    count_le (fun _ => True)
      (fun z : (G ≃* G) × (G ≃* G) => fixedSubgroup z.1 ⊔ fixedSubgroup z.2) J

end OMA.S_mo_255073

open OMA.S_mo_255073 in
theorem OMA.solution : type_of% @OMA.S_mo_255073.main := by
  intro G _ _
  let fixed := fixedSubgroup (G := G)
  have hExact (H : Subgroup G) : exactCount H = 0 ↔ H ∉ Set.range fixed := by
    rw [exactCount_eq, count_eq_zero]
    rfl
  classical
  unfold obstruction
  simp only [hExact, meetTransform_eq, joinTransform_eq]
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h H _
      by_cases hH : H ∈ Set.range fixed
      · simp [hH]
      · rw [if_pos hH,
          (closed_under_iff fixed (· ⊓ ·)).mp h.infClosed H hH,
          (closed_under_iff fixed (· ⊔ ·)).mp h.supClosed H hH, add_zero]
    · intro h
      have hPair (H : Subgroup G) (hH : H ∉ Set.range fixed) := by
        have hZero := h H (Finset.mem_univ H)
        rw [if_pos hH] at hZero
        exact (add_eq_zero_iff_of_nonneg (count_nonneg _) (count_nonneg _)).mp hZero
      exact ⟨(closed_under_iff fixed (· ⊔ ·)).mpr (fun H hH => (hPair H hH).2),
        (closed_under_iff fixed (· ⊓ ·)).mpr (fun H hH => (hPair H hH).1)⟩
  · intro H _
    split
    · exact add_nonneg (count_nonneg _) (count_nonneg _)
    · exact le_rfl
