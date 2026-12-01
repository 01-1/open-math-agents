import OMAStatements.S_mo_364633
import Mathlib
open OMA.S_mo_364633
namespace Work
variable {p q : ℕ}
private def D (c : C p q) (r : R p q) (x : Box p q) : Box p q := ((c.val (r.val x)).1,x.2)
private theorem injD (c : C p q) (r : R p q) : Function.Injective (D c r) ↔ ∀ j, test c r j := by
 constructor
 · intro h j i k e
   exact congrArg Prod.fst (h (show D c r (i,j) = D c r (k,j) from Prod.ext e rfl))
 · rintro h ⟨i,j⟩ ⟨k,l⟩ e
   have a : j = l := congrArg Prod.snd e
   subst l
   have he := congrArg Prod.fst e
   exact Prod.ext (h j he) rfl
private theorem forced (a : R p q) (c : C p q) (r : R p q) (b : C p q) (h : closed (a,c,r,b)) : ∀ x, b.val.symm x = D c r x := by
 intro x
 have e := DFunLike.congr_fun h (b.val.symm x)
 change a.val (c.val (r.val (b.val (b.val.symm x)))) = b.val.symm x at e
 rw [Equiv.apply_symm_apply] at e
 apply Prod.ext
 · rw [← e]; exact a.property _
 · change (b.val.symm x).2 = x.2
   simpa using (b.property (b.val.symm x)).symm
private noncomputable def equivQ : {t : R p q × C p q × R p q × C p q // closed t} ≃ Σ c : C p q, {r : R p q // ∀ j, test c r j} := by
 classical
 let f : {t : R p q × C p q × R p q × C p q // closed t} → Σ c : C p q, {r : R p q // ∀ j, test c r j} := fun ⟨⟨a,c,r,b⟩,h⟩ => ⟨c,r,(injD c r).mp (by rw [← funext (forced a c r b h)]; exact b.val.symm.injective)⟩
 apply Equiv.ofBijective f
 constructor
 · rintro ⟨⟨a,c,r,b⟩,h⟩ ⟨⟨a',c',r',b'⟩,h'⟩ e
   have ec : c = c' := congrArg Sigma.fst e
   subst c'
   have er : r = r' := by simpa [f] using e
   subst r'
   have hs : b.val.symm = b'.val.symm := Equiv.ext fun x => (forced a c r b h x).trans (forced a' c r b' h' x).symm
   have eb : b = b' := Subtype.ext (congrArg (fun z : Equiv.Perm (Box p q) => z.symm) hs)
   subst b'
   change a.val * c.val * r.val * b.val = 1 at h
   change a'.val * c.val * r.val * b.val = 1 at h'
   have ea : a = a' := Subtype.ext (mul_right_cancel (mul_right_cancel (mul_right_cancel (h.trans h'.symm))))
   subst a'; rfl
 · rintro ⟨c,r,h⟩
   let d := Equiv.ofBijective (D c r) ((Finite.injective_iff_bijective).mp ((injD c r).mpr h))
   let m := c.val * r.val
   let a : R p q := ⟨d * m⁻¹, fun x => by change (m (m.symm x)).1 = x.1; simp⟩
   let b : C p q := ⟨d.symm, fun x => by have e := congrArg Prod.snd (d.apply_symm_apply x); exact e⟩
   have hh : closed (a,c,r,b) := by change (d * m⁻¹) * c.val * r.val * d⁻¹ = 1; dsimp [m]; group
   exact ⟨⟨(a,c,r,b),hh⟩,rfl⟩
end Work
theorem OMA.solution : type_of% @OMA.S_mo_364633.main := by
 classical
 intro p q hp hq
 rw [Nat.card_congr Work.equivQ, Nat.card_eq_fintype_card, Fintype.card_sigma]
 apply Finset.sum_congr rfl
 intro c _
 rw [Fintype.card_subtype, Finset.card_filter]
 apply Finset.sum_congr rfl
 intro r _
 by_cases h : ∀ j, test c r j
 · simp [h]
 · obtain ⟨j,hj⟩ := not_forall.mp h
   rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]
