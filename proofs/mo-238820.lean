import OMAStatements.S_mo_238820
import Mathlib
namespace OMA.S_mo_238820
private abbrev F := ZMod 2
private abbrev K := AlgebraicClosure F
private theorem tors (a : Kˣ) : ∃ m : ℕ, 0 < m ∧ a^m = 1 := by
  let E := IntermediateField.adjoin F ({(a : K)} : Set K)
  letI : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) (a : K))
  letI : Finite E := Module.finite_of_finite F
  let x : E := ⟨a, IntermediateField.mem_adjoin_simple_self F _⟩
  have hx : x ≠ 0 := fun h => a.ne_zero (congrArg Subtype.val h)
  let u := Units.mk0 x hx
  refine ⟨orderOf u, orderOf_pos u, Units.ext ?_⟩
  exact congrArg (fun v : Eˣ => ((v : E) : K)) (pow_orderOf_eq_one u)
private noncomputable abbrev q := QuotientAddGroup.mk' (rel K 2)
private noncomputable def s (t : Fin 2 → Kˣ) := q (FreeAbelianGroup.of t)
private noncomputable def slot (t : Fin 2 → Kˣ) (i : Fin 2) : Additive Kˣ →+ Milnor K 2 := by
  let f := fun a : Additive Kˣ => s (Function.update t i a.toMul)
  have h (a b : Additive Kˣ) : f (a+b) = f a + f b := by
    have hr : FreeAbelianGroup.of (Function.update t i (a.toMul*b.toMul)) - FreeAbelianGroup.of (Function.update t i a.toMul) - FreeAbelianGroup.of (Function.update t i b.toMul) ∈ rel K 2 := AddSubgroup.subset_closure (Or.inl ⟨t,i,a.toMul,b.toMul,rfl⟩)
    have hz := (QuotientAddGroup.eq_zero_iff _).2 hr
    change q (_ - _ - _) = 0 at hz
    rw [map_sub, map_sub] at hz
    change f (a+b) - f a - f b = 0 at hz
    simpa [add_comm] using eq_add_of_sub_eq (sub_eq_zero.mp hz)
  exact { toFun := f, map_zero' := add_eq_left.mp (by simpa only [zero_add] using (h 0 0).symm), map_add' := h }
private theorem vanish (t : Fin 2 → Kˣ) : s t = 0 := by
  obtain ⟨m,hm,ha⟩ := tors (t 0)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((t 1 : Kˣ) : K) hm
  have hn : z ≠ 0 := by intro e; rw [e,zero_pow hm.ne'] at hz; exact (t 1).ne_zero hz.symm
  let b := Units.mk0 z hn
  have hb : b^m = t 1 := Units.ext hz
  let u := Function.update t 1 b
  have h₁ := (slot t 1).map_nsmul m (Additive.ofMul b)
  have h₀ := (slot u 0).map_nsmul m (Additive.ofMul (t 0))
  change s (Function.update t 1 (b^m)) = m • s u at h₁
  change s (Function.update u 0 ((t 0)^m)) = m • s (Function.update u 0 (t 0)) at h₀
  rw [hb,Function.update_eq_self] at h₁
  have hu : t 0 = u 0 := by simp [u]
  rw [ha, hu, Function.update_eq_self] at h₀
  have he := (slot u 0).map_zero
  change s (Function.update u 0 1) = 0 at he
  exact h₁.trans (h₀.symm.trans he)
end OMA.S_mo_238820
open OMA.S_mo_238820
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238820.main) := by
  intro h
  letI := h K 2 le_rfl
  obtain ⟨a,b,hab⟩ := exists_pair_ne (Milnor K 2)
  have allz (x : Milnor K 2) : x = 0 := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (rel K 2) x
    induction y using FreeAbelianGroup.induction_on with
    | zero => exact map_zero _
    | of t => exact vanish t
    | neg t ht => simp [map_neg, ht]
    | add x y hx hy => simp [map_add,hx,hy]
  exact hab ((allz a).trans (allz b).symm)
