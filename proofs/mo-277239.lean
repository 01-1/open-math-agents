import OMAStatements.S_mo_277239
import Mathlib
namespace Five
inductive P | a | b | c | d | f deriving DecidableEq
open P
instance : Fintype P := ⟨{a,b,c,d,f}, by intro x; cases x <;> decide⟩
def level : P → Nat | a | b => 0 | c => 1 | d | f => 2
instance : Preorder P where
  le x y := x = y ∨ level x < level y
  le_refl _ := Or.inl rfl
  le_trans x y z h k := by
    rcases h with rfl|h
    · exact k
    rcases k with rfl|k
    · exact Or.inr h
    exact Or.inr (lt_trans h k)
instance : DecidableRel ((· ≤ ·) : P → P → Prop) := fun x y => inferInstanceAs (Decidable (x = y ∨ level x < level y))
instance : TopologicalSpace P := Topology.upperSet P
instance : Topology.IsUpperSet P := ⟨rfl⟩
def push : P → P | a | b => c | x => x
private noncomputable def jump (f g : C(P,P)) (h : ∀ x, f x ≤ g x) : f.Homotopy g where
  toFun p := if p.1 = 0 then f p.2 else g p.2
  continuous_toFun := by
    constructor
    intro u hu
    have he : (fun p : unitInterval × P => if p.1 = 0 then f p.2 else g p.2) ⁻¹' u = Prod.snd ⁻¹' (f ⁻¹' u) ∪ (Prod.fst ⁻¹' ({0}ᶜ : Set unitInterval) ∩ Prod.snd ⁻¹' (g ⁻¹' u)) := by
      ext ⟨t,x⟩
      have sub : f x ∈ u → g x ∈ u := fun hx => (show IsUpperSet u from hu) (h x) hx
      by_cases ht : t = 0 <;> simp [ht, Set.mem_preimage]
      exact sub
    rw [he]
    exact ((hu.preimage f.continuous).preimage continuous_snd).union (((isClosed_singleton.isOpen_compl).preimage continuous_fst).inter ((hu.preimage g.continuous).preimage continuous_snd))
  map_zero_left := by simp
  map_one_left := by simp
end Five
open Five Five.P in
theorem OMA.solution : type_of% @OMA.S_mo_277239.main := by
  let p : C(P,P) := ⟨push, Topology.IsUpperSet.monotone_iff_continuous.mp (by decide : Monotone push)⟩
  have H := (Five.jump (ContinuousMap.id P) p (by decide : ∀ x, x ≤ push x)).trans (Five.jump (ContinuousMap.const P c) p (by decide : ∀ x, c ≤ push x)).symm
  refine ⟨P, inferInstance, ?_, ?_⟩
  · exact ⟨⟨⟨ContinuousMap.const P (), ContinuousMap.const Unit c, ⟨H.symm⟩, ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Unit)⟩⟩⟩⟩
  · rintro ⟨e,m,hm,he⟩
    have L (x : P) : Monotone (fun y => m (x,y)) := Topology.IsUpperSet.monotone_iff_continuous.mpr (hm.comp (continuous_const.prodMk continuous_id))
    have R (y : P) : Monotone (fun x => m (x,y)) := Topology.IsUpperSet.monotone_iff_continuous.mpr (hm.comp (continuous_id.prodMk continuous_const))
    have up (hd : e ≤ d) (hf : e ≤ f) : False := by
      have h : m (d,e) ≤ m (d,f) := L d hf
      have k : m (e,f) ≤ m (d,f) := R f hd
      rw [(he d).2] at h
      rw [(he f).1] at k
      exact (by decide : ∀ x : P, d ≤ x → f ≤ x → False) _ h k
    have dn (ha : a ≤ e) (hb : b ≤ e) : False := by
      have h : m (a,b) ≤ m (a,e) := L a hb
      have k : m (a,b) ≤ m (e,b) := R b ha
      rw [(he a).2] at h
      rw [(he b).1] at k
      exact (by decide : ∀ x : P, x ≤ a → x ≤ b → False) _ h k
    cases e <;> first | exact up (by decide) (by decide) | exact dn (by decide) (by decide)
