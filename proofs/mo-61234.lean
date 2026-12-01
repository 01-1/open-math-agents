import OMAStatements.S_mo_61234
import Mathlib
open OMA.S_mo_61234
namespace BellProof
def flip (x y : Bool) := if x then !y else y
private theorem twice (x y : Bool) : flip x (flip x y) = y := by cases x <;> cases y <;> rfl
noncomputable def L : Table →ₗ[ℝ] Table where
  toFun p i j x y z := p i j x (flip x y) z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem inv : Function.Involutive L := by
  intro p
  funext i j x y z
  change p i j x (flip x (flip x y)) z = _
  rw [twice]
noncomputable def T : Table ≃ₗ[ℝ] Table := LinearEquiv.ofInvolutive L inv
def act (a : Bool) (s : Strategy) : Strategy := (fun i => flip a (s.1 i), s.2)
private theorem onV (a : Bool) (s : Strategy) : T (vertex a s) = vertex a (act a s) := by
  funext i j x y z
  change (if x = a ∧ flip x y = s.1 i ∧ z = s.2 j then (1:ℝ) else 0) = (if x = a ∧ y = flip a (s.1 i) ∧ z = s.2 j then 1 else 0)
  cases a <;> cases x <;> cases y <;> cases h : s.1 i <;> simp [flip,h]
private theorem identify {a b : Bool} {s t : Strategy} (h : vertex a s = vertex b t) : s.1 false = t.1 false := by
  have e := congrFun (congrFun (congrFun (congrFun (congrFun h false) false) a) (s.1 false)) (s.2 false)
  simp only [vertex, and_self, if_true] at e
  split at e <;> simp_all
end BellProof
open BellProof
theorem OMA.solution : type_of% @OMA.S_mo_61234.main := by
  refine ⟨T, ?_, ?_⟩
  · change L '' convexHull ℝ _ = convexHull ℝ _
    rw [L.image_convexHull]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨a,s,rfl⟩,rfl⟩
      exact ⟨a,act a s,onV a s⟩
    · rintro ⟨a,s,rfl⟩
      refine ⟨T (vertex a s), ⟨a,act a s,onV a s⟩,inv _⟩
  · rintro ⟨u,v,h⟩
    let s : Strategy := (fun _ => false, fun _ => false)
    have h₀ := h false s
    have h₁ := h true s
    rw [onV] at h₀ h₁
    have e := (identify h₀).trans (identify h₁).symm
    contradiction
