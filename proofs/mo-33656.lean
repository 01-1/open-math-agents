import OMAStatements.S_mo_33656
import Mathlib
open CategoryTheory OMA.S_mo_33656
namespace Tail
universe u
variable (A : Type u)
abbrev B := ℕ × A → Bool
abbrev J := (Finset (A → B A))ᵒᵖ
def S (j : J A) := {y : B A // ∀ f ∈ j.unop, ∀ x, f x ≠ y}
def D : J A ⥤ Pointed.{u} where
  obj j := ⟨Option (S A j), none⟩
  map {i j} t := ⟨Option.map (fun y => ⟨y.1, fun f h => y.2 f (leOfHom t.unop h)⟩), rfl⟩
  map_id i := by apply ConcreteCategory.hom_ext (C := Pointed) _ _; intro x; cases x <;> rfl
  map_comp f g := by apply ConcreteCategory.hom_ext (C := Pointed) _ _; intro x; cases x <;> rfl
noncomputable def X : Obj := ⟨J A, D A⟩
theorem nz : NonzeroObj (X A) := by
  classical
  refine ⟨Opposite.op ∅, ?_⟩
  intro i a
  let e := i.unop.equivFin
  let y : B A := fun (n,x) => if h : n < i.unop.card then !((e.symm ⟨n,h⟩).val x (n,x)) else false
  have hy : ∀ f ∈ i.unop, ∀ x, f x ≠ y := by
    intro f h x he
    let n := e ⟨f,h⟩
    have hh := congrFun he (n.val,x)
    simp [y,n] at hh
  exact ⟨some ⟨y,hy⟩, Option.some_ne_none _⟩
end Tail
theorem OMA.solution : type_of% @OMA.S_mo_33656.main := by
  classical
  rintro ⟨G,hG⟩
  let A := Σ i : G.I, G.D.obj i
  obtain ⟨f,j,hj⟩ := hG (Tail.X A) (Tail.nz A)
  let v (x : G.D.obj (f.idx j)) : Tail.B A := match f.val j x with | none => fun _ => false | some y => y.val
  let w (z : A) : Tail.B A := if h : z.1 = f.idx j then v (h ▸ z.2) else fun _ => false
  let k : Tail.J A := Opposite.op (insert w j.unop)
  let t : k ⟶ j := (homOfLE (Finset.subset_insert w j.unop)).op
  obtain ⟨i,a,b,h⟩ := f.compat t
  obtain ⟨x,hx⟩ := hj i b
  let z := G.D.map b x
  have H := h x
  change (Tail.D A).map t (f.val k (G.D.map a x)) = f.val j z at H
  cases he : f.val k (G.D.map a x) with
  | none => rw [he] at H; exact hx H.symm
  | some y =>
    rw [he] at H
    have q : w ⟨f.idx j,z⟩ = y.val := by simp [w,v,← H]; rfl
    exact y.property w (Finset.mem_insert_self ..) _ q
