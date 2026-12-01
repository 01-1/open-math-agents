import OMAStatements.S_mo_244692
import Mathlib
open OMA.S_mo_244692
private def flipV : Equiv.Perm V where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv p := by simp
  right_inv p := by simp
private def mirror (e : E) : E := ((e.1.1, -e.1.2 - (if e.2 then 1 else 0)),e.2)
private def flipE : Equiv.Perm E where
  toFun := mirror
  invFun := mirror
  left_inv := by rintro ⟨⟨i,j⟩,d⟩; cases d <;> simp [mirror]
  right_inv := by rintro ⟨⟨i,j⟩,d⟩; cases d <;> simp [mirror]
private theorem connected (v w : V) : Relation.ReflTransGen adj v w := by
  have step (i j k l : ℤ) (h : (k=i+1 ∧ l=j) ∨ (k=i-1 ∧ l=j) ∨ (k=i ∧ l=j+1) ∨ (k=i ∧ l=j-1)) : adj (i,j) (k,l) := by
    rcases h with ⟨hk,hl⟩|⟨hk,hl⟩|⟨hk,hl⟩|⟨hk,hl⟩ <;> rw [hk,hl]
    · exact ⟨((i,j),false),Or.inl rfl,Or.inr rfl⟩
    · exact ⟨((i-1,j),false),Or.inr (by simp [tip]),Or.inl rfl⟩
    · exact ⟨((i,j),true),Or.inl rfl,Or.inr rfl⟩
    · exact ⟨((i,j-1),true),Or.inr (by simp [tip]),Or.inl rfl⟩
  obtain ⟨i,j⟩ := v
  obtain ⟨k,l⟩ := w
  have x (t : ℤ) : Relation.ReflTransGen adj (i,j) (i+t,j) := by
    induction t using Int.induction_on with
    | zero => simp [Relation.ReflTransGen.refl]
    | succ n ih => exact ih.tail (step _ _ _ _ (by omega))
    | pred n ih => exact ih.tail (step _ _ _ _ (by omega))
  have y (t : ℤ) : Relation.ReflTransGen adj (k,j) (k,j+t) := by
    induction t using Int.induction_on with
    | zero => simp [Relation.ReflTransGen.refl]
    | succ n ih => exact ih.tail (step _ _ _ _ (by omega))
    | pred n ih => exact ih.tail (step _ _ _ _ (by omega))
  have hx := x (k-i)
  have hy := y (l-j)
  simp at hx hy
  exact hx.trans hy
theorem OMA.solution : type_of% @OMA.S_mo_244692.main := by
  refine ⟨2,1,by decide,by decide,connected,flipV,flipE,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨⟨i,j⟩,d⟩
    cases d <;> simp [flipV,flipE,mirror,inc,tip,Prod.ext_iff] <;> omega
  · rintro ⟨ρ,h⟩
    let e : E := ((0,0),false)
    let e' : E := ((1,-1),false)
    have same : colour 2 1 e = colour 2 1 e' := by decide
    have diff : colour 2 1 (flipE e) ≠ colour 2 1 (flipE e') := by decide
    exact diff ((h e).trans ((congrArg ρ same).trans (h e').symm))
