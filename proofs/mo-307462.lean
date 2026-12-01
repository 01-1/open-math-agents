import OMAStatements.S_mo_307462
import Mathlib

open CategoryTheory Limits
private abbrev ev (b : Bool) := (evaluation (Discrete Bool) Type).obj (Discrete.mk b)

private theorem rigid (b : Bool) (a : End (ev b)) : a = 𝟙 (ev b) := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  classical
  let s : X ⟶ X := Discrete.natTrans (fun i => if h : i = Discrete.mk b then
    TypeCat.ofHom (fun _ => h.symm ▸ x) else 𝟙 _)
  have h := a.naturality_apply s x
  simpa [s, ev, Discrete.natTrans] using h

private noncomputable def uniq (b : Bool) : Unique (End (ev b)) where
  default := 𝟙 _
  uniq := rigid b

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307462.main) := by
  intro claim
  letI := uniq true
  letI := uniq false
  obtain ⟨e⟩ := claim (Discrete Bool ⥤ Type) (ev true) (ev false) ⟨MulEquiv.ofUnique⟩
  let X := Discrete.functor (fun b : Bool => Fin (if b then 2 else 3))
  have eqc := Fintype.card_congr (α := Fin 2) (β := Fin 3) (e.app X).toEquiv
  simp at eqc
