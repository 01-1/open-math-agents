import OMAStatements.S_mo_424303
import Mathlib
open OMA.S_mo_424303
private theorem plug_ok {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool)
    (p : Formula (Fin n ⊕ Fin m)) : (plug x p).eval y = p.eval (Sum.elim x y) := by
  induction p with
  | lit => rfl
  | var v => cases v <;> rfl
  | neg p ih => simp [plug, Formula.eval, ih]
  | conj p q ih jh => simp [plug, Formula.eval, ih, jh]
private theorem expand_ok {V : Type} (a : V → Bool) (n : Nat) (k : (Fin n → Bool) → Formula V) :
    (expand n k).eval a = true ↔ ∀ x, (k x).eval a = true := by
  induction n with
  | zero =>
    constructor
    · intro h x
      have e : x = (fun i => nomatch i) := Subsingleton.elim _ _
      simpa [e, expand] using h
    · intro h; exact h _
  | succ n ih =>
    simp only [expand, Formula.eval, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,j⟩ x
      have e : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
      rw [← e]
      cases hx : x 0 with
      | false => exact h _
      | true => exact j _
    · intro h; exact ⟨fun _ => h _, fun _ => h _⟩
theorem OMA.solution : type_of% @OMA.S_mo_424303.main := by
  intro n m p y
  simp [convert, expand_ok, Formula.eval, plug_ok]
