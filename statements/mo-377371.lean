import Mathlib

/-!
# The displayed matrix does not descend under scalar rescaling

Source: https://mathoverflow.net/questions/377371

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The question displays an alleged formula on PGL(2,ℂ). Evaluated on the
identity and twice the identity (which represent the same projective
class), its matrices are respectively I and 4I. Thus the displayed
formula as written is not invariant under representatives. This checks
only that issue, not the subsequent geometric interpretation.
-/
namespace OMA.S_mo_377371

noncomputable def displayed (p q r s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![p*s+q*r, Complex.I*p*r+Complex.I*q*s, -p*r+q*s;
     -Complex.I*p*q-Complex.I*r*s, p^2/2+q^2/2+r^2/2+s^2/2,
       Complex.I*p^2/2-Complex.I*q^2/2+Complex.I*r^2/2-Complex.I*s^2/2;
     -p*q+r*s, -Complex.I*p^2/2-Complex.I*q^2/2+Complex.I*r^2/2+Complex.I*s^2/2,
       p^2/2-q^2/2-r^2/2+s^2/2]

theorem main : displayed 1 0 0 1 = 1 ∧
    displayed 2 0 0 2 = (4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    displayed 1 0 0 1 ≠ displayed 2 0 0 2 := by
  sorry
end OMA.S_mo_377371