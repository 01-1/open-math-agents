import Mathlib

/-!
For two equal positive charges at (-a,0) and (a,0), and exponent α=2,
the midpoint is a nondegenerate critical point. The four displayed partial
derivatives give the Jacobian diagonal entries -2/a² and 2/a².

Source: https://mathoverflow.net/questions/232728
Formalization: AI-generated with Codex (models gpt-6.1-terra and GPT-6), submitted by @Genbox.
-/

namespace OMA.S_mo_232728

noncomputable def Fx (a x y : ℝ) : ℝ := (x+a)/((x+a)^2+y^2) + (x-a)/((x-a)^2+y^2)
noncomputable def Fy (a x y : ℝ) : ℝ := y/((x+a)^2+y^2) + y/((x-a)^2+y^2)

theorem main : ∀ a : ℝ, a ≠ 0 →
    Fx a 0 0 = 0 ∧ Fy a 0 0 = 0 ∧
    deriv (fun x => Fx a x 0) 0 = -2/a^2 ∧
    deriv (fun y => Fx a 0 y) 0 = 0 ∧
    deriv (fun x => Fy a x 0) 0 = 0 ∧
    deriv (fun y => Fy a 0 y) 0 = 2/a^2 ∧
    (-2/a^2) * (2/a^2) ≠ 0 := by sorry

end OMA.S_mo_232728