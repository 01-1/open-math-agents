import Mathlib
/-! # Fractional iteration of a variant of sine
https://mathoverflow.net/questions/273697

Existence of an ordinary formal half-iterate at the fixed point (in the translated coordinate). -/
namespace OMA.S_mo_273697
noncomputable def shifted : PowerSeries ℂ := PowerSeries.mk fun n => if n = 0 ∨ Odd n then 0 else (-1 : ℂ)^(n/2) * (Real.pi / 2 : ℂ)^n / n.factorial

theorem main : ∃ h : PowerSeries ℂ, PowerSeries.constantCoeff h = 0 ∧ PowerSeries.subst h h = shifted := by sorry
end OMA.S_mo_273697
