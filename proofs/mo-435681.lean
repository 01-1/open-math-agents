import OMAStatements.S_mo_435681
import Mathlib
open OMA.S_mo_435681

theorem OMA.solution : type_of% @OMA.S_mo_435681.main := by
  intro G _ H _ c hc s hs h1
  dsimp only
  constructor
  · intro g k x
    rw [← hc]
    congr 1
    apply Subtype.ext
    change (s x)⁻¹ * (g*k * s ((g*k)⁻¹ • x)) = ((s x)⁻¹ * (g * s (g⁻¹ • x))) * ((s (g⁻¹ • x))⁻¹ * (k * s (k⁻¹ • g⁻¹ • x)))
    rw [mul_inv_rev, mul_smul]
    group
  · intro h
    congr 1
    apply Subtype.ext
    have hf : (h : G)⁻¹ • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk (1 : G) := by
      change QuotientGroup.mk ((h : G)⁻¹ * 1) = _
      apply QuotientGroup.eq.mpr
      simpa using h.property
    change (s _)⁻¹ * ((h : G) * s _) = _
    rw [hf, h1]
    simp
