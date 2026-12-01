import Mathlib
/-! # Continuity of left regular representation on space of continuous functions
https://mathoverflow.net/questions/393920 -/
namespace OMA.S_mo_393920
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def translate (p : G × C(G, ℂ)) : C(G, ℂ) := ⟨fun x => p.2 (p.1⁻¹ * x), by fun_prop⟩
variable [T2Space G]
theorem main : Continuous (translate (G := G)) ↔ LocallyCompactSpace G := by sorry
end
end OMA.S_mo_393920
