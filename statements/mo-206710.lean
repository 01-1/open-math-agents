import Mathlib
/-! # Concentration for a rectangular Gaussian matrix and its Gram matrix
https://mathoverflow.net/questions/206710
-/
namespace OMA.S_mo_206710
open MeasureTheory ProbabilityTheory
/-- Two (non-sharp) Gaussian tail bounds, parametrized by the scalar cutoff `t`.
The second uses the entrywise maximum norm. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n m : ℕ) (hn : 0 < n) (hm : n < m) (X : Ω → Matrix (Fin n) (Fin m) ℝ)
    (law : ∀ i j, HasLaw (fun w => X w i j) (gaussianReal 0 1) P)
    (ind : iIndepFun (fun (k : Fin n × Fin m) w => X w k.1 k.2) P)
    (v : Fin m → ℝ) (ε δ t : ℝ) (hv : Real.sqrt (∑ j, v j ^ 2) ≤ ε) (ht : 0 ≤ t) (hd : 0 < δ),
    let b := ∑ _i : Fin n, ∑ _j : Fin m, (gaussianReal 0 1) {z : ℝ | t ≤ |z|}
    ((n : ℝ) * ((m : ℝ) * (t * ε)) ^ 2 < δ ^ 2 →
      P {w | δ ≤ Real.sqrt (∑ i, ((X w).mulVec v i) ^ 2)} ≤ b) ∧
    ((n : ℝ) * (t ^ 2 + 1) < δ → P {w | ∃ i j, δ ≤ |(((X w).transpose * X w) - (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j|} ≤ b) := by sorry
end OMA.S_mo_206710
