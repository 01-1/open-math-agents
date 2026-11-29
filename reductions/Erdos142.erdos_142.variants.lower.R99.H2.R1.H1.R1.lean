import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R1

open Real

/-- A summable moment of the cardinalities of progression-free dyadic blocks. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 →
    ∃ B : ℕ → ℕ, Summable (fun j : ℕ => (B j : ℝ) * ((j+1 : ℝ)^δ / 2^j)) ∧
      ∀ j (T : Finset ℕ), (T : Set ℕ).IsAPOfLengthFree k →
        (∀ n ∈ T, Nat.log 2 (n+1) = j) → T.card ≤ B j

/-- Analytic estimate for the discrete increment on a dyadic block. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
    let j := Nat.log 2 (n+1)
    log ((n+1 : ℕ) : ℝ)^(1+δ) - log (n : ℝ)^(1+δ) ≤ D * ((j+1 : ℝ)^δ / 2^j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1.H1 := by
  rintro ⟨δ,hδ,blocks⟩ estimate
  obtain ⟨D,hD,bound⟩ := estimate δ hδ
  refine ⟨δ,hδ,fun k hk hm => ?_⟩
  obtain ⟨B,hs,hB⟩ := blocks k hk hm
  let w (j : ℕ) : ℝ := ((j+1 : ℝ)^δ / 2^j)
  let level (n : ℕ) := Nat.log 2 (n+1)
  refine ⟨D * ∑' j, (B j : ℝ) * w j, fun A free => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun n => Finset.mem_image_of_mem level (s := A))]
  calc
    _ ≤ ∑ j ∈ A.image level, D * ((B j : ℝ) * w j) := by
      apply Finset.sum_le_sum
      intro j _
      let T := A.filter fun n => level n = j
      have count := hB j T (fun U hU => free U (fun x hx => (Finset.mem_filter.mp (hU hx)).1))
        (fun n hn => (Finset.mem_filter.mp hn).2)
      calc
        _ ≤ ∑ _n ∈ T, D * w j := Finset.sum_le_sum fun n hn => by
          have e : level n = j := (Finset.mem_filter.mp hn).2
          simpa only [← e, w, level] using bound n
        _ = (T.card : ℝ) * (D * w j) := by simp
        _ ≤ (B j : ℝ) * (D * w j) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast count)
          dsimp [w]
          positivity
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => by positivity)) hD

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R1
