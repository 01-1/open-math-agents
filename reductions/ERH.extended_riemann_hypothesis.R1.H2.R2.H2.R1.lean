import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2

/-! Split the finite certificates into the Euler region and its complement.
For u=(j+ik)/D, the integer disk (4j-D)^2+(4k)^2 ≤ 9D² is the part
mapped by (2+u)/(1-u) to Re(s) ≥ 1.  On each fixed closed subdisk,
nonvanishing on this region and uniform Taylor approximation imply that
its nodes pass eventually. The genuinely open condition concerns the
outside nodes only. Fixing the denominator makes the two tests share
one mesh, and eventual success on the first region synchronizes them. -/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1
open Complex NumberField

/-- At all sufficiently late truncations the Euler nodes satisfy the margin. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let l := (n+1)^2+2
      let D := l*(n+1)
      let B := ∑ i ∈ Finset.range l, ‖a i‖*(i:ℝ)
      ∀ j ∈ Finset.Icc (-(D:ℤ)) D, ∀ k ∈ Finset.Icc (-(D:ℤ)) D,
        let v : ℂ := ⟨(j:ℝ)/D,(k:ℝ)/D⟩
        (4*j-(D:ℤ))^2 + (4*k)^2 ≤ 9*(D:ℤ)^2 → ‖v‖ ≤ (m:ℝ)/(m+1) →
          1/((n:ℝ)+1) + 2*B/(D:ℝ) < ‖∑ i ∈ Finset.range l, a i*v^i‖

/-- Arbitrarily late truncations pass on the remaining nodes, with the same mesh. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    ∀ m L : ℕ, ∃ n ≥ L,
      let l := (n+1)^2+2
      let D := l*(n+1)
      let B := ∑ i ∈ Finset.range l, ‖a i‖*(i:ℝ)
      ∀ j ∈ Finset.Icc (-(D:ℤ)) D, ∀ k ∈ Finset.Icc (-(D:ℤ)) D,
        let v : ℂ := ⟨(j:ℝ)/D,(k:ℝ)/D⟩
        9*(D:ℤ)^2 < (4*j-(D:ℤ))^2 + (4*k)^2 → ‖v‖ ≤ (m:ℝ)/(m+1) →
          1/((n:ℝ)+1) + 2*B/(D:ℝ) < ‖∑ i ∈ Finset.range l, a i*v^i‖

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2.H2 := by
  intro hEuler hOuter K _ _
  dsimp only
  intro m L
  obtain ⟨N, hN⟩ := hEuler K m
  obtain ⟨n, hn, houtside⟩ := hOuter K m (max N L)
  let D := ((n+1)^2+2)*(n+1)
  refine ⟨n, D, (le_max_right _ _).trans hn, by dsimp [D]; positivity, ?_⟩
  intro j hj k hk hv
  by_cases within : (4*j-(D:ℤ))^2 + (4*k)^2 ≤ 9*(D:ℤ)^2
  · exact hN n ((le_max_left _ _).trans hn) j hj k hk within hv
  · exact houtside j hj k hk (lt_of_not_ge within) hv

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1
