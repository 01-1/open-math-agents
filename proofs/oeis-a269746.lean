import OMAStatements.S_oeis_a269746

namespace OMA.P_oeis_a269746

open OMA.S_oeis_a269746

/-!
## Disproof of the OEIS A269746 Conjecture

The conjecture asserts that for every `n ≥ 1`, any optimal solution `S ⊆ {1, ..., 2n - 1}` for
the equilateral triangle problem (A269746) is also an optimal solution for the `n × n` square
Toeplitz matrix problem (A269745), and vice versa.

This is FALSE, already at `n = 2` (and also at `n = 6, 7, 8`, e.g. `S = {1, 3, 6, 7, 10}` at
`n = 6` has `10 = A269746(6)` ones in the triangle but only `17 < 18 = A269745(6)` ones in the
square).

At `n = 2`:
- The equilateral triangle has three points `(0, 0), (1, 0), (0, 1)` with vertical-line indices
  `2, 1, 3` respectively (1 point on each vertical line).
- `S = {1, 3}` avoids the unique subtriangle `{1, 2, 3}` and achieves `triOnes 2 {1, 3} = 2`,
  which is optimal since any valid `T ⊆ {1, 2, 3}` omits at least one of `1, 2, 3`.
- However, in the `2 × 2` square grid, diagonal `2` has two cells `(0, 0), (1, 1)` while
  diagonals `1` and `3` each have one cell. Thus `sqOnes 2 {1, 3} = 2`, strictly less than
  `sqOnes 2 {1, 2} = 3` (where `{1, 2}` has no subsquare). Hence `{1, 3}` is NOT optimal for
  A269745.
-/

private lemma opt_tri_2 : IsOptTri 2 ({1, 3} : Finset ℕ) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro r c d hd hrc ⟨h1, h2, h3⟩
    have hr : r = 0 := by omega
    have hc : c = 0 := by omega
    subst hr; subst hc
    simp [diagIdx] at h1
  · intro T hT hno
    have hval : triOnes 2 ({1, 3} : Finset ℕ) = 2 := by decide
    rw [hval]
    have hnotall : ¬(1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T) := by
      rintro ⟨h1, h2, h3⟩
      exact hno 0 0 1 (by omega) (by omega) ⟨by simpa [diagIdx] using h2,
        by simpa [diagIdx] using h1, by simpa [diagIdx] using h3⟩
    have htri : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
        fun p => p.1.val + p.2.val < 2 ∧ diagIdx 2 p.1.val p.2.val ∈ T) ⊂
        {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩),
         (⟨0, by decide⟩, ⟨1, by decide⟩)} := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        interval_cases r <;> interval_cases c <;> simp_all
      · intro heq
        apply hnotall
        have m00 : (⟨0, by decide⟩, ⟨0, by decide⟩) ∈
            ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
              fun p => p.1.val + p.2.val < 2 ∧ diagIdx 2 p.1.val p.2.val ∈ T) := by
          rw [heq]; simp
        have m10 : (⟨1, by decide⟩, ⟨0, by decide⟩) ∈
            ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
              fun p => p.1.val + p.2.val < 2 ∧ diagIdx 2 p.1.val p.2.val ∈ T) := by
          rw [heq]; simp
        have m01 : (⟨0, by decide⟩, ⟨1, by decide⟩) ∈
            ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
              fun p => p.1.val + p.2.val < 2 ∧ diagIdx 2 p.1.val p.2.val ∈ T) := by
          rw [heq]; simp
        have h00 := (Finset.mem_filter.mp m00).2.2
        have h10 := (Finset.mem_filter.mp m10).2.2
        have h01 := (Finset.mem_filter.mp m01).2.2
        exact ⟨h10, h00, h01⟩
    have hlt := Finset.card_lt_card htri
    have hcard3 : ({(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩),
        (⟨0, by decide⟩, ⟨1, by decide⟩)} : Finset (Fin 2 × Fin 2)).card = 3 := by decide
    unfold triOnes
    omega

private lemma not_opt_sq_2 : ¬ IsOptSq 2 ({1, 3} : Finset ℕ) := by
  rintro ⟨_, _, hmax⟩
  have h12_sub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (2 * 2 - 1) := by decide
  have h12_no : HasNoSubsquare 2 ({1, 2} : Finset ℕ) := by
    intro r c d hd hr hc ⟨_, _, h3, _⟩
    have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    have hd1 : d = 1 := by omega
    subst hr0; subst hc0; subst hd1
    simp [diagIdx] at h3
  have hle := hmax ({1, 2} : Finset ℕ) h12_sub h12_no
  have h12_val : sqOnes 2 ({1, 2} : Finset ℕ) = 3 := by decide
  have h13_val : sqOnes 2 ({1, 3} : Finset ℕ) = 2 := by decide
  omega

theorem main_disproof : ¬ (∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, IsOptTri n S ↔ IsOptSq n S) := by
  intro h
  exact not_opt_sq_2 ((h 2 (by omega) {1, 3}).mp opt_tri_2)

end OMA.P_oeis_a269746

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269746.main) :=
  OMA.P_oeis_a269746.main_disproof
