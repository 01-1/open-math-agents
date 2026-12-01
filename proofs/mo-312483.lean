import OMAStatements.S_mo_312483
import Mathlib
open Matrix OMA.S_mo_312483

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by
  intro d _ C A B hAB hBA hC
  classical
  have mem (z : V d ℤ) : (fun k => (z k : ℝ)) ∈ dual C ↔ ∀ i, 0 ≤ (vecMul z A) i := by
    have castEq : vecMul (fun k => (z k : ℝ)) (A.map (fun x => (x : ℝ))) = fun i => ((vecMul z A i : ℤ) : ℝ) := by
      ext i
      simp [vecMul, dotProduct, Matrix.map_apply]
    constructor
    · intro hz i
      let t : V d ℝ := Pi.single i 1
      have ht : ∀ k, 0 ≤ t k := by
        intro k
        by_cases h : k = i
        · subst k; simp [t]
        · simp [t, Pi.single_eq_of_ne h]
      have hy : (A.map (fun x => (x : ℝ))).mulVec t ∈ C := by
        rw [hC]; exact ⟨t, ht, rfl⟩
      have h := hz _ hy
      rw [dotProduct_mulVec, castEq] at h
      simpa [t] using h
    · intro h y hy
      rw [hC] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      rw [dotProduct_mulVec, castEq]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (Int.cast_nonneg (h i)) (ht i)
  have rowEq (j : Fin d) : vecMul (B j) A = Pi.single j 1 := by
    ext k
    change (B * A) j k = _
    rw [hBA]
    by_cases h : k = j
    · subst k; simp
    · simp [Ne.symm h]
  refine ⟨d, fun j => B j, A.mulVec (fun _ => 1), ?_, ?_, ?_⟩
  · intro j
    apply (mem _).2
    intro k
    rw [rowEq]
    by_cases h : k = j
    · subst k; simp
    · simp [Pi.single_eq_of_ne h]
  · intro j
    rw [dotProduct_mulVec, rowEq]
    simp
  · intro z hz
    have hn := (mem z).1 hz
    refine ⟨fun j => ((vecMul z A) j).toNat, ?_⟩
    intro k
    simp only [Int.toNat_of_nonneg (hn _)]
    change z k = vecMul (vecMul z A) B k
    rw [vecMul_vecMul, hAB, vecMul_one]
