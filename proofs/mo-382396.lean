import OMAStatements.S_mo_382396
import Mathlib
open OMA.S_mo_382396

private lemma memC {x v : V} (h : BCOrbit x v) : Compound x v := by
  let I : Mat := fun i j => if i = j then 1 else 0
  refine ⟨v,I,h,⟨?_,?_⟩,?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      simp [I]
    · simp [I, hij, Ne.symm hij]
  · intro w
    simp [I]
  · funext i
    simp only [act, I]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb hbi
      simp [Ne.symm hbi]
    · simp

private lemma decomp {x : V} (hx : UniformSeed x) (i : Fin 8) : ∃ n : ℕ, x i = 1 + (n : ℝ) * Real.sqrt 2 := by
  induction i using Fin.induction with
  | zero => exact ⟨0, by simpa using hx.1⟩
  | succ i ih =>
    obtain ⟨n,hn⟩ := ih
    rcases hx.2.2 i with he | he
    · exact ⟨n,he.trans hn⟩
    · have hp := hx.2.1 (Fin.castSucc_le_succ i)
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      have hpos := Real.sqrt_nonneg (2:ℝ)
      have heq : x i.succ - x i.castSucc = Real.sqrt 2 := by
        nlinarith [sq_nonneg (x i.succ - x i.castSucc - Real.sqrt 2),
          mul_self_inj_of_nonneg (sub_nonneg.mpr hp) hpos]
      exact ⟨n+1, by push_cast; linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_382396.main := by
  rintro x hx ht
  let s : Fin 8 → ℚ := fun i => if i = 0 then -1 else 1
  let y : V := fun i => (s i : ℝ) * x i
  have hv : BCOrbit x x := ⟨Equiv.refl _, fun _ => 1, by simp, by simp⟩
  have hw : BCOrbit x y := ⟨Equiv.refl _, fun i => (s i : ℝ), by
    intro i; by_cases h : i = 0 <;> simp [s,h], by simp [y]⟩
  obtain ⟨A,hA,ha⟩ := ht x y (memC hv) (memC hw)
  choose n hn using decomp hx
  have row (i : Fin 8) : (∑ j, A i j) = s i := by
    let b : ℚ := (∑ j, A i j * n j) - s i * n i
    have he := congrFun ha i
    simp only [act,y,hn,mul_add,mul_one,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul] at he
    have he' : ((∑ j, A i j : ℚ) : ℝ) - s i + (b : ℝ) * Real.sqrt 2 = 0 := by
      push_cast [b]
      linarith
    by_cases hb : b = 0
    · rw [hb] at he'
      simp only [Rat.cast_zero, zero_mul, add_zero, sub_eq_zero] at he'
      exact_mod_cast he'
    · exfalso
      have hsqrt : Real.sqrt 2 =
          ((s i : ℚ) - ∑ j, A i j) / b := by
        apply (eq_div_iff (by exact_mod_cast hb)).2
        push_cast [b]
        linarith
      apply irrational_sqrt_two.ne_rat ((s i - ∑ j, A i j) / b)
      simpa using hsqrt
  have hl : Lattice (fun _ => (1/2 : ℚ)) :=
    ⟨Or.inr (fun i => ⟨0,by norm_num⟩),⟨2,by norm_num⟩⟩
  obtain ⟨k,hk⟩ := ((hA.2 _).mp hl).2
  simp_rw [← Finset.sum_mul,row] at hk
  have hs : (∑ i : Fin 8, s i) = 6 := by
    simp [s, Fin.sum_univ_eight]
    norm_num
  rw [hs] at hk
  norm_num at hk
  have hi : (3 : ℤ) = 2 * k := by exact_mod_cast hk
  omega
