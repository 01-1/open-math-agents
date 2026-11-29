import OMAStatements.S_mo_102487

section

open OMA.S_mo_102487

private lemma kernel_eq_zero_of_eq_sub {G : Type*} [AddCommGroup G] [Infinite G] {n : ℕ}
    (a b : Fin n → G → ℂ) (ha : SquareSummable a) (hb : SquareSummable b)
    (f : G → ℂ) (hf : ∀ x y, kernel a b x y = f (x - y)) :
    ∀ x y, kernel a b x y = 0 := by
  have hf0 : ∀ z : G, f z = 0 := by
    intro z
    have hsum_a : ∀ i : Fin n, Summable fun y : G => ‖a i (z + y)‖ ^ 2 := fun i =>
      ((Equiv.addLeft z).summable_iff (f := fun x => ‖a i x‖ ^ 2)).mpr (ha i)
    have hsum_bound : Summable fun y : G =>
        ∑ i : Fin n, (‖a i (z + y)‖ ^ 2 + ‖b i y‖ ^ 2) / 2 :=
      summable_sum fun i _ => ((hsum_a i).add (hb i)).div_const 2
    have hle : ∀ y : G,
        ‖f z‖ ≤ ∑ i : Fin n, (‖a i (z + y)‖ ^ 2 + ‖b i y‖ ^ 2) / 2 := by
      intro y
      have hfz : f z = kernel a b (z + y) y := by
        simpa [add_sub_cancel_right] using (hf (z + y) y).symm
      rw [hfz, kernel]
      calc
        ‖∑ i : Fin n, a i (z + y) * b i y‖
            ≤ ∑ i : Fin n, ‖a i (z + y) * b i y‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, ‖a i (z + y)‖ * ‖b i y‖ := by
            refine Finset.sum_congr rfl fun i _ => norm_mul _ _
        _ ≤ ∑ i : Fin n, (‖a i (z + y)‖ ^ 2 + ‖b i y‖ ^ 2) / 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            nlinarith [sq_nonneg (‖a i (z + y)‖ - ‖b i y‖)]
    have hconst : Summable fun _ : G => ‖f z‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_bound
    have hnorm : ‖f z‖ = 0 := (summable_const_iff (‖f z‖)).mp hconst
    exact norm_eq_zero.mp hnorm
  intro x y
  rw [hf x y, hf0 (x - y)]

theorem OMA.solution : type_of% @OMA.S_mo_102487.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ n a b ha hb
    exact ⟨fun ⟨f, hf⟩ => kernel_eq_zero_of_eq_sub a b ha hb f hf,
      fun h => ⟨fun _ => 0, fun x y => h x y⟩⟩
  · let a : Fin 1 → ℤ → ℂ := fun _ x => if x = 0 then 1 else 0
    refine ⟨a, ?_, ?_⟩
    · intro i
      have hsupp : (fun x : ℤ => ‖a i x‖ ^ 2) = fun x : ℤ => if x = 0 then (1 : ℝ) else 0 := by
        ext x
        by_cases hx : x = 0 <;> simp [a, hx]
      rw [hsupp]
      exact summable_of_ne_finset_zero (s := {0}) fun x hx => by
        simp [Finset.mem_singleton.not.mp hx]
    · rintro ⟨f, hf⟩
      have h0 := hf 0 0
      have h1 := hf 1 1
      simp [kernel, a] at h0 h1
      exact one_ne_zero (h0.trans h1.symm)

end
