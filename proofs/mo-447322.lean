import OMAStatements.S_mo_447322

open scoped ContDiff
open Matrix

namespace OMA.P_mo_447322

/-- Completing the square for a `(m + 1) × (m + 1)` real symmetric matrix `M` with `0 < M 0 0`. -/
lemma quad_split {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : M.IsHermitian) (h00 : 0 < M 0 0) (w : Fin (m + 1) → ℝ) :
    w ⬝ᵥ (M *ᵥ w) =
      ((M 0 0 * w 0 + ∑ i : Fin m, M 0 i.succ * w i.succ) / Real.sqrt (M 0 0)) ^ 2 +
        (fun i : Fin m => w i.succ) ⬝ᵥ
          ((Matrix.of fun i j : Fin m => M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0) *ᵥ
            (fun i : Fin m => w i.succ)) := by
  let a := M 0 0
  let b : Fin m → ℝ := fun i => M 0 i.succ
  let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => M i.succ j.succ - b i * b j / a
  let v : Fin m → ℝ := fun i => w i.succ
  change w ⬝ᵥ (M *ᵥ w) =
    ((a * w 0 + ∑ i : Fin m, b i * v i) / Real.sqrt a) ^ 2 + v ⬝ᵥ (S *ᵥ v)
  have ha_ne : a ≠ 0 := ne_of_gt h00
  have hsqrt_sq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt h00)
  have hsym_entry : ∀ i : Fin m, M i.succ 0 = b i := by
    intro i
    have := congr_fun (congr_fun hSym i.succ) 0
    simpa [b] using this.symm
  have hLHS : w ⬝ᵥ (M *ᵥ w) =
      a * (w 0) ^ 2 + 2 * w 0 * (∑ i : Fin m, b i * v i) +
        ∑ i : Fin m, v i * ∑ j : Fin m, M i.succ j.succ * v j := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ]
    have h1 : w 0 * (M 0 0 * w 0 + ∑ j : Fin m, M 0 j.succ * w j.succ) =
        a * (w 0) ^ 2 + w 0 * ∑ j : Fin m, b j * v j := by
      simp only [a, b, v]; ring
    have h2 : ∑ i : Fin m, w i.succ * (M i.succ 0 * w 0 + ∑ j : Fin m, M i.succ j.succ * w j.succ) =
        w 0 * (∑ i : Fin m, b i * v i) +
          ∑ i : Fin m, v i * ∑ j : Fin m, M i.succ j.succ * v j := by
      simp_rw [hsym_entry, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [v]; ring
    rw [h1, h2]
    ring
  have hSchur : v ⬝ᵥ (S *ᵥ v) =
      (∑ i : Fin m, v i * ∑ j : Fin m, M i.succ j.succ * v j) -
        (∑ i : Fin m, b i * v i) ^ 2 / a := by
    simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      mul_sub]
    congr 1
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hLHS, hSchur, div_pow, hsqrt_sq]
  field_simp [ha_ne]
  ring

lemma posDef_zero_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hM : M.PosDef) :
    0 < M 0 0 := by
  let e0 : Fin (m + 1) → ℝ := Pi.single 0 1
  have hne : e0 ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [e0] at this
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne
  simpa [e0, Matrix.mulVec_single, single_dotProduct] using h

lemma schur_posDef {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hM : M.PosDef) :
    (Matrix.of fun i j : Fin m => M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0).PosDef := by
  have h00 : 0 < M 0 0 := posDef_zero_zero M hM
  have ha_ne : M 0 0 ≠ 0 := ne_of_gt h00
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun hM.1 i.succ) j.succ
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply] at hij ⊢
    rw [hij, mul_comm (M 0 j.succ) (M 0 i.succ)]
  · intro v hv
    let w : Fin (m + 1) → ℝ := Fin.cons (-(∑ i : Fin m, M 0 i.succ * v i) / M 0 0) v
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv
      ext i
      have := congr_fun hw0 i.succ
      simpa [w] using this
    have hpos : 0 < w ⬝ᵥ (M *ᵥ w) := by
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hw_ne
    have hsplit := quad_split M hM.1 h00 w
    have hzero : M 0 0 * w 0 + ∑ i : Fin m, M 0 i.succ * w i.succ = 0 := by
      simp only [w, Fin.cons_zero, Fin.cons_succ]
      field_simp [ha_ne]
      ring
    have hv_eq : (fun i : Fin m => w i.succ) = v := by ext i; simp [w]
    rw [hzero, zero_div, zero_pow (by norm_num), zero_add, hv_eq] at hsplit
    simpa [hsplit] using hpos

lemma solve_ind (n : ℕ) :
    ∀ (m : ℕ) (u : (Fin n → ℝ) → Fin m → ℝ) (H : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ),
      (∀ i, ContDiff ℝ ω (fun z => u z i)) →
      (∀ i j, ContDiff ℝ ω (fun z => H z i j)) →
      (∀ z, (H z).PosDef) →
      ∃ g : Fin m → (Fin n → ℝ) → ℝ, (∀ k, ContDiff ℝ ω (g k)) ∧
        ∀ z, u z ⬝ᵥ (H z *ᵥ u z) = ∑ k, (g k z) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro u H _ _ _
    refine ⟨Fin.elim0, fun k => Fin.elim0 k, fun z => ?_⟩
    simp
  | succ m ih =>
    intro u H hu hH hPos
    have h00_pos : ∀ z, 0 < H z 0 0 := fun z => posDef_zero_zero (H z) (hPos z)
    let v : (Fin n → ℝ) → Fin m → ℝ := fun z i => u z i.succ
    let S : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun z =>
      Matrix.of fun i j => H z i.succ j.succ - H z 0 i.succ * H z 0 j.succ / H z 0 0
    have hv : ∀ i, ContDiff ℝ ω (fun z => v z i) := fun i => hu i.succ
    have hS : ∀ i j, ContDiff ℝ ω (fun z => S z i j) := fun i j => by
      simp only [S, Matrix.of_apply]
      exact (hH i.succ j.succ).sub
        (((hH 0 i.succ).mul (hH 0 j.succ)).div (hH 0 0) (fun z => ne_of_gt (h00_pos z)))
    have hSPos : ∀ z, (S z).PosDef := fun z => schur_posDef (H z) (hPos z)
    obtain ⟨g', hg'_cd, hg'_eq⟩ := ih v S hv hS hSPos
    let g0 : (Fin n → ℝ) → ℝ := fun z =>
      (H z 0 0 * u z 0 + ∑ i : Fin m, H z 0 i.succ * u z i.succ) / Real.sqrt (H z 0 0)
    have hg0_cd : ContDiff ℝ ω g0 := by
      refine ContDiff.div ?_ ?_ (fun z => ne_of_gt (Real.sqrt_pos.mpr (h00_pos z)))
      · refine ((hH 0 0).mul (hu 0)).add ?_
        exact ContDiff.sum fun i _ => (hH 0 i.succ).mul (hu i.succ)
      · exact (hH 0 0).sqrt (fun z => ne_of_gt (h00_pos z))
    refine ⟨Fin.cons g0 g', ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · exact hg0_cd
      · exact hg'_cd
    · intro z
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hg'_eq z]
      exact quad_split (H z) (hPos z).1 (h00_pos z) (u z)

end OMA.P_mo_447322

theorem OMA.solution : type_of% @OMA.S_mo_447322.main :=
  fun n m u H hu hH hPos => OMA.P_mo_447322.solve_ind n m u H hu hH hPos
