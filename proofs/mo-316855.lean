import OMAStatements.S_mo_316855

open OMA.S_mo_316855

namespace OMA.X_mo_316855

private lemma coord_le {p N : ℕ} (b : Fin p) (i : Fin N) : coord b i ≤ p*N := by
  calc
    coord b i ≤ (b.val+1)*N := by unfold coord; rw [Nat.add_mul]; omega
    _ ≤ p*N := Nat.mul_le_mul_right _ b.isLt

private lemma barrier_pos {p N : ℕ} (b : Fin p) (i : Fin N) :
    0 < barrier p N (coord b i) := by
  unfold barrier
  have ht : 0 < coord b i := by unfold coord; omega
  have hu : coord b i < p*N+1 := Nat.lt_succ_of_le (coord_le b i)
  exact mul_pos (by exact_mod_cast ht) (sub_pos.mpr (by exact_mod_cast hu))

private lemma interpolation {p N : ℕ} (b : Fin p) (i : Fin N) :
    ((N:ℝ)-i.val)/((N:ℝ)+1) * barrier p N (b.val*N) +
      (((i.val:ℝ)+1)/((N:ℝ)+1)) * barrier p N (b.val*N+N+1) =
    barrier p N (coord b i) - ((i.val:ℝ)+1)*((N:ℝ)-i.val) := by
  unfold barrier coord
  push_cast
  field_simp
  ring

end OMA.X_mo_316855

open OMA.X_mo_316855

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_316855.main := by
  intro d p N hd hp hN h hh J w hw _ hsmall z v hzero hnon heq
  obtain ⟨a₀,b₀,i₀,hv₀⟩ := hnon
  let ratio (t : Fin d × Fin p × Fin N) := ‖v t.1 (coord t.2.1 t.2.2)‖ /
    barrier p N (coord t.2.1 t.2.2)
  obtain ⟨⟨a,b,i⟩, _, hm⟩ := Finset.exists_max_image Finset.univ ratio
    ⟨(a₀,b₀,i₀), Finset.mem_univ _⟩
  let M := ratio (a,b,i)
  have hM : 0 < M :=
    (div_pos (norm_pos_iff.mpr hv₀) (barrier_pos b₀ i₀)).trans_le
      (hm _ (Finset.mem_univ (a₀,b₀,i₀)))
  have hmax (a' : Fin d) (b' : Fin p) (i' : Fin N) :
      ‖v a' (coord b' i')‖ ≤ M * barrier p N (coord b' i') :=
    (div_le_iff₀ (barrier_pos b' i')).mp (hm _ (Finset.mem_univ (a',b',i')))
  have hnorm : ‖v a (coord b i)‖ = M * barrier p N (coord b i) :=
    (div_mul_cancel₀ _ (barrier_pos b i).ne').symm
  have ht (a' : Fin d) (t : ℕ) (htop : t ≤ p*N+1) : ‖v a' t‖ ≤ M * barrier p N t := by
    by_cases ht0 : t = 0
    · simp [ht0, (hzero a').1, barrier]
    by_cases ht1 : t = p*N+1
    · simp [ht1, (hzero a').2, barrier]
    let b' : Fin p := ⟨(t-1)/N, (Nat.div_lt_iff_lt_mul hN).mpr (by omega)⟩
    let i' : Fin N := ⟨(t-1)%N, Nat.mod_lt _ hN⟩
    have ht' : coord b' i' = t := by
      change (t-1)/N*N+(t-1)%N+1 = t
      have hdiv := Nat.mod_add_div (t-1) N
      rw [Nat.mul_comm N] at hdiv
      omega
    rw [← ht']
    exact hmax a' b' i'
  have hL : b.val*N ≤ p*N+1 :=
    (Nat.mul_le_mul_right N b.isLt.le).trans (Nat.le_succ _)
  have hU : b.val*N+N+1 ≤ p*N+1 := by
    rw [← Nat.add_one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right N b.isLt) 1
  let l : ℝ := ((N:ℝ)-i.val)/((N:ℝ)+1)
  let r : ℝ := ((i.val:ℝ)+1)/((N:ℝ)+1)
  have hl : 0 ≤ l := by
    have hi : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    exact div_nonneg (sub_nonneg.mpr hi) (by positivity)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let C := ∑ j : Fin N, |green h i j| * w j * barrier p N (coord b j)
  have hsum (k : Fin d) :
      ‖∑ j : Fin N, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ ≤ M * C := by
    refine (norm_sum_le _ _).trans ?_
    unfold C
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
    calc
      _ ≤ (|green h i j| * w j) * (M * barrier p N (coord b j)) :=
        mul_le_mul_of_nonneg_left (hmax k b j) (mul_nonneg (abs_nonneg _) (hw j))
      _ = _ := by ring
  have hinner : ‖∑ k : Fin d, (J a k : ℂ) *
      ∑ j : Fin N, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ ≤
      (∑ k : Fin d, |J a k|) * (M * C) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hsum k) (abs_nonneg _)
  have hfirst : ‖(l : ℂ) * v a (b.val*N)‖ ≤ l * (M * barrier p N (b.val*N)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (ht a _ hL) hl
  have hsecond : ‖(r : ℂ) * v a (b.val*N+N+1)‖ ≤ r * (M * barrier p N (b.val*N+N+1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (ht a _ hU) hr
  have hact : ‖action J h w v a b i‖ ≤
      l * (M * barrier p N (b.val*N)) + r * (M * barrier p N (b.val*N+N+1)) +
        (∑ k : Fin d, |J a k|) * (M*C) := by
    unfold action
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hinner)
  have hinter := interpolation b i
  change l * barrier p N (b.val*N) + r * barrier p N (b.val*N+N+1) = _ at hinter
  have hstrict : ‖action J h w v a b i‖ < M * barrier p N (coord b i) := by
    refine hact.trans_lt ?_
    have hs := mul_lt_mul_of_pos_left (hsmall a b i) hM
    change M * ((∑ k : Fin d, |J a k|) * C) <
      M * (((i.val:ℝ)+1)*((N:ℝ)-i.val)) at hs
    linear_combination (norm := ring_nf) hs + M * hinter <;> positivity
  rw [← heq, norm_mul, hnorm] at hstrict
  exact (mul_lt_mul_iff_of_pos_right (mul_pos hM (barrier_pos b i))).mp (by simpa only [one_mul] using hstrict)
