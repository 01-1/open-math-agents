import OMAStatements.S_mo_431487

namespace OMA.X_mo_431487

open Real

theorem holder_rpow {A B e : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e) (he1 : e ≤ 1) :
    |A ^ e - B ^ e| ≤ |A - B| ^ e := by
  rcases le_total A B with h | h
  · have h1 : B ^ e ≤ A ^ e + (B - A) ^ e := by
      have := rpow_add_le_add_rpow hA (sub_nonneg.2 h) he he1
      rwa [add_sub_cancel] at this
    have h2 : A ^ e ≤ B ^ e := rpow_le_rpow hA h he
    rw [abs_sub_comm A B, abs_of_nonneg (sub_nonneg.2 h), abs_of_nonpos (by linarith)]
    linarith
  · have h1 : A ^ e ≤ B ^ e + (A - B) ^ e := by
      have := rpow_add_le_add_rpow hB (sub_nonneg.2 h) he he1
      rwa [add_sub_cancel] at this
    have h2 : B ^ e ≤ A ^ e := rpow_le_rpow hB h he
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by linarith)]
    linarith

theorem iff_lemma {a b t0 tm : ℝ} (h0 : t0 < tm) (ha : ¬ (t0 < a ∧ a ≤ tm))
    (hb : ¬ (t0 ≤ b ∧ b < tm)) : (a ≤ t0 ∧ t0 ≤ b) ↔ (a ≤ tm ∧ tm ≤ b) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    by_contra h3
    exact hb ⟨h2, lt_of_not_ge h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    by_contra h3
    exact ha ⟨lt_of_not_ge h3, h1⟩

theorem dist_single (s t : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 1) s) (EuclideanSpace.single (0 : Fin 1) t) = |s - t| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

theorem dist_one (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

end OMA.X_mo_431487

open OMA.X_mo_431487 OMA.S_mo_431487 Real in
theorem OMA.solution : type_of% @OMA.S_mo_431487.main := by
  intro H
  obtain ⟨r, hr, H2⟩ := H 1 one_pos 1 1 one_pos one_pos
  set e : ℝ := min (r / 2) (1 / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have her : e ≤ r / 2 := min_le_left _ _
  obtain ⟨c, hc, N₀, H3⟩ := H2 (fun t => t ^ e) (by simp [zero_rpow he0.ne'])
    (fun s hs t ht hst => rpow_le_rpow hs hst he0.le)
    ((continuous_rpow_const he0.le).continuousWithinAt)
  set v : ℝ := (10 : ℝ) ^ (r / 2) with hv
  have hvpos : 0 < v := by positivity
  set L : ℝ := (2 * c * v) ^ (2 / r) with hL
  set N : ℕ := max N₀ ⌈L⌉₊ + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hNL : L ≤ N := by
    have h1 := Nat.le_ceil L
    have : ((⌈L⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (show ⌈L⌉₊ ≤ N by omega)
    linarith
  set K : ℝ := 2 * N + 1 with hK
  have hKpos : 0 < K := by positivity
  have hpi := pi_pos
  let g : ℝ → ℝ := fun t => (|sin (π * K * t)| / (π * K)) ^ e
  let f : ↥(cube 1 1) → EuclideanSpace ℝ (Fin 1) := fun x => EuclideanSpace.single 0 (g (x.1 0))
  have hfω : ∀ x y, dist (f x) (f y) ≤ (dist x y) ^ e := by
    intro x y
    simp only [f]
    rw [dist_single, Subtype.dist_eq, dist_one]
    refine (holder_rpow (by positivity) (by positivity) he0.le he1).trans ?_
    apply rpow_le_rpow (abs_nonneg _) _ he0.le
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < π * K), div_le_iff₀ (by positivity)]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ((abs_sin_sub_sin_le _ _).trans ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < π * K)]
    ring_nf; rfl
  have hfuc : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε ^ e⁻¹, by positivity, fun {x y} hxy => ?_⟩
    calc dist (f x) (f y) ≤ (dist x y) ^ e := hfω x y
      _ < (ε ^ e⁻¹) ^ e := rpow_lt_rpow dist_nonneg hxy he0
      _ = ε := rpow_inv_rpow hε.le he0.ne'
  obtain ⟨a, b, k, δ, hδ, happ⟩ := H3 N (by omega) (by omega) f hfuc hfω
  -- pigeonhole
  let kA : Fin N → ℤ := fun j => ⌈K * a j 0⌉ - 1
  let kB : Fin N → ℤ := fun j => ⌊K * b j 0⌋
  let S : Finset ℤ := Finset.univ.image kA ∪ Finset.univ.image kB
  have hS : S.card < (Finset.Ico (0 : ℤ) (2 * N + 1)).card := by
    have h1 : S.card ≤ N + N := by
      refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_) <;>
        exact Finset.card_image_le.trans (by simp)
    simp only [Int.card_Ico, sub_zero]
    omega
  obtain ⟨i, hiT, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  rw [Finset.mem_Ico] at hiT
  have hi0 : (0 : ℝ) ≤ i := by exact_mod_cast hiT.1
  have hi1 : (i : ℝ) + 1 ≤ K := by
    have : i + 1 ≤ 2 * (N : ℤ) + 1 := by omega
    have : ((i + 1 : ℤ) : ℝ) ≤ ((2 * (N : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  set t0 : ℝ := i / K with ht0
  set tm : ℝ := (2 * i + 1) / (2 * K) with htm
  have h0m : t0 < tm := by
    rw [ht0, htm, div_lt_div_iff₀ hKpos (by positivity)]; nlinarith
  have ht0c : t0 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 ≤ t0 := by positivity
      linarith
    · rw [ht0, div_le_one hKpos]; linarith
  have htmc : tm ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 ≤ tm := by positivity
      linarith
    · rw [htm, div_le_one (by positivity)]; linarith
  let x0 : ↥(cube 1 1) := ⟨EuclideanSpace.single 0 t0, fun i' => by
    rw [Fin.fin_one_eq_zero i']; simpa using ht0c⟩
  let xm : ↥(cube 1 1) := ⟨EuclideanSpace.single 0 tm, fun i' => by
    rw [Fin.fin_one_eq_zero i']; simpa using htmc⟩
  have hbox : boxSum a b k x0.val = boxSum a b k xm.val := by
    simp only [boxSum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hiff : (∀ i', x0.val i' ∈ Set.Icc (a j i') (b j i')) ↔
        (∀ i', xm.val i' ∈ Set.Icc (a j i') (b j i')) := by
      simp only [Fin.forall_fin_one, x0, xm, PiLp.single_apply, if_true, Set.mem_Icc]
      apply iff_lemma h0m
      · rintro ⟨h1, h2⟩
        apply hiS
        apply Finset.mem_union_left
        apply Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩
        simp only [kA]
        have : ⌈K * a j 0⌉ = i + 1 := by
          rw [Int.ceil_eq_iff]
          push_cast
          constructor
          · rw [ht0, div_lt_iff₀ hKpos] at h1; linarith
          · rw [htm, le_div_iff₀ (by positivity)] at h2; nlinarith
        omega
      · rintro ⟨h1, h2⟩
        apply hiS
        apply Finset.mem_union_right
        apply Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩
        simp only [kB]
        rw [Int.floor_eq_iff]
        constructor
        · rw [ht0, div_le_iff₀ hKpos] at h1; linarith
        · rw [htm, lt_div_iff₀ (by positivity)] at h2; nlinarith
    by_cases h1 : ∀ i', x0.val i' ∈ Set.Icc (a j i') (b j i')
    · rw [if_pos h1, if_pos (hiff.1 h1)]
    · rw [if_neg h1, if_neg (mt hiff.2 h1)]
  have e0 := happ x0
  have em := happ xm
  rw [hbox] at e0
  have hfd : dist (f xm) (f x0) ≤ 2 * δ := by
    rw [dist_eq_norm]
    calc ‖f xm - f x0‖ = ‖(boxSum a b k xm.val - f x0) - (boxSum a b k xm.val - f xm)‖ := by
          congr 1; abel
      _ ≤ ‖boxSum a b k xm.val - f x0‖ + ‖boxSum a b k xm.val - f xm‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  have gx0 : g t0 = 0 := by
    simp only [g]
    rw [show π * K * t0 = (i : ℤ) * π by rw [ht0]; field_simp, sin_int_mul_pi]
    simp [zero_rpow he0.ne']
  have gxm : g tm = (1 / (π * K)) ^ e := by
    simp only [g]
    rw [show π * K * tm = π / 2 + (i : ℤ) * π by rw [htm]; field_simp; ring, sin_add_int_mul_pi]
    simp [abs_mul, abs_pow]
  have hfd' : dist (f xm) (f x0) = (1 / (π * K)) ^ e := by
    simp only [f, x0, xm, PiLp.single_apply, if_true]
    rw [dist_single, gx0, gxm, sub_zero, abs_of_nonneg (by positivity)]
  rw [hfd'] at hfd
  -- numeric contradiction
  have hπK : π * K ≤ 10 * N := by
    have := pi_lt_d2; rw [hK]; nlinarith
  have step1 : (1 / (10 * (N : ℝ))) ^ (r / 2) ≤ (1 / (π * K)) ^ e := by
    calc (1 / (10 * (N : ℝ))) ^ (r / 2) ≤ (1 / (10 * (N : ℝ))) ^ e := by
          apply rpow_le_rpow_of_exponent_ge (by positivity) _ her
          rw [div_le_one (by positivity)]; linarith
      _ ≤ (1 / (π * K)) ^ e := by
          apply rpow_le_rpow (by positivity) _ he0.le
          apply one_div_le_one_div_of_le (by positivity) hπK
  set u : ℝ := (N : ℝ) ^ (r / 2) with hu
  have hupos : 0 < u := by positivity
  have hNr : (N : ℝ) ^ (-r) = (u ^ 2)⁻¹ := by
    rw [rpow_neg (by positivity), hu, ← rpow_natCast, ← rpow_mul (by positivity)]
    norm_num
  have h10N : (1 / (10 * (N : ℝ))) ^ (r / 2) = 1 / (v * u) := by
    rw [div_rpow (by norm_num) (by positivity), one_rpow, mul_rpow (by norm_num) (by positivity)]
  have huv : 2 * c * v ≤ u := by
    have : (2 * c * v) = L ^ (r / 2) := by
      rw [hL, ← rpow_mul (by positivity)]
      rw [show 2 / r * (r / 2) = 1 by field_simp, rpow_one]
    rw [this, hu]
    exact rpow_le_rpow (by positivity) hNL (by positivity)
  have : 2 * c * (N : ℝ) ^ (-r) ≤ (1 / (π * K)) ^ e := by
    refine le_trans ?_ (h10N ▸ step1)
    calc 2 * c * (N : ℝ) ^ (-r) = (2 * c * v) / (v * u * u) := by
          rw [hNr]; field_simp
      _ ≤ u / (v * u * u) := by gcongr
      _ = 1 / (v * u) := by field_simp
  linarith
