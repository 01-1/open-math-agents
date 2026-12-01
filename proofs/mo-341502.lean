import OMAStatements.S_mo_341502

namespace OMA.P_mo_341502

open Function Set MeasureTheory TopologicalSpace
open scoped Topology

private lemma lipschitz_iter (φ : ℝ → ℝ) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y) :
    ∀ m x y, dist (φ^[m] x) (φ^[m] y) ≤ dist x y
  | 0, _, _ => le_rfl
  | m + 1, x, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hφ _ _).trans (lipschitz_iter φ hφ m x y)

theorem disproof :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
        [MeasurableSpace X] [BorelSpace X] (φ : X → X),
        Injective φ → Continuous φ → (¬ ∃ g : X →ᵃ[ℝ] X, ∀ x, φ x = g x) →
        ∀ A : Set X, Dense A → IsGδ A →
        ∀ μ : Measure X, (∀ x : X, μ {x} = 0) → (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) →
        μ (OMA.S_mo_341502.orb φ A)ᶜ = 0) := by
  intro h
  let φ : ℝ → ℝ := fun x => (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * Real.sin x
  have hφ_lip : ∀ x y, dist (φ x) (φ y) ≤ dist x y := by
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have hsin : |Real.sin x - Real.sin y| ≤ |x - y| := Real.abs_sin_sub_sin_le x y
    have hdiff : φ x - φ y = (1 / 2 : ℝ) * (x - y) + (1 / 4 : ℝ) * (Real.sin x - Real.sin y) := by
      dsimp [φ]; ring
    rw [hdiff]
    calc |(1 / 2 : ℝ) * (x - y) + (1 / 4 : ℝ) * (Real.sin x - Real.sin y)|
        ≤ |(1 / 2 : ℝ) * (x - y)| + |(1 / 4 : ℝ) * (Real.sin x - Real.sin y)| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |x - y| + (1 / 4 : ℝ) * |Real.sin x - Real.sin y| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ (1 / 2 : ℝ) * |x - y| + (1 / 4 : ℝ) * |x - y| := by gcongr
      _ ≤ |x - y| := by linarith [abs_nonneg (x - y)]
  have hφ_inj : Injective φ := by
    have hmono : ∀ a b : ℝ, a ≤ b → φ a = φ b → a = b := by
      intro a b hab heq
      have hsin : |Real.sin b - Real.sin a| ≤ |b - a| := Real.abs_sin_sub_sin_le b a
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hsin
      have hsin_lb : -(b - a) ≤ Real.sin b - Real.sin a := (abs_le.mp hsin).1
      have hdiff : φ b - φ a = (1 / 2 : ℝ) * (b - a) + (1 / 4 : ℝ) * (Real.sin b - Real.sin a) := by
        dsimp [φ]; ring
      rw [heq, sub_self] at hdiff
      linarith
    intro x y hxy
    rcases le_total x y with hle | hle
    · exact hmono x y hle hxy
    · exact (hmono y x hle hxy.symm).symm
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    continuity
  have hφ_nonaff : ¬ ∃ g : ℝ →ᵃ[ℝ] ℝ, ∀ x, φ x = g x := by
    rintro ⟨g, hg⟩
    have h0 : g 0 = 0 := by simp [← hg, φ]
    have h2pi : g (2 * Real.pi) = Real.pi := by
      rw [← hg]
      dsimp [φ]
      rw [Real.sin_two_pi]
      ring
    have hpi2 : g (Real.pi / 2) = Real.pi / 4 + 1 / 4 := by
      rw [← hg]
      dsimp [φ]
      rw [Real.sin_pi_div_two]
      ring
    have hlin : ∀ t : ℝ, g (t * (2 * Real.pi)) = t * g (2 * Real.pi) + (1 - t) * g 0 := by
      intro t
      have h1 : g (t • (2 * Real.pi)) - g 0 = g.linear (t • (2 * Real.pi)) := by
        simpa [vsub_eq_sub] using (g.linearMap_vsub (t • (2 * Real.pi)) 0).symm
      have h2 : g (2 * Real.pi) - g 0 = g.linear (2 * Real.pi) := by
        simpa [vsub_eq_sub] using (g.linearMap_vsub (2 * Real.pi) 0).symm
      rw [g.linear.map_smul, smul_eq_mul, ← h2] at h1
      rw [smul_eq_mul] at h1
      linarith
    have hval := hlin (1 / 4 : ℝ)
    rw [show (1 / 4 : ℝ) * (2 * Real.pi) = Real.pi / 2 by ring, hpi2, h2pi, h0] at hval
    linarith
  obtain ⟨q0, hq0⟩ := exists_surjective_nat ℚ
  let q : ℕ → ℝ := fun k => (q0 k : ℝ)
  let r : ℕ → ℕ → ℝ := fun n k => (1 / 2 : ℝ) ^ (n + k + 2)
  let U : ℕ → Set ℝ := fun n => ⋃ k : ℕ, Set.Ioo (q k - r n k) (q k + r n k)
  let A : Set ℝ := ⋂ n : ℕ, U n
  have hU_open : ∀ n, IsOpen (U n) := fun n => isOpen_iUnion fun _ => isOpen_Ioo
  have hU_dense : ∀ n, Dense (U n) := by
    intro n
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ U n := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := hq0 x
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      have hr : 0 < r n k := by dsimp [r]; positivity
      have hqk : q k = (x : ℝ) := by simp [q, hk]
      rw [hqk]
      exact ⟨by linarith, by linarith⟩
    exact Rat.denseRange_cast.mono hsub
  have hA_dense : Dense A := dense_iInter_of_isOpen_nat hU_open hU_dense
  have hA_Gδ : IsGδ A := by
    refine ⟨Set.range U, ?_, Set.countable_range U, by simp [A]⟩
    rintro _ ⟨n, rfl⟩
    exact hU_open n
  have h_null : ∀ m : ℕ, volume (φ^[m] '' A) = 0 := by
    intro m
    have hbound : ∀ n : ℕ, volume (φ^[m] '' A) ≤ (1 / 2 : ENNReal) ^ n := by
      intro n
      have himg_sub : φ^[m] '' A ⊆ ⋃ k : ℕ, Set.Ioo (φ^[m] (q k) - r n k) (φ^[m] (q k) + r n k) := by
        rintro _ ⟨a, ha, rfl⟩
        have haU : a ∈ U n := Set.mem_iInter.mp ha n
        rcases Set.mem_iUnion.mp haU with ⟨k, hk⟩
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        have hdist : dist a (q k) < r n k := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
        have hdist_m : dist (φ^[m] a) (φ^[m] (q k)) < r n k :=
          (lipschitz_iter φ hφ_lip m a (q k)).trans_lt hdist
        rw [Real.dist_eq, abs_sub_lt_iff] at hdist_m
        exact ⟨by linarith [hdist_m.2], by linarith [hdist_m.1]⟩
      calc volume (φ^[m] '' A)
          ≤ volume (⋃ k : ℕ, Set.Ioo (φ^[m] (q k) - r n k) (φ^[m] (q k) + r n k)) :=
            measure_mono himg_sub
        _ ≤ ∑' k : ℕ, volume (Set.Ioo (φ^[m] (q k) - r n k) (φ^[m] (q k) + r n k)) :=
            measure_iUnion_le _
        _ = ∑' k : ℕ, ENNReal.ofReal (2 * r n k) := by
            congr 1; ext k
            rw [Real.volume_Ioo]
            congr 1; ring
        _ = ∑' k : ℕ, (1 / 2 : ENNReal) ^ (n + k + 1) := by
            congr 1; ext k
            have h2r : 2 * r n k = (1 / 2 : ℝ) ^ (n + k + 1) := by
              dsimp [r]
              rw [pow_succ']
              ring
            rw [h2r, ENNReal.ofReal_pow (by norm_num),
              show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) by
                rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← one_div]]
        _ = (1 / 2 : ENNReal) ^ n := by
            have hpow : ∀ k : ℕ, (1 / 2 : ENNReal) ^ (n + k + 1) =
                (1 / 2 : ENNReal) ^ n * (1 / 2 : ENNReal) * (1 / 2 : ENNReal) ^ k := by
              intro k
              rw [show n + k + 1 = n + 1 + k by ring, pow_add, pow_add, pow_one]
            simp_rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            rw [show (1 - (1 / 2 : ENNReal))⁻¹ = 2 by norm_num]
            rw [mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    have htend : Filter.Tendsto (fun n : ℕ => (1 / 2 : ENNReal) ^ n) Filter.atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ENNReal) < 1)
    have hle0 : volume (φ^[m] '' A) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
    exact le_zero_iff.mp hle0
  have horb_eq : OMA.S_mo_341502.orb φ A = ⋃ m : ℕ, φ^[m] '' A := by
    ext x
    simp only [OMA.S_mo_341502.orb, Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨a, ha, m, hm⟩
      exact ⟨m, a, ha, hm⟩
    · rintro ⟨m, a, ha, hm⟩
      exact ⟨a, ha, m, hm⟩
  have horb_null : volume (OMA.S_mo_341502.orb φ A) = 0 := by
    rw [horb_eq]
    exact measure_iUnion_null h_null
  have hcomp_zero := h ℝ φ hφ_inj hφ_cont hφ_nonaff A hA_dense hA_Gδ volume
    (fun _ => measure_singleton _) (fun _ hU hne => hU.measure_pos volume hne)
  have huniv : volume (Set.univ : Set ℝ) ≤ volume (OMA.S_mo_341502.orb φ A) + volume (OMA.S_mo_341502.orb φ A)ᶜ := by
    calc volume (Set.univ : Set ℝ)
        = volume (OMA.S_mo_341502.orb φ A ∪ (OMA.S_mo_341502.orb φ A)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ volume (OMA.S_mo_341502.orb φ A) + volume (OMA.S_mo_341502.orb φ A)ᶜ := measure_union_le _ _
  rw [horb_null, hcomp_zero, zero_add, Real.volume_univ] at huniv
  exact absurd huniv (by simp)

end OMA.P_mo_341502

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341502.main) := OMA.P_mo_341502.disproof
