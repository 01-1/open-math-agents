import OMAStatements.S_mo_485209
import Mathlib
namespace OMA.S_mo_485209
open Complex Filter Topology
private theorem ftc {g : ℝ → ℂ} (h : Continuous g) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in (0:ℝ)..u, g x) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
private theorem ph (Ω t : ℝ) : HasDerivAt (phase Ω) (I * (Real.cos (Ω*t) : ℂ)) t := by
  apply ftc
  fun_prop
private theorem phc (Ω : ℝ) : Continuous (phase Ω) := continuous_iff_continuousAt.mpr fun t => (ph Ω t).continuousAt
private theorem ac (Ω k d : ℝ) (Γ : ℂ) (n : ℕ) : Continuous (approx Ω k d Γ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    unfold approx
    apply Continuous.mul
    · exact (phc Ω).neg.cexp
    · apply continuous_iff_continuousAt.mpr
      intro t
      apply (ftc _ t).continuousAt
      unfold drive
      have := phc Ω
      fun_prop
private theorem az (Ω k d : ℝ) (Γ : ℂ) (n : ℕ) : approx Ω k d Γ n 0 = 0 := by cases n <;> simp [approx]
private theorem stable (Ω k d : ℝ) (Γ : ℂ) (hd : 0 < d) (n : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ n*d → approx Ω k d Γ (n+1) t = approx Ω k d Γ n t := by
  induction n with
  | zero =>
    intro t ht hh
    simp only [Nat.cast_zero, zero_mul] at hh
    obtain rfl := le_antisymm hh ht
    simp [az]
  | succ n ih =>
    intro t ht hh
    simp only [approx]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have he := ih (max (s-d) 0) (le_max_right _ _) (max_le (by push_cast at hh; linarith [hs.2]) (by positivity))
    exact congrArg (fun z => exp (phase Ω s) * (drive k s - Γ * z)) he
private theorem agree (Ω k d : ℝ) (Γ : ℂ) (hd : 0 < d) {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ n*d) : approx Ω k d Γ m t = approx Ω k d Γ n t := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [stable Ω k d Γ hd m t ht (hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd.le)), ih]
end OMA.S_mo_485209
open OMA.S_mo_485209 Complex Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_485209.main := by
  intro Ω k d Γ hd
  have bound (t : ℝ) : ∃ n : ℕ, t < (n:ℝ)*d := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t/d)
    exact ⟨n, (div_lt_iff₀ hd).mp hn⟩
  let f := fun t => approx Ω k d Γ (Classical.choose (bound t)) t
  have eqn (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ n*d) : f t = approx Ω k d Γ n t := by
    dsimp [f]
    rcases le_total n (Classical.choose (bound t)) with h|h
    · exact agree Ω k d Γ hd h ht hh
    · exact (agree Ω k d Γ hd h ht (Classical.choose_spec (bound t)).le).symm
  have hz : f 0 = 0 := (eqn 0 0 le_rfl (by simp)).trans rfl
  refine ⟨f, hz, eqn, ?_⟩
  intro t ht
  obtain ⟨n, hn⟩ := bound t
  let g := fun s => exp (phase Ω s) * (drive k s - Γ * approx Ω k d Γ n (max (s-d) 0))
  have gc : Continuous g := by
    dsimp [g, drive]
    have := ac Ω k d Γ n
    have := phc Ω
    fun_prop
  have hp := ((ph Ω t).neg.cexp.mul (ftc gc t)).hasDerivWithinAt (s := Set.Ici 0)
  have hb : t < (n+1:ℕ)*d := by push_cast; linarith
  have he : f =ᶠ[𝓝[Set.Ici 0] t] approx Ω k d Γ (n+1) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with s hs hu
    exact eqn _ s hs (le_of_lt hu)
  have hp' := hp.congr_of_eventuallyEq he (eqn _ t ht hb.le)
  apply hp'.congr_deriv
  have hf := eqn (n+1) t ht hb.le
  change f t = exp (-phase Ω t) * ∫ x in (0:ℝ)..t, g x at hf
  have hq : approx Ω k d Γ n (max (t-d) 0) = f (max (t-d) 0) := (eqn _ _ (le_max_right _ _) (max_le (by linarith) (by positivity))).symm
  simp only [Pi.neg_apply, Pi.mul_apply, hf]
  change _ = _
  generalize hi : (∫ x in (0:ℝ)..t, g x) = J
  simp only [g, hq, exp_neg, Pi.neg_apply]
  by_cases h : d ≤ t
  · simp only [if_pos h, max_eq_left (sub_nonneg.mpr h)]
    field_simp <;> ring
  · simp only [if_neg h, max_eq_right (show t-d ≤ 0 by linarith), hz]
    field_simp <;> ring
