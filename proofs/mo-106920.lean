import OMAStatements.S_mo_106920
import Mathlib

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106920.main) := by
  intro h
  let d : ℝ → ℝ := fun t => max (-36) (min 36 (3*t+t^3))
  let ρ : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, d u
  let w : ℝ → ℝ := fun t => if t ≤ 3 then 3+t^2 else 36/t
  have dc : Continuous d := by dsimp [d]; fun_prop
  have dm : Monotone d := by
    apply monotone_const.max
    apply monotone_const.min
    apply Monotone.add
    · intro a b hab; linarith
    · exact (Odd.strictMono_pow (by decide : Odd 3)).monotone
  have hd (t : ℝ) : HasDerivAt ρ (d t) t :=
    intervalIntegral.integral_hasDerivAt_right (dc.intervalIntegrable _ _) dc.stronglyMeasurable.stronglyMeasurableAtFilter dc.continuousAt
  have diff : Differentiable ℝ ρ := fun t => (hd t).differentiableAt
  have de : deriv ρ = d := funext fun t => (hd t).deriv
  have cv : ConvexOn ℝ Set.univ ρ := by
    apply MonotoneOn.convexOn_of_deriv (convex_univ) diff.continuous.continuousOn diff.differentiableOn
    rw [de]; exact dm.monotoneOn _
  have mon : MonotoneOn ρ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) diff.continuous.continuousOn
    · exact diff.differentiableOn
    · intro t ht; rw [de]; apply le_trans _ (dm (interior_subset ht : (0:ℝ) ≤ t)); norm_num [d]
  have wc : ContinuousAt w 0 := by
    apply ContinuousAt.congr_of_eventuallyEq (f := fun t : ℝ => 3+t^2) (by fun_prop)
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 3 by norm_num)] with t ht
    simp [w, ht.le]
  have wp (t : ℝ) (_ : 0 ≤ t) : 0 < w t := by
    dsimp [w]; split_ifs with ht
    · positivity
    · exact div_pos (by norm_num) (by linarith)
  have we (t : ℝ) (ht : 0 < t) : w t = deriv ρ t / t := by
    rw [de]; dsimp [w,d]; split_ifs with h3
    · have cube := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone h3
      have pos : 0 ≤ 3*t+t^3 := by positivity
      rw [min_eq_right (by nlinarith), max_eq_right (by linarith : (-36:ℝ) ≤ 3*t+t^3)]
      field_simp <;> ring
    · have cube := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone (le_of_lt (lt_of_not_ge h3))
      rw [min_eq_left (by nlinarith), max_eq_right (by norm_num)]
  let x : Fin 2 → ℝ := ![-2,2]
  let m : ℕ → ℝ := fun k => (-1)^k
  have signs (k : ℕ) : m k = 1 ∨ m k = -1 := by
    induction k with
    | zero => simp [m]
    | succ k ih => change (-1:ℝ)^(k+1) = _ ∨ _; rcases ih with hi|hi <;> simp [m,pow_succ,show (-1:ℝ)^k = _ from hi]
  have recu (k : ℕ) : m (k+1) = (∑ i, w |x i - m k| * x i) / (∑ i, w |x i - m k|) := by
    have hs : m (k+1) = m k * (-1) := pow_succ _ _
    rw [hs]; rcases signs k with hi|hi <;> norm_num [hi,Fin.sum_univ_two,x,w]
  obtain ⟨a,ha,_⟩ := h 2 (by decide) x ρ w cv diff (by simp [ρ]) mon ⟨36,fun t _ => by rw [de,abs_le]; exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left ..)⟩⟩ wc wp we m recu
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 ha 1 (by norm_num)
  have h1 := hn n le_rfl
  have h2 := hn (n+1) (by omega)
  rw [Real.dist_eq,abs_lt] at h1 h2
  have hs : m (n+1) = m n * (-1) := pow_succ _ _
  rcases signs n with hi|hi <;> rw [hs,hi] at h2 <;> rw [hi] at h1 <;> linarith
