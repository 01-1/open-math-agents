import OMAStatements.S_mo_482961
import Mathlib
open Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_482961.main := by
 intro X H B V _ _ _ _ _ _ _ _ _ b e k r v sep hb hv ε hε h z w
 have hc : Continuous b := b.toLinearMap.continuous_of_seq_closed_graph (by
   intro u x y hx hy
   apply b.symm.injective
   apply sep
   intro t
   change inner ℂ (k t) (b.symm y) = inner ℂ (k t) (b.symm (b x))
   rw [LinearEquiv.symm_apply_apply, ← hb t (b.symm y), LinearEquiv.apply_symm_apply]
   exact tendsto_nhds_unique ((tendsto_const_nhds.inner hy) : Tendsto (fun i => inner ℂ (r t) (b (u i))) _ _) (by simpa only [hb] using (tendsto_const_nhds.inner hx : Tendsto (fun i => inner ℂ (k t) (u i)) _ _)))
 let L : H →L[ℂ] B := ⟨b.toLinearMap,hc⟩
 let d := fun n => |ε n| * ‖L‖ ^ 2
 have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using hε.abs.mul_const (‖L‖ ^ 2)
 have bound (n) (x : H) : |‖e n x‖ ^ 2 - ‖x‖ ^ 2| ≤ d n * ‖x‖ ^ 2 := by
   calc
    _ ≤ ε n * ‖b x‖ ^ 2 := h n x
    _ ≤ |ε n| * ‖b x‖ ^ 2 := by gcongr; exact le_abs_self _
    _ ≤ |ε n| * (‖L‖ * ‖x‖) ^ 2 := by gcongr; exact L.le_opNorm x
    _ = _ := by dsimp [d]; ring
 let p := fun n => (e n).symm (v n w)
 have ep (n) : e n (p n) = v n w := (e n).apply_symm_apply _
 have self (n) : (inner ℂ (k w) (p n)).re = ‖v n w‖ ^ 2 := by
   rw [← hv n w (p n), ep]
   exact inner_self_eq_norm_sq (𝕜 := ℂ) (E := V n) (v n w)
 have delta : Tendsto (fun n => ‖p n - k w‖ ^ 2) atTop (𝓝 0) := by
   apply squeeze_zero' (f := fun n => ‖p n - k w‖ ^ 2) (g := fun n => d n * (5 * ‖k w‖ ^ 2))
   · exact Eventually.of_forall fun n => sq_nonneg _
   · filter_upwards [hd.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn
     have hp := (abs_le.mp (bound n (p n))).1
     rw [ep] at hp
     have hs := self n
     have hi : (inner ℂ (k w) (p n)).re ≤ ‖k w‖ * ‖p n‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
     have small : ‖p n‖ ≤ 2 * ‖k w‖ := by
       by_contra! hh
       nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr hn)) (sq_nonneg ‖p n‖), mul_pos (sub_pos.mpr hh) (show 0 < ‖p n‖ by linarith [norm_nonneg (k w)])]
     have gap := sq_nonneg ‖v n w - e n (k w)‖
     rw [norm_sub_sq (𝕜 := ℂ), hv, inner_self_eq_norm_sq] at gap
     rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm]
     change ‖p n‖ ^ 2 - 2 * (inner ℂ (k w) (p n)).re + ‖k w‖ ^ 2 ≤ _
     rw [hs]
     have hu := (abs_le.mp (bound n (k w))).2
     have hm : d n * ‖p n‖ ^ 2 ≤ d n * (2 * ‖k w‖) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small 2) (by dsimp [d]; positivity)
     linarith only [hp, hm, gap, hu]
   · simpa using hd.mul_const (5 * ‖k w‖ ^ 2)
 have hn := delta.sqrt
 simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hn
 have hh := tendsto_iff_norm_sub_tendsto_zero.mpr hn
 have key (n) : inner ℂ (v n z) (v n w) = inner ℂ (k z) (p n) := by rw [← ep, hv]
 simpa only [key] using (tendsto_const_nhds.inner hh : Tendsto (fun n => inner ℂ (k z) (p n)) _ _)
