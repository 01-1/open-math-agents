import OMAStatements.S_mo_445912
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro E _ _ _ A hA lam hs
  ext z
  constructor
  · rintro ⟨x,y,hn,hx,hy⟩
    have h := hA x y
    rw [hx, hy] at h
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h
    have hp : 0 < inner ℝ x x + inner ℝ y y := by
      rcases hn with hn|hn
      · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hn) real_inner_self_nonneg
      · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (real_inner_self_pos.mpr hn)
    have hz : z.im = 0 := (mul_eq_zero.mp (show z.im * (inner ℝ x x + inner ℝ y y) = 0 by linarith only [h])).resolve_right (ne_of_gt hp)
    simp [hz] at hx hy
    have he : ∃ v : E, v ≠ 0 ∧ A v = z.re • v := hn.elim (fun a => ⟨x,a,hx⟩) (fun b => ⟨y,b,hy⟩)
    obtain ⟨n,hh⟩ := (hs _).mp he
    exact ⟨n, Complex.ext (by simpa using hh) (by simp [hz])⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨x,hn,hx⟩ := (hs (lam n)).mpr ⟨n,rfl⟩
    exact ⟨x,0,Or.inl hn,by simpa using hx,by simp⟩
