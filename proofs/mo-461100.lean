import OMAStatements.S_mo_461100
import Mathlib
open OMA.S_mo_461100
 theorem OMA.solution : type_of% @OMA.S_mo_461100.main := by
  intro P h f m ε he
  refine ⟨m, ε, he, ?_⟩
  intro g hg b k
  by_cases hk : k = 0
  · subst k
    simp [(h g b).1, (h f b).1, he.le]
  obtain ⟨hg0, t, ht⟩ := (h g b).2 k hk
  obtain ⟨hf0, s, hs⟩ := (h f b).2 k hk
  let u := (P g).c b k - (P f).c b k
  let v := (t-s) • wave k
  have ho : inner ℝ u v = 0 := by simp [u, v, inner_smul_right, inner_sub_left, hg0, hf0]
  have eq : g.c b k - f.c b k = u + v := by
    dsimp [u,v]
    rw [sub_smul, ← ht, ← hs]
    abel
  have hp := norm_add_sq_real u v
  rw [ho] at hp
  have hb : ‖u‖ ≤ ‖u + v‖ := by nlinarith [norm_nonneg (u+v), norm_nonneg u, sq_nonneg ‖v‖]
  exact (mul_le_mul_of_nonneg_left (eq ▸ hb) (by unfold weight; positivity)).trans (hg b k)
