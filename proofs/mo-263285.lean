import OMAStatements.S_mo_263285
import Mathlib

open OMA.S_mo_263285

theorem OMA.solution : type_of% @OMA.S_mo_263285.main := by
  intro w hw hw'
  have build (d : ℝ) (hd : w < d) (hd' : d ≤ 1-w) : placement w (w/2) (w/2+d) := by
    refine ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩, Set.disjoint_left.mpr ?_⟩
    intro p hp hq
    have h₁ : p.1 ≤ w/2+w/2 := hp.1.2
    have h₂ : w/2+d-w/2 ≤ p.1 := hq.1.1
    linarith
  constructor
  · exact ⟨_, _, build (1-w) (by linarith) le_rfl⟩
  rintro ⟨x, y, ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hdis⟩, hmin⟩
  have hgap : w < |x-y| := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    let p : ℝ × ℝ := ((x+y)/2, 0)
    have hp (z : ℝ) (hl : z-w/2 ≤ (x+y)/2) (hr : (x+y)/2 ≤ z+w/2) : p ∈ rect w z :=
      ⟨⟨hl,hr⟩, ⟨by norm_num [p], by norm_num [p]⟩⟩
    exact Set.disjoint_left.mp hdis (hp x (by linarith) (by linarith)) (hp y (by linarith) (by linarith))
  have hub : |x-y| ≤ 1-w := abs_le.mpr ⟨by linarith, by linarith⟩
  let d := (w+|x-y|)/2
  have hd : w < d := by dsimp [d]; linarith
  have hd' : d ≤ 1-w := by dsimp [d]; linarith
  have hm := hmin _ _ (build d hd hd')
  rw [show w/2-(w/2+d) = -d by ring, abs_neg, abs_of_pos (lt_trans hw hd)] at hm
  dsimp [d] at hm
  linarith
