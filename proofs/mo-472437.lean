import OMAStatements.S_mo_472437
import Mathlib
open OMA.S_mo_472437
private lemma symmSig (x y : ℝ) : sigmoid (x-y) = 1 - sigmoid (y-x) := by
  unfold sigmoid
  rw [show -(y-x) = -(-(x-y)) by ring, Real.exp_neg]
  have h := Real.exp_pos (-(x-y))
  field_simp
  <;> nlinarith
private lemma ltSig (x y : ℝ) : sigmoid (x-y) < 1/2 ↔ x < y := by
  unfold sigmoid
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  constructor
  · intro hh
    have e : 1 < Real.exp (-(x-y)) := by linarith
    have := Real.one_lt_exp_iff.mp e
    linarith
  · intro hh
    have he : 1 < Real.exp (-(x-y)) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
private lemma chainExample (n : ℕ) : ¬ (type_of% @OMA.S_mo_472437.main) := by
  intro H
  let a : Fin n → ℝ := fun i => i.val
  let p : Fin n → Fin n → ℝ := fun i j => sigmoid (a i - a j)
  have ltP (i j : Fin n) : p i j < 1/2 ↔ i < j := by
    change sigmoid (_ - _) < _ ↔ _
    rw [ltSig]
    change (i.val : ℝ) < (j.val : ℝ) ↔ i.val < j.val
    exact_mod_cast (Iff.rfl : i.val < j.val ↔ i.val < j.val)
  obtain ⟨c,hc,hl⟩ := H n p (by
    intro i j
    dsimp [p,sigmoid]
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      linarith [Real.exp_pos (-(a i - a j))]) (fun i j => symmSig _ _) (by intro i; norm_num [p,sigmoid]) (by
    intro i j hij
    rw [ltP]; exact ⟨fun h => lt_of_le_of_ne h hij, le_of_lt⟩) (by
    intro i j hij
    constructor
    · intro ⟨h,k⟩; exact False.elim ((le_total i j).elim h k)
    · intro e
      rcases lt_or_gt_of_ne hij with h|h
      · linarith [(ltP i j).2 h]
      · have s := symmSig (a i) (a j)
        change p i j = 1 - p j i at s
        linarith [(ltP j i).2 h])
  have h := hl a
  simp [p] at h
  linarith
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472437.main) := by
  exact chainExample 3
