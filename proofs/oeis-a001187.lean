import OMAStatements.S_oeis_a001187

open MeasureTheory
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001187.main) := by
  classical
  intro H
  have h := H 3 (by decide)
  change 2 * volume (OMA.S_oeis_a001187.cayleyPolytope 2) =
    (Nat.card {G : SimpleGraph (Fin 2) // G.Connected} : ℝ≥0∞) at h
  let box : Set (Fin 2 → ℝ) := Set.Icc (fun _ => 1) (fun _ => 2)
  have hb : box ⊆ OMA.S_oeis_a001187.cayleyPolytope 2 := by
    intro x hx
    change (∀ i, 1 ≤ x i) ∧ (∀ i : Fin 2, i.val = 0 → x i ≤ 2) ∧
      ∀ i j : Fin 2, j.val = i.val + 1 → x j ≤ 2 * x i
    exact ⟨hx.1, fun i _ => hx.2 i, fun i j _ => by linarith [hx.1 i, hx.2 j]⟩
  have hbox : volume box = 1 := by norm_num [box, Real.volume_Icc_pi]
  have hvol : (1 : ℝ≥0∞) ≤ volume (OMA.S_oeis_a001187.cayleyPolytope 2) := by
    rw [← hbox]
    exact measure_mono hb
  have only_one : Subsingleton {G : SimpleGraph (Fin 2) // G.Connected} := by
    constructor
    intro G J
    apply Subtype.ext
    ext u v
    by_cases hue : u = v
    · subst v
      simp
    · have complete (K : SimpleGraph (Fin 2)) (hK : K.Connected) : K.Adj u v := by
        obtain ⟨p⟩ := hK.preconnected u v
        cases p with
        | nil => exact (hue rfl).elim
        | @cons x y z hxy p =>
          have unique (a b c : Fin 2) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
          have he := unique _ _ _ hxy.ne hue
          simpa only [he] using hxy
      exact iff_of_true (complete G.val G.property) (complete J.val J.property)
  have hcard : Nat.card {G : SimpleGraph (Fin 2) // G.Connected} ≤ 1 := by
    exact Finite.card_le_one_iff_subsingleton.mpr only_one
  have hc : (Nat.card {G : SimpleGraph (Fin 2) // G.Connected} : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast hcard
  have hr : (2 : ℝ≥0∞) ≤ 2 * volume (OMA.S_oeis_a001187.cayleyPolytope 2) := by
    calc
      2 = (2 : ℝ≥0∞) * 1 := by simp
      _ ≤ _ := by gcongr
  rw [h] at hr
  exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1) (hr.trans hc)