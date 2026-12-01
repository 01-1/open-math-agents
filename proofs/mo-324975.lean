import OMAStatements.S_mo_324975
import Mathlib

open OMA.S_mo_324975

private theorem product_close {α : Type*} (s : Finset α) (f : α → ℂ)
    (b : ℂ) (u : ℝ) (hb : ‖b‖ = 1)
    (hf : ∀ i ∈ s, ‖f i‖ = 1) (hc : ∀ i ∈ s, ‖f i - b‖ ≤ u) :
    ‖(∏ i ∈ s, f i) - b ^ s.card‖ ≤ (s.card : ℝ) * u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hca := hc a (Finset.mem_insert_self a s)
    have hi := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have he : f a * (∏ i ∈ s, f i) - b ^ s.card * b =
      f a * ((∏ i ∈ s, f i) - b ^ s.card) + (f a - b) * b ^ s.card := by ring
    rw [he]
    calc
      _ ≤ ‖f a * ((∏ i ∈ s, f i) - b ^ s.card)‖ + ‖(f a - b) * b ^ s.card‖ := norm_add_le _ _
      _ = ‖(∏ i ∈ s, f i) - b ^ s.card‖ + ‖f a - b‖ := by simp [norm_mul, norm_pow, hb, hfa]
      _ ≤ (↑s.card + 1) * u := by linarith
      _ = ↑(s.card + 1) * u := by push_cast; ring

 theorem OMA.solution : type_of% @OMA.S_mo_324975.main := by
  classical
  intro μ d hd u t ht
  let S := tableaux μ d
  let a : (↥μ.cells → Fin d) → ℂ := fun T => ∏ c : ↥μ.cells, t (T c)
  have ha : ∀ T, ‖a T‖ = 1 := by
    intro T
    simp [a, norm_prod, ht]
  have hu : ‖schur μ d t‖ ≤ (S.card : ℝ) := by
    calc
      ‖schur μ d t‖ = ‖∑ T ∈ S, a T‖ := rfl
      _ ≤ ∑ T ∈ S, ‖a T‖ := norm_sum_le _ _
      _ = (S.card : ℝ) := by simp [ha]
  constructor
  · intro hclose
    let b := t ⟨0, hd⟩
    let z := b ^ μ.cells.card
    have hb : ‖b‖ = 1 := ht _
    have hz : ‖z‖ = 1 := by simp [z, norm_pow, hb]
    have hc : ∀ T, ‖a T - z‖ ≤ (μ.cells.card : ℝ) * u := by
      intro T
      have h := product_close Finset.univ (fun c : ↥μ.cells => t (T c)) b u hb
        (fun c _ => ht _) (fun c _ => le_of_lt (hclose _ _))
      simpa [a, z] using h
    have hdiff : ‖schur μ d t - (S.card : ℂ) * z‖ ≤ (S.card : ℝ) * ((μ.cells.card : ℝ) * u) := by
      calc
        ‖schur μ d t - (S.card : ℂ) * z‖ = ‖∑ T ∈ S, (a T - z)‖ := by
          congr 1
          simp [schur, S, a, Finset.sum_sub_distrib]
        _ ≤ ∑ T ∈ S, ‖a T - z‖ := norm_sum_le _ _
        _ ≤ ∑ _T ∈ S, ((μ.cells.card : ℝ) * u) := Finset.sum_le_sum (fun T _ => hc T)
        _ = (S.card : ℝ) * ((μ.cells.card : ℝ) * u) := by simp
    have hn : ‖(S.card : ℂ) * z‖ = (S.card : ℝ) := by simp [norm_mul, hz]
    have hl : (S.card : ℝ) * (1 - (μ.cells.card : ℝ) * u) ≤ ‖schur μ d t‖ := by
      have h := norm_sub_norm_le ((S.card : ℂ) * z) (schur μ d t)
      rw [hn, norm_sub_rev] at h
      nlinarith
    constructor
    · change (S.card : ℝ) * max 0 (1 - (μ.cells.card : ℝ) * u) ≤ _
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg S.card), mul_zero]
      exact max_le (norm_nonneg _) hl
    · exact hu
  · intro _
    exact ⟨norm_nonneg _, hu⟩
