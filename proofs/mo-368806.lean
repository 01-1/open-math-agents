import OMAStatements.S_mo_368806
import Mathlib

namespace OMA.S_mo_368806
variable {A : Type*} [Fintype A] [DecidableEq A]

private def wins (s : List A) (rs : List (List A)) (w : List A) : Prop :=
  s <:+: w ∨ ∃ r ∈ rs, r <+: w

private theorem mem_adv (a : A) (rs : List (List A)) (t : List A) : t ∈ advance a rs ↔ a :: t ∈ rs := by
  simp only [advance, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | nil => simp at h
    | cons b u => split at h <;> simp_all
  · intro h
    exact ⟨a :: t, h, by simp⟩

private theorem step (s : List A) (rs : List (List A)) (a : A) (w : List A) (h : [] ∉ s :: rs) :
    wins s rs (a :: w) ↔ wins s (advance a (s :: rs)) w := by
  simp only [wins, List.infix_cons_iff, mem_adv, List.mem_cons]
  constructor
  · intro H
    have aux (r : List A) (hm : r ∈ s :: rs) (hp : r <+: a :: w) : ∃ t, (a :: t = s ∨ a :: t ∈ rs) ∧ t <+: w := by
      cases r with
      | nil => exact (h hm).elim
      | cons b t =>
        obtain ⟨u, hu⟩ := hp
        simp only [List.cons_append, List.cons.injEq] at hu
        obtain ⟨rfl, hu⟩ := hu
        exact ⟨t, by simpa using hm, u, hu⟩
    rcases H with (hp | hi) | ⟨r, hr, hp⟩
    · exact Or.inr (aux s (by simp) hp)
    · exact Or.inl hi
    · exact Or.inr (aux r (by simp [hr]) hp)
  · rintro (hi | ⟨t, ht, u, hu⟩)
    · exact Or.inl (Or.inr hi)
    · have hp : a :: t <+: a :: w := ⟨u, by simp [hu]⟩
      rcases ht with rfl | ht
      · exact Or.inl (Or.inl hp)
      · exact Or.inr ⟨_, ht, hp⟩

private theorem splitSum (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    ∑ w, f w = ∑ a, ∑ v, f (Fin.cons a v) := by
  let g := fun p : A × (Fin n → A) => f (Fin.cons p.1 p.2)
  trans ∑ p, g p
  · exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) g f (fun _ => rfl)).symm
  · exact Fintype.sum_prod_type g

private theorem calcHit (D : A → ℝ) (h1 : ∑ a, D a = 1) (s : List A) (n : ℕ) (rs : List (List A)) :
    (∑ w : Fin n → A, @ite ℝ (wins s rs (List.ofFn w)) (Classical.propDecidable _) (∏ i, D (w i)) 0) = hit D s n rs := by
  classical
  induction n generalizing rs with
  | zero => simp [wins, hit, List.IsPrefix, List.IsInfix]
  | succ n ih =>
    rw [splitSum, hit]
    split
    next h =>
      have hw (w : List A) : wins s rs w := by
        rcases List.mem_cons.mp h with he | hm
        · subst s; exact Or.inl ⟨[], w, rfl⟩
        · exact Or.inr ⟨[], hm, w, rfl⟩
      simp only [hw, if_true, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have mass (m : ℕ) : (∑ w : Fin m → A, ∏ i, D (w i)) = 1 := by
        induction m with
        | zero => simp
        | succ m im => rw [splitSum]; simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, im, mul_one, h1]
      simp [← Finset.mul_sum, mass, h1]
    next h =>
      apply Finset.sum_congr rfl
      intro a _
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ, step s rs a _ h]
      split <;> simp_all

end OMA.S_mo_368806

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := by
  classical
  intro A _ _ D _ h1 s n
  simpa [S_mo_368806.wins] using S_mo_368806.calcHit D h1 s n []
