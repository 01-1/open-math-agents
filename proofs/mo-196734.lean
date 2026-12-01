import OMAStatements.S_mo_196734
import Mathlib

open OMA.S_mo_196734

private abbrev Sets (m : ℕ) := {s : Finset (Fin m) // ∀ x : Fin m, x.val = 0 → x ∈ s}

private def armEquiv (m : ℕ) : Arms m ≃ Sets m where
  toFun a := ⟨a.left.toFinset, by simpa using a.canonical⟩
  invFun s := {
    left := s.val.sort (· ≤ ·)
    right := s.valᶜ.sort (· ≤ ·)
    incL := Finset.sortedLT_sort _
    incR := Finset.sortedLT_sort _
    partition := by simp
    canonical := by simpa using s.property }
  left_inv a := by
    have hL : a.left.toFinset.sort (· ≤ ·) = a.left := (Finset.sortedLT_sort _).eq_of_mem_iff a.incL (by simp)
    have hR : a.left.toFinsetᶜ.sort (· ≤ ·) = a.right := (Finset.sortedLT_sort _).eq_of_mem_iff a.incR (by intro x; simp [a.partition])
    cases a
    simp_all
  right_inv s := by apply Subtype.ext; simp

private def bits (k : ℕ) : Sets (k+1) ≃ (Fin k → Bool) where
  toFun s i := decide (i.succ ∈ s.val)
  invFun f := ⟨insert 0 ((Finset.univ.filter (fun i : Fin k => f i = true)).image Fin.succ), by
    intro x hx
    have : x = 0 := Fin.ext hx
    simp [this]⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp [s.property 0 rfl]
    · simp
  right_inv f := by
    funext i
    simp

theorem OMA.solution : type_of% @OMA.S_mo_196734.main := by
  intro m
  rw [Nat.card_prod, Nat.card_congr (armEquiv m)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  cases m with
  | zero => decide
  | succ k =>
    have h := Nat.card_congr (bits k)
    simp at h
    simp [h]
