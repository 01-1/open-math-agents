import OMAStatements.S_mo_501696
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501696.main) := by
  intro h
  have aux (R : Type) [CommRing R] [Nontrivial R] (f : (ℕ → R) → R)
      (hf : ∀ x y, f (x + y) = f x + f y)
      (hs : ∀ (r : R) x, f (fun k => r * x k) = r * f x) :
      ∃ (s : Finset ℕ) (a : ℕ → R), ∀ x, f x = ∑ k ∈ s, a k * x k := by
    let d : (ℕ → R) →ₗ[R] R := { toFun := f, map_add' := hf, map_smul' := hs }
    exact h R d
  let R := ℕ → ℤ
  obtain ⟨s, a, ha⟩ := aux R (fun x i => x i i) (fun _ _ => rfl) (fun _ _ => rfl)
  let j := s.sup id + 1
  have hj : j ∉ s := by
    intro hm
    have hh : id j ≤ s.sup id := Finset.le_sup hm
    change s.sup id + 1 ≤ s.sup id at hh
    omega
  let x : ℕ → R := fun k => if k = j then 1 else 0
  have hz : ∑ k ∈ s, a k * x k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hn : k ≠ j := fun e => hj (e ▸ hk)
    simp [x, hn]
  have eq := congrFun ((ha x).trans hz) j
  change (if j = j then (1 : R) else 0) j = (0 : ℤ) at eq
  rw [if_pos rfl] at eq
  exact (one_ne_zero : (1 : ℤ) ≠ 0) eq
