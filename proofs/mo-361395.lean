import OMAStatements.S_mo_361395
import Mathlib
open OMA.S_mo_361395

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361395.main) := by
  intro h
  obtain ⟨C,K,h⟩ := h 8 1 (by decide) (by decide)
  let n := K+C+1
  have hb := h (n+n) (by dsimp [n]; omega) (by dsimp [n]; omega) (fun _ => 1) (by intro i; constructor; decide; exact Nat.succ_le_of_lt (by positivity)) (9*n)
  let f (x : Fin n → Fin 8) : {y : Fin (n+n) → Fin 8 // ∑ i, (fun _ : Fin (n+n) => 1) i * ((y i).val + 1) = 9*n} := ⟨Fin.addCases x (fun j => (x j).rev), by
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, 9 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.addCases_left, Fin.addCases_right, one_mul, Fin.val_rev]
        have := (x i).isLt
        omega
      _ = _ := by simp [Nat.mul_comm]⟩
  have hinj : Function.Injective f := by
    intro x y he
    funext i
    simpa [f] using congrArg (fun z => z.val (Fin.castAdd n i)) he
  have hl := Fintype.card_le_of_injective f hinj
  change Fintype.card (Fin n → Fin 8) ≤ count (n+n) 8 (fun _ => 1) (9*n) at hl
  simp only [Fintype.card_fun,Fintype.card_fin] at hl
  have hh := hl.trans hb
  rw [show (8:ℕ) = 2*(2*2) by decide, mul_pow, mul_pow, pow_add 2 n n] at hh
  have hs : C < 2^n := lt_trans (by dsimp [n]; omega : C < n) Nat.lt_two_pow_self
  have hp : 0 < 2^n := by positivity
  exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_right hs (Nat.mul_pos hp hp))
