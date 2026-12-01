import OMAStatements.S_mo_481790
import Mathlib

open OMA.S_mo_481790

private def ev (n : ℕ) : Finset (V n) := Finset.univ.filter (fun i => i.val % 2 = 0)
private theorem flag {n} (i : V n) : ind (ev n) i = if i.val % 2 = 0 then 1 else 0 := by simp [ind, ev]
private theorem alternates {n} (t : ℕ) (i : V n) : walk (ind (ev n)) t i = if (i.val+t)%2=0 then 1 else 0 := by
  induction t generalizing i with
  | zero => simp [walk, flag]
  | succ t ih =>
    rw [walk, ih, ih]
    have hl : ((left i).val + t)%2 = (i.val + (t+1))%2 := by dsimp [left]; split <;> omega
    have hr : ((right i).val + t)%2 = (i.val + (t+1))%2 := by dsimp [right]; split <;> omega
    rw [hl, hr]; split <;> norm_num

private theorem halfMass (n : ℕ) : stat n (ind (ev n)) = 1/2 := by
  have pair (j : Fin (n+1)) : ind (ev n) j.castSucc + ind (ev n) j.succ = 1 := by
    simp only [flag, Fin.val_castSucc, Fin.val_succ]; split <;> split <;> first | solve | norm_num | omega
  simp only [stat, pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481790.main) := by
  rintro ⟨_, c, C, hc, hC, h⟩
  obtain ⟨N, hN⟩ := h (1/4) (by norm_num) (by norm_num)
  obtain ⟨t, ht, _⟩ := hN N le_rfl
  let μ : V N → ℝ := fun i => if i = 0 then 1 else 0
  have hm : law μ := by
    constructor
    · intro i; dsimp [μ]; split <;> norm_num
    · simp [μ]
  have hb := ht.1 μ hm (ev N)
  have he : expect μ t (ind (ev N)) = walk (ind (ev N)) t 0 := by simp [expect, μ, ite_mul]
  rw [he, halfMass, alternates] at hb
  split at hb <;> norm_num at hb
