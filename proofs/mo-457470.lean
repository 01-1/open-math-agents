import OMAStatements.S_mo_457470
import Mathlib

open OMA.S_mo_457470

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _ hN
  unfold closest
  let s := Finset.range (Nat.log q N + 1)
  let f := fun b : ℕ => p ^ Nat.log p (N / q ^ b) * q ^ b
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_sup s hs f
  refine ⟨⟨Nat.log p (N / q ^ b), b, he⟩, Finset.sup_le ?_, ?_⟩
  · intro j hj
    have hj' : j ≤ Nat.log q N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hpow := (Nat.le_log_iff_pow_le hq.one_lt hN.ne').mp hj'
    have hpos := pow_pos hq.pos j
    exact (Nat.le_div_iff_mul_le hpos).mp (Nat.pow_log_le_self p (Nat.div_pos hpow hpos).ne')
  · intro i j hij
    have hpos := pow_pos hq.pos j
    have hdiv := (Nat.le_div_iff_mul_le hpos).mpr hij
    have hj' := Nat.le_log_of_pow_le hq.one_lt ((Nat.le_mul_of_pos_left (q ^ j) (pow_pos hp.pos i)).trans hij)
    have hle : p ^ i ≤ p ^ Nat.log p (N / q ^ j) := Nat.pow_le_pow_right hp.pos (Nat.le_log_of_pow_le hp.one_lt hdiv)
    exact (Nat.mul_le_mul_right (q ^ j) hle).trans (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')))
