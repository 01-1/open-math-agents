import OMAStatements.S_mo_380394
import Mathlib.Data.Nat.PadicValNat

open OMA.S_mo_380394

-- Residue certificate from @romechenko (#16411).
private def residues : List (ZMod 2048) :=
  [1,1,2,9,170,634,152,393,1162,834,1528,1530,1656,1080,608,1545,
   650,1442,1528,1730,1240,1176,864,122,1656,152,1888,696,864,1888,1024]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem residues_recurrence : ∀ n : Fin 30, residues[n.val+1]! =
    ∑ i : Fin (n.val+1), residues[i.val]!^2 * residues[n.val-i.val]!^2 := by decide

private theorem cast_w (n : ℕ) (hn : n ≤ 30) : (w n : ZMod 2048) = residues[n]! := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [w, residues]
    | succ n =>
      rw [w, Nat.cast_sum, ← Nat.succ_eq_add_one, residues_recurrence (⟨n,by omega⟩ : Fin 30)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ih i.val (by omega) (by omega), ih (n-i.val) (by omega) (by omega)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380394.main) := by
  intro h
  have hmod := congrArg ZMod.val (cast_w 30 (by decide))
  rw [ZMod.val_natCast, show (residues[30]!).val = 1024 by decide] at hmod
  have hval : 8 ≤ multiplicity 2 (w 30) :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (show w 30 ≠ 0 by omega)).mp
      (by norm_num; omega)
  have h30 : (padicValNat 2 (w 30) : ℤ) = 7 := by
    rw [h, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose_eq_descFactorial_div_factorial]
    decide
  rw [Nat.padicValNat_def] at h30
  omega
