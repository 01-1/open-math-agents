import OMAStatements.S_mo_227342
import Mathlib
open MvPolynomial OMA.S_mo_227342
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private noncomputable def F : MvPolynomial (Fin 1) ℤ := (X 0 - 1)^2 * (X 0 + 1)
private theorem many (k : ℕ) (hk : 0 < k) : 3^k ≤ count 1 3 (k+k) F := by
  classical
  let q := 3^k
  have hq : 1 < q := one_lt_pow₀ (by decide) (by omega)
  have hmod : 3^(k+k) = q*q := pow_add ..
  let a (j : Fin q) := 1+q*j.val
  have small (j : Fin q) : a j < 3^(k+k) := by
    rw [hmod]; have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt j.isLt); dsimp [a]; nlinarith
  have unit (j : Fin q) : IsUnit (a j : ZMod (3^(k+k))) := by
    apply (ZMod.isUnit_iff_coprime ..).2
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hd : 3 ∣ 3^l * 3 * j.val := ⟨3^l * j.val, by ring⟩
    simpa only [a,q,pow_succ, ← Nat.dvd_add_iff_left hd] using (by decide : ¬ 3 ∣ 1)
  let T := {x : Fin 1 → (ZMod (3^(k+k)))ˣ // eval₂ (Int.castRingHom _) (fun i => (x i : ZMod (3^(k+k)))) F = 0}
  let g (j : Fin q) : T := ⟨fun _ => (unit j).unit, by
    have hz : (q : ZMod (3^(k+k))) * q = 0 := by rw [← Nat.cast_mul, ← hmod]; exact (ZMod.natCast_eq_zero_iff ..).2 dvd_rfl
    simp [F, IsUnit.unit_spec, a, add_sub_cancel_left]
    linear_combination ((j.val : ZMod (3^(k+k)))^2 * (1 + q * (j.val : ZMod (3^(k+k))) + 1)) * hz⟩
  have inj : Function.Injective g := by
    intro i j h
    have e := congrArg (fun z : T => ((z.val 0 : ZMod (3^(k+k))).val)) h
    simp only [g, IsUnit.unit_spec, ZMod.val_natCast_of_lt (small _)] at e
    apply Fin.ext; dsimp [a] at e; nlinarith
  simpa [count,Nat.card_eq_fintype_card,T,q] using Fintype.card_le_of_injective g inj
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227342.main) := by
  intro h
  obtain ⟨μ, _, ht⟩ := h 1 3 (by decide) F ⟨fun _ => -1, by simp [F], 0, by norm_num [F,pderiv_mul,pderiv_pow]⟩
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  obtain ⟨k,hk⟩ := exists_nat_gt (max B 1)
  have kpos : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith [le_max_right B 1])
  have hb := hB (Set.mem_range_self (k+k))
  have hc := many k kpos
  have hd : 0 < Nat.totient (3^(k+k)) := Nat.totient_pos.mpr (by positivity)
  have hd' := Nat.totient_le (3^(k+k))
  change ratio 1 3 F (k+k) ≤ B at hb
  rw [ratio,pow_one, div_le_iff₀ (by exact_mod_cast hd)] at hb
  push_cast at hb
  have hb0 : 0 ≤ B := by
    by_contra! hn
    have hh := mul_neg_of_neg_of_pos hn (show (0:ℝ) < Nat.totient (3^(k+k)) by exact_mod_cast hd)
    have hp : (0:ℝ) ≤ 3^(k+k) * count 1 3 (k+k) F := by positivity
    exact (not_lt_of_ge (hp.trans hb)) hh
  have hx : B * (Nat.totient (3^(k+k)):ℝ) ≤ B * (3:ℝ)^(k+k) := by apply mul_le_mul_of_nonneg_left _ hb0; exact_mod_cast hd'
  have hbig : B < (count 1 3 (k+k) F : ℝ) := by
    have hp : k < 3^k := lt_of_lt_of_le (show k < 2^k from Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left ..) hk) (by exact_mod_cast (le_trans hp.le hc))
  exact (not_lt_of_ge (le_trans hb hx)) (by simpa [mul_comm] using mul_lt_mul_of_pos_right hbig (show (0:ℝ)<3^(k+k) by positivity))
