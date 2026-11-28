import OMAStatements.S_oeis_a182381
import Mathlib

namespace OMA.A182381

open OMA.S_oeis_a182381

theorem key (C p g : ℕ) (hp : p.Prime) (hC : IsCarmichael C) (hpC : p ∣ C) (hg : Nat.Coprime g p) :
    ((g : ZMod p)) ^ (C - 1) = 1 := by
  obtain ⟨h1, -, hF⟩ := hC
  have hC0 : C ≠ 0 := by omega
  have ha : C.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hC0 hpC).ne'
  have hco : Nat.Coprime (p ^ C.factorization p) (C / p ^ C.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hC0)
  have hmul : p ^ C.factorization p * (C / p ^ C.factorization p) = C :=
    Nat.ordProj_mul_ordCompl_eq_self C p
  obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco g 1
  have hbp : b ≡ g [MOD p] := hb1.of_dvd (dvd_pow_self p ha)
  have hbC : Nat.Coprime b C := by
    rw [← hmul]
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      have := hbp.gcd_eq
      unfold Nat.Coprime
      rw [this]; exact hg
    · have := hb2.gcd_eq
      unfold Nat.Coprime
      rw [this]; exact Nat.gcd_one_left _
  have h2 : b ^ (C - 1) ≡ 1 [MOD p] := (hF b hbC).of_dvd hpC
  have h3 := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h2
  have h4 := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hbp
  push_cast at h3
  rw [← h4]; exact h3

theorem order_from_table {G : Type*} [Monoid G] (g : G) {k : ℕ}
    (hk : 0 < k) (h : g ^ k = 1) (table : ∀ j : Fin k, g ^ (j : ℕ) = 1 → (j : ℕ) = 0) :
    orderOf g = k := by
  refine (orderOf_eq_iff hk).2 ⟨h, ?_⟩
  intro j hj hp he
  exact hp.ne' (table ⟨j, hj⟩ he)

end OMA.A182381

open OMA.A182381 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182381.main := by
  intro C hC h17 h29
  have := hC.1
  have k17 := orderOf_dvd_of_pow_eq_one (key C 17 3 (by decide) hC h17 (by decide))
  have k29 := orderOf_dvd_of_pow_eq_one (key C 29 2 (by decide) hC h29 (by decide))
  have e17 : orderOf (3 : ZMod 17) = 16 :=
    order_from_table _ (by decide) (by decide) (by decide +kernel)
  have e29 : orderOf (2 : ZMod 29) = 28 :=
    order_from_table _ (by decide) (by decide) (by decide +kernel)
  change orderOf (3 : ZMod 17) ∣ C-1 at k17
  change orderOf (2 : ZMod 29) ∣ C-1 at k29
  rw [e17] at k17
  rw [e29] at k29
  exact ⟨C / 952, by omega⟩
