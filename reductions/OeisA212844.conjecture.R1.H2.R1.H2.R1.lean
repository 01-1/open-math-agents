import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1
import Mathlib

namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R1

private theorem modularWitness (n k : ℕ) (hn : 0 < n) (hk : k < n)
    (hc : (2 : ZMod n) ^ (n+2) = (k : ZMod n)) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = k := by
  refine ⟨n, hn, ?_⟩
  apply Nat.mod_eq_of_modEq _ hk
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc

/-- Every odd part between 39 and 127 has a witness at exponent three. -/
theorem exponent_three {h : ℕ} (ho : Odd h) (hlo : 39 ≤ h) (hhi : h < 128) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 8*h := by
  obtain ⟨j, rfl⟩ := ho
  have hjlo : 19 ≤ j := by omega
  have hjhi : j ≤ 63 := by omega
  interval_cases j
  · exact modularWitness 712 312 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 414 328 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 406 344 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 664 360 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 930 376 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 495 392 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1484 408 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 714 424 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 584 440 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 568 456 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 612 472 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 536 488 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1000 504 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 602 520 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 890 536 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 14668 552 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 805 568 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 676 584 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 3268 600 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 738 616 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 854 632 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 6862 648 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1320 664 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 26727 680 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 850 696 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 7592 712 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 41425 728 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 13124 744 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 966 760 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 830 776 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1708 792 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1452 808 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1640 824 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1702 840 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 4110 856 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 3255 872 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 693482 888 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1720 904 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 7748 920 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 39833 936 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 5917 952 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 2085 968 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1580 984 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 1032 1000 (by decide) (by decide) (by reduce_mod_char)
  · exact modularWitness 2530 1016 (by decide) (by decide) (by reduce_mod_char)

open OMA.R_OeisA212844_conjecture_R1_H2_R1

/-- A sufficiently large divisor of the difference supplies a witness whenever
its binary exponent period divides the index correction. -/
theorem composite_witness {h v m : ℕ} (ho : Odd m) (hm : h < m)
    (hs : h < 2^(2^v+2-v)) (hd : m ∣ 2^(2^v+2-v)-h)
    (hc : 2^(2^v*(m-1)) ≡ 1 [MOD m]) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h := by
  have hv := v.lt_two_pow_self
  have hb : 0 < (2:ℕ)^v := by positivity
  have hmult : 2^v*(m-1) + 2^v = 2^v*m := by
    calc
      _ = 2^v*((m-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hex : 2^v*m+2 = (2^v+2)+2^v*(m-1) := by omega
  have ht : 2^v+2 = v+(2^v+2-v) := by omega
  have hres : 2^(2^v+2-v) ≡ h [MOD m] :=
    ((Nat.modEq_iff_dvd' hs.le).mpr hd).symm
  have hmres : 2^(2^v*m+2) ≡ 2^v*h [MOD m] := by
    calc
      2^(2^v*m+2) ≡ 2^(2^v+2) [MOD m] := by
        rw [hex, pow_add]
        simpa only [mul_one] using hc.mul_left (2^(2^v+2))
      _ ≡ 2^v*h [MOD m] := by nth_rw 1 [ht]; rw [pow_add]; exact hres.mul_left _
  have hmod : 2^(2^v*m+2) ≡ 2^v*h [MOD 2^v] := by
    apply (Nat.modEq_zero_iff_dvd.mpr ?_).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
    exact pow_dvd_pow 2 (by omega)
  refine ⟨2^v*m, Nat.mul_pos hb (by omega), ?_⟩
  apply Nat.mod_eq_of_modEq _ (Nat.mul_lt_mul_of_pos_left hm hb)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (ho.coprime_two_left.pow_left v)).mp ⟨hmod, hmres⟩

/-- In the upper half of the range the difference is at most the odd
part, so none of its divisors can give an index by the divisor construction. -/
def H1 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 4 ≤ v → 300 < 2^v*h →
    h < 2^(2^v+2-v) → 2^(2^v+2-v) ≤ 2*h →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

/-- The lower half can exclude every difference divisor giving an index by
the binary period test, including composite divisors. -/
def H2 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 4 ≤ v → 300 < 2^v*h →
    2*h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    (∀ m : ℕ, Odd m → h < m → m ∣ 2^(2^v+2-v)-h → ¬ 2^(2^v*(m-1)) ≡ 1 [MOD m]) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1_H2_R1.H2 := by
  intro upper lower h v ho hlo hv htarget hsmall hprime
  by_cases hv4 : 4 ≤ v
  · by_cases hu : 2^(2^v+2-v) ≤ 2*h
    · exact upper h v ho hlo hv4 htarget hsmall hu hprime
    · by_cases hc : ∃ m : ℕ, Odd m ∧ h < m ∧ m ∣ 2^(2^v+2-v)-h ∧
          2^(2^v*(m-1)) ≡ 1 [MOD m]
      · obtain ⟨m, hmOdd, hmGreater, hmDiv, hmCycle⟩ := hc
        exact composite_witness hmOdd hmGreater hsmall hmDiv hmCycle
      · exact lower h v ho hlo hv4 htarget (by omega) hprime
          (fun m hmOdd hmGreater hmDiv hmCycle => hc ⟨m, hmOdd, hmGreater, hmDiv, hmCycle⟩)
  · interval_cases v
    · norm_num at hlo hsmall
      omega
    · norm_num at htarget hsmall
      omega
    · norm_num at htarget hsmall ⊢
      obtain ⟨j, hj⟩ := ho
      exact exponent_three ⟨j, hj⟩ (by omega) hsmall

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R1
