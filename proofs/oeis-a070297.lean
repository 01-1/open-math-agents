import OMAStatements.S_oeis_a070297
import Mathlib

open OMA.S_oeis_a070297 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a070297.main := by
  suffices ∀ m, unrelated m ≠ 2 ∧ unrelated m ≠ 13 from ⟨fun m => (this m).1, fun m => (this m).2⟩
  intro m
  rcases lt_or_ge m 2 with h | h
  · interval_cases m <;> decide
  by_cases hm : m.Prime
  · have : unrelated m = 0 := by
      simp only [unrelated, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_Ico]
      exact fun k hk h => h.1 (Nat.coprime_of_lt_prime (by omega) hk.2 hm).symm
    omega
  obtain ⟨p, hpd⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
  have hp : p.Prime := hpd ▸ Nat.minFac_prime (by omega)
  obtain ⟨M, hM⟩ := hpd ▸ Nat.minFac_dvd m
  have hq : p ≤ M.minFac := hpd ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime (by rintro rfl; rw [mul_one] at hM; exact hm (hM ▸ hp))).two_le
    (hM ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd M) _)
  have : (Finset.Ioo (M/2) M).card ≤ unrelated m := by
    refine Finset.card_le_card_of_injOn (· * p) (fun j hj => ?_) fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp.pos h
    simp only [Finset.coe_Ioo, Set.mem_Ioo, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hj ⊢
    refine ⟨⟨Nat.mul_pos (by omega) hp.pos, by rw [hM, mul_comm]; exact Nat.mul_lt_mul_of_pos_left hj.2 hp.pos⟩, fun h => hp.one_lt.ne' (Nat.dvd_one.mp
      (h ▸ Nat.dvd_gcd (dvd_mul_left p j) (hM ▸ dvd_mul_right p M))), fun h => ?_⟩
    have := Nat.eq_of_dvd_of_lt_two_mul (a := M) (b := j) (by omega) ((mul_dvd_mul_iff_right hp.ne_zero).1 (by rwa [hM, mul_comm p] at h)) (by omega)
    omega
  rcases lt_or_ge (unrelated m) 14 with hU | hU
  · simp only [Nat.card_Ioo] at this
    have : M ≤ 28 := by omega
    have := hp.two_le
    subst hM
    interval_cases M <;> norm_num at hq <;> interval_cases p <;> first | (norm_num at hp; done) | decide
  · omega
