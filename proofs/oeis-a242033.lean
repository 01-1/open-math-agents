import OMAStatements.S_oeis_a242033

-- Problem: A242033 contains every odd prime (Robert Israel's construction via Dirichlet's theorem).
-- Credit: @bnb9001

namespace OMA_A242033_Proof

open OMA.S_oeis_a242033

theorem exists_term {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ m, IsTerm m ∧ Nat.minFac (m - 1) = p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set M := (p - 1).factorial with hMdef
  haveI : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
    have := (Nat.Prime.dvd_factorial hp).1 h; omega
  obtain ⟨q, hqp, hq, hqu⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (ZMod.unitOfCoprime p hcop)⁻¹.isUnit p
  have hmodM : p * q ≡ 1 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hqu, ← ZMod.coe_unitOfCoprime p hcop, Units.mul_inv]
  have hpq : Odd (p * q) := (hp.odd_of_ne_two hp2).mul (hq.odd_of_ne_two (by omega))
  have := Nat.mul_le_mul hp3 hqp
  have hmin1 : Nat.minFac (p * q) = p :=
    (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)).antisymm <| (Nat.le_minFac.2 fun r hr hd =>
      (hr.dvd_mul.1 hd).elim (fun h => ((Nat.prime_dvd_prime_iff_eq hr hp).1 h).ge)
        fun h => ((Nat.prime_dvd_prime_iff_eq hr hq).1 h).symm ▸ hqp.le).resolve_left (by omega)
  have hmin2 : p + 1 ≤ Nat.minFac (p * q - 2) := (Nat.le_minFac.2 fun r hr hd => by
    by_contra! h
    rcases (show r < p ∨ r = p by omega) with h | rfl
    · have := Nat.dvd_sub ((Nat.modEq_iff_dvd' (by omega)).1
        (hmodM.of_dvd (Nat.dvd_factorial hr.pos (by omega))).symm) hd
      rw [show p * q - 1 - (p * q - 2) = 1 by omega] at this
      exact hr.not_dvd_one this
    · have := Nat.dvd_sub (dvd_mul_right r q) hd
      rw [show r * q - (r * q - 2) = 2 by omega] at this
      have := Nat.le_of_dvd two_pos this
      omega).resolve_left (by omega)
  refine ⟨p * q + 1, ⟨hpq.add_one, by omega, ?_⟩, by simp [hmin1]⟩
  simpa [hmin1] using hmin2

end OMA_A242033_Proof

open OMA.S_oeis_a242033 OMA_A242033_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a242033.main := by
  intro p hp hp2
  classical
  obtain ⟨m, hm, hmp⟩ := exists_term hp hp2
  refine ⟨Nat.count IsTerm m + 1, by omega, ?_⟩
  unfold a seq
  rw [Nat.add_sub_cancel, Nat.nth_count hm, hmp]
