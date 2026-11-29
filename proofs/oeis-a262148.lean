import OMAStatements.S_oeis_a262148

namespace OMA.S_oeis_a262148

private theorem phase_shift (n k : ℕ) : phase (n + 6 * k) = phase n := by
  apply Fin.ext
  change (n + 6 * k) % 6 = n % 6
  omega

private theorem terms_shift (n k : ℕ) : terms (n + 6 * k) = block (n / 6 + k) (phase n) := by
  unfold terms
  rw [phase_shift, show (n + 6 * k) / 6 = n / 6 + k by omega]

private theorem power_shift (n c : ℕ) : (7 : ℤ)^(2 * (n + 1) + c) = 49 * 7^(2 * n + c) := by
  rw [show 2 * (n + 1) + c = 2 * n + c + 2 by omega, pow_add]
  ring

private theorem block_recurrence (k : ℕ) (p : Fin 6) :
    block (k + 1) p = 49 * block k p := by
  unfold block
  rw [power_shift]
  ring

end OMA.S_oeis_a262148

open OMA.S_oeis_a262148

theorem OMA.solution : type_of% @OMA.S_oeis_a262148.main := by
  intro n
  rw [terms_shift n 1]
  exact block_recurrence (n / 6) (phase n)
