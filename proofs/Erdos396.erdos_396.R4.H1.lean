import OMAReductions.R_Erdos396_erdos_396_R4
import Mathlib

-- Step Erdos396.erdos_396.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4
-- Credit: @futurum-dev

/-! n + 1 divides the central binomial coefficient C(2n, n) (Catalan numbers are integers), so p^a divides it. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4.H1 := by
  intro p a n hp h
  exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (h.trans (Nat.succ_dvd_centralBinom n))
