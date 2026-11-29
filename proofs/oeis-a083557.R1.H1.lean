import OMAReductions.R_oeis_a083557_R1

-- Step oeis-a083557.R1.H1: every start below 10000 reaches 2, 5 or 167.
-- A fuel-based trial-division greatest prime factor, proved equal to `gpf`, drives a
-- kernel-checked walk of every orbit until it hits a cycle value or drops below its start.

namespace OMA.A083557H1Batch5

open OMA.S_oeis_a083557

def mfa (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f + 1, k => if n < k * k then n else if n % k = 0 then k else mfa n f (k + 2)

theorem mfa_eq (n : ℕ) : ∀ (f k : ℕ), Nat.sqrt n < f + k → mfa n f k = Nat.minFacAux n k := by
  intro f
  induction f with
  | zero =>
    intro k h
    rw [mfa, Nat.minFacAux]
    have : n < k * k := Nat.sqrt_lt.mp (by omega)
    simp [this]
  | succ f ih =>
    intro k h
    rw [mfa, Nat.minFacAux]
    by_cases h1 : n < k * k
    · simp [h1]
    · by_cases h2 : n % k = 0
      · have : k ∣ n := Nat.dvd_of_mod_eq_zero h2
        simp [h1, h2, this]
      · have : ¬ k ∣ n := fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
        simp only [h1, h2, this, if_false]
        exact ih (k + 2) (by omega)

def mf (n : ℕ) : ℕ := if n % 2 = 0 then 2 else mfa n n 3

theorem mf_eq (n : ℕ) : mf n = Nat.minFac n := by
  unfold mf Nat.minFac
  by_cases h : n % 2 = 0
  · have : 2 ∣ n := Nat.dvd_of_mod_eq_zero h
    simp [h, this]
  · have : ¬ 2 ∣ n := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
    simp only [h, this, if_false]
    exact mfa_eq n n 3 (by have := Nat.sqrt_le_self n; omega)

def gp : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n ≤ 1 then 0 else max (mf n) (gp f (n / mf n))

theorem gpf_le_one {n : ℕ} (h : n ≤ 1) : gpf n = 0 := by
  unfold gpf
  interval_cases n <;> simp

theorem gp_eq : ∀ (f n : ℕ), n ≤ f → gp f n = gpf n := by
  intro f
  induction f with
  | zero =>
    intro n h
    rw [gp, gpf_le_one (by omega)]
  | succ f ih =>
    intro n h
    rw [gp]
    by_cases h1 : n ≤ 1
    · rw [if_pos h1, gpf_le_one h1]
    · rw [if_neg h1, mf_eq]
      have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
      have hd : Nat.minFac n ∣ n := Nat.minFac_dvd n
      have hp2 := hp.two_le
      have hq0 : n / Nat.minFac n ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
        omega
      have hlt : n / Nat.minFac n ≤ f := by
        have : n / Nat.minFac n ≤ n / 2 := Nat.div_le_div_left hp2 (by omega)
        have : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
        omega
      rw [ih _ hlt]
      unfold gpf
      conv_rhs => rw [← Nat.mul_div_cancel' hd]
      rw [Nat.primeFactors_mul hp.ne_zero hq0, hp.primeFactors, Finset.singleton_union,
        Finset.sup_insert]
      rfl

def nx (x : ℕ) : ℕ := gp (3 * x + 2) (3 * x + 2)

theorem nx_eq (x : ℕ) : nx x = gpf (3 * x + 2) := gp_eq _ _ le_rfl

theorem orbit_succ' (x n : ℕ) : orbit x (n + 1) = orbit (nx x) n := by
  rw [Nat.add_comm, OMA.R_oeis_a083557_R1.orbit_add, nx_eq]
  rfl

def good (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => x == 2 || x == 5 || x == 167 || (0 < x && x < m) || good m f (nx x)

theorem good_spec (m : ℕ) : ∀ (f x : ℕ), good m f x = true →
    ∃ n, (orbit x n = 2 ∨ orbit x n = 5 ∨ orbit x n = 167) ∨
      (0 < orbit x n ∧ orbit x n < m) := by
  intro f
  induction f with
  | zero => intro x h; simp [good] at h
  | succ f ih =>
    intro x h
    simp only [good, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((h | h) | h) | h) | h
    · exact ⟨0, Or.inl (Or.inl h)⟩
    · exact ⟨0, Or.inl (Or.inr (Or.inl h))⟩
    · exact ⟨0, Or.inl (Or.inr (Or.inr h))⟩
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨n, hn⟩ := ih _ h
      exact ⟨n + 1, by rw [orbit_succ']; exact hn⟩

def rangeGood (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => good lo 30 lo && rangeGood (lo + 1) k

theorem rangeGood_spec : ∀ (k lo : ℕ), rangeGood lo k = true →
    ∀ m, lo ≤ m → m < lo + k → good m 30 m = true := by
  intro k
  induction k with
  | zero => intro lo _ m h1 h2; omega
  | succ k ih =>
    intro lo h m h1 h2
    simp only [rangeGood, Bool.and_eq_true] at h
    by_cases hm : m = lo
    · subst hm; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

theorem chk0 : rangeGood 1 999 = true := by decide +kernel
theorem chk1 : rangeGood 1000 1000 = true := by decide +kernel
theorem chk2 : rangeGood 2000 1000 = true := by decide +kernel
theorem chk3 : rangeGood 3000 1000 = true := by decide +kernel
theorem chk4 : rangeGood 4000 1000 = true := by decide +kernel
theorem chk5 : rangeGood 5000 1000 = true := by decide +kernel
theorem chk6 : rangeGood 6000 1000 = true := by decide +kernel
theorem chk7 : rangeGood 7000 1000 = true := by decide +kernel
theorem chk8 : rangeGood 8000 1000 = true := by decide +kernel
theorem chk9 : rangeGood 9000 1000 = true := by decide +kernel

theorem all_good (m : ℕ) (h0 : 0 < m) (h1 : m < 10000) : good m 30 m = true := by
  by_cases a : m < 1000
  · exact rangeGood_spec _ _ chk0 m (by omega) (by omega)
  by_cases b : m < 2000
  · exact rangeGood_spec _ _ chk1 m (by omega) (by omega)
  by_cases c : m < 3000
  · exact rangeGood_spec _ _ chk2 m (by omega) (by omega)
  by_cases d : m < 4000
  · exact rangeGood_spec _ _ chk3 m (by omega) (by omega)
  by_cases e : m < 5000
  · exact rangeGood_spec _ _ chk4 m (by omega) (by omega)
  by_cases f : m < 6000
  · exact rangeGood_spec _ _ chk5 m (by omega) (by omega)
  by_cases g : m < 7000
  · exact rangeGood_spec _ _ chk6 m (by omega) (by omega)
  by_cases i : m < 8000
  · exact rangeGood_spec _ _ chk7 m (by omega) (by omega)
  by_cases j : m < 9000
  · exact rangeGood_spec _ _ chk8 m (by omega) (by omega)
  · exact rangeGood_spec _ _ chk9 m (by omega) (by omega)

theorem reach : ∀ m : ℕ, 0 < m → m < 10000 →
    ∃ n : ℕ, orbit m n = 2 ∨ orbit m n = 5 ∨ orbit m n = 167 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 h1
    obtain ⟨n, hn⟩ := good_spec m 30 m (all_good m h0 h1)
    rcases hn with hn | ⟨hpos, hlt⟩
    · exact ⟨n, hn⟩
    · obtain ⟨n', hn'⟩ := ih _ hlt hpos (by omega)
      exact ⟨n + n', by rw [OMA.R_oeis_a083557_R1.orbit_add]; exact hn'⟩

end OMA.A083557H1Batch5

theorem OMA.solution : OMA.R_oeis_a083557_R1.H1 := OMA.A083557H1Batch5.reach
