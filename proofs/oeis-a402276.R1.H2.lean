import OMAReductions.R_oeis_a402276_R1

/-- The next indexed prime is at most any larger prime, using the counting
argument from the Andrica R1 reduction. -/
lemma nextPrime_le_of_prime (i q : ℕ) (hq : q.Prime) (hlt : Nat.nth Nat.Prime i < q) :
    Nat.nth Nat.Prime (i + 1) ≤ q := by
  have hinf := Nat.infinite_setOfPred_prime
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime i + 1) = i + 1 := by
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (Nat.prime_nth_prime i)]
  have hle : i + 1 ≤ Nat.count Nat.Prime q := hc ▸ Nat.count_monotone _ hlt
  calc
    Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
      Nat.nth_monotone hinf hle
    _ = q := Nat.nth_count hq

theorem OMA.solution : OMA.R_oeis_a402276_R1.H2 := by
  intro k d p hp hchain
  let i := Nat.count Nat.Prime (p 0)
  have hfirst : Nat.nth Nat.Prime i = p 0 := Nat.nth_count (hp 0 (Nat.zero_le _))
  have hbound (j : ℕ) (hj : j ≤ k) : Nat.nth Nat.Prime (i + j) ≤ p j := by
    induction j with
    | zero => simpa [hfirst]
    | succ j ih =>
        have hj' : j < k := by omega
        exact nextPrime_le_of_prime (i + j) (p (j + 1)) (hp (j + 1) hj)
          ((ih (Nat.le_of_lt hj')).trans_lt (hchain j hj').1)
  refine ⟨i, hfirst, ?_⟩
  intro j hj
  let q := Nat.nth Nat.Prime (i + j)
  have hex : ∃ s : ℕ, q < p s :=
    ⟨j + 1, (hbound j (Nat.le_of_lt hj)).trans_lt (hchain j hj).1⟩
  let s := Nat.find hex
  have hs : q < p s := Nat.find_spec hex
  have hsj : s ≤ j + 1 := Nat.find_min' hex ((hbound j (Nat.le_of_lt hj)).trans_lt (hchain j hj).1)
  have hspos : 0 < s := by
    have hq : p 0 ≤ q := hfirst ▸ Nat.nth_monotone Nat.infinite_setOfPred_prime
      (Nat.le_add_right i j)
    by_contra h
    have heq : s = 0 := by omega
    exact (not_lt_of_ge hq) (heq ▸ hs)
  have hprev : p (s - 1) ≤ q :=
    Nat.le_of_not_gt (Nat.find_min hex (show s - 1 < s by omega))
  have hsk : s - 1 < k := by omega
  have heq : s - 1 + 1 = s := by omega
  have hgap := (hchain (s - 1) hsk).2
  rw [heq] at hgap
  exact (nextPrime_le_of_prime (i + j) _ (hp s (by omega)) hs).trans
    (hgap.trans (Nat.add_le_add_right hprev d))
