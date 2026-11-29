import OMAStatements.S_oeis_a338800

open OMA.S_oeis_a338800

private theorem same_pair_of_equal_sum (lps : LanderParkinSelfridge) {n : ℕ} (hn : 5 ≤ n)
    (x y u v : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hu : 0 < u) (huv : u ≤ v)
    (hsum : x ^ n + y ^ n = u ^ n + v ^ n) : x = u ∧ y = v := by
  have powerInjective := Nat.pow_left_injective (show n ≠ 0 by omega)
  -- When a base occurs on both sides, cancel its power.
  by_cases hxu : x = u
  · subst u
    exact ⟨rfl, powerInjective (Nat.add_left_cancel hsum)⟩
  by_cases hxv : x = v
  · subst v
    rw [Nat.add_comm (u ^ n) (x ^ n)] at hsum
    have hyu : y = u := powerInjective (Nat.add_left_cancel hsum)
    omega
  by_cases hyu : y = u
  · subst u
    rw [Nat.add_comm (y ^ n) (v ^ n)] at hsum
    have hxv' : x = v := powerInjective (Nat.add_right_cancel hsum)
    omega
  by_cases hyv : y = v
  · subst v
    exact ⟨powerInjective (Nat.add_right_cancel hsum), rfl⟩
  -- A collision with disjoint bases would give just four terms in total.
  have hy := hx.trans_le hxy
  have hv := hu.trans_le huv
  have hxys : ∀ z ∈ [x, y], 0 < z := by simp [hx, hy]
  have huvs : ∀ z ∈ [u, v], 0 < z := by simp [hu, hv]
  have hdisjoint : ∀ z ∈ [x, y], z ∉ [u, v] := by
    simp [hxu, hxv, hyu, hyv]
  have hfour : n ≤ 4 :=
    lps n [x, y] [u, v] (by omega) (by simp) (by simp) hxys huvs hdisjoint
      (by simpa using hsum)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a338800.main := by
  intro lps n hn
  have uniquePair := same_pair_of_equal_sum lps hn
  refine ⟨uniquePair, ?_⟩
  rintro ⟨t, _, ht⟩
  obtain ⟨p, q, r, s, hp, _, hr, _, hpq, hrs, hne, hfirst, hsecond⟩ := ht.1
  obtain ⟨hpr, hqs⟩ :=
    uniquePair p q r s hp.pos hpq.le hr.pos hrs.le (hfirst.trans hsecond.symm)
  exact hne (Prod.ext hpr hqs)
