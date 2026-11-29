import OMAStatements.S_oeis_a164012

-- Problem: A164012: Zero together with row 12 of the array in A163280.
-- Upstream: formal-conjectures statements/oeis-a164012.lean:0 (declaration OMA.S_oeis_a164012.main)
-- Credit: @marcelopierry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_oeis_a164012

open OMA.S_oeis_a164012

lemma of_lowerDiv (j : ℕ) (hj : 0 < j) : lowerDiv j ∣ j ∧ lowerDiv j * lowerDiv j ≤ j := by
  obtain ⟨d, hd, h⟩ := Finset.exists_mem_eq_sup ((Nat.divisors j).filter fun d => d * d ≤ j)
    ⟨1, by simp; omega⟩ id
  simp_all [lowerDiv]

lemma lowerDiv_eq (k r : ℕ) (hk : 0 < k)
    (H : ∀ s, 1 ≤ s → 2 * k * s + s * s ≤ k * r → s * (r - s) < k + s) :
    lowerDiv (k * (k + r)) = k := by
  unfold lowerDiv
  apply le_antisymm
  · refine Finset.sup_le fun d hd => ?_
    simp at hd ⊢
    by_contra! hlt
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by nlinarith : s ≤ r)
    have := H s (by omega) (by nlinarith)
    have := Nat.le_of_dvd (Nat.mul_pos (by omega) (by nlinarith [hd.2])) ((Nat.dvd_add_right hd.1.1).1 (⟨k + t, by ring⟩ : k + s ∣ k * (k + (s + t)) + s * t))
    simp at *
    omega
  · exact Finset.le_sup (f := id) (by simp [hk.ne']; nlinarith)

lemma count_eq (k R : ℕ) (hk : 0 < k)
    (H : ∀ r < R + 1, ∀ s, 1 ≤ s → 2 * k * s + s * s ≤ k * r → s * (r - s) < k + s) :
    Nat.count (fun j => lowerDiv j = k) (k * (k + R)) = R := by
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range (k * (k + R))).filter (fun j => lowerDiv j = k) =
      (Finset.range R).image (fun r => k * (k + r)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hl⟩
      obtain ⟨hd, hkk⟩ := hl ▸ of_lowerDiv j (Nat.pos_of_ne_zero (by rintro rfl; simp [lowerDiv] at hl; omega))
      obtain ⟨m, rfl⟩ := hd
      have hm1 : k ≤ m := Nat.le_of_mul_le_mul_left hkk hk
      have hm2 : m < k + R := Nat.lt_of_mul_lt_mul_left hj
      exact ⟨m - k, by omega, by rw [show k + (m - k) = m by omega]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) hk, lowerDiv_eq k r hk (H r (by omega))⟩
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    have := Nat.eq_of_mul_eq_mul_left hk hxy
    omega

lemma T_eq (k R : ℕ) (hk : 0 < k)
    (H : ∀ r < R + 1, ∀ s, 1 ≤ s → 2 * k * s + s * s ≤ k * r → s * (r - s) < k + s) :
    T (R + 1) k = k * (k + R) := by
  simpa [T, count_eq k R hk H] using Nat.nth_count (p := (lowerDiv · = k)) (lowerDiv_eq k R hk (H R (by omega)))

lemma solve : ∀ n : ℕ, 36 < n → a n = n * (n + 11) := by
  intro n hn
  rw [a, if_neg (by omega)]
  apply T_eq n 11 (by omega)
  intro r hr s hs h
  have h2 : 2 * s < r := by by_contra! hc; nlinarith [Nat.mul_le_mul_left n hc]
  have hs' : s < 7 := by omega
  interval_cases r <;> interval_cases s <;> omega

end OMA.P_oeis_a164012

theorem OMA.solution : type_of% @OMA.S_oeis_a164012.main := OMA.P_oeis_a164012.solve
