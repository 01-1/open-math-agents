import FormalConjectures.ErdosProblems.«358»
open Finset Erdos358

theorem OMA.solution : type_of% @Erdos358.f_id := by
  have sumIcc : ∀ u k : ℕ, 2 * ∑ i ∈ Icc u (u + k), i = (k + 1) * (2 * u + k) := by
    intro u k; induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, sum_Icc_succ_top (by omega), mul_add, ih]; ring
  funext n
  show Nat.card (intervalRepresentations id n) = _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hinf : (intervalRepresentations id 0).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k + 2, 1))
        (fun _ _ h => by simp at h; omega) fun k =>
        ⟨by omega, by omega, by rw [Icc_eq_empty (by omega), sum_empty]⟩
    have := hinf.to_subtype
    simp [Nat.card_eq_zero_of_infinite]
  · let g (p : ℕ × ℕ) : ℕ := if Odd (p.2 - p.1 + 1) then p.2 - p.1 + 1 else p.1 + p.2
    have par : ∀ {u v}, (u, v) ∈ intervalRepresentations id n →
        ∃ k, v = u + k ∧ 0 < u ∧ 2 * n = (k + 1) * (2 * u + k) := by
      rintro u v ⟨hu, _, hs⟩
      have hle : u ≤ v := by by_contra h; rw [Icc_eq_empty h, sum_empty] at hs; omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact ⟨k, rfl, hu, hs ▸ sumIcc u k⟩
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun p _ => g p) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      obtain ⟨k, rfl, _, h⟩ := par hp
      have hg : g (u, u + k) = if Odd (k + 1) then k + 1 else 2 * u + k := by
        simp [g, two_mul, add_assoc]
      have ho : Odd (g (u, u + k)) := by
        rw [hg]; split_ifs with h1; exact h1; simp [Nat.odd_iff] at h1 ⊢; omega
      have hd : g (u, u + k) ∣ 2 * n := by
        rw [hg, h]; split_ifs; exact dvd_mul_right _ _; exact dvd_mul_left _ _
      simp only [mem_coe, mem_filter, Nat.mem_divisors]
      exact ⟨⟨(Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd, hn.ne'⟩, ho⟩
    · rintro ⟨u, v⟩ ⟨u', v'⟩ hp hp' hg
      obtain ⟨k, rfl, hu, h⟩ := par hp
      obtain ⟨k', rfl, hu', h'⟩ := par hp'
      have lo : ∀ u k, 0 < u → 2 * n = (k + 1) * (2 * u + k) →
          min (g (u, u + k)) (2 * n / g (u, u + k)) = k + 1 := by
        intro u k hu h; simp only [g, Nat.add_sub_cancel_left, show u + (u + k) = 2 * u + k by omega]
        rw [h]; split_ifs
        · rw [Nat.mul_div_cancel_left _ (by omega), min_eq_left (by omega)]
        · rw [Nat.mul_div_cancel _ (by omega), min_eq_right (by omega)]
      have hk : k = k' := by have := lo u k hu h; have := lo u' k' hu' h'; rw [hg] at *; omega
      subst hk
      have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (h.symm.trans h')
      ext <;> omega
    · intro d hd
      simp only [mem_coe, mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨⟨c, rfl⟩, _⟩, ⟨j, rfl⟩⟩ := hd
      have hc : 0 < c := by by_contra h; simp [show c = 0 by omega] at hn
      by_cases hlt : j < c
      · refine ⟨(c - j, c + j), ⟨by omega, by omega, ?_⟩, ?_⟩
        · have := sumIcc (c - j) (2 * j); rw [show c - j + 2 * j = c + j by omega] at this
          have : 2 * (c - j) + 2 * j = 2 * c := by omega
          simp only [id_eq]; nlinarith
        · simp [g, show c + j - (c - j) + 1 = 2 * j + 1 by omega, show Odd (2 * j + 1) from ⟨j, rfl⟩]
      · refine ⟨(j + 1 - c, j + c), ⟨by omega, by omega, ?_⟩, ?_⟩
        · have := sumIcc (j + 1 - c) (2 * c - 1); rw [show j + 1 - c + (2 * c - 1) = j + c by omega] at this
          have : 2 * (j + 1 - c) + (2 * c - 1) = 2 * j + 1 := by omega
          have : (2 * c - 1) + 1 = 2 * c := by omega
          simp only [id_eq]; nlinarith
        · have hev : ¬ Odd (j + c - (j + 1 - c) + 1) := by
            rw [show j + c - (j + 1 - c) + 1 = 2 * c by omega, Nat.not_odd_iff_even]; exact ⟨c, by omega⟩
          simp [g, hev]; omega
