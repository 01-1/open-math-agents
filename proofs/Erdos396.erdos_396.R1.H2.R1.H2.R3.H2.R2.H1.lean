import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2

/-!
# Prefix Kummer carries from `p ^ L ∣ n + 1`

If `p ^ L ∣ n + 1` then for every `1 ≤ j ≤ L` we have `p ^ j ∣ n + 1`, hence
`n % p ^ j = p ^ j - 1` (the last `j` base-`p` digits of `n` are all `p - 1`).
Since `p ^ j ≥ p ≥ 2`, this gives `p ^ j ≤ 2 * (p ^ j - 1) = 2 * (n % p ^ j)`: adding `n` to
itself carries out of position `j`. Moreover `p ^ j ≤ n + 1 ≤ 2 * n` (as `n ≥ 1`), so
`j ≤ Nat.log p (2 * n)`. Thus `Icc 1 L` is contained in the filtered set, whose cardinality is
therefore at least `L`.
-/

namespace OMAProof.Erdos396PrefixCarry

/-- If `q ∣ n + 1` then `n % q = q - 1`. -/
theorem mod_of_dvd_succ {q n : ℕ} (h : q ∣ n + 1) : n % q = q - 1 := by
  obtain ⟨c, hc⟩ := h
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hc0 : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hn : n = (q - 1) + q * (c - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add, Nat.mul_one] at hc
    omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end OMAProof.Erdos396PrefixCarry

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro p n L hp hn hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hsub : Icc 1 L ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [mem_Icc] at hj
    have hj' : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hmod := OMAProof.Erdos396PrefixCarry.mod_of_dvd_succ hj'
    have hpj : p ≤ p ^ j := Nat.le_self_pow (by omega) p
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hj'
    rw [mem_filter, mem_Icc, hmod]
    refine ⟨⟨hj.1, Nat.le_log_of_pow_le (by omega) (by omega)⟩, by omega⟩
  have := card_le_card hsub
  simpa using this
