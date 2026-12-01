import OMAStatements.S_mse_823134

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := by
  intro B h
  by_contra hc
  push_neg at hc
  choose! N hN using hc
  obtain ⟨p, q, hNp, hpq, hqB, hp, hq⟩ := h (∑ d ∈ Finset.range (B + 1), N d + 3)
  have hle : N (q - p) ≤ ∑ d ∈ Finset.range (B + 1), N d :=
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have heven : Even (q - p) := Nat.Odd.sub_odd hqo hpo
  apply hN (q - p) (by omega) hqB heven p (by omega) hp
  rw [show p + (q - p) = q by omega]
  exact hq
