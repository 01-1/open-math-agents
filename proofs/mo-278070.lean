import OMAStatements.S_mo_278070
import Mathlib
open Set OMA.S_mo_278070
open scoped ENNReal

private noncomputable def d (S : Set ℕ) : ℝ≥0∞ := by
  classical
  exact if S.Nonempty then 1 else 0

private theorem dm : Monotone d := by
  classical
  intro S T h
  by_cases hs : S.Nonempty
  · simp [d, hs, hs.mono h]
  · simp [d, hs]

private theorem dn (S : Set ℕ) (h : 0 < tailNorm d S) : tailNorm d S = 1 := by
  unfold tailNorm at *
  have hall (n : ℕ) : (S \ Iio n).Nonempty := by
    by_contra he
    have hv := iInf_le (fun k : ℕ => d (S \ Iio k)) n
    rw [show d (S \ Iio n) = 0 by simp [d, he]] at hv
    exact (not_lt_of_ge hv) h
  simp [d, hall]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278070.main) := by
  classical
  intro H
  have sub (S T : Set ℕ) : d (S ∪ T) ≤ d S + d T := by
    by_cases hs : S.Nonempty <;> by_cases ht : T.Nonempty <;> simp [d, Set.union_nonempty, hs, ht]
  have pref (S : Set ℕ) : d S = ⨆ n : ℕ, d (S ∩ Iio n) := by
    apply le_antisymm _ (iSup_le fun n => dm inter_subset_left)
    by_cases hs : S.Nonempty
    · obtain ⟨k,hk⟩ := hs
      have hk' : (S ∩ Iio (k+1)).Nonempty := ⟨k,hk,Nat.lt_succ_self k⟩
      have hv := le_iSup (fun n : ℕ => d (S ∩ Iio n)) (k+1)
      simpa [d, hk', show S.Nonempty from ⟨k,hk⟩] using hv
    · simp [d, hs]
  have hu (n : ℕ) : ((univ : Set ℕ) \ Iio n).Nonempty := ⟨n,mem_univ _,by simp⟩
  have hn : tailNorm d univ = 1 := by simp [tailNorm,d,hu]
  obtain ⟨B,_,hb,hlt⟩ := H d (by simp [d]) dm sub pref univ (by simp [hn]) (by simp [hn,d]) (by simp [d])
  simpa [dn B hb, hn] using hlt
