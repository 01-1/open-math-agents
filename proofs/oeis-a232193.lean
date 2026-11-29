import OMAStatements.S_oeis_a232193
import Mathlib

open OMA.S_oeis_a232193 Finset Equiv in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a232193.main) := by
  intro h
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have ht : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
    intro he
    have hv := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) he
    exact h01 (by simpa [τ] using hv)
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Fintype.card_perm, ht]
  have h₁ : (1 : Equiv.Perm (Fin 2)).partition.parts = Multiset.replicate 2 1 := by
    simp [Equiv.Perm.parts_partition]
  have hτ : τ.partition.parts = ({2} : Multiset ℕ) := by
    have hs := Equiv.Perm.card_support_swap h01
    have hc := (Equiv.Perm.isCycle_swap h01).cycleType
    change τ.support.card = 2 at hs
    change τ.cycleType = {τ.support.card} at hc
    simp [Equiv.Perm.parts_partition, hs, hc]
  have hm : semanticMean 2 = 3 / 2 := by
    unfold semanticMean
    rw [hu, sum_insert (by simpa using ht), sum_singleton, h₁, hτ]
    norm_num [Fintype.card_perm]
  have hp : proposed 2 = 23 / 12 := by
    have e₀ : hirzebruch 0 = 1 := by decide +kernel
    have e₁ : hirzebruch 1 = 2 := by decide +kernel
    have e₂ : hirzebruch 2 = 12 := by decide +kernel
    norm_num [proposed, cauchy, e₀, e₁, e₂, Finset.sum_range_succ, Nat.stirlingFirst]
  have hh := h 2 (by decide)
  rw [hm, hp] at hh
  exact (by decide +kernel : ¬ (3 / 2 : ℚ).num = (23 / 12 : ℚ).num) hh