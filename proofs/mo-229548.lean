import OMAStatements.S_mo_229548
import Mathlib

open OMA.S_mo_229548

theorem OMA.solution : type_of% @OMA.S_mo_229548.main := by
  intro n c hc0 hc1
  let L : Finset (Sum (Fin n) (Fin n)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let R : Finset (Sum (Fin n) (Fin n)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  refine ⟨L.powerset ∪ R.powerset, ?_, ?_⟩
  · intro A hA
    have hA_eq : A = (A ∩ L) ∪ (A ∩ R) := by
      ext x
      rcases x with a | a
      · simp [L]; tauto
      · simp [R]; tauto
    have hcard_sum : A.card ≤ (A ∩ L).card + (A ∩ R).card := by
      calc A.card = ((A ∩ L) ∪ (A ∩ R)).card := congrArg Finset.card hA_eq
        _ ≤ (A ∩ L).card + (A ∩ R).card := Finset.card_union_le _ _
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    rcases le_total (A ∩ R).card (A ∩ L).card with hle | hle
    · refine ⟨A ∩ L, Finset.mem_union_left _ (Finset.mem_powerset.mpr Finset.inter_subset_right),
        Finset.inter_subset_left, ?_⟩
      have h2 : (A.card : ℝ) ≤ 2 * ((A ∩ L).card : ℝ) := by
        exact_mod_cast (by omega : A.card ≤ 2 * (A ∩ L).card)
      nlinarith
    · refine ⟨A ∩ R, Finset.mem_union_right _ (Finset.mem_powerset.mpr Finset.inter_subset_right),
        Finset.inter_subset_left, ?_⟩
      have h2 : (A.card : ℝ) ≤ 2 * ((A ∩ R).card : ℝ) := by
        exact_mod_cast (by omega : A.card ≤ 2 * (A ∩ R).card)
      nlinarith
  · calc (L.powerset ∪ R.powerset).card
        ≤ L.powerset.card + R.powerset.card := Finset.card_union_le _ _
      _ = 2 ^ L.card + 2 ^ R.card := by simp [Finset.card_powerset]
      _ = 2 ^ n + 2 ^ n := by simp [L, R]
      _ = 2 ^ (n + 1) := by ring
