import OMAStatements.S_oeis_a159619
import Mathlib.Tactic

namespace OMA.A159619Proof

lemma sInf_eq_of_mem {s : Set ℕ} {k : ℕ} (hk : k ∈ s) (hlt : ∀ m < k, m ∉ s) :
    sInf s = k := by
  apply le_antisymm
  · exact Nat.sInf_le hk
  · by_contra h
    have hslt : sInf s < k := by omega
    exact (hlt (sInf s) hslt) (Nat.sInf_mem ⟨k, hk⟩)

lemma a026491_one : OMA.S_oeis_a159619.a026491 1 = 4 := by
  rw [OMA.S_oeis_a159619.a026491]
  change sInf {k : ℕ | 1 < k ∧
    OMA.S_oeis_a159619.a001285 (k - 1) = OMA.S_oeis_a159619.a001285 0} = 4
  apply sInf_eq_of_mem
  · norm_num [OMA.S_oeis_a159619.a001285, OMA.S_oeis_a159619.thueBlock]
  · intro n hn
    interval_cases n <;>
      norm_num [OMA.S_oeis_a159619.a001285, OMA.S_oeis_a159619.thueBlock]

lemma a026491_two : OMA.S_oeis_a159619.a026491 2 = 5 := by
  rw [OMA.S_oeis_a159619.a026491, a026491_one]
  apply sInf_eq_of_mem
  · norm_num [OMA.S_oeis_a159619.a001285, OMA.S_oeis_a159619.thueBlock]
  · intro n hn
    interval_cases n <;>
      norm_num [OMA.S_oeis_a159619.a001285, OMA.S_oeis_a159619.thueBlock]

lemma a026491_three : OMA.S_oeis_a159619.a026491 3 = 8 := by
  rw [OMA.S_oeis_a159619.a026491, a026491_two]
  apply sInf_eq_of_mem
  · norm_num [OMA.S_oeis_a159619.a001285, OMA.S_oeis_a159619.thueBlock]
  · intro n hn
    interval_cases n <;>
      norm_num [OMA.S_oeis_a159619.a001285, OMA.S_oeis_a159619.thueBlock]

end OMA.A159619Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a159619.main) := by
  intro h
  have h1 := h 1 (by norm_num)
  rw [OMA.A159619Proof.a026491_three] at h1
  norm_num [OMA.S_oeis_a159619.a] at h1
