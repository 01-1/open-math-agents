import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2
import Mathlib

/-!
# Cyclic-to-Integer Unwrap Bound for Prime-Cyclic `k`-AP-Free Subsets (`k ≥ 4`)

Mapping `x ↦ x.val + 1` injects any `k`-AP-free subset `E ⊆ ZMod p` into `Finset.Icc 1 p` while
preserving `k`-AP-freeness, establishing `E.card ≤ r k p`.
-/

namespace ScratchR2H1R3H2R2H1

open Erdos142

theorem cyclic_k_ap_card_le_r :
    ∀ k p : ℕ, 4 ≤ k → p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      E.card ≤ r k p := by
  intro k p hk hp E hfree
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset ℕ := E.image (fun x : ZMod p => x.val + 1)
  have hinj : Set.InjOn (fun x : ZMod p => x.val + 1) (E : Set (ZMod p)) := by
    intro x _ y _ hxy
    exact ZMod.val_injective p (Nat.succ.inj hxy)
  have hScard : S.card = E.card := Finset.card_image_of_injOn hinj
  have hSsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    have hlt : x.val < p := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hk_ne : (k : ℕ∞) ≠ 1 := by
      intro h1
      have : k = 1 := by exact_mod_cast h1
      omega
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have ht1 : t = {a} := by
        rw [heq]; ext z
        simp only [smul_zero, add_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
      rw [ht1] at hcard
      simp only [ENat.card_eq_coe_natCard, Nat.card_unique, Nat.cast_one] at hcard
      exact hk_ne hcard.symm
    have hmemS : ∀ i < k, a + i * d ∈ S := by
      intro i hi
      have hmemt : a + i * d ∈ t := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
      exact Finset.mem_coe.mp (ht hmemt)
    have h0S := hmemS 0 (by omega)
    have h1S := hmemS 1 (by omega)
    have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp (hSsub (by simpa using h0S))).1
    have ha1_le : a + d ≤ p := (Finset.mem_Icc.mp (hSsub (by simpa using h1S))).2
    have hd_lt : d < p := by omega
    have hd_zmod : (d : ZMod p) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_zero] at hv
      omega
    refine hfree ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd_zmod, fun i hi => ?_⟩
    obtain ⟨x, hxE, hxeq⟩ := Finset.mem_image.mp (hmemS i hi)
    have hx_eq : x = ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      have hnat : x.val = (a - 1) + i * d := by omega
      calc
        x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
        _ = (((a - 1) + i * d : ℕ) : ZMod p) := by rw [hnat]
        _ = ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) := by push_cast; ring
    rwa [← hx_eq]
  rw [← hScard]
  apply le_csSup
  · refine ⟨p, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    exact (Finset.card_le_card hT).trans_eq (by simp [Nat.card_Icc])
  · exact ⟨S, hSsub, hSfree, rfl⟩

end ScratchR2H1R3H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2.H1 := ScratchR2H1R3H2R2H1.cyclic_k_ap_card_le_r
