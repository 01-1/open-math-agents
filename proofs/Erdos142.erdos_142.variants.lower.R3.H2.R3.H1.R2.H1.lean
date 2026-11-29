import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2
-- Credit: @futurum-dev

/-! Lift a subset E of ZMod p to the interval [1, p] by sending a residue to its representative in
[1, p] (the residue 0 goes to p). The lift is injective and reduces back to the identity modulo p. An
integer progression a, a + d, ... of length k at least 2 inside the lift has 0 < d < p, so its
reduction is a progression in E with nonzero step. Hence the lift is free of k-term progressions and
has at most r k p elements. Uses the lemmas apFree_iff and card_le_r of the imported merged
reduction Erdos142.erdos_142.variants.lower.R3. -/

lemma OMA142Lift.lift (k p : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Erdos142.r k p := by
  have hne : NeZero p := ⟨hp.ne'⟩
  have hback : ∀ x : ZMod p, (((if x.val = 0 then p else x.val : ℕ) : ℕ) : ZMod p) = x := by
    intro x
    by_cases hx : x.val = 0
    · rw [if_pos hx, ZMod.natCast_self]
      exact ((ZMod.val_eq_zero x).mp hx).symm
    · rw [if_neg hx]
      exact ZMod.natCast_zmod_val x
  have hinj : Function.Injective (fun x : ZMod p => if x.val = 0 then p else x.val) := by
    intro x y hxy
    have h1 := hback x
    have h2 := hback y
    simp only at hxy
    rw [hxy] at h1
    exact h1.symm.trans h2
  have hcard : (E.image (fun x : ZMod p => if x.val = 0 then p else x.val)).card = E.card :=
    Finset.card_image_of_injective E hinj
  have hsub : E.image (fun x : ZMod p => if x.val = 0 then p else x.val) ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
    have hlt := ZMod.val_lt x
    rw [Finset.mem_Icc]
    by_cases hx : x.val = 0
    · simp only [if_pos hx]; omega
    · simp only [if_neg hx]; omega
  have hfree : ((E.image (fun x : ZMod p => if x.val = 0 then p else x.val) : Finset ℕ) :
      Set ℕ).IsAPOfLengthFree k := by
    rw [OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have hmem : ∀ i < k, ((a : ZMod p) + (i : ZMod p) * (d : ZMod p)) ∈ E := by
      intro i hi
      have h := hterms i hi
      rw [Finset.mem_coe] at h
      obtain ⟨x, hxE, hx⟩ := Finset.mem_image.mp h
      have h1 := hback x
      rw [hx] at h1
      rw [← h1] at hxE
      push_cast at hxE
      exact hxE
    apply hE
    refine ⟨(a : ZMod p), (d : ZMod p), ?_, hmem⟩
    intro hd0
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hd0
    have hle := Nat.le_of_dvd hd hdvd
    have h0 := hsub (Finset.mem_coe.mp (hterms 0 (by omega)))
    have h1 := hsub (Finset.mem_coe.mp (hterms 1 (by omega)))
    rw [Finset.mem_Icc] at h0 h1
    omega
  have := OMA.R_Erdos142_erdos_142_variants_lower_R3.card_le_r hsub hfree
  rw [hcard] at this
  exact this

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2.H1 :=
  fun p hp E hE => OMA142Lift.lift 4 p (by norm_num) hp.pos E hE
