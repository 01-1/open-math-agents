import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3
import Mathlib

-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3.H1 := by
  intro k N hk _ S hS hfree
  let M : ℕ := 2 * N + 1
  have : NeZero M := ⟨by omega⟩
  let E : Finset (ZMod M) := S.image (fun x : ℕ => (x : ZMod M))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod M)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨E, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i < k, ∃ x ∈ S, (x : ZMod M) = a + (i : ZMod M) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < k), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega)
    have h1 := hxseq 1 (by omega)
    rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega)
      have h1 := hxs_bd 1 (by omega)
      omega
    have hd_eq : (δ : ZMod M) = d := by
      have hsum : (xs 0 (by omega) : ZMod M) + (δ : ZMod M) = (xs 1 (by omega) : ZMod M) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod M) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod M) = a + d := by simpa using hxseq 1 (by omega)
      calc
        (δ : ZMod M) = ((xs 0 (by omega) : ZMod M) + (δ : ZMod M)) - (xs 0 (by omega) : ZMod M) := by ring
        _ = (a + d) - a := by rw [hsum, h1, h0]
        _ = d := by ring
    have hstep : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          have hj' : j < k := by omega
          have hprev := ih hj'
          have hjb := hxs_bd j hj'
          have hsb := hxs_bd (j + 1) hj
          have hcast : ((xs (j + 1) hj : ℕ) : ZMod M) = ((xs j hj' + δ : ℕ) : ZMod M) := by
            rw [Nat.cast_add, hd_eq, hxseq (j + 1) hj, hxseq j hj']
            push_cast
            ring
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          rw [hval, hprev]
          ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hstep i hi]
    exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega)
      have h1 := hxs_bd 1 (by omega)
      omega
    have hd_eq : -(δ : ZMod M) = d := by
      have hsum : (xs 1 (by omega) : ZMod M) + (δ : ZMod M) = (xs 0 (by omega) : ZMod M) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod M) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod M) = a + d := by simpa using hxseq 1 (by omega)
      have hsub : (xs 1 (by omega) : ZMod M) - (xs 0 (by omega) : ZMod M) = -(δ : ZMod M) := by
        rw [← hsum]; ring
      rw [h1, h0] at hsub
      simpa using hsub.symm
    have hstep : ∀ i (hi : i < k), xs i hi + i * δ = xs 0 (by omega) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          have hj' : j < k := by omega
          have hprev := ih hj'
          have hjb := hxs_bd j hj'
          have hsb := hxs_bd (j + 1) hj
          have hcast : ((xs (j + 1) hj + δ : ℕ) : ZMod M) = ((xs j hj' : ℕ) : ZMod M) := by
            rw [Nat.cast_add, hxseq (j + 1) hj, hxseq j hj', ← hd_eq]
            push_cast
            ring
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          have : xs (j + 1) hj + (j + 1) * δ = (xs (j + 1) hj + δ) + j * δ := by ring
          rw [this, hval, hprev]
    refine hfree ⟨xs (k - 1) (by omega), δ, hδ_pos, fun i hi => ?_⟩
    have hlast := hstep (k - 1) (by omega)
    have hidx := hstep (k - 1 - i) (by omega)
    have hmul : (k - 1 - i) * δ + i * δ = (k - 1) * δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have heq : xs (k - 1) (by omega) + i * δ = xs (k - 1 - i) (by omega) := by omega
    rw [heq]
    exact hxsS (k - 1 - i) (by omega)
