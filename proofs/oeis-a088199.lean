import OMAStatements.S_oeis_a088199
import Mathlib

namespace OMA.ProofA088199

open OMA.S_oeis_a088199

lemma sup_bound (q : ℕ) : largestNonresidue q ≤ q-1 := by
  classical
  unfold largestNonresidue
  apply Finset.sup_le
  intro a ha
  have h := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  change a ≤ q-1
  omega

lemma nonresidue_le {p a : ℕ} (ha : a < p) (hn : ¬ IsSquare (a : ZMod p)) :
    a ≤ largestNonresidue p := by
  classical
  unfold largestNonresidue
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hn⟩)

lemma cast_sub (p k : ℕ) (h : k ≤ p) : ((p-k : ℕ) : ZMod p) = -(k : ZMod p) := by
  have hz : ((p-k : ℕ) : ZMod p) + (k : ZMod p) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel h, ZMod.natCast_self]
  linear_combination hz

lemma conclusion (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (hq3 : 3 ≤ q) (hqp : q < p)
    (hnd : largestNonresidue p ≤ largestNonresidue q) : p % 8 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have hgap : q+2 ≤ p := by omega
  have hsup : largestNonresidue p ≤ q-1 := hnd.trans (sup_bound q)
  have square_large (a : ℕ) (ha : a < p) (hb : q-1 < a) : IsSquare (a : ZMod p) := by
    by_contra hn
    have hc := nonresidue_le ha hn
    omega
  have hneg1 : IsSquare (-1 : ZMod p) := by
    simpa only [cast_sub p 1 (by omega), Nat.cast_one] using
      square_large (p-1) (by omega) (by omega)
  have hneg2 : IsSquare (-2 : ZMod p) := by
    simpa only [cast_sub p 2 (by omega), Nat.cast_ofNat] using
      square_large (p-2) (by omega) (by omega)
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
  rcases (ZMod.exists_sq_eq_neg_two_iff hp2).mp hneg2 with h8 | h8
  · exact h8
  · omega

end OMA.ProofA088199

open OMA.ProofA088199 in
theorem OMA.solution : type_of% @OMA.S_oeis_a088199.main := by
  intro q p hq hp hq3 hqp _ hnd
  exact conclusion q p hq hp hq3 hqp hnd
