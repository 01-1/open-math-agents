import OMAStatements.S_arxiv_2506_21383
import Mathlib

-- Disproof of arxiv-2506.21383 (Zhao: k_G = (D(G) + 1)/2 for r(G) >= 2 and D(G) = D*(G)).
-- Credit: @SulkBash
--
-- Counterexample: G = C_2^4 = (ZMod 2)^4, with r = 4 and D(G) = D*(G) = 5, so the conjectured
-- value is 3. But k = 3 fails the defining condition at d = 2: s_{<=3}(C_2^4) > 7, witnessed by
-- seven distinct vectors with first coordinate 1 (every sum of one or three of them has first
-- coordinate 1). D(C_2^4) <= 5 holds because five vectors over ZMod 2 are linearly dependent; the
-- standard basis shows D(C_2^4) > 4.

namespace OMA.Disproof_arxiv_2506_21383

open OMA.S_arxiv_2506_21383
/-- Five elements of `C_2^4 = (ZMod 2)^4` are linearly dependent over `ZMod 2`, so some nonempty
subfamily sums to zero: `D(C_2^4) ≤ 5`. -/
theorem five_zero_sum (S : Multiset (Fin 4 → ZMod 2)) (hS : Multiset.card S = 5) :
    ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0 := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep S
  have hlen : l.length = 5 := hS
  have hni : ¬ LinearIndependent (ZMod 2) l.get := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun, hlen] at h1
    omega
  rw [Fintype.not_linearIndependent_iff] at hni
  obtain ⟨g, hg, i0, hi0⟩ := hni
  have hg01 : ∀ i, g i • l.get i = if g i ≠ 0 then l.get i else 0 := by
    intro i
    have : g i = 0 ∨ g i = 1 := by generalize g i = a; revert a; decide
    rcases this with h | h <;> simp [h]
  refine ⟨(Finset.univ.filter fun i => g i ≠ 0).val.map l.get, ?_, ?_, ?_⟩
  · have hS' : (Quotient.mk _ l : Multiset (Fin 4 → ZMod 2)) = Finset.univ.val.map l.get := by
      rw [Fin.univ_val_map, List.ofFn_get]; rfl
    rw [hS']
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ _))
  · intro h0
    rw [Multiset.map_eq_zero, Finset.val_eq_zero] at h0
    have : i0 ∈ Finset.univ.filter fun i => g i ≠ 0 := by simp [hi0]
    rw [h0] at this
    simp at this
  · rw [Finset.sum_map_val, Finset.sum_filter]
    simpa only [hg01] using hg

/-- The standard basis of `C_2^4`: no nonempty zero-sum subsequence, so `D(C_2^4) > 4`. -/
def basis4 : Multiset (Fin 4 → ZMod 2) := {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}

/-- Seven elements with first coordinate `1`: every sum of one or three of them has first
coordinate `1`, and they are distinct, so no nonempty zero-sum subsequence has length `≤ 3`. -/
def cap7 : Multiset (Fin 4 → ZMod 2) :=
  {![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 0], ![1, 1, 0, 1],
    ![1, 0, 1, 1]}

theorem basis4_free : ∀ T ∈ Multiset.powerset basis4, T ≠ 0 → T.sum ≠ 0 := by
  decide +kernel

theorem cap7_free : ∀ T ∈ Multiset.powerset cap7, T ≠ 0 → Multiset.card T ≤ 3 → T.sum ≠ 0 := by
  decide +kernel

theorem davenport : DavenportEq (Fin 4 → ZMod 2) 5 := by
  refine ⟨by norm_num, five_zero_sum, basis4, by decide, fun T hT hT0 => ?_⟩
  exact basis4_free T (Multiset.mem_powerset.mpr hT) hT0

end OMA.Disproof_arxiv_2506_21383

open OMA.Disproof_arxiv_2506_21383 OMA.S_arxiv_2506_21383 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2506_21383.main) := by
  intro h
  have hD : (1 + ∑ i : Fin 4, ((fun _ : Fin 4 => (2 : ℕ)) i - 1)) = 5 := by decide
  have hmain := h 4 (fun _ => 2) (by norm_num) (fun _ => le_rfl) (fun _ _ _ => dvd_rfl)
    (hD ▸ davenport)
  rw [hD] at hmain
  obtain ⟨⟨-, -, hgood⟩, -⟩ := hmain
  have h37 : SmallLE (Fin 4 → ZMod 2) 3 7 := hgood 2 (by norm_num)
  obtain ⟨T, hT, hT0, hTc, hTs⟩ := h37 cap7 (by decide)
  exact cap7_free T (Multiset.mem_powerset.mpr hT) hT0 hTc hTs
