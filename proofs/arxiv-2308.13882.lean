import OMAStatements.S_arxiv_2308_13882
import Mathlib

-- Disproof of arxiv-2308.13882 (Grytczuk-Pawlik-Pleszczynski, Conjecture 2: every even ternary word
-- is a dihedral shuffle square).
-- Credit: @SulkBash
--
-- Counterexample: W = 00011022 (n = 4). Every letter occurs an even number of times, but no split of
-- W into two increasing 4-subwords U, V is related by a rotation or reflection of Fin 4. (The only
-- anagram split is {0012, 0102}; the letters 1, 2 are cyclically adjacent in one and opposite in the
-- other, and dihedral maps preserve adjacency.) The finite search over all splits and all eight
-- dihedral permutations is checked by the kernel in `key`.

namespace OMA.Disproof_arxiv_2308_13882

/-- The counterexample `00011022`. -/
def W8 : Fin (2 * 4) → Fin 3 := ![0, 0, 0, 1, 1, 0, 2, 2]

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Finite core: for every split of the positions of `W8` into two increasing 4-tuples
`(a, b, c, d)` and `(e, f', g', h')`, and every offset `c0`, the two subwords are not related by the
rotation `i ↦ c0 + i` or the reflection `i ↦ c0 - i`, in either direction. -/
theorem key : ∀ a b c d : Fin (2 * 4), a < b → b < c → c < d →
    ∀ e : Fin (2 * 4), e ≠ a → e ≠ b → e ≠ c → e ≠ d →
    ∀ f' : Fin (2 * 4), e < f' → f' ≠ a → f' ≠ b → f' ≠ c → f' ≠ d →
    ∀ g' : Fin (2 * 4), f' < g' → g' ≠ a → g' ≠ b → g' ≠ c → g' ≠ d →
    ∀ h' : Fin (2 * 4), g' < h' → h' ≠ a → h' ≠ b → h' ≠ c → h' ≠ d →
    ∀ c0 : Fin 4,
      (¬ ∀ i : Fin 4, W8 (![a, b, c, d] i) = W8 (![e, f', g', h'] (c0 + i))) ∧
      (¬ ∀ i : Fin 4, W8 (![a, b, c, d] i) = W8 (![e, f', g', h'] (c0 - i))) ∧
      (¬ ∀ i : Fin 4, W8 (![e, f', g', h'] i) = W8 (![a, b, c, d] (c0 + i))) ∧
      (¬ ∀ i : Fin 4, W8 (![e, f', g', h'] i) = W8 (![a, b, c, d] (c0 - i))) := by
  decide +kernel

end OMA.Disproof_arxiv_2308_13882

open OMA.Disproof_arxiv_2308_13882 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_13882.main) := by
  intro h
  have hEven : ∀ a : Fin 3, Even ((Finset.univ.filter fun i => W8 i = a).card) := by decide
  obtain ⟨γ, ⟨c0, hγ⟩, f, g, hf, hg, hfg, heq⟩ := h 4 (by norm_num) W8 hEven
  have hfv : ∀ i, f i = ![f 0, f 1, f 2, f 3] i := by intro i; fin_cases i <;> rfl
  have hgv : ∀ i, g i = ![g 0, g 1, g 2, g 3] i := by intro i; fin_cases i <;> rfl
  obtain ⟨K1, K2, K3, K4⟩ := key (f 0) (f 1) (f 2) (f 3)
    (hf (by decide)) (hf (by decide)) (hf (by decide))
    (g 0) (hfg 0 0).symm (hfg 1 0).symm (hfg 2 0).symm (hfg 3 0).symm
    (g 1) (hg (by decide)) (hfg 0 1).symm (hfg 1 1).symm (hfg 2 1).symm (hfg 3 1).symm
    (g 2) (hg (by decide)) (hfg 0 2).symm (hfg 1 2).symm (hfg 2 2).symm (hfg 3 2).symm
    (g 3) (hg (by decide)) (hfg 0 3).symm (hfg 1 3).symm (hfg 2 3).symm (hfg 3 3).symm
    c0
  rcases hγ with hγ | hγ <;> rcases heq with heq | heq
  · apply K1; intro i
    have := congrFun heq i
    simp only [Function.comp] at this
    rw [hγ i, hfv i, hgv (c0 + i)] at this; exact this
  · apply K3; intro i
    have := congrFun heq i
    simp only [Function.comp] at this
    rw [hγ i, hgv i, hfv (c0 + i)] at this; exact this
  · apply K2; intro i
    have := congrFun heq i
    simp only [Function.comp] at this
    rw [hγ i, hfv i, hgv (c0 - i)] at this; exact this
  · apply K4; intro i
    have := congrFun heq i
    simp only [Function.comp] at this
    rw [hγ i, hgv i, hfv (c0 - i)] at this; exact this
