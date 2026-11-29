import OMAStatements.S_oeis_a379600
import Mathlib

-- Problem: OEIS A379600 (Strict nesting in the greedy sequence of primitive right triangles)
-- Upstream: statements/oeis-a379600.lean (declaration OMA.S_oeis_a379600.main)
-- Credit: @MattGaiser
-- Disproof via the 94th->95th step (bound = 10353, i = 93):
--   prev  = (5445, 6308, 8333), semiperimeter 10043
--   next  = (5568, 6545, 8593), semiperimeter 10353
--   outer = (5676, 6307, 8485), semiperimeter 10234 < 10353
-- Rotating prev by the Pythagorean rational angle 2 * arctan(1/97)
-- (cos = 4704/4705, sin = 97/4705) embeds prev strictly inside outer.

private def pairBool (l : List OMA.S_oeis_a379600.Triangle) : Bool :=
  decide (l[93]? = some ⟨5445, 6308, 8333⟩) && decide (l[94]? = some ⟨5568, 6545, 8593⟩)

private lemma pairBool_iff (l : List OMA.S_oeis_a379600.Triangle) :
    pairBool l = true ↔
      l[93]? = some ⟨5445, 6308, 8333⟩ ∧ l[94]? = some ⟨5568, 6545, 8593⟩ := by
  simp [pairBool]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
private lemma prefix_93_94 :
    (OMA.S_oeis_a379600.prefixThrough 10353)[93]? = some ⟨5445, 6308, 8333⟩ ∧
    (OMA.S_oeis_a379600.prefixThrough 10353)[94]? = some ⟨5568, 6545, 8593⟩ := by
  apply (pairBool_iff _).mp
  decide +kernel

private lemma outer_prim :
    OMA.S_oeis_a379600.primitive ⟨5676, 6307, 8485⟩ := by
  unfold OMA.S_oeis_a379600.primitive
  decide +kernel

private lemma outer_semi :
    (⟨5676, 6307, 8485⟩ : OMA.S_oeis_a379600.Triangle).semi <
      (⟨5568, 6545, 8593⟩ : OMA.S_oeis_a379600.Triangle).semi := by
  unfold OMA.S_oeis_a379600.Triangle.semi
  decide +kernel

private lemma prev_fits_outer :
    OMA.S_oeis_a379600.strictlyFits ⟨5445, 6308, 8333⟩ ⟨5676, 6307, 8485⟩ := by
  unfold OMA.S_oeis_a379600.strictlyFits
  refine ⟨((8570969 : ℝ) / 65870, (1 : ℝ) / 14),
    ((367156889 : ℝ) / 65870, (1479803 : ℝ) / 13174),
    ((1 : ℝ) / 14, (415424353 : ℝ) / 65870), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_oeis_a379600.inside
    dsimp
    norm_num
  · unfold OMA.S_oeis_a379600.inside
    dsimp
    norm_num
  · unfold OMA.S_oeis_a379600.inside
    dsimp
    norm_num
  · unfold OMA.S_oeis_a379600.sqDist
    dsimp
    norm_num
  · unfold OMA.S_oeis_a379600.sqDist
    dsimp
    norm_num
  · unfold OMA.S_oeis_a379600.sqDist
    dsimp
    norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379600.main) := by
  intro hmain
  obtain ⟨h93, h94⟩ := prefix_93_94
  exact hmain 10353 93 ⟨5445, 6308, 8333⟩ ⟨5568, 6545, 8593⟩ ⟨5676, 6307, 8485⟩
    h93 h94 outer_prim outer_semi prev_fits_outer
