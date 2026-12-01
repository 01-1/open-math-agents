import Mathlib

/-!
# A sufficient hypothesis for Noetherian power-series spectra

Source: https://mathoverflow.net/questions/323581

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

If the coefficient ring R is Noetherian, then R[[X]] is Noetherian.
Consequently every ascending chain of its ideals, including radical
ideals, stabilizes. This gives the additional sufficient hypothesis
asked for; it does not settle the question under the weaker assumption
that only the prime spectrum of R is Noetherian.
-/
namespace OMA.S_mo_323581

theorem main : ∀ (R : Type*) [CommRing R] [IsNoetherianRing R],
    IsNoetherianRing (PowerSeries R) := by
  sorry
end OMA.S_mo_323581