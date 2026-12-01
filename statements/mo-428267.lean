import Mathlib

/-!
# A finite-order consequence of Baumslag's relation

Source: https://mathoverflow.net/questions/428267

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

If a has finite order and satisfies the defining Baumslag relation
[a,a^b] = a, then its order is odd. In particular this applies in every
finite quotient. It is only a partial step; cyclicity of finite quotients and
countable domination are not proved.
-/
namespace OMA.S_mo_428267

theorem main : ∀ {G : Type*} [Group G] (a b : G) (ha : IsOfFinOrder a) (h : a = a⁻¹ * (b⁻¹*a*b)⁻¹ * a * (b⁻¹*a*b)), Odd (orderOf a) := by
  sorry
end OMA.S_mo_428267
