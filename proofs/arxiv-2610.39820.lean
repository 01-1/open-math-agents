import OMAStatements.S_arxiv_2610_39820
import Mathlib

-- Problem: arXiv 2610.39820, Lemma 5.1 and Proposition 5.2: rational points of exact period three
-- for x^2 + c.
-- Upstream: formal-conjectures statements/arxiv-2610.39820.lean:0 (declaration OMA.S_arxiv_2610_39820.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! With `x1 = x0^2 + c`, `x2 = x1^2 + c`, `x0 = x2^2 + c` and `d = x0 - x1 ≠ 0`, put
`u = x0 + x1`, `w = x1 + x2`, `v = x0 + x2`. Differencing the three equations gives
`d (1 + u + u w) = 0` and `d (u w v - 1) = 0`, so `1 + u + u w = 0` and `u w v = 1`, whence
`u ≠ 0`, `u ≠ -1` and `v = -1/(1+u)`. Since `2 x0 = u + v - w`, `x0 = x0T u` and then
`c = x1 - x0^2 = cT u`. Conversely the parametrized points form a 3-cycle by direct computation,
and `t = x0T t + x1T t` gives uniqueness. -/

namespace OMA.Period3

open OMA.S_arxiv_2610_39820

theorem alg (c x0 x1 x2 : ℚ) (h1 : x1 = x0 ^ 2 + c) (h2 : x2 = x1 ^ 2 + c) (h3 : x0 = x2 ^ 2 + c)
    (hne : x1 ≠ x0) :
    x0 + x1 ≠ 0 ∧ x0 + x1 ≠ -1 ∧ x0 + x2 = -1 / (1 + (x0 + x1)) ∧
      x0 = x0T (x0 + x1) ∧ c = cT (x0 + x1) := by
  have hd : x0 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have k1 : (x0 - x1) * (1 + (x0 + x1) + (x0 + x1) * (x1 + x2)) = 0 := by
    linear_combination h3 - h2 + (1 + x1 + x2) * (h2 - h1)
  have k1' : 1 + (x0 + x1) + (x0 + x1) * (x1 + x2) = 0 := by
    rcases mul_eq_zero.mp k1 with h | h
    · exact absurd h hd
    · exact h
  have k2 : (x0 - x1) * ((x0 + x1) * (x1 + x2) * (x0 + x2) - 1) = 0 := by
    linear_combination h1 - h3 + (x0 + x2) * (h3 - h2 + (x1 + x2) * (h2 - h1))
  have k2' : (x0 + x1) * (x1 + x2) * (x0 + x2) = 1 := by
    rcases mul_eq_zero.mp k2 with h | h
    · exact absurd h hd
    · linear_combination h
  have hu : x0 + x1 ≠ 0 := by
    intro hu
    rw [hu] at k2'
    simp at k2'
  have hu1 : 1 + (x0 + x1) ≠ 0 := by
    intro hu1
    have : (x0 + x1) * (x1 + x2) = 0 := by linear_combination k1' - hu1
    rw [this, zero_mul] at k2'
    exact zero_ne_one k2'
  have hv : (x0 + x2) * (1 + (x0 + x1)) = -1 := by
    linear_combination (x0 + x2) * k1' - k2'
  have hx0 : x0 = x0T (x0 + x1) := by
    unfold x0T
    have hden : 2 * (x0 + x1) * (x0 + x1 + 1) ≠ 0 := by
      have : x0 + x1 + 1 ≠ 0 := by
        intro h; apply hu1; linear_combination h
      exact mul_ne_zero (mul_ne_zero two_ne_zero hu) this
    rw [eq_div_iff hden]
    linear_combination (x0 + x1) * hv - (1 + (x0 + x1)) * k1'
  refine ⟨hu, fun h => hu1 (by linear_combination h), ?_, hx0, ?_⟩
  · rw [eq_div_iff hu1]
    exact hv
  · have hc : c = (x0 + x1) - x0 - x0 ^ 2 := by linear_combination -h1
    have ht1 : x0 + x1 + 1 ≠ 0 := by
      intro h; apply hu1; linear_combination h
    generalize x0 + x1 = t at hc hx0 hu ht1 ⊢
    rw [hc, hx0]
    unfold x0T cT
    field_simp
    ring

theorem cycle (t : ℚ) (h0 : t ≠ 0) (h1 : t ≠ -1) :
    f (cT t) (x0T t) = x1T t ∧ f (cT t) (x1T t) = x2T t ∧ f (cT t) (x2T t) = x0T t := by
  have h1' : t + 1 ≠ 0 := by
    intro h; apply h1; linear_combination h
  unfold f cT x0T x1T x2T
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem sum01 (t : ℚ) (h0 : t ≠ 0) (h1 : t ≠ -1) : x0T t + x1T t = t := by
  have h1' : t + 1 ≠ 0 := by
    intro h; apply h1; linear_combination h
  unfold x0T x1T
  field_simp
  ring

theorem ne01 (t : ℚ) (h0 : t ≠ 0) (h1 : t ≠ -1) : x1T t ≠ x0T t := by
  have h1' : t + 1 ≠ 0 := by
    intro h; apply h1; linear_combination h
  intro h
  have e : x0T t - x1T t = (t ^ 2 + t + 1) / (t * (t + 1)) := by
    unfold x0T x1T
    field_simp
    ring
  rw [h, sub_self] at e
  rcases div_eq_zero_iff.mp e.symm with h2 | h2
  · nlinarith [sq_nonneg (t + 1 / 2)]
  · exact mul_ne_zero h0 h1' h2

theorem period_facts (c x0 : ℚ) (h : Function.minimalPeriod (f c) x0 = 3) :
    f c (f c (f c x0)) = x0 ∧ f c x0 ≠ x0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hper, hfix⟩ := Function.minimalPeriod_eq_prime_iff.mp h
  refine ⟨?_, fun h' => hfix h'⟩
  have := hper
  simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply'] using this

theorem solve :
    (∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
      x₀ + f c x₀ ≠ 0 ∧ x₀ + f c x₀ ≠ -1 ∧
        x₀ + f c (f c x₀) = -1 / (1 + (x₀ + f c x₀))) ∧
    (∀ t : ℚ, t ≠ 0 → t ≠ -1 →
      Function.minimalPeriod (f (cT t)) (x0T t) = 3 ∧ f (cT t) (x0T t) = x1T t ∧
        f (cT t) (x1T t) = x2T t ∧ f (cT t) (x2T t) = x0T t) ∧
    (∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
      ∃! t : ℚ, t ≠ 0 ∧ t ≠ -1 ∧ c = cT t ∧ x₀ = x0T t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c x0 h
    obtain ⟨h3, hne⟩ := period_facts c x0 h
    obtain ⟨a1, a2, a3, -, -⟩ := alg c x0 (f c x0) (f c (f c x0)) rfl rfl h3.symm hne
    exact ⟨a1, a2, a3⟩
  · intro t h0 h1
    obtain ⟨e1, e2, e3⟩ := cycle t h0 h1
    refine ⟨?_, e1, e2, e3⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply Function.minimalPeriod_eq_prime
    · show (f (cT t))^[3] (x0T t) = x0T t
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [e1, e2, e3]
    · intro hfix
      have : f (cT t) (x0T t) = x0T t := hfix
      rw [e1] at this
      exact ne01 t h0 h1 this
  · intro c x0 h
    obtain ⟨h3, hne⟩ := period_facts c x0 h
    obtain ⟨a1, a2, -, a4, a5⟩ := alg c x0 (f c x0) (f c (f c x0)) rfl rfl h3.symm hne
    refine ⟨x0 + f c x0, ⟨a1, a2, a5, a4⟩, ?_⟩
    rintro t ⟨ht0, ht1, hc, hx⟩
    have e1 := (cycle t ht0 ht1).1
    rw [hc, hx, e1, sum01 t ht0 ht1]

end OMA.Period3

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39820.main := OMA.Period3.solve
