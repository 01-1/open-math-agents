import OMAStatements.S_oeis_a257915

/-!
Counterexample: `a(1) = 2`, `d(1) = 0`. Step 1 only moves to `a(k) + h` with `h > 1 - a(k)`,
that is to a value at least `2`, and Step 2 moves up, so every term is at least `2`.
Hence `1` is never a term, although the conjecture asks for all positive integers.
-/

namespace R257915
open OMA.S_oeis_a257915

theorem key (a c : ℤ) (o1 o2 : Option ℤ) (h1 : ∀ x ∈ o1, 2 ≤ a + x)
    (h2 : ∀ x ∈ o2, 1 ≤ x) (hc : 1 ≤ c) (ha : 2 ≤ a) : 2 ≤ a + o1.getD (o2.getD c) := by
  cases o1 with
  | some x => exact h1 x rfl
  | none =>
    cases o2 with
    | some y => have := h2 y rfl; simp; omega
    | none => simp; omega

theorem step_ge (s : History) (hs : 2 ≤ s.a) : 2 ≤ (step s).a := by
  unfold step
  dsimp only
  apply key s.a _ _ _ _ _ _ hs
  · intro x hx
    have hm := List.mem_of_find?_eq_some hx
    simp only [List.mem_map, List.mem_range] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    omega
  · intro x hx
    have hm := List.mem_of_find?_eq_some hx
    simp only [List.mem_map, List.mem_range] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    omega
  · omega

theorem orbit_ge : ∀ n, 2 ≤ (orbit 2 0 n).a
  | 0 => by simp [orbit]
  | n + 1 => step_ge _ (orbit_ge n)

end R257915

open OMA.S_oeis_a257915 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257915.main) := by
  intro h
  have h1 : (1 : ℤ) ∈ Set.range (fun n => (orbit 2 0 n).a) := by
    rw [(h 2 0).1.2]
    simp
  obtain ⟨n, hn⟩ := h1
  have := R257915.orbit_ge n
  simp only at hn
  omega
