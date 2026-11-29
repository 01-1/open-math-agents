import OMAStatements.S_oeis_a125731

/-!
For a prospective target n, run the allowed moves backwards by replacing it
with (w*n-1)/3, where w is the least of 1,2,4,8 that keeps the predecessor
integral and prime to 3. Starting on a residue class modulo 243, the first
four replacements act on the whole arithmetic progression by affine maps.
In 156 of the 162 admissible classes one of those maps gives strict descent.
-/
namespace OMA.R_oeis_a125731_R1

open OMA.S_oeis_a125731 Relation

private theorem halve_pow (e n : ℕ) : ReflTransGen Step (2 ^ e * n) n := by
  induction e with
  | zero => simpa only [pow_zero, one_mul] using (ReflTransGen.refl : ReflTransGen Step n n)
  | succ e ih =>
    rw [pow_succ', mul_assoc]
    exact ih.head (Or.inr ⟨even_two_mul _, by omega⟩)

private theorem affine_step (s b u v e t : ℕ)
    (hs : 3 * u = 2 ^ e * s) (hb : 3 * v + 1 = 2 ^ e * b) :
    ReflTransGen Step (u*t+v) (s*t+b) := by
  have he : 3 * (u*t+v) + 1 = 2 ^ e * (s*t+b) := by
    linear_combination t * hs + hb
  exact (halve_pow e _).head (Or.inl he.symm)

/-- Every member of a certified progression has a positive smaller
predecessor not divisible by 3. No reachability conjecture is assumed. -/
theorem descent (n : ℕ) (hn : ¬ 3 ∣ n)
    (hex : n % 243 ∉ [1, 41, 122, 149, 176, 203]) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
  let scale (b : ℕ) := if b % 9 ∈ [4,7] then 1 else if b % 9 ∈ [2,8] then 2
    else if b % 9 = 1 then 4 else 8
  let advance (p : ℕ × ℕ) := (scale p.2 * p.1 / 3, (scale p.2 * p.2 - 1) / 3)
  let state (r j : ℕ) := advance^[j] (243, r)
  have table : ∀ r : Fin 243, ¬ 3 ∣ r.val → r.val ∉ [1,41,122,149,176,203] →
      (∀ j : Fin 4, ∃ e : Fin 4,
        3 * (state r (j.val+1)).1 = 2 ^ e.val * (state r j).1 ∧
        3 * (state r (j.val+1)).2 + 1 = 2 ^ e.val * (state r j).2) ∧
      ∃ j : Fin 5, (state r j).1 ≤ 243 ∧ 0 < (state r j).2 ∧
        (state r j).2 < r ∧ 3 ∣ (state r j).1 ∧ ¬ 3 ∣ (state r j).2 := by
    decide +kernel
  let r : Fin 243 := ⟨n % 243, Nat.mod_lt _ (by decide)⟩
  let t := n / 243
  have hn' : n = 243*t+r.val := by dsimp [t,r]; omega
  obtain ⟨steps, j, hs, hb, hlt, hdiv, hunit⟩ := table r (by omega) hex
  let val (k : ℕ) := (state r k).1 * t + (state r k).2
  have path (k : ℕ) (hk : k ≤ 4) : ReflTransGen Step (val k) n := by
    induction k with
    | zero => change ReflTransGen Step (243*t+r.val) n; rw [← hn']
    | succ k ih =>
      obtain ⟨e, he, he'⟩ := steps ⟨k, by omega⟩
      exact (affine_step _ _ _ _ e t he he').trans (ih (by omega))
  refine ⟨val j, ?_, ?_, ?_, path j (by omega)⟩
  · dsimp [val]; omega
  · unfold val
    have := Nat.mul_le_mul_right t hs
    omega
  · exact fun h => hunit ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdiv t)).mpr h)

/-- Descent in the exceptional class containing the starting value. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 243 = 1 →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

/-- Descent in the five exceptional classes congruent to 2 modulo 3. -/
def H2 : Prop := ∀ n : ℕ, n % 243 ∈ [41, 122, 149, 176, 203] →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a125731.main := by
  intro h1 h2
  have extend {m n : ℕ} (path : ReflTransGen Step m n)
      (hm : ∃ k, m ∈ reach k) : ∃ k, n ∈ reach k := by
    induction path with
    | refl => exact hm
    | tail _ h ih => obtain ⟨k, hk⟩ := ih; exact ⟨k+1, _, hk, h⟩
  have result (n : ℕ) (hn : 0 < n) (h3 : ¬ 3 ∣ n) : ∃ k, n ∈ reach k := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases base : n = 1
      · exact ⟨0, base⟩
      have h : ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n := by
        by_cases hfirst : n % 243 = 1
        · exact h1 n (by omega) hfirst
        by_cases hrest : n % 243 ∈ [41,122,149,176,203]
        · exact h2 n hrest
        exact descent n h3 (by simpa only [List.mem_cons, not_or] using And.intro hfirst hrest)
      obtain ⟨m, hm, hmn, hm3, path⟩ := h
      exact extend path (ih m hmn hm hm3)
  intro n hn h3
  simp [a, result n hn h3]

end OMA.R_oeis_a125731_R1
