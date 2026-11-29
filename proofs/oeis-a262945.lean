import OMAStatements.S_oeis_a262945
import Mathlib

namespace A262945Counterexample

/-- Triangular numbers k(k+1)/2. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Pentagonal numbers k(3k-1)/2 (truncated subtraction, as in the statement). -/
def pent (k : ℕ) : ℕ := k * (3 * k - 1) / 2

lemma tri_mono : Monotone tri := by
  intro a b h
  unfold tri
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

lemma pent_mono : Monotone pent := by
  intro a b h
  unfold pent
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 h) 1))

/-- Fuel-bounded bisection: a guess for the largest m with f m ≤ r. Its output is checked
afterwards, so nothing about its correctness is needed. -/
def bs (f : ℕ → ℕ) (r lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if f ((lo + hi) / 2) ≤ r then bs f r ((lo + hi) / 2) hi fuel
    else bs f r lo ((lo + hi) / 2) fuel

/-- r lies strictly between two consecutive values of f, at the guessed position. -/
def gap (f : ℕ → ℕ) (r : ℕ) : Bool :=
  let m := bs f r 0 1024 12
  decide (f m < r) && decide (r < f (m + 1))

lemma gap_sound (f : ℕ → ℕ) (hf : Monotone f) (r : ℕ) (h : gap f r = true) (k : ℕ) :
    f k ≠ r := by
  unfold gap at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro hk
  rcases Nat.lt_or_ge (bs f r 0 1024 12) k with hlt | hge
  · have := hf (show bs f r 0 1024 12 + 1 ≤ k from hlt)
    omega
  · have := hf hge
    omega

def N : ℕ := 254702

/-- Every pair other than (21, 28) leaves a remainder that is neither triangular nor pentagonal. -/
def checkAll : Bool :=
  (List.range 23).all fun x => (List.range 357).all fun y =>
    !(decide (x ^ 4 + 2 * y ^ 2 ≤ N)) || (x == 21 && y == 28) ||
      (gap tri (N - x ^ 4 - 2 * y ^ 2) && gap pent (N - x ^ 4 - 2 * y ^ 2))

lemma checkAll_eq : checkAll = true := by decide +kernel

lemma no_rep (x y : ℕ) (hx : x < 23) (hy : y < 357) (hle : x ^ 4 + 2 * y ^ 2 ≤ N)
    (hne : ¬ (x = 21 ∧ y = 28)) :
    gap tri (N - x ^ 4 - 2 * y ^ 2) = true ∧ gap pent (N - x ^ 4 - 2 * y ^ 2) = true := by
  have h := checkAll_eq
  unfold checkAll at h
  rw [List.all_eq_true] at h
  have h1 := h x (List.mem_range.mpr hx)
  rw [List.all_eq_true] at h1
  have h2 := h1 y (List.mem_range.mpr hy)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    beq_iff_eq] at h2
  rcases h2 with (h2 | h2) | h2
  · exact absurd hle h2
  · exact absurd h2 hne
  · exact h2

lemma set_eq : {t : ℕ × ℕ | OMA.S_oeis_a262945.P N t.1 t.2} = {(21, 28)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk⟩
    have hle : x ^ 4 + 2 * y ^ 2 ≤ N := by
      rcases hk with hk | hk <;> omega
    have hx : x < 23 := by
      by_contra! hx
      have : 23 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx 4
      unfold N at hle
      omega
    have hy : y < 357 := by
      by_contra! hy
      have : 357 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
      unfold N at hle
      omega
    by_contra hne
    obtain ⟨ht, hp⟩ := no_rep x y hx hy hle hne
    rcases hk with hk | hk
    · exact gap_sound tri tri_mono _ ht k (by unfold tri; omega)
    · exact gap_sound pent pent_mono _ hp k (by unfold pent; omega)
  · rintro ⟨rfl, rfl⟩
    exact ⟨342, Or.inl (by unfold N; norm_num)⟩

lemma a_eq : OMA.S_oeis_a262945.a N = 1 := by
  unfold OMA.S_oeis_a262945.a
  rw [set_eq, Set.ncard_singleton]

end A262945Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262945.main) := by
  intro h
  have hmem := (h A262945Counterexample.N).2 A262945Counterexample.a_eq
  unfold A262945Counterexample.N at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega
