import OMAStatements.S_oeis_a229140
import Mathlib

/-!
# A229140: the values between two zeros are not always distinct

`A001481(216) = 625 = 25²` and `A001481(233) = 676 = 26²` are consecutive zeros of `a`, because
no square lies strictly between them. Between them, `A001481(218) = 628 = 12² + 22²` and
`A001481(231) = 673 = 12² + 23²` both have smallest part `12`, so `a(218) = a(231) = 12`.
This refutes the conjecture.

The four values of `A001481 = nth IsSumTwoSq` come from `Nat.nth_count`. The counts below
`625, 628, 673, 676` are computed by the kernel with a Bool test of being a sum of two squares (parts `≤ 26`), evaluated by `Nat.count`.
Every index strictly between `216` and `233` maps strictly between `625` and `676`, by strict
monotonicity of `nth`, and hence to a non-square.
-/

namespace OMA.P229140

open OMA.S_oeis_a229140

/-- Bitmask of the squares `j²`, `j ≤ 26`. -/
def SQ : ℕ := 313528531882070055199300414648546583974306758869583967722302530876707776107410894704490424775373696435003902167831408135029589618766105162644068346441516486134961950100628333406956646427862304765612458515

/-- Square test below `729`, one bit lookup. -/
def isSq (x : ℕ) : Bool := SQ.testBit x

set_option maxRecDepth 100000 in
lemma isSq_table : ∀ x < 729, isSq x = (List.range 27).any fun j => j * j == x := by
  decide +kernel

lemma isSq_iff {x : ℕ} (hx : x < 729) : isSq x = true ↔ ∃ j, j * j = x := by
  rw [isSq_table x hx]
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨j, -, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, h⟩; exact ⟨j, by nlinarith, h⟩

/-- Kernel-friendly test for being a sum of two squares, correct below `729`. -/
def isS (m : ℕ) : Bool :=
  (List.range 27).any fun k => decide (k * k ≤ m) && isSq (m - k * k)

lemma isS_iff {m : ℕ} (hm : m < 729) : isS m = true ↔ IsSumTwoSq m := by
  unfold isS
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, -, hk, hs⟩
    obtain ⟨j, hj⟩ := (isSq_iff (by omega)).1 hs
    exact ⟨k, j, by rw [sq, sq]; omega⟩
  · rintro ⟨k, l, h⟩
    refine ⟨k, by nlinarith, by nlinarith, (isSq_iff (by omega)).2 ⟨l, ?_⟩⟩
    rw [sq, sq] at h
    omega

lemma infinite : (Set.ofPred IsSumTwoSq).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => n ^ 2)
    (Nat.pow_left_injective (by norm_num)) fun n => ⟨0, n, by ring⟩

open Classical in
lemma count_eq : ∀ n, n ≤ 729 → Nat.count IsSumTwoSq n = Nat.count (fun m => isS m = true) n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    congr 1
    by_cases h : IsSumTwoSq n
    · rw [if_pos h, if_pos ((isS_iff (by omega)).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((isS_iff (by omega)).1 h'))]

set_option maxRecDepth 100000 in
lemma c625 : Nat.count (fun m => isS m = true) 625 = 215 := by decide +kernel
lemma c628 : Nat.count (fun m => isS m = true) 628 = 217 := by
  rw [show 628 = 625 + 3 from rfl, Nat.count_add, c625]
  decide +kernel
lemma c673 : Nat.count (fun m => isS m = true) 673 = 230 := by
  rw [show 673 = 625 + 48 from rfl, Nat.count_add, c625]
  decide +kernel
lemma c676 : Nat.count (fun m => isS m = true) 676 = 232 := by
  rw [show 676 = 625 + 51 from rfl, Nat.count_add, c625]
  decide +kernel

open Classical in
lemma A_val {n m : ℕ} (hm : m < 729) (hS : IsSumTwoSq m)
    (hc : Nat.count (fun m => isS m = true) m = n - 1) (hn : 1 ≤ n) : A001481 n = m := by
  unfold A001481
  rw [← hc, ← count_eq m (by omega)]
  exact Nat.nth_count hS

lemma A216 : A001481 216 = 625 := A_val (by norm_num) ⟨0, 25, by norm_num⟩ c625 (by norm_num)
lemma A218 : A001481 218 = 628 := A_val (by norm_num) ⟨12, 22, by norm_num⟩ c628 (by norm_num)
lemma A231 : A001481 231 = 673 := A_val (by norm_num) ⟨12, 23, by norm_num⟩ c673 (by norm_num)
lemma A233 : A001481 233 = 676 := A_val (by norm_num) ⟨0, 26, by norm_num⟩ c676 (by norm_num)

lemma a_zero_of {n m : ℕ} (hA : A001481 n = m) (l : ℕ) (hl : l ^ 2 = m) : a n = 0 := by
  unfold a
  rw [hA]
  exact Nat.sInf_eq_zero.2 (Or.inl ⟨l, by simpa using hl⟩)

lemma a_twelve {n m : ℕ} (hA : A001481 n = m) (l : ℕ) (hl : 12 ^ 2 + l ^ 2 = m) (hm : m < 729)
    (hsmall : ∀ k < 12, ∀ l < 27, k ^ 2 + l ^ 2 ≠ m) : a n = 12 := by
  unfold a
  rw [hA]
  have h12 : 12 ∈ {k : ℕ | ∃ l : ℕ, k ^ 2 + l ^ 2 = m} := ⟨l, hl⟩
  apply le_antisymm (Nat.sInf_le h12)
  apply le_csInf ⟨12, h12⟩
  rintro k ⟨l', hl'⟩
  by_contra hk
  push Not at hk
  exact hsmall k hk l' (by nlinarith) hl'

lemma between {t : ℕ} (h1 : 216 < t) (h2 : t < 233) : a t ≠ 0 := by
  have hmono := Nat.nth_strictMono infinite
  have hlo : A001481 216 < A001481 t := by
    unfold A001481; exact hmono (by omega)
  have hhi : A001481 t < A001481 233 := by
    unfold A001481; exact hmono (by omega)
  rw [A216] at hlo
  rw [A233] at hhi
  intro h0
  have hmem : A001481 t ∈ Set.ofPred IsSumTwoSq := by
    unfold A001481; exact Nat.nth_mem_of_infinite infinite _
  obtain ⟨k0, l0, hkl⟩ := hmem
  have hne : {k : ℕ | ∃ l : ℕ, k ^ 2 + l ^ 2 = A001481 t}.Nonempty := ⟨k0, l0, hkl⟩
  have := Nat.sInf_mem hne
  unfold a at h0
  rw [h0] at this
  obtain ⟨l, hl⟩ := this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hl
  have : 25 < l := by nlinarith
  have : l < 26 := by nlinarith
  omega

theorem not_main : ¬ ∀ z1 z2 : ℕ, 1 ≤ z1 → z1 < z2 → a z1 = 0 → a z2 = 0 →
      (∀ t, z1 < t → t < z2 → a t ≠ 0) →
      ∀ i j : ℕ, z1 < i → i < j → j < z2 → a i ≠ a j := by
  intro h
  have h218 : a 218 = 12 := a_twelve A218 22 (by norm_num) (by norm_num) (by decide)
  have h231 : a 231 = 12 := a_twelve A231 23 (by norm_num) (by norm_num) (by decide)
  exact h 216 233 (by norm_num) (by norm_num) (a_zero_of A216 25 (by norm_num))
    (a_zero_of A233 26 (by norm_num)) (fun t h1 h2 => between h1 h2) 218 231
    (by norm_num) (by norm_num) (by norm_num) (h218.trans h231.symm)

end OMA.P229140

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229140.main) := OMA.P229140.not_main
