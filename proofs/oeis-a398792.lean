import OMAStatements.S_oeis_a398792
import Mathlib

open OMA.S_oeis_a398792

private lemma oc_succ (n r : ℕ) :
    oddCount (n + 1) r = oddCount n r + if (collatz^[n]) r % 2 = 1 then 1 else 0 := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · omega

private lemma c_step (u M : ℕ) :
    collatz (u + 2 * M) = collatz u + (if u % 2 = 1 then 3 else 1) * M := by
  unfold collatz
  by_cases h : u % 2 = 0
  · have h2 : (u + 2 * M) % 2 = 0 := by omega
    have h1 : ¬ u % 2 = 1 := by omega
    rw [if_pos h2, if_pos h, if_neg h1, one_mul]; omega
  · have h1 : u % 2 = 1 := by omega
    have h2 : ¬ (u + 2 * M) % 2 = 0 := by omega
    rw [if_neg h2, if_neg h, if_pos h1]; omega

private lemma terras (x n : ℕ) :
    ∀ m : ℕ,
      (collatz^[n]) (x + 2 ^ n * m) = (collatz^[n]) x + 3 ^ oddCount n x * m ∧
      oddCount n (x + 2 ^ n * m) = oddCount n x := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    intro m
    have hp : x + 2 ^ (n + 1) * m = x + 2 ^ n * (2 * m) := by ring
    rcases ih (2 * m) with ⟨hit, hod⟩
    have hu : (collatz^[n]) (x + 2 ^ (n + 1) * m) =
        (collatz^[n]) x + 2 * (3 ^ oddCount n x * m) := by rw [hp, hit]; ring
    have hpar : (collatz^[n]) (x + 2 ^ (n + 1) * m) % 2 = (collatz^[n]) x % 2 := by omega
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hu, c_step, oc_succ]
      by_cases hx : (collatz^[n]) x % 2 = 1
      · simp [hx]; ring
      · simp [hx]
    · rw [oc_succ, oc_succ, hpar, hp, hod]

private abbrev g (n r : ℕ) : Prop :=
  (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1)

private lemma g_succ {n r : ℕ} (h : g n r) : g (n + 1) r :=
  ⟨by simp only [Function.iterate_succ_apply', h.1], by rw [oc_succ, oc_succ, h.1, h.2]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := by
  intro n
  change 2 * ((Finset.range (2 ^ n)).filter (g n)).card ≤
    ((Finset.range (2 ^ (n + 1))).filter (g (n + 1))).card
  set S := (Finset.range (2 ^ n)).filter (g n)
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hsub : S ∪ S.image (· + 2 ^ n) ⊆ (Finset.range (2 ^ (n + 1))).filter (g (n + 1)) := by
    intro z hz
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hz ⊢
    rcases hz with ⟨hr, hg⟩ | ⟨r, ⟨hr, hit, hod⟩, rfl⟩
    · exact ⟨by omega, g_succ hg⟩
    · obtain ⟨h1, h2⟩ := terras r n 1
      obtain ⟨h3, h4⟩ := terras (r + 1) n 1
      have hr1 : r + 2 ^ n = r + 2 ^ n * 1 := by omega
      have hr2 : r + 2 ^ n + 1 = r + 1 + 2 ^ n * 1 := by omega
      exact ⟨by omega, g_succ ⟨by rw [hr2, hr1, h1, h3, hit, hod], by rw [hr2, hr1, h2, h4, hod]⟩⟩
  have hdisj : Disjoint S (S.image (· + 2 ^ n)) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx hy
    rcases hy with ⟨y, -, rfl⟩; omega
  have hinj : Function.Injective (· + 2 ^ n) := fun a b (h : a + 2 ^ n = b + 2 ^ n) => by omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S hinj] at hc
  omega
