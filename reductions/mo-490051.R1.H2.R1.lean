import OMAReductions.R_mo_490051_R1

/-!
The weighted inequality holds whenever the family contains a member of
size one or two. For a two-element member {a,b}, sets containing both
have total weight 2|A|, sets containing neither need 2(|A|+1), and sets
containing exactly one need one unit. Joining into the family of sets
containing both pays these three costs by injections.

It also holds if every nonempty member has size greater than n/2.
Averaging over ground elements makes each nonempty member contribute
positively. The full ground set pays the possible empty-set contribution.

Consequently the entire problem holds for n ≤ 5. The remaining
possibilities have a three-element member or have minimum nonempty
member size at least four, with at least one member no larger than n/2.
-/

open Finset

namespace OMA.R_mo_490051_R1_H2_R1

private theorem sum_le_join_image {α : Type*} [DecidableEq α]
    (S T : Finset (Finset α)) (B : Finset α)
    (disjoint : ∀ A ∈ S, Disjoint A B)
    (closed : ∀ A ∈ S, A ∪ B ∈ T) (f g : Finset α → ℕ)
    (weight : ∀ A ∈ S, f A ≤ g (A ∪ B)) :
    ∑ A ∈ S, f A ≤ ∑ C ∈ T, g C := by
  let join (A : Finset α) := A ∪ B
  have recover {A : Finset α} (hA : A ∈ S) : join A \ B = A := by
    ext x
    simp only [join, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hb⟩
      · exact hx
      · exact (hb hx).elim
    · intro hx
      exact ⟨Or.inl hx, fun hb => disjoint_left.mp (disjoint A hA) hx hb⟩
  have hinj : Set.InjOn join (↑S : Set (Finset α)) := by
    intro A hA C hC h
    rw [← recover hA, ← recover hC, h]
  have hsub : S.image join ⊆ T := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
    exact closed A hA
  calc
    ∑ A ∈ S, f A ≤ ∑ A ∈ S, g (join A) := sum_le_sum weight
    _ = ∑ C ∈ S.image join, g C := (sum_image hinj).symm
    _ ≤ ∑ C ∈ T, g C := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem balance_iff {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (a : α) :
    0 ≤ (∑ A ∈ F, if a ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)) ↔
      (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card := by
  have eq : (∑ A ∈ F, if a ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)) =
      (∑ A ∈ F.filter (a ∈ ·), (A.card : ℤ)) -
      ∑ A ∈ F.filter (a ∉ ·), ((A.card : ℤ) + 1) := by
    simp only [sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases h : a ∈ A <;> simp [h]
  rw [eq, sub_nonneg]
  exact_mod_cast (Iff.rfl :
    (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card ↔
      (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card)

private theorem pair_witness {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {a b : α} (hne : a ≠ b)
    (hp : ({a, b} : Finset α) ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let bal (k : α) : ℤ := ∑ A ∈ F, if k ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)
  let both := F.filter fun A => a ∈ A ∧ b ∈ A
  let neither := F.filter fun A => a ∉ A ∧ b ∉ A
  let justA := F.filter fun A => a ∈ A ∧ b ∉ A
  let justB := F.filter fun A => a ∉ A ∧ b ∈ A
  have pair_size : ({a, b} : Finset α).card = 2 := by simp [hne]

  have add_neither : ∑ A ∈ neither, (A.card + 1) ≤ ∑ A ∈ both, (A.card - 1) := by
    have hdis (A) (hA : A ∈ neither) : Disjoint A ({a, b} : Finset α) := by
      have h := (mem_filter.mp hA).2
      refine disjoint_left.mpr (fun x hx hmem => ?_)
      rcases (mem_insert.mp hmem) with rfl | hmem
      · exact h.1 hx
      · exact h.2 (mem_singleton.mp hmem ▸ hx)
    refine sum_le_join_image neither both {a, b} hdis ?_ _ _ ?_
    · intro A hA
      exact mem_filter.mpr ⟨closed A (mem_filter.mp hA).1 _ hp, by simp, by simp⟩
    · intro A hA
      rw [card_union_of_disjoint (hdis A hA), pair_size]
      omega

  have count_justA : justA.card ≤ both.card := by
    have bound := sum_le_join_image justA both ({b} : Finset α)
      (fun A hA => by simpa using (mem_filter.mp hA).2.2)
      (fun A hA => by
        have joined := closed A (mem_filter.mp hA).1 _ hp
        have hmem := (mem_filter.mp hA).2.1
        have eq : A ∪ ({b} : Finset α) = A ∪ {a, b} := by
          ext x
          simp only [mem_union, mem_singleton, mem_insert]
          constructor
          · tauto
          · rintro (hx | rfl | hx)
            · exact Or.inl hx
            · exact Or.inl hmem
            · exact Or.inr hx
        exact mem_filter.mpr ⟨eq ▸ joined, by simp [hmem], by simp⟩)
      (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl)
    simpa using bound

  have count_justB : justB.card ≤ both.card := by
    have bound := sum_le_join_image justB both ({a} : Finset α)
      (fun A hA => by simpa using (mem_filter.mp hA).2.1)
      (fun A hA => by
        have joined := closed A (mem_filter.mp hA).1 _ hp
        have hmem := (mem_filter.mp hA).2.2
        have eq : A ∪ ({a} : Finset α) = A ∪ {a, b} := by
          ext x
          simp only [mem_union, mem_singleton, mem_insert]
          constructor
          · tauto
          · rintro (hx | hx | rfl)
            · exact Or.inl hx
            · exact Or.inr hx
            · exact Or.inl hmem
        exact mem_filter.mpr ⟨eq ▸ joined, by simp, by simp [hmem]⟩)
      (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl)
    simpa using bound

  have sum_sub_one : (∑ A ∈ both, (A.card - 1)) + both.card = ∑ A ∈ both, A.card := by
    calc
      _ = (∑ A ∈ both, (A.card - 1)) + (∑ _A ∈ both, 1) := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro A hA
        have hpos : 0 < A.card := card_pos.mpr ⟨a, (mem_filter.mp hA).2.1⟩
        omega

  have balance_add : bal a + bal b =
      2 * (∑ A ∈ both, (A.card : ℤ)) - 2 * (∑ A ∈ neither, ((A.card : ℤ) + 1))
        - (justA.card : ℤ) - (justB.card : ℤ) := by
    have one_sum (S : Finset (Finset α)) : (∑ _A ∈ S, (1 : ℤ)) = S.card := by simp
    rw [← one_sum justA, ← one_sum justB]
    simp only [bal, both, neither, justA, justB, sum_filter, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb] <;> ring

  have lower : 2 * (∑ A ∈ neither, (A.card + 1)) + justA.card + justB.card ≤
      2 * (∑ A ∈ both, A.card) := by omega
  have lowerZ : 2 * (∑ A ∈ neither, ((A.card : ℤ) + 1)) + justA.card + justB.card ≤
      2 * (∑ A ∈ both, (A.card : ℤ)) := by exact_mod_cast lower
  have nonneg : 0 ≤ bal a + bal b := by rw [balance_add]; omega
  by_cases ha : 0 ≤ bal a
  · exact ⟨a, (balance_iff F a).mp ha⟩
  · have hb : 0 ≤ bal b := by omega
    exact ⟨b, (balance_iff F b).mp hb⟩

private theorem singleton_witness {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {a : α} (hmem : ({a} : Finset α) ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  refine ⟨a, ?_⟩
  refine sum_le_join_image _ _ ({a} : Finset α) ?_ ?_ _ _ ?_
  · intro A hA
    simpa using (mem_filter.mp hA).2
  · intro A hA
    exact mem_filter.mpr ⟨closed A (mem_filter.mp hA).1 _ hmem, by simp⟩
  · intro A hA
    have hdis : Disjoint A ({a} : Finset α) := by simpa using (mem_filter.mp hA).2
    rw [card_union_of_disjoint hdis]
    simp

private theorem top_mem {n : ℕ} {F : Finset (Finset (Fin n))} (hn : 0 < n)
    (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) : univ ∈ F := by
  obtain ⟨A, hA, _⟩ := cover ⟨0, hn⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F card ⟨A, hA⟩
  have eq : (univ : Finset (Fin n)) = S := by
    ext k
    simp only [mem_univ, true_iff]
    obtain ⟨U, hU, hk⟩ := cover k
    have hu : S = S ∪ U := eq_of_subset_of_card_le subset_union_left (hmax _ (closed S hS U hU))
    rw [hu]
    exact mem_union.mpr (Or.inr hk)
  exact eq.symm ▸ hS

/-- Summing all the weighted balances counts a set once per element of the universe. -/
private theorem sum_balance {n : ℕ} (F : Finset (Finset (Fin n))) :
    (∑ k : Fin n, ∑ A ∈ F, if k ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)) =
      ∑ A ∈ F, ((2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) + 1) := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  calc
    _ = (∑ k : Fin n, if k ∈ A then (A.card : ℤ) else 0) -
          ∑ k : Fin n, if k ∉ A then ((A.card : ℤ) + 1) else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases h : k ∈ A <;> simp [h]
    _ = _ := by
      rw [← sum_filter, ← sum_filter]
      have hpart : (univ.filter fun k : Fin n => k ∈ A) = A := by
        ext k
        simp
      have hrest : (univ.filter fun k : Fin n => k ∉ A) = univ \ A := by
        ext k
        simp
      rw [hpart, hrest, sum_const, sum_const, card_sdiff_of_subset (subset_univ A), card_univ,
        Fintype.card_fin]
      have hsize : A.card ≤ n := by simpa using (card_le_univ A)
      simp only [nsmul_eq_mul, Nat.cast_sub hsize]
      ring

private theorem large_members_witness {n : ℕ} (F : Finset (Finset (Fin n))) (hn : 0 < n)
    (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : ∀ A ∈ F, A.Nonempty → n < 2 * A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  classical
  let bal (k : Fin n) : ℤ := ∑ A ∈ F, if k ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)
  let w (A : Finset (Fin n)) : ℤ :=
    (2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) + 1
  have hw {A : Finset (Fin n)} (hA : A ∈ F) (hne : A ≠ ∅) : 0 ≤ w A := by
    have hgap : (n : ℤ) < 2 * (A.card : ℤ) := by
      exact_mod_cast large A hA (nonempty_iff_ne_empty.mpr hne)
    unfold w
    have hmul : 0 ≤ (2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) := by
      apply mul_nonneg
      · omega
      · positivity
    omega
  have hempty : w ∅ = -(n : ℤ) := by simp [w]
  have htop : w univ = (n : ℤ) ^ 2 := by simp [w]; ring
  have hdominates : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have sum_nonneg' : 0 ≤ ∑ A ∈ F, w A := by
    by_cases he : (∅ : Finset (Fin n)) ∈ F
    · have hne : (univ : Finset (Fin n)) ≠ ∅ := by
        exact nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, mem_univ _⟩
      have ht : (univ : Finset (Fin n)) ∈ F.erase (∅ : Finset (Fin n)) :=
        mem_erase.mpr ⟨hne, top_mem hn cover closed⟩
      have hrest : 0 ≤ ∑ A ∈ (F.erase (∅ : Finset (Fin n))).erase univ, w A := by
        apply sum_nonneg
        intro A hA
        obtain ⟨ha, hb⟩ := mem_erase.mp (mem_erase.mp hA).2
        exact hw hb ha
      rw [← sum_erase_add _ _ he, ← sum_erase_add _ _ ht, hempty, htop]
      omega
    · apply sum_nonneg
      intro A hA
      exact hw hA (fun h => he (h ▸ hA))
  by_contra! failure
  have hneg (k : Fin n) : bal k < 0 := by
    exact lt_of_not_ge (fun h => (failure k).not_ge ((balance_iff F k).mp h))
  have hall : (∑ k : Fin n, bal k) < 0 := by
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    exact sum_neg (fun k _ => hneg k) hne
  simp only [bal, sum_balance] at hall
  exact hall.not_ge sum_nonneg'

/-- The remaining case with a member of size three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 6 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ B ∈ F, B.card = 3) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤
      ∑ A ∈ F.filter (k ∈ ·), A.card

/-- The remaining case where all nonempty members have at least four elements. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 4 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card ≤ n) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤
      ∑ A ∈ F.filter (k ∈ ·), A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R1.H2 := by
  intro h1 h2 n F hn cover closed noDisjoint
  by_cases hs : ∃ B ∈ F, B.card = 1
  · obtain ⟨B, hB, hcard⟩ := hs
    obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    exact singleton_witness F closed hB
  by_cases hp : ∃ B ∈ F, B.card = 2
  · obtain ⟨B, hB, hcard⟩ := hp
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hcard
    exact pair_witness F closed hne hB
  by_cases large : ∀ A ∈ F, A.Nonempty → n < 2 * A.card
  · exact large_members_witness F hn cover closed large
  have atLeastThree (A) (hA : A ∈ F) (hne : A.Nonempty) : 3 ≤ A.card := by
    have pos := card_pos.mpr hne
    have neOne : A.card ≠ 1 := fun h => hs ⟨A, hA, h⟩
    have neTwo : A.card ≠ 2 := fun h => hp ⟨A, hA, h⟩
    omega
  push Not at large
  obtain ⟨A, hA, hne, hsmall⟩ := large
  by_cases ht : ∃ B ∈ F, B.card = 3
  · have hbound := atLeastThree A hA hne
    exact h1 n F (by omega) cover closed noDisjoint atLeastThree ht
  · apply h2 n F cover closed noDisjoint ?_ ⟨A, hA, hne, hsmall⟩
    intro B hB hb
    have hbound := atLeastThree B hB hb
    have hneq : B.card ≠ 3 := fun h => ht ⟨B, hB, h⟩
    omega

end OMA.R_mo_490051_R1_H2_R1
