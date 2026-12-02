import OMAStatements.S_mo_281405
import Mathlib

namespace B3Cox
open OMA.S_mo_281405

lemma swap_lt {n : ℕ} (i : Fin n) (u w : Fin (n + 1)) (h : ¬ ((u = i.castSucc ∧ w = i.succ) ∨ (u = i.succ ∧ w = i.castSucc))) :
    (s i u < s i w ↔ u < w) := by
  unfold s
  simp only [Equiv.swap_apply_def]
  rw [Fin.lt_def, Fin.lt_def]
  have hi : (i.castSucc : Fin (n+1)).val = i.val := rfl
  have hs : (i.succ : Fin (n+1)).val = i.val + 1 := rfl
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

lemma len_step {n : ℕ} (i : Fin n) (v : Equiv.Perm (Fin (n + 1))) :
    (v⁻¹ i.castSucc < v⁻¹ i.succ → length (s i * v) = length v + 1) ∧
    (¬ v⁻¹ i.castSucc < v⁻¹ i.succ → length (s i * v) + 1 = length v) := by
  set a := v⁻¹ i.castSucc with ha
  set b := v⁻¹ i.succ with hb
  have hva : v a = i.castSucc := by simp [ha]
  have hvb : v b = i.succ := by simp [hb]
  have hab : a ≠ b := by
    intro h; have := congrArg v h; rw [hva, hvb] at this
    simp [Fin.ext_iff] at this
  have same : ∀ p q : Fin (n+1), ¬ ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) →
      (s i (v p) < s i (v q) ↔ v p < v q) := by
    intro p q hpq
    apply swap_lt
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · apply hpq; left; exact ⟨v.injective (h1.trans hva.symm), v.injective (h2.trans hvb.symm)⟩
    · apply hpq; right; exact ⟨v.injective (h1.trans hvb.symm), v.injective (h2.trans hva.symm)⟩
  have sia : s i i.castSucc = i.succ := by simp [s]
  have sib : s i i.succ = i.castSucc := by simp [s]
  unfold length
  have hcs : (i.castSucc : Fin (n+1)) < i.succ := Fin.castSucc_lt_succ
  constructor
  · intro hlt
    have : (Finset.univ.filter (fun p : Fin (n+1) × Fin (n+1) => p.1 < p.2 ∧ (s i * v) p.2 < (s i * v) p.1))
        = insert (a, b) (Finset.univ.filter (fun p : Fin (n+1) × Fin (n+1) => p.1 < p.2 ∧ v p.2 < v p.1)) := by
      ext ⟨p, q⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Prod.mk.injEq, Equiv.Perm.mul_apply]
      by_cases hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a)
      · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => ⟨hlt, ?_⟩⟩
          rw [hva, hvb, sia, sib]; exact hcs
        · constructor
          · rintro ⟨h, _⟩; exact absurd h (not_lt.2 hlt.le)
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact absurd h.symm hab
            · exact absurd h (not_lt.2 hlt.le)
      · have h1 := same p q hpq
        have h2 := same q p (by tauto)
        have hp : ¬ (p = a ∧ q = b) := fun h => hpq (Or.inl h)
        constructor
        · rintro ⟨h3, h4⟩; exact Or.inr ⟨h3, by rw [← h2]; exact h4⟩
        · rintro (h | ⟨h3, h4⟩)
          · exact absurd h hp
          · exact ⟨h3, by rw [h2]; exact h4⟩
    rw [this, Finset.card_insert_of_notMem]
    intro hm
    rw [Finset.mem_filter] at hm
    have := hm.2.2
    rw [hva, hvb] at this
    exact absurd this (not_lt.2 hcs.le)
  · intro hge
    have hba : b < a := lt_of_le_of_ne (not_lt.1 hge) hab.symm
    have : (Finset.univ.filter (fun p : Fin (n+1) × Fin (n+1) => p.1 < p.2 ∧ v p.2 < v p.1))
        = insert (b, a) (Finset.univ.filter (fun p : Fin (n+1) × Fin (n+1) => p.1 < p.2 ∧ (s i * v) p.2 < (s i * v) p.1)) := by
      ext ⟨p, q⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Prod.mk.injEq, Equiv.Perm.mul_apply]
      by_cases hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a)
      · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · constructor
          · rintro ⟨h, _⟩; exact absurd h (not_lt.2 hba.le)
          · rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact absurd h hab
            · exact absurd h (not_lt.2 hba.le)
        · refine ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => ⟨hba, ?_⟩⟩
          rw [hva, hvb]; exact hcs
      · have h1 := same p q hpq
        have h2 := same q p (by tauto)
        have hp : ¬ (p = b ∧ q = a) := fun h => hpq (Or.inr h)
        constructor
        · rintro ⟨h3, h4⟩; exact Or.inr ⟨h3, by rw [h2]; exact h4⟩
        · rintro (h | ⟨h3, h4⟩)
          · exact absurd h hp
          · exact ⟨h3, by rw [← h2]; exact h4⟩
    rw [this, Finset.card_insert_of_notMem]
    intro hm
    rw [Finset.mem_filter] at hm
    have := hm.2.2
    simp only [Equiv.Perm.mul_apply] at this
    rw [hva, hvb, sia, sib] at this
    exact absurd this (not_lt.2 hcs.le)

theorem go : ∀ (n : ℕ) (v : Equiv.Perm (Fin (n + 1))),
      (∃ w : Equiv.Perm (Fin (n + 1)),
          ∀ i : Fin n, length (s i * v) = length v + 1 → w = s i * v) ↔
        (Finset.univ.filter (fun i : Fin n => v⁻¹ i.castSucc < v⁻¹ i.succ)).card ≤ 1 := by
  intro n v
  have hiff : ∀ i : Fin n, length (s i * v) = length v + 1 ↔ v⁻¹ i.castSucc < v⁻¹ i.succ := by
    intro i
    constructor
    · intro h
      by_contra hn
      have := (len_step i v).2 hn
      omega
    · exact (len_step i v).1
  have hinj : ∀ i j : Fin n, s i * v = s j * v → i = j := by
    intro i j h
    have h' : s i = s j := mul_right_cancel h
    have e := congrArg (fun f => f i.castSucc) h'
    simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_def] at e
    apply Fin.ext
    split_ifs at e <;> simp_all [Fin.ext_iff] <;> omega
  rw [Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw⟩ i hi j hj
    exact hinj _ _ ((hw i ((hiff i).2 hi)).symm.trans (hw j ((hiff j).2 hj)))
  · intro h
    by_cases hex : ∃ i : Fin n, v⁻¹ i.castSucc < v⁻¹ i.succ
    · obtain ⟨i0, hi0⟩ := hex
      refine ⟨s i0 * v, fun i hi => ?_⟩
      rw [h i ((hiff i).1 hi) i0 hi0]
    · push Not at hex
      exact ⟨1, fun i hi => absurd ((hiff i).1 hi) (not_lt.2 (hex i))⟩

end B3Cox

theorem OMA.solution : type_of% @OMA.S_mo_281405.main := B3Cox.go
