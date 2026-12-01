import OMAStatements.S_mo_408765

open Finset OMA.S_mo_408765

namespace OMA.X_mo_408765

noncomputable def required {w : ℕ} (p : Tour w) : Finset (Fin (w + 1)) := by
  classical
  exact univ.filter fun x => ∃ i : Fin w, p i.succ < p i.castSucc ∧ p i.castSucc = x

lemma mem_required {w : ℕ} (p : Tour w) (x : Fin (w + 1)) :
    x ∈ required p ↔ ∃ i : Fin w, p i.succ < p i.castSucc ∧ p i.castSucc = x := by
  classical
  simp [required]

lemma first_iff {w : ℕ} (S : Finset (Fin (w + 1))) (p : Tour w) :
    First S p ↔ required p ⊆ S := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := (mem_required p x).1 hx
    exact h i hi
  · intro h i hi
    exact h ((mem_required p _).2 ⟨i, hi, rfl⟩)

lemma second_iff {w : ℕ} (B : Finset (Fin (w + 1))) (p : Tour w) :
    Second B p ↔ B = required p := by
  have hlast : p (Fin.last w) ∉ required p := by
    intro h
    obtain ⟨i, _, hi⟩ := (mem_required p _).1 h
    exact Fin.castSucc_ne_last i (p.injective hi)
  have hstep (i : Fin w) :
      p i.castSucc ∈ required p ↔ p i.succ < p i.castSucc := by
    constructor
    · intro h
      obtain ⟨j, hj, he⟩ := (mem_required p _).1 h
      obtain rfl := Fin.castSucc_injective _ (p.injective he)
      exact hj
    · intro h
      exact (mem_required p _).2 ⟨i, h, rfl⟩
  constructor
  · rintro ⟨hb, hs⟩
    ext x
    obtain ⟨j, rfl⟩ := p.surjective x
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [hb, hlast]
    · exact (hs i).symm.trans (hstep i).symm
  · rintro rfl
    exact ⟨hlast, fun i => (hstep i).symm⟩

lemma alternating {α : Type*} [DecidableEq α] (B D : Finset α) :
    (∑ S ∈ B.powerset, (-1 : ℤ) ^ (B.card - S.card) *
      (if D ⊆ S then 1 else 0)) = if B = D then 1 else 0 := by
  by_cases hd : D ⊆ B
  · let f (i : α) : ℤ := if i ∈ D then 0 else -1
    have hterm (S : Finset α) (hS : S ∈ B.powerset) :
        (-1 : ℤ) ^ (B.card - S.card) * (if D ⊆ S then 1 else 0) =
          ∏ i ∈ B \ S, f i := by
      by_cases hs : D ⊆ S
      · rw [if_pos hs, mul_one, ← card_sdiff_of_subset (mem_powerset.1 hS)]
        rw [Finset.prod_eq_pow_card]
        intro i hi
        exact if_neg (fun hiD => (mem_sdiff.1 hi).2 (hs hiD))
      · obtain ⟨i, hi, hiS⟩ := not_subset.1 hs
        rw [if_neg hs, mul_zero, Finset.prod_eq_zero (mem_sdiff.2 ⟨hd hi, hiS⟩)]
        simp [f, hi]
    rw [sum_congr rfl hterm]
    rw [show (∑ S ∈ B.powerset, ∏ i ∈ B \ S, f i) =
        ∏ i ∈ B, (1 + f i) by simpa using (Finset.prod_add (fun _ => (1 : ℤ)) f B).symm]
    by_cases hBD : B = D
    · subst D
      simp only [if_pos rfl]
      apply Finset.prod_eq_one
      intro i hi
      simp [f, hi]
    · have hnot : ¬ B ⊆ D := fun h => hBD (Subset.antisymm h hd)
      obtain ⟨i, hi, hiD⟩ := not_subset.1 hnot
      rw [if_neg hBD]
      exact Finset.prod_eq_zero hi (by simp [f, hiD])
  · rw [if_neg (fun h => hd h.ge)]
    apply sum_eq_zero
    intro S hS
    rw [if_neg (fun h => hd (h.trans (mem_powerset.1 hS))), mul_zero]

lemma count_as_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Nat.card {x // P x} : ℤ) = ∑ x : α, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole]

end OMA.X_mo_408765

open OMA.X_mo_408765

theorem OMA.solution : type_of% @OMA.S_mo_408765.main := by
  classical
  intro w B
  constructor
  · intro p
    simp only [second_iff, first_iff]
    constructor
    · rintro rfl
      exact ⟨required p, ⟨Subset.rfl, Subset.rfl⟩, fun S hs => Subset.antisymm hs.1 hs.2⟩
    · rintro ⟨S, ⟨hS, hD⟩, huniq⟩
      exact (huniq _ ⟨Subset.rfl, hD.trans hS⟩).trans (huniq _ ⟨hD.trans hS, Subset.rfl⟩).symm
  · simp only [firstCount, count_as_sum, first_iff, second_iff, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => (alternating B (required p)).symm
