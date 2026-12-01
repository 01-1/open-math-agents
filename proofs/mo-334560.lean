import OMAStatements.S_mo_334560
import Mathlib
open OMA.S_mo_334560
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {N : ℕ}
private theorem pick_spec (f : List (Fin N) → K) (l : List (List (Fin N))) : (pick f l = [] ∨ pick f l ∈ l) ∧ f (pick f l) ≤ f [] ∧ ∀ a ∈ l, f (pick f l) ≤ f a := by
  induction l with
  | nil => simp [pick]
  | cons a l ih =>
    simp only [pick, List.mem_cons]
    split <;> rename_i h
    · refine ⟨Or.inr (Or.inl rfl), h.trans ih.2.1, ?_⟩
      intro x hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact h.trans (ih.2.2 x hx)
    · refine ⟨ih.1.imp_right Or.inr, ih.2.1, ?_⟩
      intro x hx
      rcases hx with rfl | hx
      · exact le_of_not_ge h
      · exact ih.2.2 x hx
private theorem solve (p c : Fin N → K) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) (s : Finset (Fin N)) : valid s n (plan p c n s) ∧ ∀ u, valid s n u → V p c (plan p c n s) ≤ V p c u := by
  induction n generalizing s with
  | zero =>
    refine ⟨by simp [valid, plan], ?_⟩
    intro u hu
    have : u = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu.2.1)
    simp [this, plan]
  | succ k ih =>
    let branch := fun i : Fin N => i :: plan p c k (s.erase i)
    let l := ((List.finRange N).filter (fun i => decide (i ∈ s))).map branch
    change valid s (k+1) (pick (V p c) l) ∧ _
    have spec := pick_spec (V p c) l
    constructor
    · rcases spec.1 with h | h
      · simp [h, valid]
      · obtain ⟨i, hi, he⟩ := List.mem_map.mp h
        have his : i ∈ s := of_decide_eq_true (List.mem_filter.mp hi).2
        rw [← he]
        have ht := (ih (s.erase i)).1
        refine ⟨List.nodup_cons.mpr ⟨?_, ht.1⟩, Nat.succ_le_succ ht.2.1, ?_⟩
        · intro hm
          exact Finset.notMem_erase i s (ht.2.2 i hm)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact his
          · exact Finset.mem_of_mem_erase (ht.2.2 x hx)
    · intro u hu
      change V p c (pick (V p c) l) ≤ _
      cases u with
      | nil => exact spec.2.1
      | cons i t =>
        have hi := hu.2.2 i List.mem_cons_self
        have hb : branch i ∈ l := List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩
        apply (spec.2.2 _ hb).trans
        change c i + (1 - p i) * _ ≤ c i + (1 - p i) * V p c t
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hp i).2)) _
        apply (ih (s.erase i)).2
        refine ⟨(List.nodup_cons.mp hu.1).2, Nat.le_of_succ_le_succ hu.2.1, ?_⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hu.1).1 (e ▸ hx), hu.2.2 x (List.mem_cons_of_mem _ hx)⟩
theorem OMA.solution : type_of% @OMA.S_mo_334560.main := by
  intro K _ _ _ N p c hp _ n
  exact solve p c hp n _
