import OMAStatements.S_mo_310129
import Mathlib
open OMA.S_mo_310129
namespace PieceProof
private def extns {n : ℕ} (A : R n → Finset (R n)) (l : List (R n)) (f : R n → R n) := (deals A).filter (fun p => ∀ j, j ∉ l → p j = f j)
private theorem calcCount {n : ℕ} (A : R n → Finset (R n)) (l : List (R n)) (hl : l.Nodup) (f : R n → R n) (s : Finset (R n))
    (hs : ∀ r, r ∈ s ↔ ∀ j, j ∉ l → f j ≠ r)
    (hf : Set.InjOn f {j | j ∉ l}) (ha : ∀ j, j ∉ l → f j ∈ A j) : count A l s = (extns A l f).card := by
  classical
  induction l generalizing f s with
  | nil =>
    have inj : Function.Injective f := fun x y h => hf (by simp) (by simp) h
    let p := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
    have he : extns A [] f = {p} := by
      ext q
      simp only [extns, deals, Finset.mem_filter, Finset.mem_univ, true_and, List.not_mem_nil, Finset.mem_singleton]
      constructor
      · intro h; exact Equiv.ext (fun x => h.2 x (by simp))
      · rintro rfl; exact ⟨(fun j => ha j (by simp)), (fun x hx => rfl)⟩
    simp [count, he]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [count]
    have hmap : Set.MapsTo (fun p : Equiv.Perm (R n) => p i) (↑(extns A (i::l) f)) (↑(A i ∩ s)) := by
      intro p hp
      change p ∈ extns A (i::l) f at hp
      simp only [extns, deals, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_inter.mpr ⟨hp.1 i, (hs _).mpr ?_⟩
      intro j hj e
      have heq := p.injective ((hp.2 j hj).trans e)
      subst j
      simp at hj
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro r hr
    have key (j : R n) (hj : j ∉ l) (e : j ≠ i) : j ∉ i::l := by simp [hj,e]
    have fresh := (hs r).mp (Finset.mem_inter.mp hr).2
    have hs' : ∀ x, x ∈ s.erase r ↔ ∀ j, j ∉ l → Function.update f i r j ≠ x := by
      intro x
      rw [Finset.mem_erase, hs x]
      constructor
      · rintro ⟨hne,h⟩ j hj
        by_cases e : j = i
        · subst j; simpa using Ne.symm hne
        · simpa [Function.update_of_ne e] using h j (key j hj e)
      · intro hx
        refine ⟨?_, ?_⟩
        · exact Ne.symm (by simpa using hx i hi)
        · intro j hj
          have hj' : j ≠ i ∧ j ∉ l := by simpa using hj
          simpa [Function.update_of_ne hj'.1] using hx j hj'.2
    have hf' : Set.InjOn (Function.update f i r) {j | j ∉ l} := by
      intro x hx y hy e
      change x ∉ l at hx
      change y ∉ l at hy
      by_cases ex : x = i
      · subst x
        by_contra ey
        have h := fresh y (key y hy (Ne.symm ey))
        exact h (by simpa [Function.update_of_ne (Ne.symm ey)] using e.symm)
      · by_cases ey : y = i
        · subst y
          exact False.elim (fresh x (key x hx ex) (by simpa [Function.update_of_ne ex] using e))
        · exact hf (key x hx ex) (key y hy ey) (by simpa [Function.update_of_ne ex, Function.update_of_ne ey] using e)
    have ha' : ∀ j, j ∉ l → Function.update f i r j ∈ A j := by
      intro j hj
      by_cases e : j = i
      · subst j; simpa using (Finset.mem_inter.mp hr).1
      · simpa [Function.update_of_ne e] using ha j (key j hj e)
    rw [ih hl (Function.update f i r) (s.erase r) hs' hf' ha']
    congr 1
    ext p
    simp only [extns, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hh⟩
      refine ⟨⟨hp, ?_⟩, by simpa using hh i hi⟩
      intro j hj
      have hj' : j ≠ i ∧ j ∉ l := by simpa using hj
      simpa [Function.update_of_ne hj'.1] using hh j hj'.2
    · rintro ⟨⟨hp, hh⟩, hpi⟩
      refine ⟨hp, ?_⟩
      intro j hj
      by_cases e : j = i
      · subst j; simpa using hpi
      · simpa [Function.update_of_ne e] using hh j (key j hj e)
private theorem total {n} (A : R n → Finset (R n)) : count A (List.finRange n) Finset.univ = (deals A).card := by
  simpa [extns] using calcCount A (List.finRange n) (List.nodup_finRange n) id Finset.univ (by simp) (by simp [Set.InjOn]) (by simp)
end PieceProof
theorem OMA.solution : type_of% @OMA.S_mo_310129.main := by
  intro n A h i r
  rw [PieceProof.total, PieceProof.total]
  congr 3
  ext p
  simp only [deals, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha,hr⟩ j; split_ifs with e
    · subst j; exact Finset.mem_inter.mpr ⟨ha i, Finset.mem_singleton.mpr hr⟩
    · exact ha j
  · intro hh
    have hh' : p i ∈ A i ∧ p i = r := by simpa using hh i
    refine ⟨fun j => ?_, hh'.2⟩
    by_cases e : j = i
    · subst j; exact hh'.1
    · simpa [e] using hh j
