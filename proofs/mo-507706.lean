import OMAStatements.S_mo_507706

namespace OMA.X_mo_507706

def code {K : Type} [Field K] [DecidableEq K] (x : K) : Fin 3 :=
  if x = 0 then 0 else if x = 1 then 1 else 2

lemma three_vals {K : Type} [Field K] [CharP K 3] (x : K) (h : x ^ 3 - x = 0) :
    x = 0 ∨ x = 1 ∨ x = 2 := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have : x * (x - 1) * (x - 2) = 0 := by linear_combination h - (x ^ 2 - x) * h3
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linear_combination h2))
  · exact Or.inr (Or.inr (by linear_combination h1))

lemma two_ne {K : Type} [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff K 3 2).mp (by exact_mod_cast h)
  omega

lemma one_ne_two {K : Type} [Field K] [CharP K 3] : (1 : K) ≠ 2 := by
  intro h
  have : (2 : K) - 1 = 0 := by rw [← h]; ring
  have h1 : (1 : K) = 0 := by linear_combination this
  exact one_ne_zero h1

end OMA.X_mo_507706

open OMA.X_mo_507706 in
theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  classical
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  constructor
  · rintro ⟨x, hadj, hroot⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => code (x v)) ?_⟩
    intro u v huv heq
    have hne : x u ≠ x v := by
      intro he
      have := hadj u v huv
      rw [he, sub_self] at this
      have h2 : (2 : K) = 0 := by linear_combination this
      exact two_ne h2
    apply hne
    have hu := three_vals (x u) (hroot u)
    have hv := three_vals (x v) (hroot v)
    have h20 : (2 : K) ≠ 0 := two_ne
    have h10 : (1 : K) ≠ 0 := one_ne_zero
    have h12 : (1 : K) ≠ 2 := one_ne_two
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
      simp [code, hu, hv, h20, h10, h12, h12.symm, h20.symm, h10.symm] at heq ⊢
  · rintro ⟨c⟩
    have hpair : ∀ i j : Fin 3, i ≠ j →
        ((((i : ℕ) : K) - ((j : ℕ) : K) - 1) * (((i : ℕ) : K) - ((j : ℕ) : K) - 2)) = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
            Nat.cast_one, Nat.cast_ofNat]
           first
           | linear_combination (0:K) * h3
           | linear_combination (2:K) * h3
           | linear_combination (4:K) * h3)
    have hroot : ∀ i : Fin 3, ((i : ℕ) : K) ^ 3 - ((i : ℕ) : K) = 0 := by
      intro i
      fin_cases i <;>
        (simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
            Nat.cast_one, Nat.cast_ofNat]
         first
         | linear_combination (0:K) * h3
         | linear_combination (2:K) * h3)
    exact ⟨fun v => ((c v : ℕ) : K), fun u v huv => hpair _ _ (c.valid huv), fun v => hroot _⟩
