import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1

/-!
# Degree split for the three Erdős 1182 templates

The three large-degree cases follow from a common neighborhood argument. The
remaining cases ask for the order-nine template in hosts of maximum degree at
most seven and the two order-ten templates in hosts of maximum degree at most eight.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1

open SimpleGraph

private theorem combine {m n cutoff : ℕ} {G : SimpleGraph (Fin n)}
    (high : ∀ (C : SimpleGraph (Fin m)) [DecidableRel C.Adj], C.CliqueFree 3 →
      (∃ v, cutoff ≤ C.degree v) → G ⊑ Cᶜ)
    (low : ∀ (C : SimpleGraph (Fin m)) [DecidableRel C.Adj], C.CliqueFree 3 →
      (∀ v, C.degree v ≤ cutoff - 1) → G ⊑ Cᶜ)
    (C : SimpleGraph (Fin m)) (ht : C.CliqueFree 3) : G ⊑ Cᶜ := by
  classical
  by_cases large : ∃ v, cutoff ≤ C.degree v
  · exact high C ht large
  apply low C ht
  intro v
  have notLarge : ¬ cutoff ≤ C.degree v := fun hv => large ⟨v, hv⟩
  omega

/-- The three templates in triangle-free hosts with a vertex of large degree. -/
def H1 : Prop :=
  (∀ (C : SimpleGraph (Fin 17)) [DecidableRel C.Adj], C.CliqueFree 3 →
    (∃ v, 8 ≤ C.degree v) →
    let G : SimpleGraph (Fin 9) :=
      { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ) ∧
  (∀ (C : SimpleGraph (Fin 19)) [DecidableRel C.Adj], C.CliqueFree 3 →
    (∃ v, 9 ≤ C.degree v) →
    let G : SimpleGraph (Fin 10) :=
      { Adj := fun i j => i ≠ j ∧ (618970019714747783169716278 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ) ∧
  (∀ (C : SimpleGraph (Fin 19)) [DecidableRel C.Adj], C.CliqueFree 3 →
    (∃ v, 9 ≤ C.degree v) →
    let G : SimpleGraph (Fin 10) :=
      { Adj := fun i j => i ≠ j ∧ (72057645653176374 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ)

/-- The order-nine template with host maximum degree at most seven. -/
def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 17)) [DecidableRel C.Adj], C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    let G : SimpleGraph (Fin 9) :=
      { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- The first order-ten template with host maximum degree at most eight. -/
def H3 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) [DecidableRel C.Adj], C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 8) →
    let G : SimpleGraph (Fin 10) :=
      { Adj := fun i j => i ≠ j ∧ (618970019714747783169716278 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- The second order-ten template with host maximum degree at most eight. -/
def H4 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) [DecidableRel C.Adj], C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 8) →
    let G : SimpleGraph (Fin 10) :=
      { Adj := fun i j => i ≠ j ∧ (72057645653176374 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1.H2 := by
  classical
  intro ⟨high9, high10a, high10b⟩ low9 low10a low10b
  constructor
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst m
    exact combine high9 low9
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact combine high10a low10a
    · exact combine high10b low10b

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1
