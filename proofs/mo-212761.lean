import OMAStatements.S_mo_212761

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212761.main) := by
  intro hmain
  let e : Fin 1 → Fin 2 × Fin 2 := fun _ => (0, 1)
  let c : Fin 2 → Fin 1 := fun _ => 0
  have h := hmain 2 1 1 e c Nat.one_pos (fun a b _ => Subsingleton.elim a b)
    (fun _ => by dsimp only [e]; decide)
  have hfrac : ∀ σ : Equiv.Perm (Fin 1 × Bool), OMA.S_mo_212761.fraction e c σ = 1 := by
    intro σ
    simp [OMA.S_mo_212761.fraction, c]
  have hexp : OMA.S_mo_212761.expected e c = 1 := by
    unfold OMA.S_mo_212761.expected
    simp only [hfrac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin 1 × Bool)) := Fintype.card_pos
    exact div_self (by exact_mod_cast hpos.ne')
  have hdeg : ∀ v : Fin 2, OMA.S_mo_212761.degree e v = 1 := by
    intro v
    dsimp only [e]
    fin_cases v <;> decide
  have hprop : OMA.S_mo_212761.proposed e c = 2 := by
    unfold OMA.S_mo_212761.proposed
    simp only [hdeg, c, Fin.sum_univ_two]
    norm_num
  linarith
