import OMAStatements.S_mo_336037

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336037.main) := by
  intro h
  let G : SimpleGraph Unit := ⊥
  let : DecidableRel G.Adj := fun _ _ => isFalse False.elim
  have hprime : (OMA.S_mo_336037.colorIdeal G).IsPrime := h Unit G
  have hdeg : G.maxDegree = 0 := by simp
  have hmem : (X () - 1 : MvPolynomial Unit ℂ) * (X () + 1) ∈
      OMA.S_mo_336037.colorIdeal G := by
    have hgen : (X () ^ (G.maxDegree + 2) - 1 : MvPolynomial Unit ℂ) ∈
        OMA.S_mo_336037.colorIdeal G :=
      Ideal.subset_span ⟨(), rfl⟩
    rw [hdeg] at hgen
    have heq : (X () - 1 : MvPolynomial Unit ℂ) * (X () + 1) = X () ^ (0 + 2) - 1 := by
      ring
    rwa [heq]
  have hker : ∀ c : ℂ, c ^ 2 = 1 →
      OMA.S_mo_336037.colorIdeal G ≤ RingHom.ker (MvPolynomial.eval fun _ : Unit => c) := by
    intro c hc
    rw [OMA.S_mo_336037.colorIdeal, Ideal.span_le]
    rintro p ⟨u, rfl⟩
    simp [RingHom.mem_ker, hc]
  rcases hprime.mem_or_mem hmem with h1 | h2
  · have hev : (MvPolynomial.eval (fun _ : Unit => (-1 : ℂ))) (X () - 1) = 0 :=
      RingHom.mem_ker.mp ((hker (-1) (by norm_num)) h1)
    simp only [map_sub, map_one, eval_X] at hev
    norm_num at hev
  · have hev : (MvPolynomial.eval (fun _ : Unit => (1 : ℂ))) (X () + 1) = 0 :=
      RingHom.mem_ker.mp ((hker 1 (by norm_num)) h2)
    simp only [map_add, map_one, eval_X] at hev
    norm_num at hev
