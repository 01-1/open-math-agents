import OMAStatements.S_mo_159681

open OMA.S_mo_159681
open MvPolynomial

private lemma f_irreducible :
    Irreducible (X (0 : Fin 3) ^ 4 + X (1 : Fin 3) ^ 3 * X (2 : Fin 3) :
      MvPolynomial (Fin 3) ℤ) := by
  let e : MvPolynomial (Fin 3) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial (Fin 2) ℤ) :=
    (renameEquiv ℤ (Equiv.swap (0 : Fin 3) 2)).trans (finSuccEquiv ℤ 2)
  suffices h : Irreducible (e (X 0 ^ 4 + X 1 ^ 3 * X 2)) from
    (MulEquiv.irreducible_iff e).1 h
  have he : e (X 0 ^ 4 + X 1 ^ 3 * X 2) =
      Polynomial.C (X (0 : Fin 2) ^ 3) * Polynomial.X + Polynomial.C (X (1 : Fin 2) ^ 4) := by
    have h0 : e (X 0) = Polynomial.C (X (1 : Fin 2)) := by
      simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
      change (finSuccEquiv ℤ 2) (X (1 : Fin 2).succ) = _
      exact finSuccEquiv_X_succ
    have h1 : e (X 1) = Polynomial.C (X (0 : Fin 2)) := by
      simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
      change (finSuccEquiv ℤ 2) (X (0 : Fin 2).succ) = _
      exact finSuccEquiv_X_succ
    have h2 : e (X 2) = Polynomial.X := by
      simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
      change (finSuccEquiv ℤ 2) (X 0) = _
      exact finSuccEquiv_X_zero
    simp only [map_add, map_mul, map_pow, h0, h1, h2]
    rw [← Polynomial.C_pow, ← Polynomial.C_pow]
    ring
  rw [he]
  let P : Polynomial (MvPolynomial (Fin 2) ℤ) :=
    Polynomial.C (X 0 ^ 3) * Polynomial.X + Polynomial.C (X 1 ^ 4)
  have hdeg1 : (Polynomial.C (X (0 : Fin 2) ^ 3) * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ (pow_ne_zero 3 (X_ne_zero (R := ℤ) (0 : Fin 2)))
  have hdeg0 : (Polynomial.C (X (1 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℤ)).natDegree = 0 :=
    Polynomial.natDegree_C _
  have hdegP : P.natDegree = 1 := by
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg1, hdeg0]; decide), hdeg1]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegP
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    change P.natDegree = 0 at h0
    omega
  · intro A B hAB
    have hAne : A ≠ 0 := fun h => by rw [h, zero_mul] at hAB; exact hPne hAB
    have hBne : B ≠ 0 := fun h => by rw [h, mul_zero] at hAB; exact hPne hAB
    have hdeg := congrArg Polynomial.natDegree hAB
    change P.natDegree = (A * B).natDegree at hdeg
    rw [hdegP, Polynomial.natDegree_mul hAne hBne] at hdeg
    have one_dvd_isUnit : ∀ c : MvPolynomial (Fin 2) ℤ,
        c ∣ X 0 ^ 3 → c ∣ X 1 ^ 4 → IsUnit c := by
      intro c hc0 hc1
      let e1 : MvPolynomial (Fin 2) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial (Fin 1) ℤ) :=
        finSuccEquiv ℤ 1
      suffices IsUnit (e1 c) from (MulEquiv.isUnit_map e1).1 this
      have hc0' : e1 c ∣ Polynomial.X ^ 3 := by
        have hx : e1 (X (0 : Fin 2)) = Polynomial.X := finSuccEquiv_X_zero
        simpa [e1, hx] using map_dvd e1 hc0
      have hc1' : e1 c ∣ Polynomial.C (X (0 : Fin 1) ^ 4) := by
        have hx : e1 (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) := by
          change (finSuccEquiv ℤ 1) (X (0 : Fin 1).succ) = _
          exact finSuccEquiv_X_succ
        simpa [e1, hx, Polynomial.C_pow] using map_dvd e1 hc1
      have hc1ne : Polynomial.C (X (0 : Fin 1) ^ 4) ≠ 0 :=
        Polynomial.C_ne_zero.2 (pow_ne_zero 4 (X_ne_zero (R := ℤ) (0 : Fin 1)))
      have hdegc : (e1 c).natDegree = 0 := by
        have hdvd := Polynomial.natDegree_le_of_dvd hc1' hc1ne
        rw [Polynomial.natDegree_C] at hdvd
        omega
      obtain ⟨d, hd⟩ := Polynomial.natDegree_eq_zero.1 hdegc
      rw [← hd] at hc0' ⊢
      obtain ⟨Q, hQ⟩ := hc0'
      have hcoeff := congrArg (fun q : Polynomial (MvPolynomial (Fin 1) ℤ) => q.coeff 3) hQ
      simp only [Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_C_mul] at hcoeff
      exact Polynomial.isUnit_C.2 (isUnit_of_dvd_one ⟨Q.coeff 3, hcoeff⟩)
    rcases Nat.add_eq_one_iff.1 hdeg.symm with ⟨hA0, _⟩ | ⟨_, hB0⟩
    · left
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 hA0
      rw [← hc] at hAB ⊢
      have hc1 : c ∣ X 0 ^ 3 := by
        refine ⟨B.coeff 1, ?_⟩
        have := congrArg (fun q : Polynomial (MvPolynomial (Fin 2) ℤ) => q.coeff 1) hAB
        simpa [-map_pow, P] using this
      have hc0 : c ∣ X 1 ^ 4 := by
        refine ⟨B.coeff 0, ?_⟩
        have := congrArg (fun q : Polynomial (MvPolynomial (Fin 2) ℤ) => q.coeff 0) hAB
        simpa [-map_pow, P] using this
      exact Polynomial.isUnit_C.2 (one_dvd_isUnit c hc1 hc0)
    · right
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 hB0
      rw [← hc] at hAB ⊢
      rw [mul_comm A (Polynomial.C c)] at hAB
      have hc1 : c ∣ X 0 ^ 3 := by
        refine ⟨A.coeff 1, ?_⟩
        have := congrArg (fun q : Polynomial (MvPolynomial (Fin 2) ℤ) => q.coeff 1) hAB
        simpa [-map_pow, P] using this
      have hc0 : c ∣ X 1 ^ 4 := by
        refine ⟨A.coeff 0, ?_⟩
        have := congrArg (fun q : Polynomial (MvPolynomial (Fin 2) ℤ) => q.coeff 0) hAB
        simpa [-map_pow, P] using this
      exact Polynomial.isUnit_C.2 (one_dvd_isUnit c hc1 hc0)

theorem OMA.solution : type_of% @OMA.S_mo_159681.main := by
  intro hall
  let f : MvPolynomial (Fin 3) ℤ := X 0 ^ 4 + X 1 ^ 3 * X 2
  have hhom : f.IsHomogeneous 4 := by
    refine IsHomogeneous.add ?_ ?_
    · simpa using (isHomogeneous_X ℤ (0 : Fin 3)).pow 4
    · simpa using ((isHomogeneous_X ℤ (1 : Fin 3)).pow 3).mul (isHomogeneous_X ℤ (2 : Fin 3))
  obtain ⟨C, hCpos, hbound⟩ := hall f 4 f_irreducible hhom (by decide)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (Nat.ceil C + 1)
  have hp0 : 0 < p := hp.pos
  have hcard : p ^ 7 ≤ rho f (p ^ 3) := by
    let g : Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3) →
        {v : Fin 3 → Fin (p ^ 3) // (p ^ 3 : ℤ) ∣ eval (fun i => ((v i).val : ℤ)) f} :=
      fun ⟨a, b, c⟩ =>
        ⟨![⟨p * a.1, by calc p * a.1 < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left a.2 hp0
                             _ = p ^ 3 := by ring⟩,
           ⟨p * b.1, by calc p * b.1 < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left b.2 hp0
                             _ = p ^ 3 := by ring⟩,
           c],
         by
           refine ⟨(p : ℤ) * (a.1 : ℤ) ^ 4 + (b.1 : ℤ) ^ 3 * (c.1 : ℤ), ?_⟩
           simp [f]
           ring⟩
    have hginj : Function.Injective g := by
      rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
      have hv := congrArg Subtype.val h
      have ha : p * a1.1 = p * a2.1 := congrArg (fun v => (v 0).val) hv
      have hb : p * b1.1 = p * b2.1 := congrArg (fun v => (v 1).val) hv
      have hc : c1 = c2 := congrArg (fun v => v 2) hv
      have ha' : a1 = a2 := Fin.ext (Nat.mul_left_cancel hp0 ha)
      have hb' : b1 = b2 := Fin.ext (Nat.mul_left_cancel hp0 hb)
      simp [ha', hb', hc]
    calc p ^ 7 = p ^ 2 * (p ^ 2 * p ^ 3) := by ring
      _ = Nat.card (Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3)) := by
          simp [Nat.card_eq_fintype_card]
      _ ≤ rho f (p ^ 3) := Nat.card_le_card_of_injective g hginj
  have hb := hbound p 3 hp (by decide)
  have hb' : (p : ℝ) ^ 7 ≤ C * (p : ℝ) ^ 6 := by
    have h1 : (p : ℝ) ^ 7 ≤ (rho f (p ^ 3) : ℝ) := by exact_mod_cast hcard
    simpa using h1.trans hb
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp0
  have hle : (p : ℝ) ≤ C := by
    have hmul : (p : ℝ) * (p : ℝ) ^ 6 ≤ C * (p : ℝ) ^ 6 := by
      calc (p : ℝ) * (p : ℝ) ^ 6 = (p : ℝ) ^ 7 := by ring
        _ ≤ C * (p : ℝ) ^ 6 := hb'
    exact le_of_mul_le_mul_right hmul (pow_pos hpR 6)
  have hlt : C < (p : ℝ) := by
    calc C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      _ < ((Nat.ceil C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (Nat.ceil C)
      _ ≤ (p : ℝ) := by exact_mod_cast hpge
  linarith
