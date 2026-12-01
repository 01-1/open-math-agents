import OMAStatements.S_mo_230406

open Matrix
open scoped commutatorElement

section Helpers

variable {R : Type*} [CommRing R]

private def A (ε a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, b * ε; b, a]

private def Jmat (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, -1]

private lemma A_one_zero (ε : R) : A ε 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A]

private lemma A_mul (ε a b c d : R) :
    A ε a b * A ε c d = A ε (a * c + b * d * ε) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A] <;> ring

private lemma A_comm (ε a b c d : R) : A ε a b * A ε c d = A ε c d * A ε a b := by
  rw [A_mul, A_mul]
  congr 1 <;> ring

private lemma A_det (ε a b : R) : (A ε a b).det = a ^ 2 - ε * b ^ 2 := by
  simp [A, det_fin_two]
  ring

private lemma Jmat_mul_Jmat : Jmat R * Jmat R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jmat]

private lemma Jmat_mul_A_mul_Jmat (ε a b : R) : Jmat R * A ε a b * Jmat R = A ε a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jmat, A]

private def J_gl (R : Type*) [CommRing R] : GeneralLinearGroup (Fin 2) R where
  val := Jmat R
  inv := Jmat R
  val_inv := Jmat_mul_Jmat
  inv_val := Jmat_mul_Jmat

@[simp]
private lemma J_gl_val : (J_gl R).val = Jmat R := rfl

@[simp]
private lemma J_gl_inv : (J_gl R)⁻¹ = J_gl R := by
  ext i j
  rfl

@[simp]
private lemma J_gl_mul_J_gl : J_gl R * J_gl R = 1 := by
  ext i j
  simp [Jmat_mul_Jmat]

private lemma J_gl_mul_cancel_left (x : GeneralLinearGroup (Fin 2) R) :
    J_gl R * (J_gl R * x) = x := by
  rw [← mul_assoc, J_gl_mul_J_gl, one_mul]

private def A_gl (ε a b u : R) (hu : (a ^ 2 - ε * b ^ 2) * u = 1) :
    GeneralLinearGroup (Fin 2) R where
  val := A ε a b
  inv := A ε (u * a) (u * (-b))
  val_inv := by
    rw [A_mul, ← A_one_zero ε]
    congr 1
    · linear_combination hu
    · ring
  inv_val := by
    rw [A_mul, ← A_one_zero ε]
    congr 1
    · linear_combination hu
    · ring

private lemma A_gl_inv_val (ε a b u : R) (hu : (a ^ 2 - ε * b ^ 2) * u = 1) :
    (A_gl ε a b u hu)⁻¹.val = A ε (u * a) (u * (-b)) := rfl

private def K (ε : R) : Subgroup (GeneralLinearGroup (Fin 2) R) where
  carrier := {g | ∃ a b : R, g.val = A ε a b}
  one_mem' := ⟨1, 0, (A_one_zero ε).symm⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨a, b, h₁⟩ ⟨c, d, h₂⟩
    refine ⟨a * c + b * d * ε, a * d + b * c, ?_⟩
    change g₁.val * g₂.val = _
    rw [h₁, h₂, A_mul]
  inv_mem' := by
    rintro g ⟨a, b, hg⟩
    let u : R := (g.det⁻¹ : Rˣ)
    have hu : (a ^ 2 - ε * b ^ 2) * u = 1 := by
      have hdet : (g.det : R) = a ^ 2 - ε * b ^ 2 := by
        change g.val.det = _
        rw [hg, A_det]
      rw [← hdet]
      exact Units.mul_inv g.det
    have hge : g = A_gl ε a b u hu := by
      ext i j
      exact congr_fun (congr_fun hg i) j
    refine ⟨u * a, u * (-b), ?_⟩
    rw [hge, A_gl_inv_val]

private lemma K_comm (ε : R) {x y : GeneralLinearGroup (Fin 2) R}
    (hx : x ∈ K ε) (hy : y ∈ K ε) : x * y = y * x := by
  rcases hx with ⟨a, b, hx⟩
  rcases hy with ⟨c, d, hy⟩
  ext i j
  change (x.val * y.val) i j = (y.val * x.val) i j
  rw [hx, hy, A_comm]

private lemma conj_J_mem_K (ε : R) {x : GeneralLinearGroup (Fin 2) R} (hx : x ∈ K ε) :
    J_gl R * x * J_gl R ∈ K ε := by
  rcases hx with ⟨a, b, hx⟩
  refine ⟨a, -b, ?_⟩
  change Jmat R * x.val * Jmat R = A ε a (-b)
  rw [hx, Jmat_mul_A_mul_Jmat]

private lemma J_gl_mem_H (ε : R) : J_gl R ∈ OMA.S_mo_230406.H ε := by
  apply Subgroup.subset_closure
  refine ⟨1, 0, Or.inr ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jmat]

private lemma K_le_H (ε : R) : K ε ≤ OMA.S_mo_230406.H ε := by
  rintro g ⟨a, b, hg⟩
  apply Subgroup.subset_closure
  exact ⟨a, b, Or.inl hg⟩

private lemma mem_H_decomp (ε : R) {g : GeneralLinearGroup (Fin 2) R}
    (hg : g ∈ OMA.S_mo_230406.H ε) :
    g ∈ K ε ∨ ∃ k ∈ K ε, g = J_gl R * k := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, h | h⟩
    · exact Or.inl ⟨a, b, h⟩
    · refine Or.inr ⟨J_gl R * x, ⟨a, b, ?_⟩, ?_⟩
      · change Jmat R * x.val = A ε a b
        rw [h]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Jmat, A]
      · exact (J_gl_mul_cancel_left x).symm
  | one => exact Or.inl (one_mem _)
  | mul x y _ _ ihx ihy =>
    rcases ihx with hx | ⟨k₁, hk₁, rfl⟩ <;> rcases ihy with hy | ⟨k₂, hk₂, rfl⟩
    · exact Or.inl (mul_mem hx hy)
    · refine Or.inr ⟨(J_gl R * x * J_gl R) * k₂, mul_mem (conj_J_mem_K ε hx) hk₂, ?_⟩
      simp only [mul_assoc, J_gl_mul_cancel_left]
    · refine Or.inr ⟨k₁ * y, mul_mem hk₁ hy, by rw [mul_assoc]⟩
    · refine Or.inl ?_
      have h1 : J_gl R * k₁ * (J_gl R * k₂) = (J_gl R * k₁ * J_gl R) * k₂ := by
        simp [mul_assoc]
      rw [h1]
      exact mul_mem (conj_J_mem_K ε hk₁) hk₂
  | inv x _ ihx =>
    rcases ihx with hx | ⟨k, hk, rfl⟩
    · exact Or.inl (inv_mem hx)
    · refine Or.inr ⟨J_gl R * k⁻¹ * J_gl R, conj_J_mem_K ε (inv_mem hk), ?_⟩
      rw [_root_.mul_inv_rev, J_gl_inv]
      simp only [mul_assoc, J_gl_mul_cancel_left]

private def phi (ε : R) (k : K ε) : GeneralLinearGroup (Fin 2) R :=
  k.1 * (J_gl R * k.1⁻¹ * J_gl R)

private def phiHom (ε : R) : K ε →* GeneralLinearGroup (Fin 2) R where
  toFun := phi ε
  map_one' := by simp [phi]
  map_mul' x y := by
    simp only [phi, Subgroup.coe_mul, _root_.mul_inv_rev]
    have hyc : J_gl R * y.1⁻¹ * J_gl R ∈ K ε := conj_J_mem_K ε (inv_mem y.2)
    have hxc : J_gl R * x.1⁻¹ * J_gl R ∈ K ε := conj_J_mem_K ε (inv_mem x.2)
    have hconj : J_gl R * (y.1⁻¹ * x.1⁻¹) * J_gl R =
        (J_gl R * y.1⁻¹ * J_gl R) * (J_gl R * x.1⁻¹ * J_gl R) := by
      simp only [mul_assoc, J_gl_mul_cancel_left]
    rw [hconj]
    have hcomm := K_comm ε y.2 hxc
    have hcomm2 := K_comm ε hyc hxc
    calc
      x.1 * y.1 * ((J_gl R * y.1⁻¹ * J_gl R) * (J_gl R * x.1⁻¹ * J_gl R))
        = x.1 * (y.1 * ((J_gl R * y.1⁻¹ * J_gl R) * (J_gl R * x.1⁻¹ * J_gl R))) := by
          simp only [mul_assoc]
      _ = x.1 * (y.1 * ((J_gl R * x.1⁻¹ * J_gl R) * (J_gl R * y.1⁻¹ * J_gl R))) := by
          rw [hcomm2]
      _ = x.1 * ((y.1 * (J_gl R * x.1⁻¹ * J_gl R)) * (J_gl R * y.1⁻¹ * J_gl R)) := by
          simp only [mul_assoc]
      _ = x.1 * (((J_gl R * x.1⁻¹ * J_gl R) * y.1) * (J_gl R * y.1⁻¹ * J_gl R)) := by
          rw [hcomm]
      _ = x.1 * (J_gl R * x.1⁻¹ * J_gl R) * (y.1 * (J_gl R * y.1⁻¹ * J_gl R)) := by
          simp only [mul_assoc]

private lemma phi_eq_commutator (ε : R) (k : K ε) :
    phiHom ε k = ⁅k.1, J_gl R⁆ := by
  simp only [phiHom, MonoidHom.coe_mk, OneHom.coe_mk, phi, commutatorElement_def, J_gl_inv]
  simp only [mul_assoc]

private lemma phi_formula (ε : R) (a b u : R) (hu : (a ^ 2 - ε * b ^ 2) * u = 1) :
    (phiHom ε ⟨A_gl ε a b u hu, ⟨a, b, rfl⟩⟩).val =
      !![u * (a ^ 2 + ε * b ^ 2), u * (2 * a * b) * ε;
         u * (2 * a * b), u * (a ^ 2 + ε * b ^ 2)] := by
  simp only [phiHom, MonoidHom.coe_mk, OneHom.coe_mk, phi]
  change A ε a b * (Jmat R * (A_gl ε a b u hu)⁻¹.val * Jmat R) = _
  rw [A_gl_inv_val, Jmat_mul_A_mul_Jmat, mul_neg, neg_neg, A_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A] <;> ring

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_230406.main := by
  intro p n _hp ε g
  let S : Subgroup (GeneralLinearGroup (Fin 2) (ZMod (p ^ n))) := (phiHom ε).range
  have hS_eq : ⁅OMA.S_mo_230406.H ε, OMA.S_mo_230406.H ε⁆ = S := by
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro x hx y hy
      rcases mem_H_decomp ε hx with hxK | ⟨k₁, hk₁, rfl⟩ <;>
        rcases mem_H_decomp ε hy with hyK | ⟨k₂, hk₂, rfl⟩
      · have hcomm : ⁅x, y⁆ = 1 := by
          rw [commutatorElement_def, K_comm ε hxK hyK]
          group
        rw [hcomm]
        exact one_mem S
      · refine ⟨⟨x, hxK⟩, ?_⟩
        rw [phi_eq_commutator]
        simp only [commutatorElement_def, _root_.mul_inv_rev, J_gl_inv, mul_assoc]
        have hcomm : k₂ * (x⁻¹ * (k₂⁻¹ * J_gl (ZMod (p ^ n)))) = x⁻¹ * J_gl (ZMod (p ^ n)) := by
          rw [← mul_assoc k₂ x⁻¹, K_comm ε hk₂ (inv_mem hxK), mul_assoc x⁻¹ k₂,
            ← mul_assoc k₂ k₂⁻¹, mul_inv_cancel, one_mul]
        rw [hcomm]
      · refine ⟨⟨y⁻¹, inv_mem hyK⟩, ?_⟩
        rw [phi_eq_commutator]
        simp only [commutatorElement_def, _root_.mul_inv_rev, J_gl_inv, inv_inv, mul_assoc]
        have h1 : k₁ * (y * (k₁⁻¹ * (J_gl (ZMod (p ^ n)) * y⁻¹))) =
            y * (J_gl (ZMod (p ^ n)) * y⁻¹) := by
          rw [← mul_assoc y k₁⁻¹, K_comm ε hyK (inv_mem hk₁), mul_assoc k₁⁻¹ y,
            ← mul_assoc k₁ k₁⁻¹, mul_inv_cancel, one_mul]
        rw [h1]
        have hcomm2 := K_comm ε (conj_J_mem_K ε hyK) (inv_mem hyK)
        simpa only [mul_assoc] using hcomm2.symm
      · refine ⟨⟨k₁⁻¹, inv_mem hk₁⟩ * ⟨k₂, hk₂⟩, ?_⟩
        rw [map_mul, phi_eq_commutator, phi_eq_commutator]
        simp only [commutatorElement_def, _root_.mul_inv_rev, J_gl_inv, inv_inv, mul_assoc]
        have hc1 : k₁⁻¹ * (J_gl (ZMod (p ^ n)) * (k₁ * J_gl (ZMod (p ^ n)))) =
            (J_gl (ZMod (p ^ n)) * (k₁ * J_gl (ZMod (p ^ n)))) * k₁⁻¹ := by
          simpa only [mul_assoc] using K_comm ε (inv_mem hk₁) (conj_J_mem_K ε hk₁)
        have hc2 : k₁⁻¹ * k₂ = k₂ * k₁⁻¹ := K_comm ε (inv_mem hk₁) hk₂
        calc
          k₁⁻¹ * (J_gl (ZMod (p ^ n)) * (k₁ * (J_gl (ZMod (p ^ n)) * (k₂ * (J_gl (ZMod (p ^ n)) * (k₂⁻¹ * J_gl (ZMod (p ^ n))))))))
            = (k₁⁻¹ * (J_gl (ZMod (p ^ n)) * (k₁ * J_gl (ZMod (p ^ n))))) * (k₂ * (J_gl (ZMod (p ^ n)) * (k₂⁻¹ * J_gl (ZMod (p ^ n))))) := by
              simp only [mul_assoc]
          _ = (J_gl (ZMod (p ^ n)) * (k₁ * J_gl (ZMod (p ^ n))) * k₁⁻¹) * (k₂ * (J_gl (ZMod (p ^ n)) * (k₂⁻¹ * J_gl (ZMod (p ^ n))))) := by
              rw [hc1]
          _ = J_gl (ZMod (p ^ n)) * (k₁ * (J_gl (ZMod (p ^ n)) * ((k₁⁻¹ * k₂) * (J_gl (ZMod (p ^ n)) * (k₂⁻¹ * J_gl (ZMod (p ^ n))))))) := by
              simp only [mul_assoc]
          _ = J_gl (ZMod (p ^ n)) * (k₁ * (J_gl (ZMod (p ^ n)) * (k₂ * (k₁⁻¹ * (J_gl (ZMod (p ^ n)) * (k₂⁻¹ * J_gl (ZMod (p ^ n)))))))) := by
              rw [hc2]; simp only [mul_assoc]
    · rintro x ⟨k, rfl⟩
      rw [phi_eq_commutator]
      exact Subgroup.commutator_mem_commutator (K_le_H ε k.2) (J_gl_mem_H ε)
  rw [hS_eq]
  constructor
  · rintro ⟨⟨k, ⟨a, b, hk⟩⟩, rfl⟩
    let u : ZMod (p ^ n) := (k.det⁻¹ : (ZMod (p ^ n))ˣ)
    have hu : (a ^ 2 - ε * b ^ 2) * u = 1 := by
      have hdet : (k.det : ZMod (p ^ n)) = a ^ 2 - ε * b ^ 2 := by
        change k.val.det = _
        rw [hk, A_det]
      rw [← hdet]
      exact Units.mul_inv k.det
    have hke : k = A_gl ε a b u hu := by
      ext i j
      exact congr_fun (congr_fun hk i) j
    refine ⟨a, b, u, hu, ?_⟩
    have hsub : (⟨k, ⟨a, b, hk⟩⟩ : K ε) = ⟨A_gl ε a b u hu, ⟨a, b, rfl⟩⟩ := by
      ext1
      exact hke
    rw [hsub]
    exact phi_formula ε a b u hu
  · rintro ⟨a, b, u, hu, hg⟩
    refine ⟨⟨A_gl ε a b u hu, ⟨a, b, rfl⟩⟩, ?_⟩
    ext i j
    rw [phi_formula ε a b u hu, ← hg]
