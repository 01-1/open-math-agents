import OMAStatements.S_mo_347176

open OMA.S_mo_347176
open scoped InnerProductSpace

namespace OMA.X_mo_347176

private abbrev V := EuclideanSpace ℝ (Fin 6)

private noncomputable def directions : Fin 2 → V :=
  ![!₂[1,0,2,0,3,0], !₂[0,1,0,2,0,3]]

private noncomputable def parts : Fin 4 → Fin 2 → V :=
  ![![!₂[1,0,0,0,0,0], !₂[0,1,0,0,0,0]],
    ![!₂[0,0,1,0,0,0], !₂[0,0,0,1,0,0]],
    ![!₂[0,0,0,0,1,0], !₂[0,0,0,0,0,1]],
    ![!₂[1,0,1,0,1,0], !₂[0,1,0,1,0,1]]]

private noncomputable def generators (i j : Fin 4) : Fin 6 → V :=
  ![parts i 0, parts i 1, parts j 0, parts j 1, directions 0, directions 1]

private lemma parts_mem (i : Fin 4) (k : Fin 2) : parts i k ∈ planes i := by
  fin_cases i <;> fin_cases k <;>
    (apply Submodule.subset_span; simp [parts, planes])

private lemma dir_independent : LinearIndependent ℝ directions := by
  rw [Fintype.linearIndependent_iff]
  intro g h k
  have h₀ := congrArg (fun x : V => x 0) h
  have h₁ := congrArg (fun x : V => x 1) h
  norm_num [directions, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul] at h₀ h₁
  fin_cases k <;> assumption

set_option maxHeartbeats 2000000 in
private lemma generators_independent (i j : Fin 4) (hij : i ≠ j) :
    LinearIndependent ℝ (generators i j) := by
  rw [Fintype.linearIndependent_iff]
  intro g h k
  have h₀ := congrArg (fun x : V => x 0) h
  have h₁ := congrArg (fun x : V => x 1) h
  have h₂ := congrArg (fun x : V => x (Fin.succ (Fin.succ (0 : Fin 4)))) h
  have h₃ := congrArg (fun x : V => x (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3))))) h
  have h₄ := congrArg (fun x : V => x (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))))) h
  have h₅ := congrArg (fun x : V => x (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))))) h
  have g3 : g (Fin.succ (2 : Fin 5)) = g 3 := rfl
  have g4 : g (Fin.succ (Fin.succ (2 : Fin 4))) = g 4 := rfl
  have g5 : g (Fin.succ (Fin.succ (Fin.succ (2 : Fin 3)))) = g 5 := rfl
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    norm_num [generators, parts, directions, Fin.sum_univ_succ, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] at h₀ h₁ h₂ h₃ h₄ h₅
    simp only [g3,g4,g5] at h₀ h₁ h₂ h₃ h₄ h₅
    fin_cases k <;>
      first
      | change g 0 = 0
      | change g 1 = 0
      | change g 2 = 0
      | change g 3 = 0
      | change g 4 = 0
      | change g 5 = 0
    all_goals linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

private noncomputable def normals : Submodule ℝ V := Submodule.span ℝ (Set.range directions)

private lemma dir_mem (k : Fin 2) : directions k ∈ normals :=
  Submodule.subset_span (Set.mem_range_self _)

end OMA.X_mo_347176

open OMA.X_mo_347176

theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  refine ⟨id, id, normalsᗮ, differentiable_id, differentiable_id, ?_, ?_, ?_⟩
  · have h := normals.finrank_add_finrank_orthogonal
    have hd : Module.finrank ℝ normals = 2 := by
      change Module.finrank ℝ (Submodule.span ℝ (Set.range directions)) = 2
      rw [finrank_span_eq_card dir_independent, Fintype.card_fin]
    rw [hd, finrank_euclideanSpace_fin] at h
    exact Nat.add_left_cancel h
  · intro i j hij
    let S := planes i ⊔ planes j ⊔ normalsᗮᗮ
    have htop : Submodule.span ℝ (Set.range (generators i j)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simp [finrank_span_eq_card (generators_independent i j hij), finrank_euclideanSpace_fin]
    apply top_le_iff.mp
    rw [← htop, Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    have hp (k : Fin 2) : parts i k ∈ S :=
      (le_sup_left.trans le_sup_left : planes i ≤ S) (parts_mem i k)
    have hq (k : Fin 2) : parts j k ∈ S :=
      (le_sup_right.trans le_sup_left : planes j ≤ S) (parts_mem j k)
    have hd (k : Fin 2) : directions k ∈ S :=
      (normals.le_orthogonal_orthogonal.trans le_sup_right : normals ≤ S) (dir_mem k)
    change generators i j k ∈ S
    fin_cases k
    · exact hp 0
    · exact hp 1
    · exact hq 0
    · exact hq 1
    · exact hd 0
    · exact hd 1
  · intro z
    dsimp only [id_eq]
    intro h
    let a := Complex.exp z
    have hr := (normals.mem_orthogonal _).mp h _ (dir_mem 0)
    have hi := (normals.mem_orthogonal _).mp h _ (dir_mem 1)
    change inner ℝ (directions 0) (!₂[a.re,a.im,(-a).re,(-a).im,a.re,a.im] : V) = 0 at hr
    change inner ℝ (directions 1) (!₂[a.re,a.im,(-a).re,(-a).im,a.re,a.im] : V) = 0 at hi
    norm_num [directions, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ, Matrix.cons_val_succ] at hr hi
    apply Complex.exp_ne_zero z
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith
