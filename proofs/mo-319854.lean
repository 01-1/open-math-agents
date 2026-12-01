import OMAStatements.S_mo_319854

theorem OMA.solution : type_of% @OMA.S_mo_319854.main := by
  classical
  intro R _ ⟨P, hproj, hsep, hcomm⟩
  refine ⟨P, ?_, hproj, hsep, hcomm⟩
  let L : Submodule R R := {
    carrier := { x : R | ∃ (n : ℕ) (f : Fin n → (P →ₗ[R] R)) (p : Fin n → P), ∑ i, f i (p i) = x }
    zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    add_mem' := by
      rintro a b ⟨n, f, p, rfl⟩ ⟨m, g, q, rfl⟩
      refine ⟨n + m, Fin.append f g, Fin.append p q, ?_⟩
      simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    smul_mem' := by
      rintro r x ⟨n, f, p, rfl⟩
      refine ⟨n, f, fun i => r • p i, ?_⟩
      simp [smul_eq_mul, Finset.mul_sum]
  }
  have h1_mem : (1 : R) ∈ L := by
    let q : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ L) := ModuleCat.ofHom L.mkQ
    have hq0 : q = 0 := by
      apply hsep
      intro Z hZ φ
      rw [CategoryTheory.ObjectProperty.singleton_iff] at hZ
      subst hZ
      ext x
      change L.mkQ (φ.hom x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨1, fun _ => φ.hom, fun _ => x, by simp⟩
    have hq1 : L.mkQ (1 : R) = 0 := by
      have := congrArg (fun (m : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ L)) => m.hom (1 : R)) hq0
      simpa [q] using this
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq1
  obtain ⟨n, f, p, hsum⟩ := h1_mem
  obtain ⟨s, hs⟩ := hproj.out
  let h_end : P → Module.End R P := fun i => {
    toFun := fun y => (s y i) • i
    map_add' := fun y z => by simp [add_smul]
    map_smul' := fun r y => by simp [mul_smul]
  }
  let g_end : Fin n → P → Module.End R P := fun k x => {
    toFun := fun y => (f k y) • x
    map_add' := fun y z => by simp [add_smul]
    map_smul' := fun r y => by simp [mul_smul]
  }
  let J : Finset P := Finset.univ.biUnion (fun k => (s (p k)).support)
  rw [Module.finite_def]
  refine ⟨J, eq_top_iff.mpr fun x _ => ?_⟩
  have hx_sum : ∑ k : Fin n, g_end k x (p k) = x := by
    simp only [g_end, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_smul, hsum, one_smul]
  have hi_zero : ∀ i ∉ J, h_end i x = 0 := by
    intro i hi
    rw [← hx_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hcomm_eq : h_end i (g_end k x (p k)) = g_end k x (h_end i (p k)) := by
      change (h_end i * g_end k x) (p k) = (g_end k x * h_end i) (p k)
      rw [hcomm]
    rw [hcomm_eq]
    have hnot : i ∉ (s (p k)).support :=
      fun hk => hi (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩)
    have hsz : s (p k) i = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h_end, g_end, hsz]
  have hx_repr : x = ∑ i ∈ J, (s x i) • i := by
    have hleft : Finsupp.linearCombination R id (s x) = x := hs x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hleft
    calc x
        = ∑ a ∈ (s x).support, (s x a) • id a := hleft.symm
      _ = ∑ i ∈ J ∩ (s x).support, (s x i) • i := by
            symm
            refine Finset.sum_subset Finset.inter_subset_right fun i his hiJ => ?_
            exact hi_zero i fun h => hiJ (Finset.mem_inter.mpr ⟨h, his⟩)
      _ = ∑ i ∈ J, (s x i) • i := by
            refine Finset.sum_subset Finset.inter_subset_left fun i hiJ hi => ?_
            have hsz : s x i = 0 :=
              Finsupp.notMem_support_iff.mp fun his => hi (Finset.mem_inter.mpr ⟨hiJ, his⟩)
            simp [hsz]
  rw [hx_repr]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by simpa using hi))
