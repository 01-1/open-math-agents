import OMAStatements.S_mo_432533

open OMA.S_mo_432533

private lemma linearIndependent_pi_single {F : Type} [Field F] {n d : ℕ}
    (f : Fin d → Fin n) (hf : Function.Injective f) :
    LinearIndependent F (fun j : Fin d => (Pi.single (f j) (1 : F) : Fin n → F)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congr_fun hc (f j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply] at h
  rw [Finset.sum_eq_single j] at h
  · simpa using h
  · intro k _ hkj
    have hne : f j ≠ f k := fun heq => hkj (hf heq).symm
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma finset_card_lt_choose {n d : ℕ} (hd : 2 ≤ d) (hdn : d < n) :
    n - d + 1 < n.choose d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    by_cases hdn' : d = n
    · subst hdn'
      have h1 : (d + 1).choose d = d + 1 := calc
        (d + 1).choose d = (d + 1).choose (d + 1 - d) := (Nat.choose_symm (by omega)).symm
        _ = (d + 1).choose 1 := by congr 1; omega
        _ = d + 1 := Nat.choose_one_right _
      omega
    · have hlt : d < n := by omega
      have ih_val := ih hd hlt
      have hpos : 0 < n.choose (d - 1) := Nat.choose_pos (by omega)
      have hd_eq : d = (d - 1) + 1 := by omega
      have hch : (n + 1).choose d = n.choose (d - 1) + n.choose d := by
        conv_lhs => rw [hd_eq]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hd_eq]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_432533.main := by
  intro F _ n d hd hdn
  refine ⟨?_, ?_, finset_card_lt_choose hd hdn⟩
  · -- Part 1: Plücker family of size `n.choose d`
    let I := {s : Finset (Fin n) // s.card = d}
    have hcard : Fintype.card I = n.choose d := by
      have h1 : Fintype.card I = Fintype.card ↥(Finset.powersetCard d (Finset.univ : Finset (Fin n))) := by
        refine Fintype.card_congr ⟨fun s => ⟨s.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, s.2⟩⟩,
          fun s => ⟨s.1, (Finset.mem_powersetCard.1 s.2).2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      rw [h1, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let e : Fin (n.choose d) ≃ I := (Fintype.equivFinOfCardEq hcard).symm
    let vI : I → Fin d → (Fin n → F) := fun s j =>
      Pi.single (s.1.orderEmbOfFin s.2 j) 1
    have hvI_li : ∀ s : I, LinearIndependent F (vI s) := fun s =>
      linearIndependent_pi_single (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2).injective
    let UI : I → Gr F n d := fun s =>
      ⟨Submodule.span F (Set.range (vI s)), by
        rw [finrank_span_eq_card (hvI_li s), Fintype.card_fin]⟩
    have hUI_inj : Function.Injective UI := by
      intro s t hst
      have hsub : ∀ a b : I, UI a = UI b → a.1 ⊆ b.1 := by
        intro a b hab x hx
        have hx' : x ∈ Set.range (a.1.orderEmbOfFin a.2) := by
          rwa [Finset.range_orderEmbOfFin]
        obtain ⟨j, rfl⟩ := hx'
        have hmem : vI a j ∈ (UI b).1 := by
          rw [← hab]
          exact Submodule.subset_span ⟨j, rfl⟩
        have hsupp : ∀ y ∈ (UI b).1, ∀ k : Fin n, y k ≠ 0 → k ∈ b.1 := by
          intro y hy
          refine Submodule.span_induction (fun z hz k hzk => ?_) (fun k hzk => by simp at hzk)
            (fun y₁ y₂ _ _ ih₁ ih₂ k hk => by
              by_cases h1 : y₁ k = 0
              · apply ih₂
                simpa [h1] using hk
              · exact ih₁ k h1)
            (fun c y₁ _ ih₁ k hk => by
              apply ih₁
              intro h0
              apply hk
              simp [h0]) hy
          obtain ⟨m, rfl⟩ := hz
          by_cases hk : k = b.1.orderEmbOfFin b.2 m
          · subst hk
            exact Finset.orderEmbOfFin_mem b.1 b.2 m
          · simp [vI, hk] at hzk
        exact hsupp (vI a j) hmem (a.1.orderEmbOfFin a.2 j) (by simp [vI])
      exact Subtype.ext (Finset.Subset.antisymm (hsub s t hst) (hsub t s hst.symm))
    have hPluckI : LinearIndependent F (fun s : I => exteriorPower.ιMulti F d (vI s)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc t
      let proj : (Fin n → F) →ₗ[F] (Fin d → F) :=
        { toFun := fun x j => x (t.1.orderEmbOfFin t.2 j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let alt : (Fin n → F) [⋀^Fin d]→ₗ[F] F :=
        (Matrix.detRowAlternating (n := Fin d) (R := F)).compLinearMap proj
      let L : ↥(⋀[F]^d (Fin n → F)) →ₗ[F] F :=
        exteriorPower.alternatingMapLinearEquiv alt
      have hL := congrArg L hc
      rw [map_zero, map_sum] at hL
      simp only [map_smul, smul_eq_mul] at hL
      have hval : ∀ s : I, L (exteriorPower.ιMulti F d (vI s)) = if s = t then 1 else 0 := by
        intro s
        change (exteriorPower.alternatingMapLinearEquiv alt) (exteriorPower.ιMulti F d (vI s)) = _
        rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
        change Matrix.det (fun i j : Fin d => vI s i (t.1.orderEmbOfFin t.2 j)) = _
        by_cases hst : s = t
        · subst hst
          rw [if_pos rfl]
          have hmat : (fun i j : Fin d => vI s i (s.1.orderEmbOfFin s.2 j)) = (1 : Matrix (Fin d) (Fin d) F) := by
            ext i j
            simp only [vI, Pi.single_apply, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : s.1.orderEmbOfFin s.2 j ≠ s.1.orderEmbOfFin s.2 i :=
                fun h => hij ((s.1.orderEmbOfFin s.2).injective h).symm
              simp [hij, hne]
          rw [hmat, Matrix.det_one]
        · rw [if_neg hst]
          have hnot : ∃ i : Fin d, s.1.orderEmbOfFin s.2 i ∉ t.1 := by
            by_contra hall
            push Not at hall
            have hsub : s.1 ⊆ t.1 := by
              intro x hx
              have hx' : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
                rwa [Finset.range_orderEmbOfFin]
              obtain ⟨i, rfl⟩ := hx'
              exact hall i
            exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2])))
          obtain ⟨i, hi⟩ := hnot
          refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
          have hne : t.1.orderEmbOfFin t.2 j ≠ s.1.orderEmbOfFin s.2 i := by
            intro h
            apply hi
            rw [← h]
            exact Finset.orderEmbOfFin_mem t.1 t.2 j
          simp [vI, hne]
      rw [Finset.sum_eq_single t] at hL
      · simpa [hval t] using hL
      · intro s _ hst
        simp [hval s, hst]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    refine ⟨fun k => UI (e k), hUI_inj.comp e.injective, fun k => vI (e k),
      fun k => ⟨hvI_li (e k), rfl⟩, ?_⟩
    exact hPluckI.comp e e.injective
  · -- Part 2: Dilworth family has size ≤ n - d + 1
    intro N U hU
    by_cases hN : N = 0
    · subst hN; omega
    · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
        Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
      have hcard := hU Finset.univ hne
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      have hle : Module.finrank F (⨆ i ∈ (Finset.univ : Finset (Fin N)), (U i).val : Submodule F (Fin n → F)) ≤ n := by
        simpa [Module.finrank_fin_fun] using
          Submodule.finrank_le (⨆ i ∈ (Finset.univ : Finset (Fin N)), (U i).val : Submodule F (Fin n → F))
      omega
