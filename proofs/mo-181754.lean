import OMAStatements.S_mo_181754

namespace OMA.X_mo_181754

open Module

theorem inv_sup {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [Group G]
    (ρ : Representation k G V) (N : Subgroup G) {A B : Submodule k V}
    (hA : ∀ n : N, ∀ v ∈ A, ρ n v ∈ A) (hB : ∀ n : N, ∀ v ∈ B, ρ n v ∈ B) :
    ∀ n : N, ∀ v ∈ A ⊔ B, ρ n v ∈ A ⊔ B := by
  intro n v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (hA n a ha) (hB n b hb)

end OMA.X_mo_181754

open Module OMA.X_mo_181754 in
theorem OMA.solution : type_of% @OMA.S_mo_181754.main := by
  intro k _ G _ N hN V _ _ _ ρ hρ
  classical
  -- invariance predicate
  let Inv : Submodule k V → Prop := fun M => ∀ n : N, ∀ v ∈ M, ρ n v ∈ M
  have hnt : (⊤ : Submodule k V) ≠ ⊥ := by
    intro h
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    exact h.symm
  have hex : ∃ m : ℕ, ∃ M : Submodule k V, Inv M ∧ M ≠ ⊥ ∧ finrank k M = m :=
    ⟨_, ⊤, fun _ _ _ => Submodule.mem_top, hnt, rfl⟩
  set d0 := Nat.find hex with hd0
  obtain ⟨W0, hW0inv, hW0ne, hW0d⟩ := Nat.find_spec hex
  have hmin : ∀ M : Submodule k V, Inv M → M ≠ ⊥ → d0 ≤ finrank k M :=
    fun M h1 h2 => Nat.find_min' hex ⟨M, h1, h2, rfl⟩
  have hirr : ∀ M U : Submodule k V, finrank k M = d0 → Inv U → U ≤ M → U = ⊥ ∨ U = M := by
    intro M U hM hU hUM
    by_cases h : U = ⊥
    · exact Or.inl h
    · right
      apply Submodule.eq_of_le_of_finrank_eq hUM
      have := hmin U hU h
      have := Submodule.finrank_mono hUM
      omega
  -- translates
  let e : G → (V ≃ₗ[k] V) := fun g => LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by ext v; simp [Representation.self_inv_apply])
    (by ext v; simp [Representation.inv_self_apply])
  let f : G → Submodule k V := fun g => W0.map (ρ g)
  have hfd : ∀ g, finrank k (f g) = d0 := by
    intro g
    show finrank k (f g) = d0
    rw [hd0, ← hW0d]
    exact LinearEquiv.finrank_map_eq (e g) W0
  have hfinv : ∀ g, Inv (f g) := by
    intro g n v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
    have hc : g⁻¹ * (n : G) * g ∈ N := by
      have := hN.conj_mem n n.2 g⁻¹
      simpa using this
    have hw' := hW0inv ⟨_, hc⟩ w hw
    refine Submodule.mem_map.2 ⟨_, hw', ?_⟩
    simp only
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  have hfne : ∀ g, f g ≠ ⊥ := by
    intro g h
    have := hfd g
    rw [h, finrank_bot] at this
    have := hW0d ▸ (Submodule.finrank_eq_zero.not.2 hW0ne)
    omega
  -- sup of all translates is everything
  have hall : (⨆ g, f g) = ⊤ := by
    let X : Subrepresentation ρ := ⟨⨆ g, f g, by
      intro h v hv
      have : (⨆ g, f g) ≤ (⨆ g, f g).comap (ρ h) := by
        apply iSup_le
        intro g
        rw [← Submodule.map_le_iff_le_comap]
        have : (f g).map (ρ h) = f (h * g) := by
          simp only [f, Submodule.map_comp, ← Module.End.mul_eq_comp, map_mul]
          rw [← Submodule.map_comp, ← Module.End.mul_eq_comp]
        rw [this]
        exact le_iSup f (h * g)
      exact this hv⟩
    rcases hρ.eq_bot_or_eq_top X with h | h
    · exfalso
      have h1 : f 1 ≤ ⨆ g, f g := le_iSup f 1
      have h2 : (⨆ g, f g) = ⊥ := congrArg Subrepresentation.toSubmodule h
      rw [h2, le_bot_iff] at h1
      exact hfne 1 h1
    · exact congrArg Subrepresentation.toSubmodule h
  -- maximal independent family
  let Q : ℕ → Prop := fun m => ∃ T : Finset G, T.SupIndep f ∧ T.card = m
  have hQb : ∀ m, Q m → m ≤ finrank k V := by
    rintro m ⟨T, hT, rfl⟩
    have hi : iSupIndep (f ∘ ((↑) : T → G)) := hT.independent
    have := hi.subtype_ne_bot_le_finrank
    have hc : Fintype.card {i : T // (f ∘ ((↑) : T → G)) i ≠ ⊥} = T.card := by
      rw [Fintype.card_subtype]
      simp [hfne]
    omega
  set m0 := Nat.findGreatest Q (finrank k V) with hm0
  have hQ0 : Q 0 := ⟨∅, Finset.supIndep_empty _, rfl⟩
  obtain ⟨T, hT, hTc⟩ : Q m0 := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hTinv : Inv (T.sup f) := by
    apply Finset.sup_induction
    · intro n v hv; rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
    · intro A hA B hB; exact inv_sup ρ N hA hB
    · intro g _; exact hfinv g
  have hle : ∀ g, f g ≤ T.sup f := by
    intro g
    rcases hirr (f g) (f g ⊓ T.sup f) (hfd g)
      (fun n v hv => ⟨hfinv g n v hv.1, hTinv n v hv.2⟩) inf_le_left with h | h
    · exfalso
      have hgT : g ∉ T := by
        intro hg
        have : f g ≤ T.sup f := Finset.le_sup (f := f) hg
        rw [inf_eq_left.2 this] at h
        exact hfne g h
      have hdis : Disjoint (f g) (T.sup f) := disjoint_iff.2 h
      have hQ : Q (m0 + 1) := ⟨insert g T, hT.insert hdis, by rw [Finset.card_insert_of_notMem hgT, hTc]⟩
      have := Nat.le_findGreatest (hQb _ hQ) hQ
      omega
    · exact inf_eq_left.1 h
  have hTtop : T.sup f = ⊤ := by
    rw [eq_top_iff, ← hall]
    exact iSup_le hle
  -- build the answer
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let W : Fin T.card → Subrepresentation (ρ.comp N.subtype) := fun i =>
    ⟨f (eT i), fun n v hv => hfinv (eT i) n v hv⟩
  refine ⟨T.card, W, ?_, ?_, ?_⟩
  · apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact hT.independent.comp eT.injective
    · rw [← hTtop, Finset.sup_eq_iSup]
      apply le_antisymm
      · exact iSup_le fun i => le_biSup f (eT i).2
      · refine iSup₂_le fun g hg => ?_
        have := le_iSup (fun i => (W i).toSubmodule) (eT.symm ⟨g, hg⟩)
        simpa [W] using this
  · intro i
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
    · intro h
      have h' := congrArg Subrepresentation.toSubmodule h
      have : (⊤ : Submodule k (W i).toSubmodule) = ⊥ := h'.symm
      rw [Submodule.eq_bot_iff] at this
      apply hfne (eT i)
      rw [Submodule.eq_bot_iff]
      intro v hv
      have := this ⟨v, hv⟩ Submodule.mem_top
      simpa using congrArg Subtype.val this
    · intro U
      let U' : Submodule k V := U.toSubmodule.map (W i).toSubmodule.subtype
      have hU'inv : Inv U' := by
        intro n v hv
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hv
        exact Submodule.mem_map.2 ⟨_, U.apply_mem_toSubmodule n hx, rfl⟩
      have hU'le : U' ≤ f (eT i) := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := Submodule.mem_map.1 hv
        exact x.2
      rcases hirr (f (eT i)) U' (hfd _) hU'inv hU'le with h | h
      · left
        apply Subrepresentation.toSubmodule_injective
        show U.toSubmodule = ⊥
        rw [Submodule.eq_bot_iff]
        intro x hx
        have : (x : V) ∈ U' := Submodule.mem_map.2 ⟨x, hx, rfl⟩
        rw [h, Submodule.mem_bot] at this
        exact Subtype.ext this
      · right
        apply Subrepresentation.toSubmodule_injective
        show U.toSubmodule = ⊤
        rw [eq_top_iff]
        intro x _
        have : (x : V) ∈ U' := by rw [h]; exact x.2
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 this
        have : y = x := Subtype.ext hyx
        rw [← this]; exact hy
  · intro i j
    exact (hfd _).trans (hfd _).symm
