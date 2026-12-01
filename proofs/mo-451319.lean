import OMAStatements.S_mo_451319

theorem OMA.solution : type_of% @OMA.S_mo_451319.main := by
  intro h F H X _ A Z hZ
  -- the closure, and the pair (X \ Z, A \ Z)
  set C : Set X := closure Z with hC
  let Y : Set X := Zᶜ
  let AY : Set ↥Y := Subtype.val ⁻¹' A
  let Z' : Set ↥Y := Subtype.val ⁻¹' C
  have hZ'c : IsClosed Z' := isClosed_closure.preimage continuous_subtype_val
  have hZ'i : Z' ⊆ interior AY := by
    intro y hy
    exact preimage_interior_subset_interior_preimage continuous_subtype_val (hZ hy)
  have h1 := H (↥Y) AY Z' hZ'c hZ'i
  have h2 := H X A C isClosed_closure hZ
  -- comparison maps between (X \ Z) \ (C \ Z) and X \ C
  let φ : ↥(Z'ᶜ) → ↥(Cᶜ) := fun w => ⟨w.val.val, w.property⟩
  let ψ : ↥(Cᶜ) → ↥(Z'ᶜ) := fun x =>
    ⟨⟨x.val, fun hx => x.property (subset_closure hx)⟩, x.property⟩
  have hφ : Continuous φ :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hψ : Continuous ψ := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have mφ : Set.MapsTo φ (Subtype.val ⁻¹' AY) (Subtype.val ⁻¹' A) := fun _ hx => hx
  have mψ : Set.MapsTo ψ (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' AY) := fun _ hx => hx
  have hbij : Function.Bijective (F.map φ hφ mφ) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨F.map ψ hψ mψ, ?_, ?_⟩
    · intro a
      exact (F.map_comp φ ψ hφ hψ mφ mψ a).symm.trans (F.map_id _ a)
    · intro a
      exact (F.map_comp ψ φ hψ hφ mψ mφ a).symm.trans (F.map_id _ a)
  -- the two factorisations of the inclusion of X \ C in X
  have hcomm : (F.map (A := Subtype.val ⁻¹' A) (B := A) (Subtype.val : ↥(Cᶜ) → X)
        continuous_subtype_val (fun _ hx => hx)) ∘ F.map φ hφ mφ =
      (F.map (A := AY) (B := A) (Subtype.val : ↥Y → X) continuous_subtype_val
        (fun _ hx => hx)) ∘
      (F.map (A := Subtype.val ⁻¹' AY) (B := AY) (Subtype.val : ↥(Z'ᶜ) → ↥Y)
        continuous_subtype_val (fun _ hx => hx)) := by
    funext a
    exact (F.map_comp (C := A) φ (Subtype.val : ↥(Cᶜ) → X) hφ continuous_subtype_val mφ
      (fun _ hx => hx) a).symm.trans
      (F.map_comp (A := Subtype.val ⁻¹' AY) (B := AY) (C := A) (Subtype.val : ↥(Z'ᶜ) → ↥Y)
        (Subtype.val : ↥Y → X) continuous_subtype_val continuous_subtype_val
        (fun _ hx => hx) (fun _ hx => hx) a)
  have h3 := h2.comp hbij
  rw [hcomm] at h3
  exact (Function.Bijective.of_comp_iff _ h1).mp h3
