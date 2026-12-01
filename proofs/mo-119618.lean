import OMAStatements.S_mo_119618

namespace OMA.P_mo_119618

open OMA.S_mo_119618

def finSuppSub : Submodule (ZMod 2) (ℕ → ZMod 2) where
  carrier := {f : ℕ → ZMod 2 | Set.Finite {n : ℕ | f n ≠ 0}}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    apply (ha.union hb).subset
    intro n hn
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hn
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra h
    push Not at h
    exact hn (by simp [h.1, h.2])
  smul_mem' c {a} ha := by
    apply ha.subset
    intro n hn
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hn ⊢
    intro h0
    apply hn
    simp [h0]

def G : Type := Multiplicative finSuppSub

instance : Group G := inferInstanceAs (Group (Multiplicative finSuppSub))
instance : TopologicalSpace G := ⊥
instance : DiscreteTopology G := ⟨rfl⟩

lemma denseRange_finSuppSub : DenseRange (fun g : G => (g.toAdd : ℕ → ZMod 2)) := by
  rw [denseRange_iff_closure_range]
  ext f
  simp only [Set.mem_univ, iff_true, mem_closure_iff]
  intro U hU hfU
  rw [isOpen_pi_iff] at hU
  obtain ⟨s, t, ht, hsub⟩ := hU f hfU
  let g0 : ℕ → ZMod 2 := fun n => if n ∈ s then f n else 0
  have hg0 : g0 ∈ finSuppSub := by
    show Set.Finite {n : ℕ | g0 n ≠ 0}
    apply s.finite_toSet.subset
    intro n hn
    simp only [Set.mem_ofPred_eq, g0] at hn
    by_contra hns
    exact hn (if_neg hns)
  refine ⟨g0, hsub ?_, ⟨Multiplicative.ofAdd ⟨g0, hg0⟩, rfl⟩⟩
  intro i hi
  have hi' : i ∈ s := hi
  have hfi : f i ∈ t i := (ht i hi).2
  dsimp only [g0]
  rw [if_pos hi']
  exact hfi

lemma exists_linear_vanishing_finSuppSub :
    ∃ ℓ : (ℕ → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ g ∈ finSuppSub, ℓ g = 0) ∧ ℓ (fun _ => 1) = 1 := by
  let V := (ℕ → ZMod 2) ⧸ finSuppSub
  let q : (ℕ → ZMod 2) →ₗ[ZMod 2] V := finSuppSub.mkQ
  let v0 : V := q (fun _ => 1)
  have hv0 : v0 ≠ 0 := by
    intro h
    have hmem : (fun _ : ℕ => (1 : ZMod 2)) ∈ finSuppSub :=
      (Submodule.Quotient.mk_eq_zero finSuppSub).mp h
    have hfin : Set.Finite {n : ℕ | (1 : ZMod 2) ≠ 0} := hmem
    have huniv : ({n : ℕ | (1 : ZMod 2) ≠ 0} : Set ℕ) = Set.univ := by
      ext n
      simp
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) {v0})
  let fSpan : Submodule.span (ZMod 2) {v0} →ₗ[ZMod 2] ZMod 2 :=
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) V v0 hv0).symm.toLinearMap
  let proj : V →ₗ[ZMod 2] Submodule.span (ZMod 2) {v0} :=
    Submodule.projectionOnto (Submodule.span (ZMod 2) {v0}) W hW
  let ℓV : V →ₗ[ZMod 2] ZMod 2 := fSpan.comp proj
  refine ⟨ℓV.comp q, ?_, ?_⟩
  · intro g hg
    simp only [LinearMap.comp_apply]
    have hqg : q g = 0 := (Submodule.Quotient.mk_eq_zero finSuppSub).mpr hg
    simp [hqg]
  · simp only [LinearMap.comp_apply]
    change fSpan (proj v0) = 1
    have hv0_mem : v0 ∈ Submodule.span (ZMod 2) {v0} := Submodule.subset_span rfl
    have hproj : proj v0 = ⟨v0, hv0_mem⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨v0, hv0_mem⟩
    rw [hproj]
    change (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) V v0 hv0).symm ⟨v0, hv0_mem⟩ = 1
    apply (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) V v0 hv0).injective
    simp [LinearEquiv.apply_symm_apply]

noncomputable def zmod2ToCircle : ZMod 2 → Circle :=
  fun x => if x = 0 then 1 else -1

lemma zmod2ToCircle_zero : zmod2ToCircle 0 = 1 := if_pos rfl

lemma zmod2ToCircle_one : zmod2ToCircle 1 = -1 := if_neg one_ne_zero

lemma zmod2ToCircle_add (x y : ZMod 2) :
    zmod2ToCircle (x + y) = zmod2ToCircle x * zmod2ToCircle y := by
  have hx : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hy : y = 0 ∨ y = 1 := by
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [zmod2ToCircle_zero]
  · simp [zmod2ToCircle_zero, zmod2ToCircle_one]
  · simp [zmod2ToCircle_zero, zmod2ToCircle_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, zmod2ToCircle_zero, zmod2ToCircle_one]
    simp

lemma zmod2ToCircle_one_ne_one : zmod2ToCircle 1 ≠ 1 := by
  simp only [zmod2ToCircle, one_ne_zero, ↓reduceIte, ne_eq]
  intro h
  have hc := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at hc

lemma hasDiscontinuousChar :
    HasDiscontinuousStoneCechChar G := by
  let ι : G → (ℕ → ZMod 2) := fun g => (g.toAdd : ℕ → ZMod 2)
  have hι_cont : Continuous ι := continuous_of_discreteTopology
  let π : StoneCech G → (ℕ → ZMod 2) := stoneCechExtend hι_cont
  have hπ_cont : Continuous π := continuous_stoneCechExtend hι_cont
  have hπ_unit : ∀ g : G, π (stoneCechUnit g) = ι g := fun g =>
    stoneCechExtend_stoneCechUnit hι_cont g
  have hπ_left : ∀ (g : G) (y : StoneCech G),
      π (leftMul g y) = ι g + π y := by
    intro g y
    have hc1 : Continuous (fun z : StoneCech G => π (leftMul g z)) :=
      hπ_cont.comp (continuous_stoneCechExtend continuous_of_discreteTopology)
    have hc2 : Continuous (fun z : StoneCech G => ι g + π z) :=
      continuous_const.add hπ_cont
    have heq : Set.EqOn (fun z => π (leftMul g z)) (fun z => ι g + π z)
        (Set.range (stoneCechUnit : G → StoneCech G)) := by
      rintro _ ⟨h, rfl⟩
      have hlm : leftMul g (stoneCechUnit h) = stoneCechUnit (g * h) :=
        stoneCechExtend_stoneCechUnit
          (continuous_of_discreteTopology : Continuous fun k : G => stoneCechUnit (g * k)) h
      dsimp only
      rw [hlm, hπ_unit, hπ_unit]
      rfl
    exact congrFun (hc1.ext_on denseRange_stoneCechUnit hc2 heq) y
  have hπ_mul : ∀ x y : StoneCech G, π (stoneCechMul x y) = π x + π y := by
    intro x y
    have hc1 : Continuous (fun z : StoneCech G => π (stoneCechMul z y)) :=
      hπ_cont.comp (continuous_stoneCechExtend continuous_of_discreteTopology)
    have hc2 : Continuous (fun z : StoneCech G => π z + π y) :=
      hπ_cont.add continuous_const
    have heq : Set.EqOn (fun z => π (stoneCechMul z y)) (fun z => π z + π y)
        (Set.range (stoneCechUnit : G → StoneCech G)) := by
      rintro _ ⟨g, rfl⟩
      have hsm : stoneCechMul (stoneCechUnit g) y = leftMul g y :=
        stoneCechExtend_stoneCechUnit
          (continuous_of_discreteTopology : Continuous fun k : G => leftMul k y) g
      dsimp only
      rw [hsm, hπ_left, hπ_unit]
    exact congrFun (hc1.ext_on denseRange_stoneCechUnit hc2 heq) x
  have hπ_surj : Function.Surjective π := by
    have hcl : IsClosed (Set.range π) :=
      isCompact_range hπ_cont |>.isClosed
    have hsub : Set.range ι ⊆ Set.range π := by
      rintro _ ⟨g, rfl⟩
      exact ⟨stoneCechUnit g, hπ_unit g⟩
    have huniv : Set.range π = Set.univ := by
      rw [← Set.univ_subset_iff, ← denseRange_finSuppSub.closure_range]
      exact hcl.closure_subset_iff.mpr hsub
    intro t
    have ht : t ∈ Set.range π := by rw [huniv]; trivial
    exact ht
  obtain ⟨ℓ, hℓ_zero, hℓ_one⟩ := exists_linear_vanishing_finSuppSub
  let γ : StoneCech G → Circle := fun x => zmod2ToCircle (ℓ (π x))
  refine ⟨γ, ?_, ?_⟩
  · intro x y
    simp only [γ, hπ_mul, map_add, zmod2ToCircle_add]
  · intro hγ_cont
    have h1 : ∀ g : G, γ (stoneCechUnit g) = 1 := by
      intro g
      simp only [γ, hπ_unit]
      have hg : ℓ (ι g) = 0 := hℓ_zero (ι g) g.toAdd.2
      simp [hg, zmod2ToCircle]
    have hall1 : ∀ x : StoneCech G, γ x = 1 := by
      intro x
      exact congrFun (hγ_cont.ext_on denseRange_stoneCechUnit continuous_const
        (by rintro _ ⟨g, rfl⟩; exact h1 g)) x
    obtain ⟨x0, hx0⟩ := hπ_surj (fun _ => 1)
    have hγx0 : γ x0 = zmod2ToCircle 1 := by
      simp [γ, hx0, hℓ_one]
    rw [hall1 x0] at hγx0
    exact zmod2ToCircle_one_ne_one hγx0.symm

end OMA.P_mo_119618

theorem OMA.solution : type_of% @OMA.S_mo_119618.main :=
  ⟨OMA.P_mo_119618.G, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_119618.hasDiscontinuousChar⟩
