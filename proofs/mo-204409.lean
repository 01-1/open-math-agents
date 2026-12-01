import OMAStatements.S_mo_204409

/-!
# Existence of a finitely additive Lebesgue extension with no interval-half splitter

Source: https://mathoverflow.net/questions/204409
-/

open MeasureTheory Set
open scoped BigOperators

namespace OMA.P_mo_204409

open OMA.S_mo_204409

private lemma refMass_empty : refMass ∅ = 0 := by
  simp [refMass]

private lemma refMass_univ : refMass Set.univ = 1 := by
  simp [refMass]

private lemma refMass_nonneg (A : Set ℝ) : 0 ≤ refMass A :=
  ENNReal.toReal_nonneg

private lemma refMass_mono {A B : Set ℝ} (h : A ⊆ B) : refMass A ≤ refMass B := by
  unfold refMass
  have hne : volume (B ∩ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    simp
  exact ENNReal.toReal_mono hne (measure_mono (Set.inter_subset_inter_left _ h))

private lemma refMass_union {A B : Set ℝ} (_hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) : refMass (A ∪ B) = refMass A + refMass B := by
  unfold refMass
  rw [Set.union_inter_distrib_right]
  have hdisj : Disjoint (A ∩ Set.Icc (0 : ℝ) 1) (B ∩ Set.Icc (0 : ℝ) 1) :=
    hAB.mono Set.inter_subset_left Set.inter_subset_left
  have hB' : MeasurableSet (B ∩ Set.Icc (0 : ℝ) 1) := hB.inter measurableSet_Icc
  have hneA : volume (A ∩ Set.Icc (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_right)
  have hneB : volume (B ∩ Set.Icc (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_right)
  rw [measure_union hdisj hB', ENNReal.toReal_add hneA hneB]

private structure PartExt where
  carrier : Set (Set ℝ)
  empty_mem : ∅ ∈ carrier
  univ_mem : Set.univ ∈ carrier
  union_mem : ∀ {A B}, A ∈ carrier → B ∈ carrier → A ∪ B ∈ carrier
  sdiff_mem : ∀ {A B}, A ∈ carrier → B ∈ carrier → A \ B ∈ carrier
  val : Set ℝ → ℝ
  val_nonneg : ∀ A, 0 ≤ val A
  val_empty : val ∅ = 0
  val_univ : val Set.univ = 1
  val_add : ∀ {A B}, A ∈ carrier → B ∈ carrier → Disjoint A B → val (A ∪ B) = val A + val B
  measurable_mem : ∀ {A}, MeasurableSet A → A ∈ carrier
  measurable_eq : ∀ {A}, MeasurableSet A → val A = refMass A
  dense : ∀ {Y}, Y ∈ carrier → ∀ ε : ℝ, 0 < ε → ∃ A, MeasurableSet A ∧ val (symmDiff Y A) < ε

namespace PartExt

private lemma inter_mem (p : PartExt) {A B : Set ℝ} (hA : A ∈ p.carrier) (hB : B ∈ p.carrier) :
    A ∩ B ∈ p.carrier := by
  have : A ∩ B = A \ (A \ B) := by ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  rw [this]
  exact p.sdiff_mem hA (p.sdiff_mem hA hB)

private lemma symmDiff_mem (p : PartExt) {A B : Set ℝ} (hA : A ∈ p.carrier) (hB : B ∈ p.carrier) :
    symmDiff A B ∈ p.carrier :=
  p.union_mem (p.sdiff_mem hA hB) (p.sdiff_mem hB hA)

private lemma val_mono (p : PartExt) {A B : Set ℝ} (hA : A ∈ p.carrier) (hB : B ∈ p.carrier)
    (hAB : A ⊆ B) : p.val A ≤ p.val B := by
  have h1 : A ∪ (B \ A) = B := Set.union_sdiff_cancel hAB
  have h2 : Disjoint A (B \ A) := disjoint_sdiff_self_right
  rw [← h1, p.val_add hA (p.sdiff_mem hB hA) h2]
  linarith [p.val_nonneg (B \ A)]

private lemma val_union_le (p : PartExt) {A B : Set ℝ} (hA : A ∈ p.carrier) (hB : B ∈ p.carrier) :
    p.val (A ∪ B) ≤ p.val A + p.val B := by
  have h1 : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [h1, p.val_add hA (p.sdiff_mem hB hA) disjoint_sdiff_self_right]
  linarith [p.val_mono (p.sdiff_mem hB hA) hB Set.sdiff_subset]

end PartExt

private noncomputable def baseExt : PartExt where
  carrier := {A | MeasurableSet A}
  empty_mem := Set.mem_ofPred.mpr MeasurableSet.empty
  univ_mem := Set.mem_ofPred.mpr MeasurableSet.univ
  union_mem hA hB := Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hA).union (Set.mem_ofPred.mp hB))
  sdiff_mem hA hB := Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hA).diff (Set.mem_ofPred.mp hB))
  val := refMass
  val_nonneg A := refMass_nonneg A
  val_empty := refMass_empty
  val_univ := refMass_univ
  val_add hA hB hAB := refMass_union (Set.mem_ofPred.mp hA) (Set.mem_ofPred.mp hB) hAB
  measurable_mem hA := Set.mem_ofPred.mpr hA
  measurable_eq _ := rfl
  dense {Y} hY ε hε := ⟨Y, Set.mem_ofPred.mp hY, by simp [symmDiff_self, refMass_empty, hε]⟩

private instance : Preorder PartExt where
  le p₁ p₂ := p₁.carrier ⊆ p₂.carrier ∧ ∀ A ∈ p₁.carrier, p₁.val A = p₂.val A
  le_refl p := ⟨Subset.rfl, fun _ _ => rfl⟩
  le_trans p₁ p₂ p₃ h12 h23 :=
    ⟨h12.1.trans h23.1, fun A hA => (h12.2 A hA).trans (h23.2 A (h12.1 hA))⟩

private noncomputable def chainUB (c : Set PartExt) (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) : PartExt := by
  classical
  let carrier := ⋃ p ∈ c, p.carrier
  let val : Set ℝ → ℝ := fun A => if h : ∃ p ∈ c, A ∈ p.carrier then h.choose.val A else 0
  have hval_eq : ∀ {p : PartExt}, p ∈ c → ∀ {A : Set ℝ}, A ∈ p.carrier → val A = p.val A := by
    intro p hp A hA
    have hex : ∃ q ∈ c, A ∈ q.carrier := ⟨p, hp, hA⟩
    change (if h : ∃ q ∈ c, A ∈ q.carrier then h.choose.val A else 0) = p.val A
    rw [dif_pos hex]
    have hq := hex.choose_spec
    rcases hc.total hq.1 hp with hle | hle
    · exact hle.2 A hq.2
    · exact (hle.2 A hA).symm
  let p₀ := hne.some
  have hp₀ : p₀ ∈ c := hne.some_mem
  refine
    { carrier := carrier
      empty_mem := Set.mem_biUnion hp₀ p₀.empty_mem
      univ_mem := Set.mem_biUnion hp₀ p₀.univ_mem
      union_mem := fun {A B} hA hB => by
        obtain ⟨p₁, hp₁, hAp₁⟩ := Set.mem_iUnion₂.mp hA
        obtain ⟨p₂, hp₂, hBp₂⟩ := Set.mem_iUnion₂.mp hB
        rcases hc.total hp₁ hp₂ with hle | hle
        · exact Set.mem_biUnion hp₂ (p₂.union_mem (hle.1 hAp₁) hBp₂)
        · exact Set.mem_biUnion hp₁ (p₁.union_mem hAp₁ (hle.1 hBp₂))
      sdiff_mem := fun {A B} hA hB => by
        obtain ⟨p₁, hp₁, hAp₁⟩ := Set.mem_iUnion₂.mp hA
        obtain ⟨p₂, hp₂, hBp₂⟩ := Set.mem_iUnion₂.mp hB
        rcases hc.total hp₁ hp₂ with hle | hle
        · exact Set.mem_biUnion hp₂ (p₂.sdiff_mem (hle.1 hAp₁) hBp₂)
        · exact Set.mem_biUnion hp₁ (p₁.sdiff_mem hAp₁ (hle.1 hBp₂))
      val := val
      val_nonneg := fun A => by
        by_cases h : ∃ p ∈ c, A ∈ p.carrier
        · simp only [val, h, ↓reduceDIte]
          exact h.choose.val_nonneg A
        · simp [val, h]
      val_empty := by
        rw [hval_eq hp₀ p₀.empty_mem, p₀.val_empty]
      val_univ := by
        rw [hval_eq hp₀ p₀.univ_mem, p₀.val_univ]
      val_add := fun {A B} hA hB hAB => by
        obtain ⟨p₁, hp₁, hAp₁⟩ := Set.mem_iUnion₂.mp hA
        obtain ⟨p₂, hp₂, hBp₂⟩ := Set.mem_iUnion₂.mp hB
        rcases hc.total hp₁ hp₂ with hle | hle
        · have hAp₂ := hle.1 hAp₁
          rw [hval_eq hp₂ (p₂.union_mem hAp₂ hBp₂), hval_eq hp₂ hAp₂, hval_eq hp₂ hBp₂]
          exact p₂.val_add hAp₂ hBp₂ hAB
        · have hBp₁ := hle.1 hBp₂
          rw [hval_eq hp₁ (p₁.union_mem hAp₁ hBp₁), hval_eq hp₁ hAp₁, hval_eq hp₁ hBp₁]
          exact p₁.val_add hAp₁ hBp₁ hAB
      measurable_mem := fun {A} hA => Set.mem_biUnion hp₀ (p₀.measurable_mem hA)
      measurable_eq := fun {A} hA => by
        rw [hval_eq hp₀ (p₀.measurable_mem hA), p₀.measurable_eq hA]
      dense := fun {Y} hY ε hε => by
        obtain ⟨p, hp, hYp⟩ := Set.mem_iUnion₂.mp hY
        obtain ⟨A, hAm, hlt⟩ := p.dense hYp ε hε
        refine ⟨A, hAm, ?_⟩
        rw [hval_eq hp (p.symmDiff_mem hYp (p.measurable_mem hAm))]
        exact hlt }

private noncomputable def outerM (p : PartExt) (S : Set ℝ) : ℝ :=
  sInf (p.val '' {B | B ∈ p.carrier ∧ S ⊆ B})

private lemma outerM_nonneg (p : PartExt) (S : Set ℝ) : 0 ≤ outerM p S := by
  apply Real.sInf_nonneg
  rintro _ ⟨B, _, rfl⟩
  exact p.val_nonneg B

private lemma outerM_le_val (p : PartExt) {S B : Set ℝ} (hB : B ∈ p.carrier) (hSB : S ⊆ B) :
    outerM p S ≤ p.val B := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨C, _, rfl⟩
    exact p.val_nonneg C
  · exact ⟨B, ⟨hB, hSB⟩, rfl⟩

private lemma outerM_eq_val (p : PartExt) {A : Set ℝ} (hA : A ∈ p.carrier) :
    outerM p A = p.val A := by
  refine le_antisymm (outerM_le_val p hA Subset.rfl) ?_
  refine le_csInf ⟨p.val A, ⟨A, ⟨hA, Subset.rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨B, ⟨hB, hAB⟩, rfl⟩
  exact p.val_mono hA hB hAB

private lemma outerM_add_inter (p : PartExt) (X : Set ℝ) {A₁ A₂ : Set ℝ}
    (hA₁ : A₁ ∈ p.carrier) (hA₂ : A₂ ∈ p.carrier) (hdisj : Disjoint A₁ A₂) :
    outerM p (X ∩ (A₁ ∪ A₂)) = outerM p (X ∩ A₁) + outerM p (X ∩ A₂) := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hne1 : (p.val '' {B | B ∈ p.carrier ∧ X ∩ A₁ ⊆ B}).Nonempty :=
      ⟨p.val Set.univ, Set.univ, ⟨p.univ_mem, Set.subset_univ _⟩, rfl⟩
    have hne2 : (p.val '' {B | B ∈ p.carrier ∧ X ∩ A₂ ⊆ B}).Nonempty :=
      ⟨p.val Set.univ, Set.univ, ⟨p.univ_mem, Set.subset_univ _⟩, rfl⟩
    obtain ⟨_, ⟨B₁, ⟨hB₁, hsub₁⟩, rfl⟩, hlt₁⟩ :=
      Real.lt_sInf_add_pos hne1 (half_pos hε)
    obtain ⟨_, ⟨B₂, ⟨hB₂, hsub₂⟩, rfl⟩, hlt₂⟩ :=
      Real.lt_sInf_add_pos hne2 (half_pos hε)
    change p.val B₁ < outerM p (X ∩ A₁) + ε / 2 at hlt₁
    change p.val B₂ < outerM p (X ∩ A₂) + ε / 2 at hlt₂
    have hB : (B₁ ∩ A₁) ∪ (B₂ ∩ A₂) ∈ p.carrier :=
      p.union_mem (p.inter_mem hB₁ hA₁) (p.inter_mem hB₂ hA₂)
    have hsub : X ∩ (A₁ ∪ A₂) ⊆ (B₁ ∩ A₁) ∪ (B₂ ∩ A₂) := by
      rintro x ⟨hx, hx1 | hx2⟩
      · exact Or.inl ⟨hsub₁ ⟨hx, hx1⟩, hx1⟩
      · exact Or.inr ⟨hsub₂ ⟨hx, hx2⟩, hx2⟩
    have hle := outerM_le_val p hB hsub
    have hdisj' : Disjoint (B₁ ∩ A₁) (B₂ ∩ A₂) :=
      hdisj.mono Set.inter_subset_right Set.inter_subset_right
    rw [p.val_add (p.inter_mem hB₁ hA₁) (p.inter_mem hB₂ hA₂) hdisj'] at hle
    have hm₁ := p.val_mono (p.inter_mem hB₁ hA₁) hB₁ Set.inter_subset_left
    have hm₂ := p.val_mono (p.inter_mem hB₂ hA₂) hB₂ Set.inter_subset_left
    linarith
  · refine le_csInf ⟨p.val Set.univ, Set.univ, ⟨p.univ_mem, Set.subset_univ _⟩, rfl⟩ ?_
    rintro _ ⟨B, ⟨hB, hsub⟩, rfl⟩
    have h1 : outerM p (X ∩ A₁) ≤ p.val (B ∩ A₁) :=
      outerM_le_val p (p.inter_mem hB hA₁) fun x ⟨hx, hx1⟩ => ⟨hsub ⟨hx, Or.inl hx1⟩, hx1⟩
    have h2 : outerM p (X ∩ A₂) ≤ p.val (B ∩ A₂) :=
      outerM_le_val p (p.inter_mem hB hA₂) fun x ⟨hx, hx2⟩ => ⟨hsub ⟨hx, Or.inr hx2⟩, hx2⟩
    have hdisj' : Disjoint (B ∩ A₁) (B ∩ A₂) :=
      hdisj.mono Set.inter_subset_right Set.inter_subset_right
    have hu := p.val_mono (p.union_mem (p.inter_mem hB hA₁) (p.inter_mem hB hA₂)) hB
      (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    rw [p.val_add (p.inter_mem hB hA₁) (p.inter_mem hB hA₂) hdisj'] at hu
    linarith

private lemma outerM_compl_well_def (p : PartExt) (X : Set ℝ) {B₁ B₂ : Set ℝ}
    (hB₁ : B₁ ∈ p.carrier) (hB₂ : B₂ ∈ p.carrier) (heq : B₁ \ X = B₂ \ X) :
    p.val B₁ - outerM p (B₁ ∩ X) = p.val B₂ - outerM p (B₂ ∩ X) := by
  have aux : ∀ {C₁ C₂ : Set ℝ}, C₁ ∈ p.carrier → C₂ ∈ p.carrier → C₁ \ X = C₂ \ X →
      p.val C₁ - outerM p (C₁ ∩ X) = p.val (C₁ ∩ C₂) - outerM p ((C₁ ∩ C₂) ∩ X) := by
    intro C₁ C₂ hC₁ hC₂ hCeq
    have hsub : C₁ \ C₂ ⊆ X := by
      intro x ⟨hx1, hx2⟩
      by_contra hxX
      have : x ∈ C₁ \ X := ⟨hx1, hxX⟩
      rw [hCeq] at this
      exact hx2 this.1
    have hC1_eq : (C₁ ∩ C₂) ∪ (C₁ \ C₂) = C₁ := Set.inter_union_sdiff C₁ C₂
    have hdisj : Disjoint (C₁ ∩ C₂) (C₁ \ C₂) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hval1 : p.val C₁ = p.val (C₁ ∩ C₂) + p.val (C₁ \ C₂) := by
      conv_lhs => rw [← hC1_eq]
      exact p.val_add (p.inter_mem hC₁ hC₂) (p.sdiff_mem hC₁ hC₂) hdisj
    have hout1 : outerM p (C₁ ∩ X) = outerM p ((C₁ ∩ C₂) ∩ X) + p.val (C₁ \ C₂) := by
      have : C₁ ∩ X = X ∩ ((C₁ ∩ C₂) ∪ (C₁ \ C₂)) := by
        rw [hC1_eq, Set.inter_comm]
      rw [this, outerM_add_inter p X (p.inter_mem hC₁ hC₂) (p.sdiff_mem hC₁ hC₂) hdisj]
      have h1 : X ∩ (C₁ ∩ C₂) = (C₁ ∩ C₂) ∩ X := Set.inter_comm _ _
      have h2 : X ∩ (C₁ \ C₂) = C₁ \ C₂ := Set.inter_eq_right.mpr hsub
      rw [h1, h2, outerM_eq_val p (p.sdiff_mem hC₁ hC₂)]
    linarith
  have h1 := aux hB₁ hB₂ heq
  have h2 := aux hB₂ hB₁ heq.symm
  rw [Set.inter_comm B₂ B₁] at h2
  linarith

private noncomputable def extendExt (p : PartExt) (X : Set ℝ) : PartExt := by
  classical
  let carrier' : Set (Set ℝ) := {S | ∃ A ∈ p.carrier, ∃ B ∈ p.carrier, S = (A ∩ X) ∪ (B \ X)}
  let val' : Set ℝ → ℝ := fun S =>
    if h : S ∈ carrier' then
      let A := h.choose
      let B := h.choose_spec.2.choose
      outerM p (A ∩ X) + (p.val B - outerM p (B ∩ X))
    else 0
  have hval'_eq : ∀ {S A B : Set ℝ}, A ∈ p.carrier → B ∈ p.carrier →
      S = (A ∩ X) ∪ (B \ X) →
      val' S = outerM p (A ∩ X) + (p.val B - outerM p (B ∩ X)) := by
    intro S A B hA hB hS
    have hmem : S ∈ carrier' := ⟨A, hA, B, hB, hS⟩
    simp only [val', hmem, ↓reduceDIte]
    set A' := hmem.choose
    have hA' : A' ∈ p.carrier := hmem.choose_spec.1
    set B' := hmem.choose_spec.2.choose
    have hB' : B' ∈ p.carrier := hmem.choose_spec.2.choose_spec.1
    have hS' : S = (A' ∩ X) ∪ (B' \ X) := hmem.choose_spec.2.choose_spec.2
    have heqA : A' ∩ X = A ∩ X := by
      ext x
      have hx := congr_arg (fun T => x ∈ T) (hS'.symm.trans hS)
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff] at hx ⊢
      tauto
    have heqB : B' \ X = B \ X := by
      ext x
      have hx := congr_arg (fun T => x ∈ T) (hS'.symm.trans hS)
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff] at hx ⊢
      tauto
    rw [heqA, outerM_compl_well_def p X hB' hB heqB]
  have hp_sub : p.carrier ⊆ carrier' := fun A hA =>
    ⟨A, hA, A, hA, (Set.inter_union_sdiff A X).symm⟩
  have h_union : ∀ {S₁ S₂}, S₁ ∈ carrier' → S₂ ∈ carrier' → S₁ ∪ S₂ ∈ carrier' := by
    rintro S₁ S₂ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    refine ⟨A₁ ∪ A₂, p.union_mem hA₁ hA₂, B₁ ∪ B₂, p.union_mem hB₁ hB₂, ?_⟩
    ext x; simp; tauto
  have h_sdiff : ∀ {S₁ S₂}, S₁ ∈ carrier' → S₂ ∈ carrier' → S₁ \ S₂ ∈ carrier' := by
    rintro S₁ S₂ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    refine ⟨A₁ \ A₂, p.sdiff_mem hA₁ hA₂, B₁ \ B₂, p.sdiff_mem hB₁ hB₂, ?_⟩
    ext x; simp; tauto
  have h_nonneg : ∀ S, 0 ≤ val' S := fun S => by
    by_cases h : S ∈ carrier'
    · obtain ⟨A, hA, B, hB, hS⟩ := h
      rw [hval'_eq hA hB hS]
      have h1 : 0 ≤ outerM p (A ∩ X) := outerM_nonneg p (A ∩ X)
      have h2 : outerM p (B ∩ X) ≤ p.val B := outerM_le_val p hB Set.inter_subset_left
      linarith
    · simp [val', h]
  have h_add : ∀ {S₁ S₂}, S₁ ∈ carrier' → S₂ ∈ carrier' → Disjoint S₁ S₂ →
      val' (S₁ ∪ S₂) = val' S₁ + val' S₂ := by
    rintro S₁ S₂ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ hdisj
    have hdisjAX : Disjoint (A₁ ∩ X) (A₂ ∩ X) :=
      hdisj.mono Set.subset_union_left Set.subset_union_left
    have hdisjBX : Disjoint (B₁ \ X) (B₂ \ X) :=
      hdisj.mono Set.subset_union_right Set.subset_union_right
    let A₂' := A₂ \ A₁
    let B₂' := B₂ \ B₁
    have hA₂' : A₂' ∈ p.carrier := p.sdiff_mem hA₂ hA₁
    have hB₂' : B₂' ∈ p.carrier := p.sdiff_mem hB₂ hB₁
    have hAX_eq : A₂' ∩ X = A₂ ∩ X := by
      ext x; constructor
      · rintro ⟨⟨hx2, _⟩, hxX⟩; exact ⟨hx2, hxX⟩
      · rintro ⟨hx2, hxX⟩
        refine ⟨⟨hx2, fun hx1 => ?_⟩, hxX⟩
        exact hdisjAX.le_bot ⟨⟨hx1, hxX⟩, ⟨hx2, hxX⟩⟩
    have hBX_eq : B₂' \ X = B₂ \ X := by
      ext x; constructor
      · rintro ⟨⟨hx2, _⟩, hxX⟩; exact ⟨hx2, hxX⟩
      · rintro ⟨hx2, hxX⟩
        refine ⟨⟨hx2, fun hx1 => ?_⟩, hxX⟩
        exact hdisjBX.le_bot ⟨⟨hx1, hxX⟩, ⟨hx2, hxX⟩⟩
    have hUnion_eq : ((A₁ ∩ X) ∪ (B₁ \ X)) ∪ ((A₂ ∩ X) ∪ (B₂ \ X)) =
        ((A₁ ∪ A₂') ∩ X) ∪ ((B₁ ∪ B₂') \ X) := by
      ext x; simp [A₂', B₂']; tauto
    rw [hval'_eq (p.union_mem hA₁ hA₂') (p.union_mem hB₁ hB₂') hUnion_eq]
    rw [hval'_eq hA₁ hB₁ rfl, hval'_eq hA₂ hB₂ rfl]
    have hdisjA : Disjoint A₁ A₂' := disjoint_sdiff_self_right
    have hdisjB : Disjoint B₁ B₂' := disjoint_sdiff_self_right
    have haA : outerM p ((A₁ ∪ A₂') ∩ X) = outerM p (A₁ ∩ X) + outerM p (A₂' ∩ X) := by
      rw [Set.inter_comm _ X, outerM_add_inter p X hA₁ hA₂' hdisjA,
        Set.inter_comm X A₁, Set.inter_comm X A₂']
    have haB : outerM p ((B₁ ∪ B₂') ∩ X) = outerM p (B₁ ∩ X) + outerM p (B₂' ∩ X) := by
      rw [Set.inter_comm _ X, outerM_add_inter p X hB₁ hB₂' hdisjB,
        Set.inter_comm X B₁, Set.inter_comm X B₂']
    rw [haA, hAX_eq, p.val_add hB₁ hB₂' hdisjB, haB]
    have hwd := outerM_compl_well_def p X hB₂' hB₂ hBX_eq
    linarith
  have h_mono : ∀ {S₁ S₂}, S₁ ∈ carrier' → S₂ ∈ carrier' → S₁ ⊆ S₂ → val' S₁ ≤ val' S₂ := by
    intro S₁ S₂ h₁ h₂ h12
    have h1 : S₁ ∪ (S₂ \ S₁) = S₂ := Set.union_sdiff_cancel h12
    rw [← h1, h_add h₁ (h_sdiff h₂ h₁) disjoint_sdiff_self_right]
    linarith [h_nonneg (S₂ \ S₁)]
  have h_union_le : ∀ {S₁ S₂}, S₁ ∈ carrier' → S₂ ∈ carrier' →
      val' (S₁ ∪ S₂) ≤ val' S₁ + val' S₂ := by
    intro S₁ S₂ h₁ h₂
    have h1 : S₁ ∪ S₂ = S₁ ∪ (S₂ \ S₁) := by ext x; by_cases hx : x ∈ S₁ <;> simp [hx]
    rw [h1, h_add h₁ (h_sdiff h₂ h₁) disjoint_sdiff_self_right]
    linarith [h_mono (h_sdiff h₂ h₁) h₂ Set.sdiff_subset]
  refine
    { carrier := carrier'
      empty_mem := hp_sub p.empty_mem
      univ_mem := hp_sub p.univ_mem
      union_mem := h_union
      sdiff_mem := h_sdiff
      val := val'
      val_nonneg := h_nonneg
      val_empty := by
        rw [hval'_eq p.empty_mem p.empty_mem (by simp)]
        have h00 : outerM p (∅ ∩ X) = 0 := by
          simpa [p.val_empty] using outerM_eq_val p p.empty_mem
        rw [h00, p.val_empty]
        ring
      val_univ := by
        rw [hval'_eq p.univ_mem p.univ_mem (Set.inter_union_sdiff Set.univ X).symm, p.val_univ]
        ring
      val_add := h_add
      measurable_mem := fun {A} hA => hp_sub (p.measurable_mem hA)
      measurable_eq := fun {A} hA => by
        have hAp := p.measurable_mem hA
        rw [hval'_eq hAp hAp (Set.inter_union_sdiff A X).symm, p.measurable_eq hA]
        ring
      dense := fun {S} hS ε hε => by
        obtain ⟨A, hA, B, hB, rfl⟩ := hS
        have hε4 : 0 < ε / 4 := by linarith
        have hne1 : (p.val '' {C | C ∈ p.carrier ∧ A ∩ X ⊆ C}).Nonempty :=
          ⟨p.val Set.univ, Set.univ, ⟨p.univ_mem, Set.subset_univ _⟩, rfl⟩
        have hne2 : (p.val '' {C | C ∈ p.carrier ∧ B ∩ X ⊆ C}).Nonempty :=
          ⟨p.val Set.univ, Set.univ, ⟨p.univ_mem, Set.subset_univ _⟩, rfl⟩
        obtain ⟨_, ⟨C₁', ⟨hC₁', hsub₁⟩, rfl⟩, hlt₁⟩ := Real.lt_sInf_add_pos hne1 hε4
        obtain ⟨_, ⟨C₂', ⟨hC₂', hsub₂⟩, rfl⟩, hlt₂⟩ := Real.lt_sInf_add_pos hne2 hε4
        change p.val C₁' < outerM p (A ∩ X) + ε / 4 at hlt₁
        change p.val C₂' < outerM p (B ∩ X) + ε / 4 at hlt₂
        let C₁ := C₁' ∩ A
        let C₂ := C₂' ∩ B
        have hC₁ : C₁ ∈ p.carrier := p.inter_mem hC₁' hA
        have hC₂ : C₂ ∈ p.carrier := p.inter_mem hC₂' hB
        have hsubC₁ : A ∩ X ⊆ C₁ := fun x ⟨hxA, hxX⟩ => ⟨hsub₁ ⟨hxA, hxX⟩, hxA⟩
        have hsubC₂ : B ∩ X ⊆ C₂ := fun x ⟨hxB, hxX⟩ => ⟨hsub₂ ⟨hxB, hxX⟩, hxB⟩
        have hC₁X : C₁ ∩ X = A ∩ X :=
          Set.Subset.antisymm (Set.inter_subset_inter_left X Set.inter_subset_right)
            (Set.subset_inter hsubC₁ Set.inter_subset_right)
        have hC₂X : C₂ ∩ X = B ∩ X :=
          Set.Subset.antisymm (Set.inter_subset_inter_left X Set.inter_subset_right)
            (Set.subset_inter hsubC₂ Set.inter_subset_right)
        let D₂ := B \ C₂
        have hD₂ : D₂ ∈ p.carrier := p.sdiff_mem hB hC₂
        have hsymm1 : symmDiff (A ∩ X) C₁ = (∅ ∩ X) ∪ (C₁ \ X) := by
          ext x
          have hx1 := @hsubC₁ x
          have hx2 : x ∈ C₁ → x ∈ A := fun hx => hx.2
          simp only [symmDiff, Set.sup_eq_union, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff,
            Set.mem_empty_iff_false, false_and, false_or]
          tauto
        have hsymm2 : symmDiff (B \ X) D₂ = (∅ ∩ X) ∪ (C₂ \ X) := by
          ext x
          have hx1 := @hsubC₂ x
          have hx2 : x ∈ C₂ → x ∈ B := fun hx => hx.2
          simp only [symmDiff, Set.sup_eq_union, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff,
            Set.mem_empty_iff_false, false_and, false_or, D₂]
          tauto
        have h0 : outerM p (∅ ∩ X) = 0 := by
          simpa [p.val_empty] using outerM_eq_val p p.empty_mem
        have hv1 : val' (symmDiff (A ∩ X) C₁) < ε / 4 := by
          rw [hval'_eq p.empty_mem hC₁ hsymm1]
          have hm1 : p.val C₁ ≤ p.val C₁' := p.val_mono hC₁ hC₁' Set.inter_subset_left
          rw [h0, hC₁X]
          linarith
        have hv2 : val' (symmDiff (B \ X) D₂) < ε / 4 := by
          rw [hval'_eq p.empty_mem hC₂ hsymm2]
          have hm2 : p.val C₂ ≤ p.val C₂' := p.val_mono hC₂ hC₂' Set.inter_subset_left
          rw [h0, hC₂X]
          linarith
        let C := C₁ ∪ D₂
        have hC : C ∈ p.carrier := p.union_mem hC₁ hD₂
        have hAX_mem : A ∩ X ∈ carrier' := ⟨A, hA, ∅, p.empty_mem, by simp⟩
        have hBX_mem : B \ X ∈ carrier' := ⟨∅, p.empty_mem, B, hB, by simp⟩
        have hS_mem : (A ∩ X) ∪ (B \ X) ∈ carrier' := h_union hAX_mem hBX_mem
        have hsymm_sub : symmDiff ((A ∩ X) ∪ (B \ X)) C ⊆
            symmDiff (A ∩ X) C₁ ∪ symmDiff (B \ X) D₂ := by
          intro x hx
          simp only [symmDiff, Set.sup_eq_union, Set.mem_union, Set.mem_sdiff, C] at hx ⊢
          tauto
        have hsd1_mem : symmDiff (A ∩ X) C₁ ∈ carrier' :=
          h_union (h_sdiff hAX_mem (hp_sub hC₁)) (h_sdiff (hp_sub hC₁) hAX_mem)
        have hsd2_mem : symmDiff (B \ X) D₂ ∈ carrier' :=
          h_union (h_sdiff hBX_mem (hp_sub hD₂)) (h_sdiff (hp_sub hD₂) hBX_mem)
        have hsdS_C_mem : symmDiff ((A ∩ X) ∪ (B \ X)) C ∈ carrier' :=
          h_union (h_sdiff hS_mem (hp_sub hC)) (h_sdiff (hp_sub hC) hS_mem)
        have hvSC : val' (symmDiff ((A ∩ X) ∪ (B \ X)) C) < ε / 2 := by
          have hm := h_mono hsdS_C_mem (h_union hsd1_mem hsd2_mem) hsymm_sub
          have hu := h_union_le hsd1_mem hsd2_mem
          linarith
        obtain ⟨M, hMm, hvCM⟩ := p.dense hC (ε / 2) (by linarith)
        refine ⟨M, hMm, ?_⟩
        have hCM_eq : val' (symmDiff C M) = p.val (symmDiff C M) := by
          have hCMp := p.symmDiff_mem hC (p.measurable_mem hMm)
          rw [hval'_eq hCMp hCMp (Set.inter_union_sdiff _ X).symm]
          ring
        have htri : symmDiff ((A ∩ X) ∪ (B \ X)) M ⊆
            symmDiff ((A ∩ X) ∪ (B \ X)) C ∪ symmDiff C M := by
          simpa [Set.sup_eq_union] using symmDiff_triangle ((A ∩ X) ∪ (B \ X)) C M
        have hsdS_M_mem : symmDiff ((A ∩ X) ∪ (B \ X)) M ∈ carrier' :=
          h_union (h_sdiff hS_mem (hp_sub (p.measurable_mem hMm)))
            (h_sdiff (hp_sub (p.measurable_mem hMm)) hS_mem)
        have hsdC_M_mem : symmDiff C M ∈ carrier' :=
          hp_sub (p.symmDiff_mem hC (p.measurable_mem hMm))
        have hm := h_mono hsdS_M_mem (h_union hsdS_C_mem hsdC_M_mem) htri
        have hu := h_union_le hsdS_C_mem hsdC_M_mem
        linarith }

private lemma extendExt_ge (p : PartExt) (X : Set ℝ) : p ≤ extendExt p X := by
  refine ⟨fun A hA => ⟨A, hA, A, hA, (Set.inter_union_sdiff A X).symm⟩, fun A hA => ?_⟩
  classical
  let carrier' : Set (Set ℝ) := {S | ∃ A ∈ p.carrier, ∃ B ∈ p.carrier, S = (A ∩ X) ∪ (B \ X)}
  have hmem : A ∈ carrier' := ⟨A, hA, A, hA, (Set.inter_union_sdiff A X).symm⟩
  change p.val A = if h : A ∈ carrier' then
    outerM p (h.choose ∩ X) + (p.val h.choose_spec.2.choose - outerM p (h.choose_spec.2.choose ∩ X))
    else 0
  rw [dif_pos hmem]
  set A' := hmem.choose
  have hA' : A' ∈ p.carrier := hmem.choose_spec.1
  set B' := hmem.choose_spec.2.choose
  have hB' : B' ∈ p.carrier := hmem.choose_spec.2.choose_spec.1
  have hS' : A = (A' ∩ X) ∪ (B' \ X) := hmem.choose_spec.2.choose_spec.2
  have heqA : A' ∩ X = A ∩ X := by
    ext x
    have hx := congr_arg (fun T => x ∈ T) hS'
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff] at hx ⊢
    tauto
  have heqB : B' \ X = A \ X := by
    ext x
    have hx := congr_arg (fun T => x ∈ T) hS'
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff] at hx ⊢
    tauto
  rw [heqA, outerM_compl_well_def p X hB' hA heqB]
  ring

private lemma exists_dense_extension :
    ∃ m : Charge, IsExtension m ∧
      ∀ Y : Set ℝ, ∀ ε : ℝ, 0 < ε → ∃ A, MeasurableSet A ∧ m (symmDiff Y A) < ε := by
  have hz := zorn_le_nonempty₀ (Set.univ : Set PartExt) (fun c _ hc y hy => by
    refine ⟨chainUB c hc ⟨y, hy⟩, trivial, fun z hz => ?_⟩
    refine ⟨fun A hA => Set.mem_biUnion hz hA, fun A hA => ?_⟩
    classical
    have hex : ∃ q ∈ c, A ∈ q.carrier := ⟨z, hz, hA⟩
    change z.val A = if h : ∃ q ∈ c, A ∈ q.carrier then h.choose.val A else 0
    rw [dif_pos hex]
    have hq := hex.choose_spec
    rcases hc.total hq.1 hz with hle | hle
    · exact (hle.2 A hq.2).symm
    · exact hle.2 A hA) baseExt trivial
  obtain ⟨m_ext, _, _, hmax⟩ := hz
  have h_univ : ∀ X : Set ℝ, X ∈ m_ext.carrier := fun X => by
    have hle := hmax trivial (extendExt_ge m_ext X)
    exact hle.1 ⟨Set.univ, m_ext.univ_mem, ∅, m_ext.empty_mem, by simp⟩
  refine ⟨m_ext.val, ⟨m_ext.val_nonneg, m_ext.val_empty, m_ext.val_univ,
    fun A B hAB => m_ext.val_add (h_univ A) (h_univ B) hAB,
    fun A hA => m_ext.measurable_eq hA⟩,
    fun Y ε hε => m_ext.dense (h_univ Y) ε hε⟩

private noncomputable def insertInterval (a b : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(a, b)]
  | (c, d) :: rest =>
      if b ≤ c then (a, b) :: (c, d) :: rest
      else if d ≤ a then (c, d) :: insertInterval a b rest
      else insertInterval (min a c) (max b d) rest

private def listUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | (a, b) :: rest => Set.Ioo a b ∪ listUnion rest

private def SortedDisjoint : List (ℝ × ℝ) → Prop
  | [] => True
  | (a, b) :: rest =>
      0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ (∀ p ∈ rest, b ≤ p.1) ∧ SortedDisjoint rest

private lemma SortedDisjoint_left_ge (a b : ℝ) (L : List (ℝ × ℝ)) :
    ∀ q ∈ insertInterval a b L, a ≤ q.1 ∨ ∃ p ∈ L, p.1 ≤ q.1 := by
  induction L generalizing a b with
  | nil =>
      intro q hq
      simp only [insertInterval, List.mem_singleton] at hq
      subst hq
      exact Or.inl le_rfl
  | cons p rest ih =>
      rcases p with ⟨c, d⟩
      intro q hq
      simp only [insertInterval] at hq
      split_ifs at hq with hbc hda
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl le_rfl
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inr ⟨(c, d), List.mem_cons_self, le_rfl⟩
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, le_rfl⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inr ⟨(c, d), List.mem_cons_self, le_rfl⟩
        · rcases ih a b q hq with h | ⟨r, hr, hqr⟩
          · exact Or.inl h
          · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hqr⟩
      · rcases ih (min a c) (max b d) q hq with h | ⟨r, hr, hqr⟩
        · rcases le_total a c with hac | hca
          · exact Or.inl (by simpa [min_eq_left hac] using h)
          · exact Or.inr ⟨(c, d), List.mem_cons_self, by simpa [min_eq_right hca] using h⟩
        · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hqr⟩

private lemma insertInterval_sorted (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∀ L : List (ℝ × ℝ), SortedDisjoint L → SortedDisjoint (insertInterval a b L) := by
  intro L
  induction L generalizing a b with
  | nil =>
      intro _
      exact ⟨ha, hab, hb, fun _ h => by simp at h, trivial⟩
  | cons p rest ih =>
      rcases p with ⟨c, d⟩
      rintro ⟨hc, hcd, hd, hrest, hsd⟩
      simp only [insertInterval]
      split_ifs with hbc hda
      · refine ⟨ha, hab, hb, ?_, ⟨hc, hcd, hd, hrest, hsd⟩⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hbc
        · exact hbc.trans (hcd.le.trans (hrest q hq))
      · refine ⟨hc, hcd, hd, ?_, ih a b ha hab hb hsd⟩
        intro q hq
        rcases SortedDisjoint_left_ge a b rest q hq with h | ⟨r, hr, hqr⟩
        · exact hda.trans h
        · exact (hrest r hr).trans hqr
      · exact ih (min a c) (max b d) (le_min ha hc)
          (lt_of_le_of_lt (min_le_left a c) (lt_of_lt_of_le hab (le_max_left b d)))
          (max_le hb hd) hsd

private lemma insertInterval_union (a b : ℝ) (hab : a < b) :
    ∀ L : List (ℝ × ℝ), SortedDisjoint L →
      listUnion (insertInterval a b L) = Set.Ioo a b ∪ listUnion L := by
  intro L
  induction L generalizing a b with
  | nil =>
      intro _
      simp [insertInterval, listUnion]
  | cons p rest ih =>
      rcases p with ⟨c, d⟩
      rintro ⟨hc, hcd, hd, hrest, hsd⟩
      simp only [insertInterval]
      split_ifs with hbc hda
      · simp [listUnion]
      · simp only [listUnion, ih a b hab hsd]
        ext x; simp; tauto
      · have h_merge : Set.Ioo (min a c) (max b d) = Set.Ioo a b ∪ Set.Ioo c d := by
          push Not at hbc hda
          ext x
          simp only [Set.mem_Ioo, Set.mem_union, lt_max_iff, min_lt_iff]
          constructor
          · rintro ⟨hx1, hx2⟩
            rcases hx1 with hxa | hxc <;> rcases hx2 with hxb | hxd
            · exact Or.inl ⟨hxa, hxb⟩
            · by_cases hxc' : c < x
              · exact Or.inr ⟨hxc', hxd⟩
              · exact Or.inl ⟨hxa, by linarith⟩
            · by_cases hxa' : a < x
              · exact Or.inl ⟨hxa', hxb⟩
              · exact Or.inr ⟨hxc, by linarith⟩
            · exact Or.inr ⟨hxc, hxd⟩
          · rintro (⟨hxa, hxb⟩ | ⟨hxc, hxd⟩)
            · exact ⟨Or.inl hxa, Or.inl hxb⟩
            · exact ⟨Or.inr hxc, Or.inr hxd⟩
        rw [ih (min a c) (max b d)
            (lt_of_le_of_lt (min_le_left a c) (lt_of_lt_of_le hab (le_max_left b d))) hsd, h_merge]
        simp only [listUnion]
        ext x; simp; tauto

private lemma listUnion_measurable (L : List (ℝ × ℝ)) : MeasurableSet (listUnion L) := by
  induction L with
  | nil => exact MeasurableSet.empty
  | cons p rest ih => exact measurableSet_Ioo.union ih

private lemma listUnion_subset_Icc : ∀ L : List (ℝ × ℝ), SortedDisjoint L →
    listUnion L ⊆ Set.Icc (0 : ℝ) 1
  | [], _ => Set.empty_subset _
  | (a, b) :: rest, ⟨ha, _, hb, _, hsd⟩ => by
      refine Set.union_subset (fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩)
        (listUnion_subset_Icc rest hsd)

private lemma listUnion_disjoint_head {a b : ℝ} {rest : List (ℝ × ℝ)}
    (hrest : ∀ p ∈ rest, b ≤ p.1) : Disjoint (Set.Ioo a b) (listUnion rest) := by
  induction rest with
  | nil => exact Set.disjoint_empty _
  | cons q rest' ih =>
      simp only [listUnion]
      refine Disjoint.union_right ?_ (ih fun p hp => hrest p (List.mem_cons_of_mem _ hp))
      rw [Set.disjoint_iff]
      intro x ⟨hx1, hx2⟩
      have hbq := hrest q List.mem_cons_self
      linarith [hx1.2, hx2.1]

private lemma halfSplitter_listUnion {m : Charge} (hm : IsExtension m)
    {X : Set ℝ} (hXsplit : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → m (X ∩ Set.Icc a b) = (b - a) / 2) :
    ∀ L : List (ℝ × ℝ), SortedDisjoint L →
      m (X ∩ listUnion L) = refMass (listUnion L) / 2 := by
  intro L hsd
  have hm_nonneg := hm.1
  have hm_add := hm.2.2.2.1
  have hm_meas := hm.2.2.2.2
  have hm_mono : ∀ {A B : Set ℝ}, A ⊆ B → m A ≤ m B := fun {A B} hAB => by
    rw [← Set.union_sdiff_cancel hAB, hm_add A (B \ A) disjoint_sdiff_self_right]
    linarith [hm_nonneg (B \ A)]
  have hm_Ioo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → m (X ∩ Set.Ioo a b) = (b - a) / 2 := by
    intro a b ha hab hb
    have hsub : X ∩ Set.Ioo a b ⊆ X ∩ Set.Icc a b :=
      Set.inter_subset_inter_right X Set.Ioo_subset_Icc_self
    have hdiff_sub : (X ∩ Set.Icc a b) \ (X ∩ Set.Ioo a b) ⊆ {a, b} := by
      rintro x ⟨⟨_, hxa, hxb⟩, hnot⟩
      by_cases h1 : x = a
      · exact Or.inl h1
      · by_cases h2 : x = b
        · exact Or.inr h2
        · exfalso
          exact hnot ⟨‹_›, lt_of_le_of_ne hxa (Ne.symm h1), lt_of_le_of_ne hxb h2⟩
    have hdiff_le : m ((X ∩ Set.Icc a b) \ (X ∩ Set.Ioo a b)) ≤ 0 := by
      have := (hm_mono hdiff_sub).trans_eq (hm_meas {a, b}
        ((measurableSet_singleton a).union (measurableSet_singleton b)))
      have hvol : refMass {a, b} = 0 := by
        unfold refMass
        have h0 : volume (({a, b} : Set ℝ) ∩ Set.Icc (0 : ℝ) 1) = 0 :=
          measure_mono_null Set.inter_subset_left (Set.Finite.measure_zero (by simp) volume)
        rw [h0, ENNReal.toReal_zero]
      linarith
    have hdiff_eq : m ((X ∩ Set.Icc a b) \ (X ∩ Set.Ioo a b)) = 0 :=
      le_antisymm hdiff_le (hm_nonneg _)
    have hu : (X ∩ Set.Ioo a b) ∪ ((X ∩ Set.Icc a b) \ (X ∩ Set.Ioo a b)) = X ∩ Set.Icc a b :=
      Set.union_sdiff_cancel hsub
    have hsum := hm_add (X ∩ Set.Ioo a b) ((X ∩ Set.Icc a b) \ (X ∩ Set.Ioo a b))
      disjoint_sdiff_self_right
    rw [hu, hdiff_eq, add_zero] at hsum
    rw [← hsum, hXsplit a b ha hab.le hb]
  induction L with
  | nil =>
      simp [listUnion, hm.2.1, refMass_empty]
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      rcases hsd with ⟨ha, hab, hb, hrest, hsd'⟩
      simp only [listUnion, Set.inter_union_distrib_left]
      have hdisj_head := listUnion_disjoint_head (a := a) hrest
      have hdisj_X : Disjoint (X ∩ Set.Ioo a b) (X ∩ listUnion rest) :=
        hdisj_head.mono Set.inter_subset_right Set.inter_subset_right
      rw [hm_add _ _ hdisj_X, hm_Ioo a b ha hab hb, ih hsd',
        refMass_union measurableSet_Ioo (listUnion_measurable rest) hdisj_head]
      have href_Ioo : refMass (Set.Ioo a b) = b - a := by
        unfold refMass
        rw [Set.inter_eq_left.mpr (show Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 from
          fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩)]
        simp [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      rw [href_Ioo]
      ring

open Classical in
private noncomputable def ratIoo (U' : Set ℝ) (n : ℕ) : Set ℝ :=
  match Encodable.decode (α := ℚ × ℚ) n with
  | some (q₁, q₂) =>
      if (q₁ : ℝ) < q₂ ∧ Set.Ioo (q₁ : ℝ) q₂ ⊆ U' then Set.Ioo (q₁ : ℝ) q₂ else ∅
  | none => ∅

open Classical in
private noncomputable def buildList (U' : Set ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | n + 1 =>
      match Encodable.decode (α := ℚ × ℚ) n with
      | some (q₁, q₂) =>
          if (q₁ : ℝ) < q₂ ∧ Set.Ioo (q₁ : ℝ) q₂ ⊆ U' then
            insertInterval (q₁ : ℝ) q₂ (buildList U' n)
          else buildList U' n
      | none => buildList U' n

private lemma buildList_sd {U' : Set ℝ} (hU' : U' ⊆ Set.Ioo 0 1) :
    ∀ n, SortedDisjoint (buildList U' n)
  | 0 => trivial
  | n + 1 => by
      dsimp [buildList]
      cases hdec : Encodable.decode (α := ℚ × ℚ) n with
      | none => exact buildList_sd hU' n
      | some q =>
          dsimp only
          split_ifs with hq
          · have hqsub : Set.Ioo (q.1 : ℝ) q.2 ⊆ Set.Ioo 0 1 := hq.2.trans hU'
            have hle := (Set.Ioo_subset_Ioo_iff hq.1).mp hqsub
            exact insertInterval_sorted (q.1 : ℝ) q.2 hle.1 hq.1 hle.2 (buildList U' n)
              (buildList_sd hU' n)
          · exact buildList_sd hU' n

private lemma buildList_union {U' : Set ℝ} (hU' : U' ⊆ Set.Ioo 0 1) :
    ∀ n, listUnion (buildList U' (n + 1)) = Set.accumulate (ratIoo U') n
  | 0 => by
      have hacc0 : Set.accumulate (ratIoo U') 0 = ratIoo U' 0 := by
        ext x; simp
      rw [hacc0]
      dsimp [buildList, ratIoo]
      cases Encodable.decode (α := ℚ × ℚ) 0 with
      | none => simp [listUnion]
      | some q =>
          dsimp only
          split_ifs with hq
          · rw [insertInterval_union (q.1 : ℝ) q.2 hq.1 [] trivial]
            simp [listUnion]
          · simp [listUnion]
  | n + 1 => by
      have hacc : Set.accumulate (ratIoo U') (n + 1) =
          ratIoo U' (n + 1) ∪ Set.accumulate (ratIoo U') n := by
        ext x
        simp only [Set.mem_accumulate, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hxk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
          · exact Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, hxk⟩
          · exact Or.inl hxk
        · rintro (hx | ⟨k, hk, hxk⟩)
          · exact ⟨n + 1, le_rfl, hx⟩
          · exact ⟨k, hk.trans (Nat.le_succ _), hxk⟩
      rw [hacc, ← buildList_union hU' n]
      dsimp [buildList, ratIoo]
      cases Encodable.decode (α := ℚ × ℚ) (n + 1) with
      | none => simp
      | some q =>
          dsimp only
          split_ifs with hq
          · exact insertInterval_union (q.1 : ℝ) q.2 hq.1 (buildList U' (n + 1))
              (buildList_sd hU' (n + 1))
          · simp

private lemma union_sdiff_eq (A B : Set ℝ) : A ∪ B = A ∪ (B \ A) := by
  ext x; by_cases hx : x ∈ A <;> simp [hx]

private lemma exists_list_approx {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Set.Icc (0 : ℝ) 1) :
    ∃ L : List (ℝ × ℝ), SortedDisjoint L ∧ refMass (symmDiff S (listUnion L)) < 1 / 16 := by
  have hSvol : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono hS)
  obtain ⟨U, hSU, hUo, hUS⟩ :=
    hSm.exists_isOpen_sdiff_lt hSvol (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 32)).ne'
  let U' := U ∩ Set.Ioo (0 : ℝ) 1
  have hU'o : IsOpen U' := hUo.inter isOpen_Ioo
  have hU'sub : U' ⊆ Set.Ioo (0 : ℝ) 1 := Set.inter_subset_right
  have hf_eq : ⋃ n : ℕ, ratIoo U' n = U' := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun n => ?_
      dsimp [ratIoo]
      cases Encodable.decode (α := ℚ × ℚ) n with
      | none => exact Set.empty_subset _
      | some q =>
          dsimp only
          split_ifs with hq
          · exact hq.2
          · exact Set.empty_subset _
    · intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU'o x hx
      obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      have hsub : Set.Ioo (q₁ : ℝ) q₂ ⊆ U' := fun y hy => by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine Set.mem_iUnion.mpr ⟨Encodable.encode (q₁, q₂), ?_⟩
      simp only [ratIoo, Encodable.encodek]
      rw [if_pos ⟨hq₁r.trans hq₂l, hsub⟩]
      exact ⟨hq₁r, hq₂l⟩
  have hU'vol_le : volume U' ≤ 1 := by
    calc volume U' ≤ volume (Set.Ioo (0 : ℝ) 1) := measure_mono hU'sub
      _ = 1 := by simp
  have hU'vol_ne : volume U' ≠ ⊤ := ne_top_of_le_ne_top (by simp) hU'vol_le
  have htend : Filter.Tendsto (fun N => (volume (Set.accumulate (ratIoo U') N)).toReal)
      Filter.atTop (nhds (volume U').toReal) := by
    have ht := tendsto_measure_iUnion_accumulate (μ := volume) (f := ratIoo U')
    rw [hf_eq] at ht
    exact (ENNReal.tendsto_toReal hU'vol_ne).comp ht
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 32) (by norm_num)
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hN'
  let L := buildList U' (N + 1)
  refine ⟨L, buildList_sd hU'sub (N + 1), ?_⟩
  let V := listUnion L
  have hV_eq : V = Set.accumulate (ratIoo U') N := buildList_union hU'sub N
  have hV_sub_U' : V ⊆ U' := by
    change listUnion L ⊆ U'
    rw [buildList_union hU'sub N]
    exact (Set.accumulate_subset_iUnion N).trans_eq hf_eq
  have hVm : MeasurableSet V := listUnion_measurable L
  have hV_ne : volume V ≠ ⊤ := ne_top_of_le_ne_top hU'vol_ne (measure_mono hV_sub_U')
  have hU'V_lt : refMass (U' \ V) < 1 / 32 := by
    unfold refMass
    rw [Set.inter_eq_left.mpr (Set.sdiff_subset.trans hU'sub |>.trans Set.Ioo_subset_Icc_self)]
    rw [measure_sdiff hV_sub_U' hVm.nullMeasurableSet hV_ne,
      ENNReal.toReal_sub_of_le (measure_mono hV_sub_U') hU'vol_ne, hV_eq]
    linarith
  have hUS_lt : refMass (U \ S) < 1 / 32 := by
    have hle : volume ((U \ S) ∩ Set.Icc (0 : ℝ) 1) ≤ volume (U \ S) :=
      measure_mono Set.inter_subset_left
    have hlt := hle.trans_lt hUS.2
    unfold refMass
    have := ENNReal.toReal_strict_mono (by simp) hlt
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 32)] using this
  have hSU'_zero : refMass (S \ U') = 0 := by
    unfold refMass
    have hsub : (S \ U') ∩ Set.Icc (0 : ℝ) 1 ⊆ {0, 1} := by
      rintro x ⟨⟨hxS, hnot⟩, hx0, hx1⟩
      have hxU : x ∈ U := hSU hxS
      by_cases h0 : x = 0
      · exact Or.inl h0
      · by_cases h1 : x = 1
        · exact Or.inr h1
        · exfalso
          exact hnot ⟨hxU, lt_of_le_of_ne hx0 (Ne.symm h0), lt_of_le_of_ne hx1 h1⟩
    have h0 : volume ((S \ U') ∩ Set.Icc (0 : ℝ) 1) = 0 :=
      measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
    rw [h0, ENNReal.toReal_zero]
  have hsymm_sub : symmDiff S V ⊆ (S \ U') ∪ (U' \ V) ∪ (U \ S) := by
    intro x hx
    rcases hx with ⟨hxS, hxV⟩ | ⟨hxV, hxS⟩
    · by_cases hxU' : x ∈ U'
      · exact Or.inl (Or.inr ⟨hxU', hxV⟩)
      · exact Or.inl (Or.inl ⟨hxS, hxU'⟩)
    · exact Or.inr ⟨(hV_sub_U' hxV).1, hxS⟩
  have h1 := refMass_mono hsymm_sub
  have h2_eq := refMass_union
    ((hSm.diff hU'o.measurableSet).union (hU'o.measurableSet.diff hVm))
    ((hUo.measurableSet.diff hSm).diff ((hSm.diff hU'o.measurableSet).union (hU'o.measurableSet.diff hVm)))
    disjoint_sdiff_self_right
  have h2 : refMass ((S \ U') ∪ (U' \ V) ∪ (U \ S)) ≤
      refMass ((S \ U') ∪ (U' \ V)) + refMass (U \ S) := by
    rw [union_sdiff_eq, h2_eq]
    linarith [refMass_mono (Set.sdiff_subset : (U \ S) \ ((S \ U') ∪ (U' \ V)) ⊆ U \ S)]
  have h3_eq := refMass_union
    (hSm.diff hU'o.measurableSet)
    ((hU'o.measurableSet.diff hVm).diff (hSm.diff hU'o.measurableSet))
    disjoint_sdiff_self_right
  have h3 : refMass ((S \ U') ∪ (U' \ V)) ≤ refMass (S \ U') + refMass (U' \ V) := by
    rw [union_sdiff_eq, h3_eq]
    linarith [refMass_mono (Set.sdiff_subset : (U' \ V) \ (S \ U') ⊆ U' \ V)]
  linarith

end OMA.P_mo_204409

theorem OMA.solution : type_of% @OMA.S_mo_204409.main := by
  open OMA.P_mo_204409 OMA.S_mo_204409 in
  obtain ⟨m, hm_ext, hm_dense⟩ := exists_dense_extension
  refine ⟨m, hm_ext, ?_⟩
  rintro ⟨X, hXsub, hXsplit⟩
  have hm_nonneg := hm_ext.1
  have hm_add := hm_ext.2.2.2.1
  have hm_meas := hm_ext.2.2.2.2
  have hm_mono : ∀ {A B : Set ℝ}, A ⊆ B → m A ≤ m B := fun {A B} hAB => by
    rw [← Set.union_sdiff_cancel hAB, hm_add A (B \ A) disjoint_sdiff_self_right]
    linarith [hm_nonneg (B \ A)]
  have hm_union_le : ∀ A B : Set ℝ, m (A ∪ B) ≤ m A + m B := fun A B => by
    rw [union_sdiff_eq, hm_add A (B \ A) disjoint_sdiff_self_right]
    linarith [hm_mono (Set.sdiff_subset : B \ A ⊆ B)]
  have hmX : m X = 1 / 2 := by
    have h := hXsplit 0 1 le_rfl zero_le_one le_rfl
    rw [Set.inter_eq_left.mpr hXsub] at h
    linarith
  obtain ⟨A, hAm, hmXA⟩ := hm_dense X (1 / 16) (by norm_num)
  let S := A ∩ Set.Icc (0 : ℝ) 1
  have hSm : MeasurableSet S := hAm.inter measurableSet_Icc
  have hsymm_sub : symmDiff X S ⊆ symmDiff X A := by
    intro x hx
    rcases hx with ⟨hxX, hnot⟩ | ⟨⟨hxA, _⟩, hxnX⟩
    · exact Or.inl ⟨hxX, fun hxA => hnot ⟨hxA, hXsub hxX⟩⟩
    · exact Or.inr ⟨hxA, hxnX⟩
  have hmXS : m (symmDiff X S) < 1 / 16 := (hm_mono hsymm_sub).trans_lt hmXA
  have hmS_lb : 7 / 16 < m S := by
    have hsub : X ⊆ S ∪ symmDiff X S := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr (Or.inl ⟨hx, hxS⟩)
    have h1 := hm_mono hsub
    have h2 := hm_union_le S (symmDiff X S)
    linarith
  obtain ⟨L, hV_sd, hrefSV⟩ := exists_list_approx hSm Set.inter_subset_right
  let V := listUnion L
  have hVm : MeasurableSet V := listUnion_measurable L
  have hmSV : m (symmDiff S V) < 1 / 16 := by
    rw [hm_meas (symmDiff S V) (hSm.symmDiff hVm)]
    exact hrefSV
  have hmXV : m (symmDiff X V) < 1 / 8 := by
    have h1 : m (symmDiff X V) ≤ m (symmDiff X S ∪ symmDiff S V) :=
      hm_mono (by simpa [Set.sup_eq_union] using symmDiff_triangle X S V)
    have h2 := hm_union_le (symmDiff X S) (symmDiff S V)
    linarith
  have hmV_lb : 3 / 8 < m V := by
    have hsub : S ⊆ V ∪ symmDiff S V := by
      intro x hx
      by_cases hxV : x ∈ V
      · exact Or.inl hxV
      · exact Or.inr (Or.inl ⟨hx, hxV⟩)
    have h1 := hm_mono hsub
    have h2 := hm_union_le V (symmDiff S V)
    linarith
  have hmXV_eq : m (X ∩ V) = refMass V / 2 := halfSplitter_listUnion hm_ext hXsplit L hV_sd
  have hmV_eq : m V = refMass V := hm_meas V hVm
  have hmXV_lb : m V - m (symmDiff X V) ≤ m (X ∩ V) := by
    have hsub : V ⊆ (X ∩ V) ∪ symmDiff X V := by
      intro x hxV
      by_cases hxX : x ∈ X
      · exact Or.inl ⟨hxX, hxV⟩
      · exact Or.inr (Or.inr ⟨hxV, hxX⟩)
    have h1 := hm_mono hsub
    have h2 := hm_union_le (X ∩ V) (symmDiff X V)
    linarith
  linarith

