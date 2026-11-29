import OMAStatements.S_mo_220368
import Mathlib

open MeasureTheory Set

private def traceSpace {Ω : Type} (M : MeasurableSpace Ω) (E : Set Ω)
    (hE : MeasurableSet[M] E) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[M] (s ∩ E)
  measurableSet_empty := by simp
  measurableSet_compl s hs := by
    have : sᶜ ∩ E = E \ (s ∩ E) := by ext x; simp; tauto
    rw [this]
    exact hE.diff hs
  measurableSet_iUnion s hs := by
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion hs

theorem OMA.solution : type_of% @OMA.S_mo_220368.main := by
  intro Ω m f S T hS hT hmono hlim
  classical
  let M : MeasurableSpace Ω := ⨆ n, (hS n).measurableSpace
  have hle (n : ℕ) : S n ≤ T := by
    intro ω
    rw [hlim ω]
    exact le_iSup (fun n => S n ω) n
  apply le_antisymm
  · apply iSup_le
    intro n
    exact (hS n).measurableSpace_mono hT (hle n)
  · change hT.measurableSpace ≤ M
    intro A hA
    have hglobal : MeasurableSet[⨆ n, f n] A := (hT.measurableSet A).mp hA |>.1
    have ht : ∀ k : ℕ, {ω | (k : WithTop ℕ) < T ω} = ⋃ n, {ω | (k : WithTop ℕ) < S n ω} := by
      intro k
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        by_contra hn
        push Not at hn
        have ht : T ω ≤ k := by rw [hlim ω]; exact iSup_le hn
        exact not_le_of_gt h ht
      · rintro ⟨n,hn⟩
        exact lt_of_lt_of_le hn (hle n ω)
    have ht_meas (k : ℕ) : MeasurableSet[M] {ω | (k : WithTop ℕ) < T ω} := by
      rw [ht k]
      apply MeasurableSet.iUnion
      intro n
      exact le_iSup (fun n => (hS n).measurableSpace) n _ ((hS n).measurableSet_gt' k)
    let E : Set Ω := {ω | T ω = ⊤}
    have hEeq : E = ⋂ k : ℕ, {ω | (k : WithTop ℕ) < T ω} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h k; rw [h]; simp
      · intro h
        cases htval : T ω with
        | top => rfl
        | coe t =>
          have hh := h t
          rw [htval] at hh
          exact False.elim (by simpa using hh)
    have hE : MeasurableSet[M] E := by
      rw [hEeq]
      exact MeasurableSet.iInter ht_meas
    have local_meas (k : ℕ) (B : Set Ω) (hB : MeasurableSet[f k] B) :
        MeasurableSet[M] (B ∩ {ω | (k : WithTop ℕ) < T ω}) := by
      rw [ht k, Set.inter_iUnion]
      apply MeasurableSet.iUnion
      intro n
      have hB' : MeasurableSet[(isStoppingTime_const f (k+1)).measurableSpace] B := by
        rw [IsStoppingTime.measurableSpace_const]
        exact f.mono (Nat.le_succ k) _ hB
      have hpart := (isStoppingTime_const f (k+1)).measurableSet_inter_le (hS n) B hB'
      have hsub : ((isStoppingTime_const f (k+1)).min (hS n)).measurableSpace ≤ (hS n).measurableSpace := by
        exact ((isStoppingTime_const f (k+1)).min (hS n)).measurableSpace_mono (hS n)
          (fun ω => min_le_right _ _)
      apply le_iSup (fun n => (hS n).measurableSpace) n
      apply hsub
      convert hpart using 1
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      change (k : WithTop ℕ) < S n ω ↔ ((k+1 : ℕ) : WithTop ℕ) ≤ S n ω
      cases hSn : S n ω with
      | top => simp
      | coe v =>
          constructor
          · intro hv
            have hv' : k < v := WithTop.coe_lt_coe.mp hv
            exact WithTop.coe_le_coe.mpr (show k+1 ≤ v by omega)
          · intro hv
            have hv' : k+1 ≤ v := WithTop.coe_le_coe.mp hv
            exact WithTop.coe_lt_coe.mpr (show k < v by omega)
    have hEglobal : ∀ B : Set Ω, MeasurableSet[⨆ k, f k] B → MeasurableSet[M] (B ∩ E) := by
      have hbound : (⨆ k, f k) ≤ traceSpace M E hE := by
        apply iSup_le
        intro k B hB
        change MeasurableSet[M] (B ∩ E)
        have hloc := local_meas k B hB
        have heq : (B ∩ {ω | (k : WithTop ℕ) < T ω}) ∩ E = B ∩ E := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E]
          constructor
          · intro h; exact ⟨h.1.1,h.2⟩
          · rintro ⟨hB,hT⟩
            exact ⟨⟨hB, by rw [hT]; simp⟩,hT⟩
        rw [← heq]
        exact hloc.inter hE
      intro B hB
      exact hbound B hB
    have hpiece (n : ℕ) : MeasurableSet[M] (A ∩ {ω | T ω ≤ S n ω}) := by
      have hp := hT.measurableSet_inter_le (hS n) A hA
      have hsub : (hT.min (hS n)).measurableSpace ≤ (hS n).measurableSpace :=
        (hT.min (hS n)).measurableSpace_mono (hS n) (fun ω => min_le_right _ _)
      exact le_iSup (fun n => (hS n).measurableSpace) n _ (hsub _ hp)
    have hdecomp : A = (⋃ n, A ∩ {ω | T ω ≤ S n ω}) ∪ (A ∩ E) := by
      ext ω
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, E]
      constructor
      · intro hAω
        by_cases htop : T ω = ⊤
        · exact Or.inr ⟨hAω, htop⟩
        · left
          have hex : ∃ n, T ω ≤ S n ω := by
            cases htval : T ω with
            | top => exact False.elim (htop htval)
            | coe t =>
              cases t with
              | zero =>
                refine ⟨0, ?_⟩
                exact bot_le
              | succ t =>
                have hlt : (t : WithTop ℕ) < T ω := by
                  rw [htval]
                  exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t)
                have hmem : ω ∈ ⋃ n, {ω | (t : WithTop ℕ) < S n ω} := by
                  rw [← ht t]
                  exact hlt
                obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hmem
                refine ⟨n, ?_⟩
                cases hsval : S n ω with
                | top => simp [hsval]
                | coe v =>
                  simp only [Set.mem_ofPred_eq, hsval, WithTop.coe_lt_coe] at hn
                  have hn' : t < v := WithTop.coe_lt_coe.mp hn
                  exact WithTop.coe_le_coe.mpr (by omega)
          obtain ⟨n,hn⟩ := hex
          exact ⟨n,hAω,hn⟩
      · rintro (⟨n,hAω,_⟩ | ⟨hAω,_⟩) <;> exact hAω
    rw [hdecomp]
    exact (MeasurableSet.iUnion hpiece).union (hEglobal A hglobal)