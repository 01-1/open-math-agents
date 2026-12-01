import OMAStatements.S_mo_393133

open Metric

theorem OMA.solution : type_of% @OMA.S_mo_393133.main := by
  intro X _ _ α hα A B hA hB hAn hBn
  let f : ℝ → ℝ := fun t => (max t 0) ^ α
  have hfm : Monotone f := fun s t hst =>
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max hst le_rfl) hα.le
  have hfc : Continuous f :=
    (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hα.le)
  have hfe : ∀ t, 0 ≤ t → f t = t ^ α := fun t ht => by simp [f, max_eq_left ht]
  have : Nonempty A := hAn.to_subtype
  have : Nonempty B := hBn.to_subtype
  have hne : Metric.hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hAn hBn hA.isCompact.isBounded
      hB.isCompact.isBounded
  have hne' : Metric.hausdorffEDist B A ≠ ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  have bdd1 : BddAbove (Set.range fun b : B => infDist (b : X) A) := by
    refine ⟨hausdorffDist A B, ?_⟩
    rintro _ ⟨b, rfl⟩
    rw [hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem b.2 hne'
  have bdd2 : BddAbove (Set.range fun a : A => infDist (a : X) B) := by
    refine ⟨hausdorffDist A B, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact infDist_le_hausdorffDist_of_mem a.2 hne
  have hH : hausdorffDist A B = max (⨆ b : B, infDist (b : X) A) (⨆ a : A, infDist (a : X) B) := by
    apply le_antisymm
    · obtain ⟨b0, hb0⟩ := hBn
      refine hausdorffDist_le_of_infDist ?_ ?_ ?_
      · exact le_max_of_le_left (le_ciSup_of_le bdd1 ⟨b0, hb0⟩ infDist_nonneg)
      · intro a ha
        exact le_max_of_le_right (le_ciSup bdd2 ⟨a, ha⟩)
      · intro b hb
        exact le_max_of_le_left (le_ciSup bdd1 ⟨b, hb⟩)
    · refine max_le (ciSup_le fun b => ?_) (ciSup_le fun a => ?_)
      · rw [hausdorffDist_comm]
        exact infDist_le_hausdorffDist_of_mem b.2 hne'
      · exact infDist_le_hausdorffDist_of_mem a.2 hne
  have hS1 : (⨆ b : B, infDist (b : X) A ^ α) = f (⨆ b : B, infDist (b : X) A) := by
    rw [Monotone.map_ciSup_of_continuousAt hfc.continuousAt hfm bdd1]
    exact iSup_congr fun b => (hfe _ infDist_nonneg).symm
  have hS2 : (⨆ a : A, infDist (a : X) B ^ α) = f (⨆ a : A, infDist (a : X) B) := by
    rw [Monotone.map_ciSup_of_continuousAt hfc.continuousAt hfm bdd2]
    exact iSup_congr fun a => (hfe _ infDist_nonneg).symm
  have hD : OMA.S_mo_393133.snowD α A B = hausdorffDist A B ^ α := by
    simp only [OMA.S_mo_393133.snowD]
    rw [hS1, hS2, ← hfm.map_max, ← hH, hfe _ hausdorffDist_nonneg]
  refine ⟨hD, ?_⟩
  simp only [OMA.S_mo_393133.snowD, OMA.S_mo_393133.snowflakeHausdorff]
  have hinf : ∀ (S T : Set X) [Nonempty S] (y : X),
      (⨅ s : S, dist (s : X) y ^ α) = infDist y S ^ α := by
    intro S T _ y
    have hb : BddBelow (Set.range fun s : S => dist y (s : X)) :=
      ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩
    rw [infDist_eq_iInf, ← hfe _ (le_ciInf fun s => dist_nonneg),
      Monotone.map_ciInf_of_continuousAt hfc.continuousAt hfm hb]
    exact iInf_congr fun s => by rw [dist_comm, hfe _ dist_nonneg]
  congr 1
  · exact iSup_congr fun b => (hinf A A b).symm
  · exact iSup_congr fun a => (hinf B B a).symm
