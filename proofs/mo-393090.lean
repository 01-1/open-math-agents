import OMAStatements.S_mo_393090

open Set

theorem OMA.solution : type_of% @OMA.S_mo_393090.main := by
  intro f a b x hf h0 ha hb he
  rcases he with he | he
  · have hg : ContinuousOn (fun t => a + f t) (Icc 0 1) := continuousOn_const.add hf
    have hm : x ∈ Icc (a + f 0) (a + f 1) := ⟨by simpa [h0] using ha, he.le⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc zero_le_one hg hm
    exact ⟨t, ht, Or.inl ht'.symm⟩
  · have hg : ContinuousOn (fun t => b + f t) (Icc 0 1) := continuousOn_const.add hf
    have hm : x ∈ Icc (b + f 1) (b + f 0) := ⟨he.le, by simpa [h0] using hb⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' zero_le_one hg hm
    exact ⟨t, ht, Or.inr ht'.symm⟩
