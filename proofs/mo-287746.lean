import OMAStatements.S_mo_287746

open OMA.S_mo_287746

namespace OMA.X_mo_287746

theorem sr_to_lu {S : Type*} [Semigroup S] (b : S) (h : StronglyRegular b) : LocalUnit b := by
  obtain ⟨x, y, hx, hy⟩ := h
  have F1 : b * (b * x) = b := by rw [← mul_assoc]; exact hx.symm
  have F2 : y * b * b = b := by rw [mul_assoc]; exact hy.symm
  have F3 : y * b = b * x := by
    calc y * b = y * (b * (b * x)) := by rw [F1]
      _ = y * (b * b) * x := by simp only [mul_assoc]
      _ = b * x := by rw [← hy]
  have ee : b * x * (b * x) = b * x := by
    calc b * x * (b * x) = y * b * (b * x) := by rw [F3]
      _ = y * (b * (b * x)) := by simp only [mul_assoc]
      _ = y * b := by rw [F1]
      _ = b * x := F3
  have eb : b * x * b = b := by rw [← F3]; exact F2
  have hc : b * x * x = y * y * b := by
    calc b * x * x = y * b * x := by rw [F3]
      _ = y * (b * x) := mul_assoc _ _ _
      _ = y * (y * b) := by rw [F3]
      _ = y * y * b := (mul_assoc _ _ _).symm
  have ec : b * x * (b * x * x) = b * x * x := by
    calc b * x * (b * x * x) = b * x * (b * x) * x := by simp only [mul_assoc]
      _ = b * x * x := by rw [ee]
  have ce : b * x * x * (b * x) = b * x * x := by
    rw [hc]
    calc y * y * b * (b * x) = y * y * (b * (b * x)) := by simp only [mul_assoc]
      _ = y * y * b := by rw [F1]
  have bc : b * (b * x * x) = b * x := by
    calc b * (b * x * x) = b * (b * x) * x := by simp only [mul_assoc]
      _ = b * x := by rw [F1]
  have cb : b * x * x * b = b * x := by
    rw [hc]
    calc y * y * b * b = y * (y * b * b) := by simp only [mul_assoc]
      _ = y * b := by rw [F2]
      _ = b * x := F3
  exact ⟨b * x, b * x * x, ee, eb, F1, ec, ce, bc, cb⟩

theorem lu_to_sr {S : Type*} [Semigroup S] (b : S) (h : LocalUnit b) : StronglyRegular b := by
  obtain ⟨e, c, -, heb, hbe, -, -, hbc, hcb⟩ := h
  refine ⟨c, c, ?_, ?_⟩
  · rw [mul_assoc, hbc, hbe]
  · rw [← mul_assoc, hcb, heb]

end OMA.X_mo_287746

theorem OMA.solution : type_of% @OMA.S_mo_287746.main := by
  refine ⟨fun S _ a => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨b, hab, hb⟩
    exact ⟨b, hab, OMA.X_mo_287746.sr_to_lu b hb⟩
  · rintro ⟨b, hab, hb⟩
    exact ⟨b, hab, OMA.X_mo_287746.lu_to_sr b hb⟩
  · rintro ⟨b, hab, hb⟩
    refine ⟨b, hab, b, b, ?_, ?_⟩
    · rw [hb, hb]
    · rw [hb, hb]
  · refine ⟨Multiplicative ℤ, inferInstance, Multiplicative.ofAdd 1, ?_, ?_⟩
    · refine ⟨(Multiplicative.ofAdd 1)⁻¹, ⟨by group, by group⟩, Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 1, by group, by group⟩
    · rintro ⟨b, ⟨h1, -⟩, hb⟩
      have hb1 : b = 1 := by
        have := hb
        rwa [mul_eq_left] at this
      rw [hb1, mul_one, mul_eq_left] at h1
      exact absurd h1 (by decide)
