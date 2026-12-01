import OMAStatements.S_mo_375339

open OMA.S_mo_375339

theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  constructor
  · intro a b c d e f hdet
    constructor
    · intro himg
      have hP : ∀ x : ℝ, c * x + d * x ^ 2 + f = (a * x + b * x ^ 2 + e) ^ 2 := by
        intro x
        have hx : (x, x ^ 2) ∈ P := rfl
        have hmem : aff a b c d e f (x, x ^ 2) ∈ P := himg ▸ Set.mem_image_of_mem _ hx
        simpa [P, aff] using hmem
      have h0 := hP 0
      have h1 := hP 1
      have hm1 := hP (-1)
      have h2 := hP 2
      have hm2 := hP (-2)
      have hb2 : b ^ 2 = 0 := by nlinarith
      have hb : b = 0 := by nlinarith
      subst hb
      have hf : f = e ^ 2 := by nlinarith
      have hd : d = a ^ 2 := by nlinarith
      have hc : c = 2 * a * e := by nlinarith
      have ha : a ≠ 0 := by
        intro ha0
        apply hdet
        simp [ha0, hd]
      refine ⟨a, e, ha, ?_⟩
      ext ⟨x, y⟩ <;> simp [aff, tau, hf, hd, hc] <;> ring
    · rintro ⟨s, t, hs, hEq⟩
      rw [hEq]
      ext ⟨u, v⟩
      simp only [Set.mem_image, P, Set.mem_ofPred_eq, Prod.exists, tau]
      constructor
      · rintro ⟨x, y, rfl, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        ring
      · intro hv
        refine ⟨(u - t) / s, ((u - t) / s) ^ 2, rfl, ?_⟩
        ext <;> dsimp only
        · field_simp
          ring
        · rw [hv]
          field_simp
          ring
  · intro s t s' t'
    ext ⟨x, y⟩ <;> simp [tau] <;> ring
