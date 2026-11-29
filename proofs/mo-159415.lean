import OMAStatements.S_mo_159415
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159415.main) := fun h => by
  let M : Ideal (Zsqrtd (-3)) :=
    { carrier := {z | 6 ∣ z.re ∧ 12 ∣ 3 * z.im - z.re}
      add_mem' := by
        rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
        simp only [Set.mem_ofPred_eq, Zsqrtd.re_add, Zsqrtd.im_add]
        omega
      zero_mem' := by simp
      smul_mem' := by
        rintro c x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        have him : x.im = 2 * a + 4 * b := by omega
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
        refine ⟨⟨c.re * a - c.im * a - 2 * c.im * b, ?_⟩,
          ⟨c.re * b + 2 * c.im * a + c.im * b, ?_⟩⟩
        · rw [ha, him]; ring
        · rw [ha, him]; ring }
  let I : Ideal (Zsqrtd (-3)) := Ideal.span {⟨3, 3⟩}
  let J : Ideal (Zsqrtd (-3)) := Ideal.span {⟨3, 1⟩}
  let K : Ideal (Zsqrtd (-3)) := Ideal.span {⟨2, 0⟩}
  have hIK : I ⊓ K ≤ M := by
    intro z hz
    obtain ⟨hzI, hzK⟩ := Submodule.mem_inf.mp hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hzI
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hzK
    have h1 := congrArg Zsqrtd.re hd
    have h2 := congrArg Zsqrtd.im hd
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
    show 6 ∣ _ ∧ 12 ∣ _
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    omega
  have hJK : J ⊓ K ≤ M := by
    intro z hz
    obtain ⟨hzJ, hzK⟩ := Submodule.mem_inf.mp hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hzJ
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hzK
    have h1 := congrArg Zsqrtd.re hd
    have h2 := congrArg Zsqrtd.im hd
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
    show 6 ∣ _ ∧ 12 ∣ _
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    omega
  have hIJ : (⟨0, 2⟩ : Zsqrtd (-3)) ∈ I ⊔ J := by
    have e : (⟨0, 2⟩ : Zsqrtd (-3)) = ⟨3, 3⟩ - ⟨3, 1⟩ := by ext <;> simp
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
      (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hK : (⟨0, 2⟩ : Zsqrtd (-3)) ∈ K :=
    Ideal.mem_span_singleton'.mpr ⟨⟨0, 1⟩, by ext <;> simp⟩
  have hnot : (⟨0, 2⟩ : Zsqrtd (-3)) ∉ M := by
    rintro ⟨_, h2⟩
    simp at h2
  have hcyc : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hgeom := hζ.geom_sum_eq_zero (by norm_num : 1 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hgeom
  have hs : (2 * IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ) + 1) *
      (2 * IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ) + 1) =
        ((-3 : ℤ) : CyclotomicField 3 ℚ) := by
    push_cast
    linear_combination 4 * hgeom
  let f : Zsqrtd (-3) →+* CyclotomicField 3 ℚ := Zsqrtd.lift ⟨_, hs⟩
  have hf : Function.Injective f :=
    Zsqrtd.lift_injective _ (fun n hn => by nlinarith [mul_self_nonneg n])
  have hbij : Function.Bijective f.rangeRestrict :=
    ⟨fun x y hxy => hf (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩
  let o := Ideal.relIsoOfBijective f.rangeRestrict hbij
  have key : (I ⊔ J) ⊓ K = I ⊓ K ⊔ J ⊓ K := by
    have := congrArg o (h (CyclotomicField 3 ℚ) f.range (o.symm I) (o.symm J) (o.symm K))
    simpa only [OrderIso.map_sup, OrderIso.map_inf, OrderIso.apply_symm_apply] using this
  have hmem : (⟨0, 2⟩ : Zsqrtd (-3)) ∈ I ⊓ K ⊔ J ⊓ K :=
    key ▸ Submodule.mem_inf.mpr ⟨hIJ, hK⟩
  exact hnot (sup_le hIK hJK hmem)
