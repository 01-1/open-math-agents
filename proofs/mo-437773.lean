import OMAStatements.S_mo_437773

open OMA.S_mo_437773

namespace OMA.P_mo_437773

private noncomputable def vec {d : ℕ} (s : ℕ) (A : Finset (Fin d)) : Fin d → ℝ :=
  fun j => if j ∈ A then (Real.sqrt s)⁻¹ else 0

private lemma vec_injective {d s : ℕ} (hs : 0 < s) : Function.Injective (vec (d := d) s) := by
  intro A B h
  have hsqrt : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  ext j
  have hj := congr_fun h j
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp [vec, hA, hB] at hj ⊢
  all_goals linarith

private lemma sdiff_card_eq {d : ℕ} {A B : Finset (Fin d)} (hAB : A.card = B.card) :
    (A \ B).card = (B \ A).card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

private lemma dist_sq_vec {d s : ℕ} (hs : 0 < s) {A B : Finset (Fin d)}
    (hA : A.card = s) (hB : B.card = s) :
    ∑ j : Fin d, (vec s A j - vec s B j) ^ 2 = 2 * ((A \ B).card : ℝ) / s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hc_sq : ((Real.sqrt s)⁻¹) ^ 2 = (s : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hs_pos.le]
  have hterm : ∀ j : Fin d, (vec s A j - vec s B j) ^ 2 =
      (if j ∈ A \ B then (s : ℝ)⁻¹ else 0) + (if j ∈ B \ A then (s : ℝ)⁻¹ else 0) := by
    intro j
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;>
      simp [vec, hjA, hjB, hc_sq]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  rw [sdiff_card_eq (hA.trans hB.symm)]
  ring

end OMA.P_mo_437773

theorem OMA.solution : type_of% @OMA.S_mo_437773.main := by
  intro d k ε hε s hsk hsd
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨{0}, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simp
    · simp [Set.pairwise_singleton]
    · simp only [Nat.choose_zero_right, Finset.card_singleton, one_mul]
      have h0 : 0 ∈ (Finset.range (0 + 1)).filter (fun i : ℕ => 2 * (i : ℝ) ≤ ε ^ 2 * (0 : ℕ)) := by
        simp
      have hle := Finset.single_le_sum (fun i _ => Nat.zero_le ((0 : ℕ).choose i * (d - 0).choose i)) h0
      simpa [OMA.S_mo_437773.volume] using hle
  · let U : Finset (Finset (Fin d)) := Finset.univ.powersetCard s
    let X : Finset (Fin d → ℝ) := U.image (OMA.P_mo_437773.vec s)
    let R : (Fin d → ℝ) → (Fin d → ℝ) → Prop := fun x y => ε ^ 2 < ∑ j, (x j - y j) ^ 2
    let C : Finset (Finset (Fin d → ℝ)) := X.powerset.filter (fun P => (P : Set (Fin d → ℝ)).Pairwise R)
    have hC_empty : (∅ : Finset (Fin d → ℝ)) ∈ C := by
      simp [C]
    obtain ⟨P, hPC, hPmax⟩ := C.exists_max_image Finset.card ⟨∅, hC_empty⟩
    have hPX : P ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hPC).1
    have hPpair : (P : Set (Fin d → ℝ)).Pairwise R := (Finset.mem_filter.mp hPC).2
    refine ⟨P, ?_, hPpair, ?_⟩
    · intro x hx
      obtain ⟨A, hAU, rfl⟩ := Finset.mem_image.mp (hPX hx)
      have hAcard : A.card = s := (Finset.mem_powersetCard.mp hAU).2
      refine ⟨?_, ?_⟩
      · have hfilt : Finset.univ.filter (fun i => OMA.P_mo_437773.vec s A i ≠ 0) = A := by
          ext i
          have hc : (Real.sqrt s)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)).ne'
          simp [OMA.P_mo_437773.vec, hc]
        rw [hfilt, hAcard]
        exact hsk
      · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
        have hc_sq : ((Real.sqrt s)⁻¹) ^ 2 = (s : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt hs_pos.le]
        have hsum : ∑ i : Fin d, (OMA.P_mo_437773.vec s A i) ^ 2 = ∑ i ∈ A, (s : ℝ)⁻¹ := by
          have : ∀ i : Fin d, (OMA.P_mo_437773.vec s A i) ^ 2 = if i ∈ A then (s : ℝ)⁻¹ else 0 := by
            intro i
            by_cases hi : i ∈ A <;> simp [OMA.P_mo_437773.vec, hi, hc_sq]
          simp [this]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, hAcard, mul_inv_cancel₀ hs_pos.ne']
    · have hcover : X ⊆ P.biUnion (fun x => X.filter (fun y => ∑ j, (x j - y j) ^ 2 ≤ ε ^ 2)) := by
        intro y hyX
        rw [Finset.mem_biUnion]
        by_contra hnone
        push Not at hnone
        have hyP : y ∉ P := by
          intro hyP
          have h0 : ∑ j, (y j - y j) ^ 2 ≤ ε ^ 2 := by
            simp [sq_nonneg]
          exact hnone y hyP (Finset.mem_filter.mpr ⟨hyX, h0⟩)
        have hRsymm : ∀ a b, R a b → R b a := by
          intro a b hab
          simpa [R, sub_sq_comm] using hab
        have hP' : insert y P ∈ C := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hyX, hPX⟩, ?_⟩
          rw [Finset.coe_insert, Set.pairwise_insert]
          refine ⟨hPpair, fun x hx _ => ?_⟩
          have hx' := hnone x hx
          simp only [Finset.mem_filter, hyX, true_and, not_le] at hx'
          exact ⟨hRsymm x y hx', hx'⟩
        have hle := hPmax (insert y P) hP'
        rw [Finset.card_insert_of_notMem hyP] at hle
        omega
      have hXcard : X.card = d.choose s := by
        rw [Finset.card_image_of_injective U (OMA.P_mo_437773.vec_injective hs)]
        simp [U]
      have hball : ∀ x ∈ P, (X.filter (fun y => ∑ j, (x j - y j) ^ 2 ≤ ε ^ 2)).card ≤
          OMA.S_mo_437773.volume d s ε := by
        intro x hxP
        obtain ⟨A, hAU, rfl⟩ := Finset.mem_image.mp (hPX hxP)
        have hAcard : A.card = s := (Finset.mem_powersetCard.mp hAU).2
        have hsub : X.filter (fun y => ∑ j, (OMA.P_mo_437773.vec s A j - y j) ^ 2 ≤ ε ^ 2) ⊆
            (U.filter (fun B => 2 * ((A \ B).card : ℝ) ≤ ε ^ 2 * s)).image (OMA.P_mo_437773.vec s) := by
          intro y hy
          rw [Finset.mem_filter] at hy
          rcases hy with ⟨hyX, hdist⟩
          obtain ⟨B, hBU, rfl⟩ := Finset.mem_image.mp hyX
          have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBU).2
          rw [OMA.P_mo_437773.dist_sq_vec hs hAcard hBcard,
            div_le_iff₀ (Nat.cast_pos.mpr hs)] at hdist
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBU, hdist⟩)
        refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
        have hpart : U.filter (fun B => 2 * ((A \ B).card : ℝ) ≤ ε ^ 2 * s) ⊆
            ((Finset.range (s + 1)).filter (fun i : ℕ => 2 * (i : ℝ) ≤ ε ^ 2 * s)).biUnion
              (fun i => U.filter (fun B => (A \ B).card = i)) := by
          intro B hB
          rw [Finset.mem_filter] at hB
          rw [Finset.mem_biUnion]
          refine ⟨(A \ B).card, Finset.mem_filter.mpr ⟨?_, hB.2⟩, Finset.mem_filter.mpr ⟨hB.1, rfl⟩⟩
          rw [Finset.mem_range, Nat.lt_succ_iff, ← hAcard]
          exact Finset.card_le_card Finset.sdiff_subset
        refine (Finset.card_le_card hpart).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun i _ => ?_
        have hinj : (U.filter (fun B => (A \ B).card = i)).card ≤
            ((A.powersetCard i) ×ˢ ((Finset.univ \ A).powersetCard i)).card := by
          refine Finset.card_le_card_of_injOn (fun B => (A \ B, B \ A)) ?_ ?_
          · intro B hB
            rw [Finset.mem_coe, Finset.mem_filter] at hB
            have hBcard : B.card = s := (Finset.mem_powersetCard.mp hB.1).2
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
            refine ⟨⟨Finset.sdiff_subset, hB.2⟩, ⟨?_, ?_⟩⟩
            · intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
              exact hx.2
            · rw [← OMA.P_mo_437773.sdiff_card_eq (hAcard.trans hBcard.symm), hB.2]
          · intro B₁ _ B₂ _ hEq
            have h1 : A \ B₁ = A \ B₂ := congr_arg Prod.fst hEq
            have h2 : B₁ \ A = B₂ \ A := congr_arg Prod.snd hEq
            ext x
            by_cases hx : x ∈ A
            · have h1x := congr_arg (fun S => x ∈ S) h1
              simp only [Finset.mem_sdiff, hx, true_and] at h1x
              tauto
            · have h2x := congr_arg (fun S => x ∈ S) h2
              simp only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] at h2x
              exact eq_iff_iff.mp h2x
        refine hinj.trans ?_
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hAcard,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAcard]
      calc d.choose s = X.card := hXcard.symm
        _ ≤ (P.biUnion (fun x => X.filter (fun y => ∑ j, (x j - y j) ^ 2 ≤ ε ^ 2))).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ x ∈ P, (X.filter (fun y => ∑ j, (x j - y j) ^ 2 ≤ ε ^ 2)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ P, OMA.S_mo_437773.volume d s ε := Finset.sum_le_sum hball
        _ = P.card * OMA.S_mo_437773.volume d s ε := by rw [Finset.sum_const, smul_eq_mul]
