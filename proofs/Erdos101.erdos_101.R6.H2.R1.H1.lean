import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1

/-!
# Four-partite dual rainbow partitioning for Erdos101.erdos_101.R6.H2.R1.H1

Averaging over all `4^|A|` functions `χ : A → Fin 4`, every 4-fold dual concurrency vertex
`q ∈ Q` receives all four colors on `24 * 4^(|A| - 4) = (3 / 32) * 4^|A|` colorings.
Hence there exists a 4-coloring whose color classes `A0, A1, A2, A3` satisfy
`|Q'| ≥ (3 / 32) * η * |A|^2`.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101R6H2R1H1Proof

private lemma four_distinct_of_card_four {S : Finset ℝ²} (h : S.card = 4) :
    ∃ x0 x1 x2 x3 : ℝ², S = {x0, x1, x2, x3} ∧
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
  have hpos : 0 < S.card := by omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
  let S1 := S.erase x0
  have h1 : S1.card = 3 := by rw [Finset.card_erase_of_mem hx0, h]
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
  let S2 := S1.erase x1
  have h2 : S2.card = 2 := by rw [Finset.card_erase_of_mem hx1, h1]
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
  let S3 := S2.erase x2
  have h3 : S3.card = 1 := by rw [Finset.card_erase_of_mem hx2, h2]
  obtain ⟨x3, hx3eq⟩ := Finset.card_eq_one.mp h3
  have hx3 : x3 ∈ S3 := hx3eq.symm ▸ Finset.mem_singleton_self x3
  have h10 : x1 ≠ x0 := (Finset.mem_erase.mp hx1).1
  have h21 : x2 ≠ x1 := (Finset.mem_erase.mp hx2).1
  have h20 : x2 ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx2).2).1
  have h32 : x3 ≠ x2 := (Finset.mem_erase.mp hx3).1
  have h31 : x3 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3).2).1
  have h30 : x3 ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx3).2).2).1
  refine ⟨x0, x1, x2, x3, ?_, h10.symm, h20.symm, h30.symm, h21.symm, h31.symm, h32.symm⟩
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy
    by_cases e0 : y = x0
    · exact Or.inl e0
    · right
      have hy1 : y ∈ S1 := Finset.mem_erase.mpr ⟨e0, hy⟩
      by_cases e1 : y = x1
      · exact Or.inl e1
      · right
        have hy2 : y ∈ S2 := Finset.mem_erase.mpr ⟨e1, hy1⟩
        by_cases e2 : y = x2
        · exact Or.inl e2
        · right
          have hy3 : y ∈ S3 := Finset.mem_erase.mpr ⟨e2, hy2⟩
          rw [hx3eq, Finset.mem_singleton] at hy3
          exact hy3
  · rintro (rfl | rfl | rfl | rfl)
    · exact hx0
    · exact (Finset.mem_erase.mp hx1).2
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx2).2).2
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx3).2).2).2

private lemma rainbow_colorings_card {A : Finset ℝ²} {F : Finset ℝ²}
    (hFA : F ⊆ A) (hF4 : F.card = 4) :
    24 * 4 ^ (A.card - 4) ≤
      (Finset.univ.filter (fun χ : {a // a ∈ A} → Fin 4 =>
        ∀ c : Fin 4, (F.filter (fun a => ∃ ha : a ∈ A, χ ⟨a, ha⟩ = c)).card = 1)).card := by
  obtain ⟨x0, x1, x2, x3, hFeq, h01, h02, h03, h12, h13, h23⟩ := four_distinct_of_card_four hF4
  have hx0A : x0 ∈ A := hFA (hFeq.symm ▸ by simp)
  have hx1A : x1 ∈ A := hFA (hFeq.symm ▸ by simp)
  have hx2A : x2 ∈ A := hFA (hFeq.symm ▸ by simp)
  have hx3A : x3 ∈ A := hFA (hFeq.symm ▸ by simp)
  let Rest := {a : {a // a ∈ A} // a.1 ∉ F}
  have hRest_card : Fintype.card Rest = A.card - 4 := by
    have h1 : Fintype.card Rest = (A \ F).card := by
      rw [Fintype.card_subtype]
      let g : {a // a ∈ A} → ℝ² := Subtype.val
      have heq : (Finset.univ.filter (fun a : {a // a ∈ A} => a.1 ∉ F)).image g = A \ F := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, g]
        constructor
        · rintro ⟨⟨a, ha⟩, hnot, rfl⟩; exact ⟨ha, hnot⟩
        · rintro ⟨ha, hnot⟩; exact ⟨⟨x, ha⟩, hnot, rfl⟩
      rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [h1, Finset.card_sdiff_of_subset hFA, hF4]
  let φ : Equiv.Perm (Fin 4) × (Rest → Fin 4) → ({a // a ∈ A} → Fin 4) := fun ⟨σ, ψ⟩ a =>
    if h0 : a.1 = x0 then σ 0
    else if h1 : a.1 = x1 then σ 1
    else if h2 : a.1 = x2 then σ 2
    else if h3 : a.1 = x3 then σ 3
    else ψ ⟨a, by
      rw [hFeq]; simp [h0, h1, h2, h3]⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨σ1, ψ1⟩ ⟨σ2, ψ2⟩ heq
    have hσ : σ1 = σ2 := by
      apply Equiv.ext
      intro c
      fin_cases c
      · have h := congrFun heq ⟨x0, hx0A⟩; simpa [φ] using h
      · have h := congrFun heq ⟨x1, hx1A⟩; simpa [φ, h01.symm] using h
      · have h := congrFun heq ⟨x2, hx2A⟩; simpa [φ, h02.symm, h12.symm] using h
      · have h := congrFun heq ⟨x3, hx3A⟩; simpa [φ, h03.symm, h13.symm, h23.symm] using h
    have hψ : ψ1 = ψ2 := by
      funext ⟨a, haNot⟩
      have h0 : a.1 ≠ x0 := fun h => haNot (hFeq.symm ▸ by simp [h])
      have h1 : a.1 ≠ x1 := fun h => haNot (hFeq.symm ▸ by simp [h])
      have h2 : a.1 ≠ x2 := fun h => haNot (hFeq.symm ▸ by simp [h])
      have h3 : a.1 ≠ x3 := fun h => haNot (hFeq.symm ▸ by simp [h])
      have h := congrFun heq a
      simpa [φ, h0, h1, h2, h3] using h
    simp [hσ, hψ]
  have hφ_mem : ∀ p, φ p ∈ Finset.univ.filter (fun χ : {a // a ∈ A} → Fin 4 =>
      ∀ c : Fin 4, (F.filter (fun a => ∃ ha : a ∈ A, χ ⟨a, ha⟩ = c)).card = 1) := by
    rintro ⟨σ, ψ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
    have h0 : φ (σ, ψ) ⟨x0, hx0A⟩ = σ 0 := by simp [φ]
    have h1 : φ (σ, ψ) ⟨x1, hx1A⟩ = σ 1 := by simp [φ, h01.symm]
    have h2 : φ (σ, ψ) ⟨x2, hx2A⟩ = σ 2 := by simp [φ, h02.symm, h12.symm]
    have h3 : φ (σ, ψ) ⟨x3, hx3A⟩ = σ 3 := by simp [φ, h03.symm, h13.symm, h23.symm]
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, σ k = c := ⟨σ.symm c, σ.apply_symm_apply c⟩
    fin_cases k
    · have heq : F.filter (fun a => ∃ ha : a ∈ A, φ (σ, ψ) ⟨a, ha⟩ = c) = {x0} := by
        ext a
        simp only [hFeq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, ha, hval⟩
          · rfl
          · exfalso; rw [h1, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · exfalso; rw [h2, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · exfalso; rw [h3, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
        · rintro rfl; exact ⟨Or.inl rfl, hx0A, h0.trans hk⟩
      rw [heq, Finset.card_singleton]
    · have heq : F.filter (fun a => ∃ ha : a ∈ A, φ (σ, ψ) ⟨a, ha⟩ = c) = {x1} := by
        ext a
        simp only [hFeq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, ha, hval⟩
          · exfalso; rw [h0, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · rfl
          · exfalso; rw [h2, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · exfalso; rw [h3, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hx1A, h1.trans hk⟩
      rw [heq, Finset.card_singleton]
    · have heq : F.filter (fun a => ∃ ha : a ∈ A, φ (σ, ψ) ⟨a, ha⟩ = c) = {x2} := by
        ext a
        simp only [hFeq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, ha, hval⟩
          · exfalso; rw [h0, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · exfalso; rw [h1, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · rfl
          · exfalso; rw [h3, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hx2A, h2.trans hk⟩
      rw [heq, Finset.card_singleton]
    · have heq : F.filter (fun a => ∃ ha : a ∈ A, φ (σ, ψ) ⟨a, ha⟩ = c) = {x3} := by
        ext a
        simp only [hFeq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, ha, hval⟩
          · exfalso; rw [h0, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · exfalso; rw [h1, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · exfalso; rw [h2, ← hk] at hval; exact absurd (σ.injective hval) (by decide)
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hx3A, h3.trans hk⟩
      rw [heq, Finset.card_singleton]
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin 4) × (Rest → Fin 4))).image φ ⊆
      Finset.univ.filter (fun χ : {a // a ∈ A} → Fin 4 =>
        ∀ c : Fin 4, (F.filter (fun a => ∃ ha : a ∈ A, χ ⟨a, ha⟩ = c)).card = 1) := by
    intro χ hχ
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hχ
    exact hφ_mem p
  calc 24 * 4 ^ (A.card - 4)
      = Fintype.card (Equiv.Perm (Fin 4)) * Fintype.card (Rest → Fin 4) := by
        rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hRest_card]
        norm_num [Nat.factorial]
    _ = (Finset.univ : Finset (Equiv.Perm (Fin 4) × (Rest → Fin 4))).card := by
        rw [Finset.card_univ, Fintype.card_prod]
    _ = ((Finset.univ : Finset (Equiv.Perm (Fin 4) × (Rest → Fin 4))).image φ).card :=
        (Finset.card_image_of_injective _ hφ_inj).symm
    _ ≤ _ := Finset.card_le_card hsub

end Erdos101R6H2R1H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R1.H1 := by
  intro η hη
  refine ⟨(3 / 32 : ℝ) * η, by positivity, 4, ?_⟩
  intro A Q hA4 _hle4 heq4 hQge
  let Col := {a // a ∈ A} → Fin 4
  let good : ℝ² → Col → Prop := fun q χ =>
    ∀ c : Fin 4, ((A.filter (fun a => q 1 = a 0 * q 0 - a 1)).filter
      (fun a => ∃ ha : a ∈ A, χ ⟨a, ha⟩ = c)).card = 1
  have hper_q : ∀ q ∈ Q, 24 * 4 ^ (A.card - 4) ≤ (Finset.univ.filter (fun χ : Col => good q χ)).card := by
    intro q hq
    exact Erdos101R6H2R1H1Proof.rainbow_colorings_card (Finset.filter_subset _ A) (heq4 q hq)
  have hswap : (∑ q ∈ Q, (Finset.univ.filter (fun χ : Col => good q χ)).card) =
      ∑ χ : Col, (Q.filter (fun q => good q χ)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨χ, _, hχMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset Col) (fun χ => (Q.filter (fun q => good q χ)).card) hCol_ne
  let Q' := Q.filter (fun q => good q χ)
  have hCol_card : (Finset.univ : Finset Col).card = 4 ^ A.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hpow : 4 ^ A.card = 256 * 4 ^ (A.card - 4) := by
    have h1 : A.card = 4 + (A.card - 4) := by omega
    conv_lhs => rw [h1, pow_add]
    norm_num
  have hnat : Q.card * (24 * 4 ^ (A.card - 4)) ≤ 4 ^ A.card * Q'.card := by
    calc Q.card * (24 * 4 ^ (A.card - 4))
        = ∑ _q ∈ Q, (24 * 4 ^ (A.card - 4)) := by simp
      _ ≤ ∑ q ∈ Q, (Finset.univ.filter (fun χ' : Col => good q χ')).card := Finset.sum_le_sum hper_q
      _ = ∑ χ' : Col, (Q.filter (fun q => good q χ')).card := hswap
      _ ≤ ∑ _χ' : Col, Q'.card := Finset.sum_le_sum fun χ' _ => hχMax χ' (Finset.mem_univ _)
      _ = (Finset.univ : Finset Col).card * Q'.card := by simp
      _ = 4 ^ A.card * Q'.card := by rw [hCol_card]
  have hQ'card_nat : 3 * Q.card ≤ 32 * Q'.card := by
    rw [hpow] at hnat
    have hpos : 0 < 4 ^ (A.card - 4) := by positivity
    have h1 : (Q.card * 24) * 4 ^ (A.card - 4) ≤ (256 * Q'.card) * 4 ^ (A.card - 4) := by linarith
    have h2 : Q.card * 24 ≤ 256 * Q'.card := Nat.le_of_mul_le_mul_right h1 hpos
    omega
  have hQ'ge : (3 / 32 : ℝ) * η * (A.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    have hR : (3 : ℝ) * (Q.card : ℝ) ≤ 32 * (Q'.card : ℝ) := by exact_mod_cast hQ'card_nat
    linarith
  let part (c : Fin 4) : Finset ℝ² := A.filter (fun a => ∃ ha : a ∈ A, χ ⟨a, ha⟩ = c)
  have hdisj : ∀ c1 c2 : Fin 4, c1 ≠ c2 → Disjoint (part c1) (part c2) := by
    intro c1 c2 hne
    refine Finset.disjoint_left.mpr fun a h1 h2 => ?_
    obtain ⟨_, ha1, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, ha2, hc2⟩ := Finset.mem_filter.mp h2
    exact hne (hc1.symm.trans hc2)
  have hflt_eq : ∀ (q : ℝ²) (c : Fin 4),
      (part c).filter (fun a => q 1 = a 0 * q 0 - a 1) =
      (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).filter (fun a => ∃ ha : a ∈ A, χ ⟨a, ha⟩ = c) := by
    intro q c
    ext a
    simp only [part, Finset.mem_filter]
    tauto
  refine ⟨part 0, part 1, part 2, part 3, Q',
    Finset.filter_subset _ A, Finset.filter_subset _ A, Finset.filter_subset _ A,
    Finset.filter_subset _ A, Finset.filter_subset _ Q,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), hQ'ge, ?_⟩
  intro q hq
  have hg := (Finset.mem_filter.mp hq).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hflt_eq q 0]; exact hg 0
  · rw [hflt_eq q 1]; exact hg 1
  · rw [hflt_eq q 2]; exact hg 2
  · rw [hflt_eq q 3]; exact hg 3
