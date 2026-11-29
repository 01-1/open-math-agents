import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R4.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R1
-- Credit: @futurum-dev

/-! Double counting of cherries. Put e = min(eta, 1) and n = |V|. Every w in V2 has at least e n quadruples through
it, with pairwise distinct first points, so its neighbourhood Nb(w) in V0 has at least e n >= 2 elements and carries
at least e n (e n - 1) >= (e n)^2 / 2 ordered pairs of distinct points. Summing over the at least e n points of V2
gives at least e^3 n^3 / 2 triples (u, v, w); there are at most n^2 ordered pairs (u, v), so some pair u != v has at
least e^3 n / 4 common neighbours w. -/

namespace OMA101Focus

open EuclideanGeometry
open scoped Classical

lemma focus {α β : Type*} [DecidableEq α] [DecidableEq β] (V0 : Finset α) (V2 : Finset β)
    (Nb : β → Finset α) (hNb : ∀ w ∈ V2, Nb w ⊆ V0) (n e : ℝ) (he : 0 < e) (hn : 2 ≤ e * n)
    (hV0 : (V0.card : ℝ) ≤ n) (hV2 : e * n ≤ V2.card) (hdeg : ∀ w ∈ V2, e * n ≤ (Nb w).card) :
    ∃ u ∈ V0, ∃ v ∈ V0, u ≠ v ∧
      e ^ 3 / 4 * n ≤ ((V2.filter (fun w => u ∈ Nb w ∧ v ∈ Nb w)).card : ℝ) := by
  by_contra hcon
  have hn0 : 0 < n := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hlt : ∀ p ∈ V0.offDiag,
      ((V2.filter (fun w => p.1 ∈ Nb w ∧ p.2 ∈ Nb w)).card : ℝ) ≤ e ^ 3 / 4 * n := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    by_contra h
    rw [not_le] at h
    exact hcon ⟨p.1, h1, p.2, h2, h3, h.le⟩
  have hoff : ∀ w ∈ V2, (Nb w).offDiag = V0.offDiag.filter (fun p => p.1 ∈ Nb w ∧ p.2 ∈ Nb w) := by
    intro w hw
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨⟨hNb w hw ha, hNb w hw hb, hab⟩, ha, hb⟩
    · rintro ⟨⟨_, _, hab⟩, ha, hb⟩
      exact ⟨ha, hb, hab⟩
  have hdc : ∑ p ∈ V0.offDiag, (V2.filter (fun w => p.1 ∈ Nb w ∧ p.2 ∈ Nb w)).card
      = ∑ w ∈ V2, (Nb w).offDiag.card := by
    calc ∑ p ∈ V0.offDiag, (V2.filter (fun w => p.1 ∈ Nb w ∧ p.2 ∈ Nb w)).card
        = ∑ p ∈ V0.offDiag, ∑ w ∈ V2, (if p.1 ∈ Nb w ∧ p.2 ∈ Nb w then 1 else 0) := by
          simp only [Finset.card_filter]
      _ = ∑ w ∈ V2, ∑ p ∈ V0.offDiag, (if p.1 ∈ Nb w ∧ p.2 ∈ Nb w then 1 else 0) := Finset.sum_comm
      _ = ∑ w ∈ V2, (V0.offDiag.filter (fun p => p.1 ∈ Nb w ∧ p.2 ∈ Nb w)).card := by
          simp only [Finset.card_filter]
      _ = ∑ w ∈ V2, (Nb w).offDiag.card := Finset.sum_congr rfl (fun w hw => by rw [hoff w hw])
  have hR : ∑ p ∈ V0.offDiag, ((V2.filter (fun w => p.1 ∈ Nb w ∧ p.2 ∈ Nb w)).card : ℝ)
      = ∑ w ∈ V2, ((Nb w).offDiag.card : ℝ) := by exact_mod_cast hdc
  have hV0n : (0 : ℝ) ≤ V0.card := Nat.cast_nonneg _
  have hup : ∑ p ∈ V0.offDiag, ((V2.filter (fun w => p.1 ∈ Nb w ∧ p.2 ∈ Nb w)).card : ℝ)
      ≤ n * n * (e ^ 3 / 4 * n) := by
    calc ∑ p ∈ V0.offDiag, ((V2.filter (fun w => p.1 ∈ Nb w ∧ p.2 ∈ Nb w)).card : ℝ)
        ≤ ∑ _p ∈ V0.offDiag, e ^ 3 / 4 * n := Finset.sum_le_sum hlt
      _ = (V0.offDiag.card : ℝ) * (e ^ 3 / 4 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * n * (e ^ 3 / 4 * n) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : V0.offDiag.card ≤ V0.card * V0.card := by
            rw [Finset.offDiag_card]; exact Nat.sub_le _ _
          have h2 : (V0.offDiag.card : ℝ) ≤ (V0.card : ℝ) * V0.card := by exact_mod_cast h1
          exact h2.trans (mul_le_mul hV0 hV0 hV0n hn0.le)
  have hlow : (V2.card : ℝ) * (e * n * (e * n / 2)) ≤ ∑ w ∈ V2, ((Nb w).offDiag.card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro w hw
    have hd := hdeg w hw
    have hcast : ((Nb w).offDiag.card : ℝ) = ((Nb w).card : ℝ) * (Nb w).card - (Nb w).card := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
      push_cast
      ring
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : (0 : ℝ) ≤ ((Nb w).card : ℝ) + e * n - 1)]
  have hpos : 0 < e ^ 3 * n ^ 3 := by positivity
  have h3 : e * n * (e * n * (e * n / 2)) ≤ (V2.card : ℝ) * (e * n * (e * n / 2)) :=
    mul_le_mul_of_nonneg_right hV2 (by positivity)
  rw [hR] at hup
  nlinarith

theorem main (η : ℝ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V V0 V2 : Finset ℝ², N ≤ V.card → V0 ⊆ V → η * (V.card : ℝ) ≤ V2.card →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ V0) →
        (∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r) →
        (∀ p ∈ V2, η * (V.card : ℝ) ≤ (Q.filter (fun q => q.2.2.1 = p)).card) →
        ∃ u ∈ V0, ∃ v ∈ V0, u ≠ v ∧ ∃ W2 : Finset ℝ², W2 ⊆ V2 ∧ c * (V.card : ℝ) ≤ W2.card ∧
          ∀ w ∈ W2,
            (∃ q ∈ Q, q.1 = u ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = v ∧ q.2.2.1 = w) ∧
            c * (V.card : ℝ) ≤ (Q.filter (fun q => q.2.2.1 = w)).card := by
  obtain ⟨e, he0, heη, he1⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ η ∧ e ≤ 1 :=
    ⟨min η 1, lt_min hη one_pos, min_le_left _ _, min_le_right _ _⟩
  refine ⟨e ^ 3 / 4, by positivity, ⌈2 / e⌉₊ + 1, ?_⟩
  intro V V0 V2 hN h0 hc2 Q hQ hinj hdeg
  have hn2 : 2 ≤ e * (V.card : ℝ) := by
    have h1 : (2 / e : ℝ) ≤ ⌈2 / e⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 / e⌉₊ + 1 : ℕ) : ℝ) ≤ V.card := by exact_mod_cast hN
    push_cast at h2
    have h3 : 2 / e ≤ (V.card : ℝ) := by linarith
    rw [div_le_iff₀ he0] at h3
    linarith
  have hnn : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have hen : e * (V.card : ℝ) ≤ η * V.card := mul_le_mul_of_nonneg_right heη hnn
  have hcard : ∀ w, ((Q.filter (fun q => q.2.2.1 = w)).image (fun q => q.1)).card
      = (Q.filter (fun q => q.2.2.1 = w)).card := by
    intro w
    apply Finset.card_image_of_injOn
    intro q hq r hr hqr
    have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    have hr' := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    exact hinj q hq'.1 r hr'.1 hqr (hq'.2.trans hr'.2.symm)
  obtain ⟨u, hu, v, hv, huv, hW⟩ := focus V0 V2
    (fun w => (Q.filter (fun q => q.2.2.1 = w)).image (fun q => q.1))
    (fun w _ x hx => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact hQ q (Finset.mem_filter.mp hq).1)
    (V.card : ℝ) e he0 hn2 (by exact_mod_cast Finset.card_le_card h0) (hen.trans hc2)
    (fun w hw => by rw [hcard w]; exact hen.trans (hdeg w hw))
  refine ⟨u, hu, v, hv, huv, _, Finset.filter_subset _ _, hW, ?_⟩
  intro w hw
  obtain ⟨hw2, hu', hv'⟩ := Finset.mem_filter.mp hw
  obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
  obtain ⟨r, hr, hrv⟩ := Finset.mem_image.mp hv'
  refine ⟨⟨q, (Finset.mem_filter.mp hq).1, hqu, (Finset.mem_filter.mp hq).2⟩,
    ⟨r, (Finset.mem_filter.mp hr).1, hrv, (Finset.mem_filter.mp hr).2⟩, ?_⟩
  refine le_trans ?_ (hen.trans (hdeg w hw2))
  have : e ^ 3 / 4 ≤ e := by nlinarith [sq_nonneg e, mul_pos he0 he0]
  exact mul_le_mul_of_nonneg_right this hnn

end OMA101Focus

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R1.H1 := by
  intro η hη
  obtain ⟨c, hc, N, h⟩ := OMA101Focus.main η hη
  refine ⟨c, hc, N, ?_⟩
  intro V V0 V1 V2 V3 hN _ h0 _ _ _ _ _ _ _ _ _ _ _ hc2 _ Q hQ hinj hdeg
  exact h V V0 V2 hN h0 hc2 Q (fun q hq => (hQ q hq).1) hinj hdeg
