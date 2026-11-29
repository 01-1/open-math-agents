import OMAReductions.R_Erdos626_erdos_626_parts_ii_R1
import Mathlib

namespace OMA.Aux_Erdos626_erdos_626_parts_ii_R1_H1

open Filter
open scoped Topology

lemma h_bdd (m n : ℕ) : BddAbove {c : ℕ | ∃ G : SimpleGraph (Fin n),
    (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} := by
  refine ⟨n, ?_⟩
  rintro c ⟨G, -, hG⟩
  have hle := G.chromaticNumber_le_card
  rw [hG, Fintype.card_fin] at hle
  exact_mod_cast hle

lemma h_small (m n : ℕ) (hm : m ≤ 2) : Erdos626.h m n = n := by
  unfold Erdos626.h
  apply IsGreatest.csSup_eq
  refine ⟨⟨⊤, ?_, by simp [SimpleGraph.chromaticNumber_top]⟩, ?_⟩
  · exact lt_of_lt_of_le (by exact_mod_cast (by omega : m < 3))
      (⊤ : SimpleGraph (Fin n)).three_le_egirth
  · rintro c ⟨G, -, hG⟩
    have hle := G.chromaticNumber_le_card
    rw [hG, Fintype.card_fin] at hle
    exact_mod_cast hle

lemma chi_nat {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ c : ℕ, G.chromaticNumber = c ∧ G.Colorable c := by
  have hle := G.chromaticNumber_le_card
  rw [Fintype.card_fin] at hle
  have hne : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) hle
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨c, hc.symm, ?_⟩
  exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hc.symm)

lemma upper (m n B : ℕ)
    (hB : ∀ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth →
      ∃ f : Fin n → Fin B, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) :
    Erdos626.h m n ≤ B := by
  unfold Erdos626.h
  apply csSup_le'
  rintro c ⟨G, hg, hG⟩
  obtain ⟨f, hf⟩ := hB G hg
  have hcol : G.Colorable B := ⟨SimpleGraph.Coloring.mk f (fun {u v} huv => hf u v huv)⟩
  have hle := hcol.chromaticNumber_le
  rw [hG] at hle
  exact_mod_cast hle

lemma lower (m n : ℕ) (x : ℝ)
    (hx : ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < x →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) :
    x ≤ (Erdos626.h m n : ℝ) := by
  obtain ⟨G, hg, hG⟩ := hx
  obtain ⟨c, hc, hcol⟩ := chi_nat G
  have h1 : c ≤ Erdos626.h m n := le_csSup (h_bdd m n) ⟨G, hg, hc⟩
  have h2 : x ≤ (c : ℝ) := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨C⟩ := hcol
    exact hG c hlt ⟨fun v => C v, fun u v huv => C.valid huv⟩
  exact h2.trans (by exact_mod_cast h1)

end OMA.Aux_Erdos626_erdos_626_parts_ii_R1_H1

open Filter in
open scoped Topology in
open OMA.Aux_Erdos626_erdos_626_parts_ii_R1_H1 in
theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R1.H1 := by
  intro H m
  by_cases hm : m ≤ 2
  · refine ⟨1, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [h_small m n hm]
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn
    have h2 := Real.log_pos h1
    field_simp
  · obtain ⟨L, hL⟩ := H m (by omega)
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hL (ε / 2) (by positivity)
    refine ⟨max N 2, fun n hn => ?_⟩
    obtain ⟨hup, hlo⟩ := hN n (le_of_max_le_left hn)
    have hn2 : (1 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn)
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog := Real.log_pos hn2
    have h1 : (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ (L + ε / 2) := by
      have h0 := upper m n _ hup
      have h' : ((Erdos626.h m n : ℕ) : ℝ) ≤ (⌊(n : ℝ) ^ (L + ε / 2)⌋₊ : ℝ) := by
        exact_mod_cast h0
      exact h'.trans (Nat.floor_le (by positivity))
    have h2 : (n : ℝ) ^ (L - ε / 2) ≤ (Erdos626.h m n : ℝ) := lower m n _ hlo
    have hpos : (0 : ℝ) < Erdos626.h m n := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) h2
    have l1 : Real.log (Erdos626.h m n) ≤ (L + ε / 2) * Real.log n := by
      rw [← Real.log_rpow hn0]; exact Real.log_le_log hpos h1
    have l2 : (L - ε / 2) * Real.log n ≤ Real.log (Erdos626.h m n) := by
      rw [← Real.log_rpow hn0]; exact Real.log_le_log (Real.rpow_pos_of_pos hn0 _) h2
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog]; nlinarith
