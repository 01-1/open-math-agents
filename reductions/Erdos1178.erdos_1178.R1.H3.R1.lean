import OMAReductions.R_Erdos1178_erdos_1178_R1

/-!
Project each edge to a triple, extending the argument for three edges in
GWDx’s PR #49609 to arbitrary e. Any e projected edges supported on e+3
vertices lift to edges supported on at most (r-2)e+3 vertices.
The remaining density conjecture is restricted to linear triple systems.
-/
namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R1

open Asymptotics Filter Finset

def H1 : Prop :=
  ∀ e : ℕ, 4 ≤ e →
    (fun n => ((Hypergraph.extremalNumber n 3 (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e)) : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)

/-- A bounded pair degree allows greedy selection of a large linear subsystem. -/
def H2 : Prop :=
  ∀ (n e : ℕ), 4 ≤ e → ∀ H : Finset (Finset (Fin n)), H.IsUniform 3 →
    (∀ p : Finset (Fin n), p.card = 2 → (H.filter fun a => p ⊆ a).card < e) →
    ∃ G ⊆ H, G.IsLinearHypergraph ∧ H.card ≤ (3*e)*G.card

/-- If any e members of A would have a small common cover, then A has fewer than e members. -/
lemma few {n v e k : ℕ} {H A : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (hn : v ≤ n) (hf : ¬ H.ContainsSubgraph v e) (ha : A ⊆ H)
    (hsize : S.card + e*k ≤ v) (hrest : ∀ a ∈ A, (a \ S).card ≤ k) : A.card < e := by
  classical
  by_contra! hm
  obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq hm
  let U := S ∪ T.biUnion (fun a => a \ S)
  have hU : U.card ≤ v := by
    refine (card_union_le _ _).trans (le_trans (Nat.add_le_add_left ?_ S.card) hsize)
    simpa only [← hT] using card_biUnion_le_card_mul T (fun a => a \ S) k
      (fun a h => hrest a (hTA h))
  obtain ⟨V, hUV, hV⟩ := exists_superset_card_eq hU (by simpa using hn)
  have hTV : T ⊆ H.filter (fun a => a ⊆ V) := by
    intro a hat
    refine mem_filter.mpr ⟨ha (hTA hat), fun x hx => hUV ?_⟩
    by_cases hs : x ∈ S
    · exact mem_union_left _ hs
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, hat, mem_sdiff.mpr ⟨hx,hs⟩⟩)
  exact hf ⟨V, hV, by simpa only [← hT] using card_le_card hTV⟩

lemma project_triples {n r e : ℕ} (hr : 3 ≤ r) (he : 1 ≤ e)
    (hn : (r-2)*e+3 ≤ n) :
    Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e ≤
      (e-1) * Hypergraph.configurationExtremalNumber n 3 (e+3) e := by
  classical
  have hsizes : (e+3) + e*(r-3) = (r-2)*e+3 := by
    have h : r-2 = (r-3)+1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_comm (r-3) e]
    omega
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  obtain ⟨hadm, hfree⟩ := mem_filter.mp hH
  have hU : H.IsUniform r := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  have hex (a : Finset (Fin n)) (ha : a ∈ H) : ∃ t ⊆ a, t.card = 3 :=
    exists_subset_card_eq (by rw [hU a ha]; exact hr)
  let pick (a : Finset (Fin n)) := if ha : a ∈ H then (hex a ha).choose else ∅
  have hp {a} (ha : a ∈ H) : pick a ⊆ a ∧ (pick a).card = 3 := by
    simpa only [pick, dif_pos ha] using (hex a ha).choose_spec
  have hsmall (S : Finset (Fin n)) (hS : S.card ≤ e+3) :
      (H.filter fun a => pick a ⊆ S).card < e := by
    apply few (k := r-3) hn hfree (filter_subset _ _)
    · exact hsizes ▸ Nat.add_le_add_right hS (e*(r-3))
    · intro a ha
      obtain ⟨ha, hs⟩ := mem_filter.mp ha
      apply (card_le_card (sdiff_subset_sdiff_right hs)).trans
      rw [card_sdiff_of_subset (hp ha).1, hU a ha, (hp ha).2]
  have hcount : H.card ≤ (e-1) * (H.image pick).card := by
    apply card_le_mul_card_image
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have hc := hsmall (pick a) (by rw [(hp ha).2]; omega)
    have hsub : (H.filter fun x => pick x = pick a) ⊆ H.filter fun x => pick x ⊆ pick a := by
      intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, h.subset⟩
    have hh := card_le_card hsub
    omega
  apply hcount.trans
  apply Nat.mul_le_mul_left
  apply Finset.le_sup
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _, (hp ha).2⟩
  · rintro ⟨S,hS,hm⟩
    let B := H.filter fun a => pick a ⊆ S
    have hi : ((H.image pick).filter fun t => t ⊆ S) ⊆ B.image pick := by
      intro t ht
      obtain ⟨ht,hs⟩ := mem_filter.mp ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,hs⟩)
    exact (not_le_of_gt (hsmall S hS.le)) (hm.trans ((card_le_card hi).trans card_image_le))

lemma restrict_linear (thin : H2) {n e : ℕ} (he : 4 ≤ e) (hn : e+3 ≤ n) :
    Hypergraph.configurationExtremalNumber n 3 (e+3) e ≤ (3*e)*(Hypergraph.extremalNumber n 3 (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e)) := by
  classical
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  obtain ⟨hadm,hfree⟩ := mem_filter.mp hH
  have hU : H.IsUniform 3 := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  have hdeg (p : Finset (Fin n)) (hp : p.card = 2) : (H.filter fun a => p ⊆ a).card < e := by
    apply few (S := p) (k := 1) hn hfree (filter_subset _ _)
    · omega
    · intro a ha
      obtain ⟨ha, hs⟩ := mem_filter.mp ha
      rw [card_sdiff_of_subset hs, hU a ha, hp] <;> decide
  obtain ⟨G,hGH,hlin,hcard⟩ := thin n e he H hU hdeg
  apply hcard.trans (Nat.mul_le_mul_left _ ?_)
  apply Finset.le_sup
  refine mem_filter.mpr ⟨mem_powerset.mpr (hGH.trans (mem_powerset.mp hadm)), hlin, ?_⟩
  rintro ⟨S,hS,hm⟩
  exact hfree ⟨S,hS,hm.trans (card_le_card (filter_subset_filter _ hGH))⟩

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1.H3 := by
  intro small thin r e hr he
  rw [isLittleO_iff]
  intro ε hε
  let K := (e-1)*(3*e)
  have hK : (0 : ℝ) < K := by
    have hp : 0 < K := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hp
  have hs := (isLittleO_iff.mp (small e he)) (c := ε / (K : ℝ)) (div_pos hε hK)
  filter_upwards [eventually_ge_atTop (max ((r-2)*e+3) (e+3)), hs] with n hn hm
  have hg := project_triples hr (by omega : 1 ≤ e) ((le_max_left _ _).trans hn)
  have hl := restrict_linear thin he ((le_max_right _ _).trans hn)
  have hnat : Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e ≤ K*(Hypergraph.extremalNumber n 3 (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e)) := by
    simpa only [K, Nat.mul_assoc] using hg.trans (Nat.mul_le_mul_left (e-1) hl)
  have hreal : (Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e : ℝ) ≤
      (K : ℝ)*((Hypergraph.extremalNumber n 3 (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e)) : ℝ) := by exact_mod_cast hnat
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hm ⊢
  calc
    _ ≤ _ := hreal
    _ ≤ (K : ℝ)*((ε/(K : ℝ))*(n : ℝ)^2) := mul_le_mul_of_nonneg_left hm hK.le
    _ = _ := by field_simp [ne_of_gt hK] <;> ring

end OMA.R_Erdos1178_erdos_1178_R1_H3_R1
