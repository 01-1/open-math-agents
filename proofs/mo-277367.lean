import OMAStatements.S_mo_277367
import Mathlib
open OMA.S_mo_277367
private theorem extendCyc {G : Type*} [Group G] [Finite G] (x : G) : ∃ y : G, Subgroup.zpowers x ≤ Subgroup.zpowers y ∧ MaxCyc y := by
  classical
  letI := Fintype.ofFinite G
  let s : Finset G := Finset.univ.filter (fun y => Subgroup.zpowers x ≤ Subgroup.zpowers y)
  have hx : x ∈ s := by simp [s]
  obtain ⟨y, hy, hm⟩ := s.exists_max_image (fun y => Nat.card (Subgroup.zpowers y)) ⟨x,hx⟩
  have hxy : Subgroup.zpowers x ≤ Subgroup.zpowers y := (Finset.mem_filter.mp hy).2
  refine ⟨y,hxy,fun z hz => ?_⟩
  have hz' : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.trans hz⟩
  exact (Subgroup.eq_of_le_of_card_ge hz (hm z hz')).symm

theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  classical
  intro p hp G _ _ _ _
  let H := Subgroup.closure {x : G | orderOf x ≠ p}
  constructor
  · intro h x y mx my hx hy
    obtain ⟨g,hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).mp h
    have aux (z : G) (mz : MaxCyc z) (hz : orderOf z ≠ p) : Subgroup.zpowers g = Subgroup.zpowers z := by
      apply mz
      rw [hg, Subgroup.zpowers_le]
      exact Subgroup.subset_closure hz
    exact (aux x mx hx).symm.trans (aux y my hy)
  · intro h
    by_cases he : ∃ x : G, x ≠ 1 ∧ orderOf x ≠ p
    · obtain ⟨x,hx,hxp⟩ := he
      have aux (a : G) (ha : a ≠ 1) (hap : orderOf a ≠ p) : ∃ b : G, Subgroup.zpowers a ≤ Subgroup.zpowers b ∧ MaxCyc b ∧ orderOf b ≠ p := by
        obtain ⟨b,hab,hb⟩ := extendCyc a
        refine ⟨b,hab,hb,fun hbp => ?_⟩
        have hm := hab (Subgroup.mem_zpowers a)
        obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hm
        have hd : orderOf a ∣ p := by
          apply orderOf_dvd_of_pow_eq_one
          rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hbp,
            pow_orderOf_eq_one, one_zpow]
        rcases (Nat.dvd_prime hp.out).mp hd with h1|h2
        · exact ha (orderOf_eq_one_iff.mp h1)
        · exact hap h2
      obtain ⟨b,_,mb,hb⟩ := aux x hx hxp
      apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers b)
      apply (Subgroup.closure_le _).mpr
      intro a ha
      by_cases h1 : a = 1
      · simp [h1]
      obtain ⟨c,hac,mc,hc⟩ := aux a h1 ha
      rw [← h c b mc mb hc hb]
      exact hac (Subgroup.mem_zpowers a)
    · apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers (1 : G))
      apply (Subgroup.closure_le _).mpr
      intro a ha
      have h1 : a = 1 := by by_contra hn; exact he ⟨a,hn,ha⟩
      simp [h1]
