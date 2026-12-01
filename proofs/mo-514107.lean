import OMAStatements.S_mo_514107

open OMA.S_mo_514107

theorem OMA.solution : type_of% @OMA.S_mo_514107.main := by
  classical
  intro r q _ _ hq _ hneg hcard
  let S := divisorClasses r q
  letI := Fintype.ofFinite (generated r q)
  let z : generated r q := ⟨-1, hneg⟩
  let e : (generated r q) ↪ (generated r q) := (Equiv.mulLeft z).toEmbedding
  have hi : ¬ Disjoint S (S.map e) := by
    intro hd
    have hu := Finset.card_le_univ (S ∪ S.map e)
    rw [Finset.card_union_of_disjoint hd, Finset.card_map] at hu
    rw [Nat.card_eq_fintype_card] at hcard
    change Fintype.card (generated r q) < 2 * S.card at hcard
    omega
  obtain ⟨x, hx, hxmap⟩ := Finset.not_disjoint_iff.mp hi
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxmap
  have repr (v : generated r q) (hv : v ∈ S) :
      ∃ a ∈ q.divisors, (a : ZMod r) = ((v.val : (ZMod r)ˣ) : ZMod r) :=
    (Finset.mem_filter.mp hv).2
  obtain ⟨a, ha, ha'⟩ := repr _ hx
  obtain ⟨b, hb, hb'⟩ := repr _ hy
  have he : (a : ZMod r) = -(b : ZMod r) := by
    rw [ha', hb']
    change ((-1 : (ZMod r)ˣ) * y.val : (ZMod r)ˣ).val = -(y.val : ZMod r)
    simp
  have had := (Nat.mem_divisors.mp ha).1
  obtain ⟨c, hc⟩ := (Nat.mem_divisors.mp hb).1
  have hcd : c ∣ q := ⟨b, by simpa [mul_comm] using hc⟩
  apply Finset.card_pos.mpr
  refine ⟨a*c, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Nat.mem_divisors.mpr ⟨by simpa [pow_two] using mul_dvd_mul had hcd, by positivity⟩
  · rw [Nat.cast_mul, he, neg_mul, ← Nat.cast_mul, ← hc]
