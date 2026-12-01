import OMAStatements.S_arxiv_2506_16919

namespace OMA.P2506_16919

open OMA.S_arxiv_2506_16919

variable {S : Type} [SemigroupWithZero S]

def adj (x y : S) : Prop := x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0

def orth (x y : S) : Prop := adj x y ∧ ∀ t, ¬ (adj x t ∧ adj y t)

theorem adj_symm (hcomm : ∀ a b : S, a * b = b * a) {x y : S} (h : adj x y) : adj y x :=
  ⟨Ne.symm h.1, h.2.2.1, h.2.1, by rw [hcomm]; exact h.2.2.2⟩

theorem orth_symm (hcomm : ∀ a b : S, a * b = b * a) {x y : S} (h : orth x y) : orth y x :=
  ⟨adj_symm hcomm h.1, fun t ht => h.2 t ⟨ht.2, ht.1⟩⟩

theorem F2 (hcomm : ∀ a b : S, a * b = b * a) {x x' e : S} (h : orth x x')
    (hx : e * x = 0) (hx' : e * x' = 0) : e = 0 ∨ e = x ∨ e = x' := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  exact h.2 e ⟨⟨Ne.symm h1, h.1.2.1, h0, by rw [hcomm]; exact hx⟩,
    ⟨Ne.symm h2, h.1.2.2.1, h0, by rw [hcomm]; exact hx'⟩⟩

theorem coreA (hcomm : ∀ a b : S, a * b = b * a)
    (hC : ∀ x y : S, x ≠ 0 → y ≠ 0 → x * y = 0 → ∃ x', orth x x')
    {a c d p q : S} (hac : orth a c) (hdc : d * c = a)
    (hpq : adj p q) (hpa : adj p a) (hqa : adj q a)
    (hS : ∀ s : S, s * a = 0 ∨ s * a = a) : False := by
  have ha0 : a ≠ 0 := hpa.2.2.1
  have hqp : adj q p := adj_symm hcomm hpq
  have hap : adj a p := adj_symm hcomm hpa
  have haq : adj a q := adj_symm hcomm hqa
  obtain ⟨q', hq⟩ := hC q a hqa.2.1 ha0 hqa.2.2.2
  obtain ⟨p', hp⟩ := hC p a hpa.2.1 ha0 hpa.2.2.2
  have hq'a : q' ≠ a := by
    intro h
    rw [h] at hq
    exact hq.2 p ⟨hqp, hap⟩
  have hq'a1 : q' * a = a :=
    (hS q').resolve_left (fun h => hq.2 a ⟨hqa, ⟨hq'a, hq.1.2.2.1, ha0, h⟩⟩)
  have hp'a : p' ≠ a := by
    intro h
    rw [h] at hp
    exact hp.2 q ⟨hpq, haq⟩
  have hp'a1 : p' * a = a :=
    (hS p').resolve_left (fun h => hp.2 a ⟨hpa, ⟨hp'a, hp.1.2.2.1, ha0, h⟩⟩)
  have hq'p : q' ≠ p := by
    intro h
    rw [h] at hq
    exact hq.2 a ⟨hqa, hpa⟩
  have hq'p0 : q' * p ≠ 0 := fun h => hq.2 p ⟨hqp, ⟨hq'p, hq.1.2.2.1, hpq.2.1, h⟩⟩
  have hed : c * q' * d = a := by
    rw [hcomm c q', mul_assoc, hcomm c d, hdc, hq'a1]
  have he0 : c * q' ≠ 0 := by
    intro h
    rw [h, zero_mul] at hed
    exact ha0 hed.symm
  have heq : c * q' * q = 0 := by
    rw [mul_assoc, hcomm q' q, hq.1.2.2.2, mul_zero]
  have hea : c * q' * a = 0 := by
    rw [mul_assoc, hq'a1, hcomm c a, hac.1.2.2.2]
  obtain ⟨e', he⟩ := hC (c * q') q he0 hqa.2.1 heq
  have hae' : a * e' = 0 := by
    rw [← hed, hcomm (c * q') d, mul_assoc, he.1.2.2.2, mul_zero]
  by_cases hea' : c * q' = a
  · have t0a : p * q' * a = 0 := by
      rw [mul_assoc, hq'a1]; exact hpa.2.2.2
    have t0c : p * q' * c = 0 := by
      rw [mul_assoc, hcomm q' c, hea']; exact hpa.2.2.2
    rcases F2 hcomm hac t0a t0c with h | h | h
    · exact hq'p0 (by rw [hcomm]; exact h)
    · have h0 : p' * a = 0 := by
        rw [← h, ← mul_assoc, hcomm p' p, hp.1.2.2.2, zero_mul]
      exact ha0 (hp'a1.symm.trans h0)
    · have hcq : c * q = 0 := by
        rw [← h, mul_assoc, hcomm q' q, hq.1.2.2.2, mul_zero]
      by_cases hcq' : c = q
      · exact hac.2 p ⟨hap, by rw [hcq']; exact hqp⟩
      · exact hac.2 q ⟨haq, ⟨hcq', hac.1.2.2.1, hqa.2.1, hcq⟩⟩
  · have hadj : adj (c * q') a := ⟨hea', he0, ha0, hea⟩
    have he'a : e' = a := by
      by_contra h
      exact he.2 a ⟨hadj, ⟨h, he.1.2.2.1, ha0, by rw [hcomm]; exact hae'⟩⟩
    have heq' : c * q' = q := by
      by_contra h
      exact he.2 q ⟨⟨h, he0, hqa.2.1, heq⟩, by rw [he'a]; exact haq⟩
    exact he.2 p ⟨by rw [heq']; exact hqp, by rw [he'a]; exact hap⟩

theorem tri_help (hcomm : ∀ a b : S, a * b = b * a) {a x y r : S} (ha0 : a ≠ 0)
    (hxy : adj x y) (hxr : adj x r) (hyr : adj y r) (hx : x * a = 0) (hy : y * a = 0) :
    ∃ p q : S, adj p q ∧ adj p a ∧ adj q a := by
  by_cases h1 : x = a
  · refine ⟨y, r, hyr, ⟨?_, hxy.2.2.1, ha0, hy⟩, ⟨?_, hxr.2.2.1, ha0, ?_⟩⟩
    · rw [← h1]; exact Ne.symm hxy.1
    · rw [← h1]; exact Ne.symm hxr.1
    · rw [← h1, hcomm]; exact hxr.2.2.2
  · by_cases h2 : y = a
    · refine ⟨x, r, hxr, ⟨h1, hxy.2.1, ha0, hx⟩, ⟨?_, hxr.2.2.1, ha0, ?_⟩⟩
      · rw [← h2]; exact Ne.symm hyr.1
      · rw [← h2, hcomm]; exact hyr.2.2.2
    · exact ⟨x, y, hxy, ⟨h1, hxy.2.1, ha0, hx⟩, ⟨h2, hxy.2.2.1, ha0, hy⟩⟩

theorem caseA (hcomm : ∀ a b : S, a * b = b * a)
    (hC : ∀ x y : S, x ≠ 0 → y ≠ 0 → x * y = 0 → ∃ x', orth x x')
    {u v w : S} (huv : adj u v) (huw : adj u w) (hvw : adj v w)
    {a b c d : S} (hab : orth a b) (hac : orth a c) (hbd : adj b d) (hdc : d * c = a) :
    False := by
  have ha0 : a ≠ 0 := hab.1.2.1
  have hbc : b ≠ c := by
    intro h
    apply ha0
    rw [← hdc, ← h, hcomm]
    exact hbd.2.2.2
  have haa : a * a = 0 := by
    nth_rewrite 1 [← hdc]
    rw [mul_assoc, hcomm c a, hac.1.2.2.2, mul_zero]
  have hS : ∀ s : S, s * a = 0 ∨ s * a = a := by
    intro s
    have h1 : s * a * a = 0 := by rw [mul_assoc, haa, mul_zero]
    have h2 : s * a * b = 0 := by rw [mul_assoc, hab.1.2.2.2, mul_zero]
    have h3 : s * a * c = 0 := by rw [mul_assoc, hac.1.2.2.2, mul_zero]
    rcases F2 hcomm hab h1 h2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rcases F2 hcomm hac h1 h3 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd (h.symm.trans h') hbc
  have key2 : ∀ x y : S, x * y = 0 → x * a = a → y * a = a → False := by
    intro x y hxy hx hy
    apply ha0
    calc a = x * a := hx.symm
      _ = x * (y * a) := by rw [hy]
      _ = 0 := by rw [← mul_assoc, hxy, zero_mul]
  have htri : ∃ p q : S, adj p q ∧ adj p a ∧ adj q a := by
    rcases hS u with hu | hu <;> rcases hS v with hv | hv
    · exact tri_help hcomm ha0 huv huw hvw hu hv
    · rcases hS w with hw | hw
      · exact tri_help hcomm ha0 huw huv (adj_symm hcomm hvw) hu hw
      · exact (key2 v w hvw.2.2.2 hv hw).elim
    · rcases hS w with hw | hw
      · exact tri_help hcomm ha0 hvw (adj_symm hcomm huv) (adj_symm hcomm huw) hv hw
      · exact (key2 u w huw.2.2.2 hu hw).elim
    · exact (key2 u v huv.2.2.2 hu hv).elim
  obtain ⟨p, q, hpq, hpa, hqa⟩ := htri
  exact coreA hcomm hC hac hdc hpq hpa hqa hS

theorem key (hcomm : ∀ a b : S, a * b = b * a)
    (hC : ∀ x y : S, x ≠ 0 → y ≠ 0 → x * y = 0 → ∃ x', orth x x')
    {u v w : S} (huv : adj u v) (huw : adj u w) (hvw : adj v w)
    {a b c d : S} (hab : orth a b) (hac : orth a c) (hbd : adj b d) : adj c d := by
  by_cases hbc : b = c
  · rw [← hbc]; exact hbd
  have ya : d * c * a = 0 := by rw [mul_assoc, hcomm c a, hac.1.2.2.2, mul_zero]
  have yb : d * c * b = 0 := by rw [hcomm d c, mul_assoc, hcomm d b, hbd.2.2.2, mul_zero]
  rcases F2 hcomm hab ya yb with h | h | h
  · refine ⟨?_, hac.1.2.2.1, hbd.2.2.1, by rw [hcomm]; exact h⟩
    intro hcd
    exact hab.2 c ⟨hac.1, ⟨hbc, hab.1.2.2.1, hac.1.2.2.1, by rw [hcd]; exact hbd.2.2.2⟩⟩
  · exact (caseA hcomm hC huv huw hvw hab hac hbd h).elim
  · have hd0 : d ≠ 0 := hbd.2.2.1
    have hb0 : b ≠ 0 := hab.1.2.2.1
    obtain ⟨d', hd⟩ := hC d b hd0 hb0 (by rw [hcomm]; exact hbd.2.2.2)
    have hbd' : b * d' = 0 := by
      rw [← h, hcomm d c, mul_assoc, hd.1.2.2.2, mul_zero]
    have hd'b : d' = b := by
      by_contra hne
      exact hd.2 b ⟨adj_symm hcomm hbd, ⟨hne, hd.1.2.2.1, hb0, by rw [hcomm]; exact hbd'⟩⟩
    rw [hd'b] at hd
    exact (caseA hcomm hC huv huw hvw (orth_symm hcomm hab) (orth_symm hcomm hd) hac.1
      (by rw [hcomm]; exact h)).elim

end OMA.P2506_16919

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_16919.main := by
  intro S _ _ hcomm hcompl hclique
  have adj_iff : ∀ x y : {a : S // a ≠ 0 ∧ ∃ b : S, b ≠ 0 ∧ a * b = 0},
      (OMA.S_arxiv_2506_16919.zeroDivisorGraph S).Adj x y ↔
        OMA.P2506_16919.adj (x : S) (y : S) := by
    intro x y
    simp only [OMA.S_arxiv_2506_16919.zeroDivisorGraph, SimpleGraph.fromRel_adj,
      OMA.P2506_16919.adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨fun e => hne (Subtype.ext e), x.2.1, y.2.1, h⟩
      · exact ⟨fun e => hne (Subtype.ext e), x.2.1, y.2.1, by rw [hcomm]; exact h⟩
    · rintro ⟨hne, -, -, h⟩
      exact ⟨fun e => hne (congrArg Subtype.val e), Or.inl h⟩
  have orth_of : ∀ x y : {a : S // a ≠ 0 ∧ ∃ b : S, b ≠ 0 ∧ a * b = 0},
      OMA.S_arxiv_2506_16919.Orthogonal (OMA.S_arxiv_2506_16919.zeroDivisorGraph S) x y →
        OMA.P2506_16919.orth (x : S) (y : S) := by
    intro x y h
    refine ⟨(adj_iff x y).1 h.1, fun t ht => h.2 ?_⟩
    refine ⟨⟨t, ht.1.2.2.1, (x : S), x.2.1, by rw [hcomm]; exact ht.1.2.2.2⟩, ?_, ?_⟩
    · exact (adj_iff x _).2 ht.1
    · exact (adj_iff y _).2 ht.2
  have hC : ∀ x y : S, x ≠ 0 → y ≠ 0 → x * y = 0 → ∃ x', OMA.P2506_16919.orth x x' := by
    intro x y hx hy hxy
    obtain ⟨b, hb⟩ := hcompl ⟨x, hx, y, hy, hxy⟩
    exact ⟨b, orth_of _ _ hb⟩
  obtain ⟨s, hs⟩ := (OMA.S_arxiv_2506_16919.zeroDivisorGraph S).exists_isNClique_cliqueNum
  have hcard : 2 < s.card := by rw [hs.card_eq]; omega
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.1 hcard
  have Huv := (adj_iff u v).1 (hs.isClique hu hv huv)
  have Huw := (adj_iff u w).1 (hs.isClique hu hw huw)
  have Hvw := (adj_iff v w).1 (hs.isClique hv hw hvw)
  refine ⟨hcompl, fun a b c _ _ _ hab hac => ?_⟩
  ext d
  simp only [SimpleGraph.mem_neighborSet]
  constructor
  · intro h
    exact (adj_iff c d).2 (OMA.P2506_16919.key hcomm hC Huv Huw Hvw (orth_of _ _ hab)
      (orth_of _ _ hac) ((adj_iff b d).1 h))
  · intro h
    exact (adj_iff b d).2 (OMA.P2506_16919.key hcomm hC Huv Huw Hvw (orth_of _ _ hac)
      (orth_of _ _ hab) ((adj_iff c d).1 h))
