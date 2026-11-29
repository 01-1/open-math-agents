import OMAStatements.S_mse_550021
import Mathlib.Tactic

/-!
Characterization of convex simple polygons via inward-pointing rays (John Lee, Axiomatic Geometry).
Original elementary Lean 4 proof via horizontal-sweep edge-pair invariant and parity at extrema.
-/

namespace OMAMse550021

open OMA.S_mse_550021
open Classical

private def sub2 (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 - q.1, p.2 - q.2)

private def dot2 (u w : ℝ × ℝ) : ℝ := u.1 * w.1 + u.2 * w.2

private def rotR (d : ℝ × ℝ) : ℝ × ℝ := (d.2, -d.1)

private lemma rotR_ne_zero {d : ℝ × ℝ} (hd : d ≠ (0, 0)) : rotR d ≠ (0, 0) := by
  intro h
  apply hd
  have h1 : d.2 = 0 := congrArg Prod.fst h
  have h2 : -d.1 = 0 := congrArg Prod.snd h
  exact Prod.ext (by linarith) h1

private lemma dot2_rotR_self (d : ℝ × ℝ) : dot2 d (rotR d) = 0 := by
  simp [dot2, rotR]; ring

private lemma cross2D_rotR (d u : ℝ × ℝ) : cross2D (rotR d) u = dot2 d u := by
  simp [cross2D, rotR, dot2]; ring

private lemma dot2_sub_left (d p q : ℝ × ℝ) : dot2 d (sub2 p q) = dot2 d p - dot2 d q := by
  simp [dot2, sub2]; ring

private lemma cross2D_self (u : ℝ × ℝ) : cross2D u u = 0 := by
  simp [cross2D]; ring

private lemma cross2D_antisymm (u w : ℝ × ℝ) : cross2D u w = -cross2D w u := by
  simp [cross2D]; ring

private lemma prod_eq_of_dot2_rotR {d p q : ℝ × ℝ} (hd : d ≠ (0, 0))
    (h1 : dot2 d p = dot2 d q) (h2 : dot2 (rotR d) p = dot2 (rotR d) q) : p = q := by
  have hnorm : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra hle; push Not at hle; apply hd; exact Prod.ext (by nlinarith) (by nlinarith)
  simp only [dot2, rotR] at h1 h2
  have hx : (d.1 ^ 2 + d.2 ^ 2) * (p.1 - q.1) = 0 := by
    calc (d.1 ^ 2 + d.2 ^ 2) * (p.1 - q.1)
        = d.1 * ((d.1 * p.1 + d.2 * p.2) - (d.1 * q.1 + d.2 * q.2)) +
          d.2 * ((d.2 * p.1 + -d.1 * p.2) - (d.2 * q.1 + -d.1 * q.2)) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hy : (d.1 ^ 2 + d.2 ^ 2) * (p.2 - q.2) = 0 := by
    calc (d.1 ^ 2 + d.2 ^ 2) * (p.2 - q.2)
        = d.2 * ((d.1 * p.1 + d.2 * p.2) - (d.1 * q.1 + d.2 * q.2)) -
          d.1 * ((d.2 * p.1 + -d.1 * p.2) - (d.2 * q.1 + -d.1 * q.2)) := by ring
      _ = 0 := by rw [h1, h2]; ring
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hnorm.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hnorm.ne'))

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval

private lemma fin_ne_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : Fin n) : k ≠ k + 1 := by
  intro h
  apply fin_one_ne_zero (n := n) hn
  have h' : k + 0 = k + 1 := by simpa using h
  exact (add_left_cancel h').symm

private lemma fin_sub_one_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : Fin n) : k - 1 ≠ k := by
  intro h
  apply fin_ne_add_one hn (k - 1)
  rw [sub_add_cancel]; exact h

private lemma fin_add_one_add_one {n : ℕ} [NeZero n] (k : Fin n) : k + 1 + 1 = k + 2 := by
  rw [add_assoc]
  apply congrArg (k + ·)
  apply Fin.ext
  calc ((1 : Fin n) + 1).val = (1 % n + 1 % n) % n := by simp [Fin.val_add]
    _ = (1 + 1) % n := by rw [Nat.mod_add_mod, Nat.add_mod_mod]
    _ = (2 : Fin n).val := by simp

private def lexLe {n : ℕ} (f : Fin n → ℝ) (a b : Fin n) : Prop :=
  f a < f b ∨ (f a = f b ∧ a ≤ b)

private instance instIsTransLexLe {n : ℕ} (f : Fin n → ℝ) : IsTrans (Fin n) (lexLe f) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

private instance instAntisymmLexLe {n : ℕ} (f : Fin n → ℝ) : Std.Antisymm (lexLe f) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hba with h2 | ⟨e2, l2⟩
    · exact (lt_asymm h1 h2).elim
    · exact (lt_irrefl _ (e2 ▸ h1)).elim
    · exact (lt_irrefl _ (e1 ▸ h2)).elim
    · exact le_antisymm l1 l2

private instance instTotalLexLe {n : ℕ} (f : Fin n → ℝ) : Std.Total (lexLe f) where
  total a b := by
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)

private lemma lexLe_imp_le {n : ℕ} {f : Fin n → ℝ} {a b : Fin n} (h : lexLe f a b) : f a ≤ f b :=
  h.elim le_of_lt (fun h' => le_of_eq h'.1)

-- =====================================================================
-- Block 1: Exact horizontal ray intersection with edges of simple polygon
-- =====================================================================

/-- Edge `k` straddles height `y` (endpoints have strictly opposite sides of `dot2 d · = y`). -/
private def straddles {n : ℕ} [NeZero n] (v : Fin n → ℝ × ℝ) (d : ℝ × ℝ) (y : ℝ) (k : Fin n) : Prop :=
  (dot2 d (v k) < y ∧ y < dot2 d (v (k + 1))) ∨
  (dot2 d (v (k + 1)) < y ∧ y < dot2 d (v k))

private lemma straddles_denom_ne_zero {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    {y : ℝ} {k : Fin n} (hk : straddles v d y k) :
    dot2 d (v (k + 1)) - dot2 d (v k) ≠ 0 := by
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- Horizontal coordinate (`dot2 (rotR d)`) where edge `k` crosses height `y`. -/
private noncomputable def edgeX {n : ℕ} [NeZero n] (v : Fin n → ℝ × ℝ) (d : ℝ × ℝ) (y : ℝ) (k : Fin n) : ℝ :=
  let y1 := dot2 d (v k)
  let y2 := dot2 d (v (k + 1))
  let x1 := dot2 (rotR d) (v k)
  let x2 := dot2 (rotR d) (v (k + 1))
  x1 + ((y - y1) / (y2 - y1)) * (x2 - x1)

/-- The unique point on edge `k` at height `y`. -/
private noncomputable def edgePt {n : ℕ} [NeZero n] (v : Fin n → ℝ × ℝ) (d : ℝ × ℝ) (y : ℝ) (k : Fin n) : ℝ × ℝ :=
  let t := (y - dot2 d (v k)) / (dot2 d (v (k + 1)) - dot2 d (v k))
  ((1 - t) * (v k).1 + t * (v (k + 1)).1, (1 - t) * (v k).2 + t * (v (k + 1)).2)

private lemma edgePt_mem_closedSeg {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    {y : ℝ} {k : Fin n} (hk : straddles v d y k) :
    edgePt v d y k ∈ closedSeg (v k) (v (k + 1)) := by
  refine ⟨(y - dot2 d (v k)) / (dot2 d (v (k + 1)) - dot2 d (v k)), ?_, ?_, rfl⟩
  · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_le_one (by linarith)]; linarith
    · rw [div_le_one_of_neg (by linarith)]; linarith

private lemma edgePt_ne_endpoints {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    {y : ℝ} {k : Fin n} (hk : straddles v d y k) :
    edgePt v d y k ≠ v k ∧ edgePt v d y k ≠ v (k + 1) := by
  have hy_eq : dot2 d (edgePt v d y k) = y := by
    have hden := straddles_denom_ne_zero hk
    simp only [edgePt, dot2]
    have hden' : (d.1 * (v (k + 1)).1 + d.2 * (v (k + 1)).2) -
        (d.1 * (v k).1 + d.2 * (v k).2) ≠ 0 := by simpa [dot2] using hden
    field_simp [hden']
    ring
  constructor
  · intro heq
    rw [heq] at hy_eq
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · intro heq
    rw [heq] at hy_eq
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

private lemma edgePt_dot_d {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    {y : ℝ} {k : Fin n} (hk : straddles v d y k) :
    dot2 d (edgePt v d y k) = y := by
  have hden := straddles_denom_ne_zero hk
  simp only [edgePt, dot2] at hden ⊢
  field_simp [hden]
  ring

private lemma edgePt_dot_rotR {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    {y : ℝ} {k : Fin n} (hk : straddles v d y k) :
    dot2 (rotR d) (edgePt v d y k) = edgeX v d y k := by
  have hden := straddles_denom_ne_zero hk
  simp only [edgePt, edgeX, dot2, rotR] at hden ⊢
  field_simp [hden]
  ring

private lemma edgePt_eq_of_mem_closedSeg {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    {y : ℝ} {k : Fin n} {x : ℝ × ℝ}
    (hk : straddles v d y k) (hx : x ∈ closedSeg (v k) (v (k + 1))) (hy : dot2 d x = y) :
    x = edgePt v d y k := by
  obtain ⟨t, _, _, rfl⟩ := hx
  have hden := straddles_denom_ne_zero hk
  have ht : t = (y - dot2 d (v k)) / (dot2 d (v (k + 1)) - dot2 d (v k)) := by
    have hlin : dot2 d (v k) + t * (dot2 d (v (k + 1)) - dot2 d (v k)) = y := by
      simp only [dot2] at hy ⊢
      linarith
    exact (eq_div_iff hden).mpr (by linarith)
  simp only [edgePt, ht]

private lemma mem_openRay_rotR_iff {d p x : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    x ∈ openRay p (rotR d) ↔ dot2 d x = dot2 d p ∧ dot2 (rotR d) p < dot2 (rotR d) x := by
  have hnorm : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra hle
    push Not at hle
    apply hd
    exact Prod.ext (by nlinarith) (by nlinarith)
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · simp only [dot2, rotR]; ring
    · simp only [dot2, rotR]
      nlinarith
  · rintro ⟨hy, hx⟩
    refine ⟨(dot2 (rotR d) x - dot2 (rotR d) p) / (d.1 ^ 2 + d.2 ^ 2),
      div_pos (by linarith) hnorm, ?_⟩
    apply prod_eq_of_dot2_rotR hd
    · rw [hy]; simp only [dot2, rotR]; ring
    · simp only [dot2, rotR]
      field_simp [hnorm.ne']
      ring

private lemma inter_openRay_rotR_closedSeg {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    (hn3 : 3 ≤ n) (hd : d ≠ (0, 0))
    (hdist : ∀ i j : Fin n, i ≠ j → dot2 d (v i) ≠ dot2 d (v j))
    (a k : Fin n) (x : ℝ × ℝ) :
    x ∈ openRay (v a) (rotR d) ∩ closedSeg (v k) (v (k + 1)) ↔
      straddles v d (dot2 d (v a)) k ∧ dot2 (rotR d) (v a) < edgeX v d (dot2 d (v a)) k ∧
        x = edgePt v d (dot2 d (v a)) k := by
  constructor
  · rintro ⟨hray, hseg⟩
    obtain ⟨hy, hx⟩ := (mem_openRay_rotR_iff hd).mp hray
    have hk_ne_k1 : k ≠ k + 1 := fin_ne_add_one (by omega) k
    have hstrad : straddles v d (dot2 d (v a)) k := by
      obtain ⟨t, ht0, ht1, rfl⟩ := hseg
      have hlin : (1 - t) * dot2 d (v k) + t * dot2 d (v (k + 1)) = dot2 d (v a) := by
        simp only [dot2] at hy ⊢; linarith
      have hkne : k ≠ a := by
        intro hka; subst hka
        by_cases ht0' : t = 0
        · subst ht0'
          simp only [sub_zero, one_mul, zero_mul, add_zero] at hx
          linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
          have hne := hdist k (k + 1) hk_ne_k1
          have : t * (dot2 d (v (k + 1)) - dot2 d (v k)) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact htpos.ne' h
          · exact hne (by linarith)
      have hk1ne : k + 1 ≠ a := by
        intro hka
        by_cases ht1' : t = 1
        · subst ht1'
          rw [hka] at hx
          simp only [sub_self, zero_mul, one_mul, zero_add] at hx
          linarith
        · have h1tpos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht1']
          rw [hka] at hlin
          have : (1 - t) * (dot2 d (v k) - dot2 d (v a)) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact h1tpos.ne' h
          · exact hdist k a hkne (by linarith)
      have h1ne : dot2 d (v k) ≠ dot2 d (v a) := hdist k a hkne
      have h2ne : dot2 d (v (k + 1)) ≠ dot2 d (v a) := hdist (k + 1) a hk1ne
      rcases lt_or_gt_of_ne h1ne with h1 | h1 <;> rcases lt_or_gt_of_ne h2ne with h2 | h2
      · exfalso; by_cases ht0' : t = 0
        · subst ht0'; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
          nlinarith
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; by_cases ht0' : t = 0
        · subst ht0'; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
          nlinarith
    have hxpt : x = edgePt v d (dot2 d (v a)) k := edgePt_eq_of_mem_closedSeg hstrad hseg hy
    refine ⟨hstrad, ?_, hxpt⟩
    rw [hxpt, edgePt_dot_rotR hstrad] at hx
    exact hx
  · rintro ⟨hstrad, hxgt, rfl⟩
    refine ⟨(mem_openRay_rotR_iff hd).mpr ⟨edgePt_dot_d hstrad, ?_⟩, edgePt_mem_closedSeg hstrad⟩
    rw [edgePt_dot_rotR hstrad]
    exact hxgt

private lemma edgePt_inj_of_simple {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ} {y : ℝ}
    (hS : IsSimplePolygon v) {j k : Fin n} (hj : straddles v d y j) (hk : straddles v d y k)
    (heq : edgePt v d y j = edgePt v d y k) : j = k := by
  by_contra hne
  have hj_mem := edgePt_mem_closedSeg hj
  have hk_mem := edgePt_mem_closedSeg hk
  rw [← heq] at hk_mem
  have hj_ne := edgePt_ne_endpoints hj
  obtain ⟨hn3, _, _, hdisj, hadj⟩ := hS
  by_cases h1 : k = j + 1
  · subst h1
    have hmem : edgePt v d y j ∈ closedSeg (v j) (v (j + 1)) ∩ closedSeg (v (j + 1)) (v (j + 2)) := by
      rw [← fin_add_one_add_one j]
      exact ⟨hj_mem, hk_mem⟩
    rw [hadj j, Set.mem_singleton_iff] at hmem
    exact hj_ne.2 hmem
  · by_cases h2 : j = k + 1
    · subst h2
      have hmem : edgePt v d y (k + 1) ∈ closedSeg (v k) (v (k + 1)) ∩ closedSeg (v (k + 1)) (v (k + 2)) := by
        rw [← fin_add_one_add_one k]
        exact ⟨hk_mem, hj_mem⟩
      rw [hadj k, Set.mem_singleton_iff] at hmem
      exact hj_ne.1 hmem
    · exact Set.disjoint_left.mp (hdisj j k hne h1 h2) hj_mem hk_mem

private lemma edgeX_ne_of_simple {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ} {y : ℝ}
    (hd : d ≠ (0, 0)) (hS : IsSimplePolygon v) {j k : Fin n} (hjk : j ≠ k)
    (hj : straddles v d y j) (hk : straddles v d y k) :
    edgeX v d y j ≠ edgeX v d y k := by
  intro heq
  apply hjk
  apply edgePt_inj_of_simple hS hj hk
  exact prod_eq_of_dot2_rotR hd
    (by rw [edgePt_dot_d hj, edgePt_dot_d hk])
    (by rw [edgePt_dot_rotR hj, edgePt_dot_rotR hk, heq])

private lemma edgeX_ne_vertex_of_simple {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    (hd : d ≠ (0, 0)) (hS : IsSimplePolygon v) {a k : Fin n}
    (hk : straddles v d (dot2 d (v a)) k) :
    edgeX v d (dot2 d (v a)) k ≠ dot2 (rotR d) (v a) := by
  intro heq
  have hpt : edgePt v d (dot2 d (v a)) k = v a :=
    prod_eq_of_dot2_rotR hd (edgePt_dot_d hk) (by rw [edgePt_dot_rotR hk, heq])
  have hmem_k : v a ∈ closedSeg (v k) (v (k + 1)) := hpt ▸ edgePt_mem_closedSeg hk
  have hmem_a : v a ∈ closedSeg (v a) (v (a + 1)) := ⟨0, le_rfl, zero_le_one, by simp⟩
  have hne_end := edgePt_ne_endpoints hk
  rw [hpt] at hne_end
  obtain ⟨_, hinj, _, hdisj, hadj⟩ := hS
  have hka : k ≠ a := fun h => hne_end.1 (by rw [h])
  have hk1a : k + 1 ≠ a := fun h => hne_end.2 (by rw [h])
  by_cases hka1 : k = a + 1
  · subst hka1
    have hmem : v a ∈ closedSeg (v a) (v (a + 1)) ∩ closedSeg (v (a + 1)) (v (a + 2)) := by
      rw [← fin_add_one_add_one a]
      exact ⟨hmem_a, hmem_k⟩
    rw [hadj a, Set.mem_singleton_iff] at hmem
    exact hne_end.1 hmem
  · exact Set.disjoint_left.mp (hdisj a k hka.symm hka1 hk1a.symm) hmem_a hmem_k

private lemma even_right_crossings_at_extremum {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ}
    (hS : IsSimplePolygon v) (hC : ∀ i : Fin n, IsConvexVertex v i)
    {d : ℝ × ℝ} (hd : d ≠ (0, 0))
    (hdist : ∀ i j : Fin n, i ≠ j → dot2 d (v i) ≠ dot2 d (v j))
    (a : Fin n)
    (hext : (dot2 d (v a) < dot2 d (v (a - 1)) ∧ dot2 d (v a) < dot2 d (v (a + 1))) ∨
            (dot2 d (v (a - 1)) < dot2 d (v a) ∧ dot2 d (v (a + 1)) < dot2 d (v a))) :
    Even (Finset.univ.filter (fun k : Fin n =>
      straddles v d (dot2 d (v a)) k ∧ dot2 (rotR d) (v a) < edgeX v d (dot2 d (v a)) k)).card := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter (fun k : Fin n =>
    straddles v d (dot2 d (v a)) k ∧ dot2 (rotR d) (v a) < edgeX v d (dot2 d (v a)) k)
  let S : Finset (ℝ × ℝ) := R.image (fun k => edgePt v d (dot2 d (v a)) k)
  have hcard : S.card = R.card := by
    apply Finset.card_image_of_injOn
    intro j hj k hk heq
    exact edgePt_inj_of_simple hS (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hk).2.1 heq
  have hS_eq : (S : Set (ℝ × ℝ)) = openRay (v a) (rotR d) ∩ polyBoundary v := by
    ext x
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, R, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff, polyBoundary, Set.mem_iUnion]
    constructor
    · rintro ⟨k, ⟨hstr, hgt⟩, rfl⟩
      have h := (inter_openRay_rotR_closedSeg hS.1 hd hdist a k (edgePt v d (dot2 d (v a)) k)).mpr
        ⟨hstr, hgt, rfl⟩
      exact ⟨h.1, k, h.2⟩
    · rintro ⟨hray, k, hseg⟩
      have h := (inter_openRay_rotR_closedSeg hS.1 hd hdist a k x).mp ⟨hray, hseg⟩
      exact ⟨k, ⟨h.1, h.2.1⟩, h.2.2.symm⟩
  have hnot_inward : ¬ IsInwardRay v a (rotR d) := by
    intro hinw
    obtain ⟨c1, c2, hc1, hc2, heq⟩ := hC a (rotR d) hinw
    have hdot := congrArg (dot2 d) heq
    rw [dot2_rotR_self] at hdot
    have hlin : dot2 d (c1 * ((v (a - 1)).1 - (v a).1) + c2 * ((v (a + 1)).1 - (v a).1),
        c1 * ((v (a - 1)).2 - (v a).2) + c2 * ((v (a + 1)).2 - (v a).2)) =
        c1 * (dot2 d (v (a - 1)) - dot2 d (v a)) + c2 * (dot2 d (v (a + 1)) - dot2 d (v a)) := by
      simp only [dot2]; ring
    rw [hlin] at hdot
    rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hnot_odd : ¬ Odd R.card := by
    intro hodd
    apply hnot_inward
    refine ⟨rotR_ne_zero hd, ?_, S, hS_eq, hcard ▸ hodd⟩
    intro j hja hmem
    have hy := ((mem_openRay_rotR_iff hd).mp hmem).1
    exact hdist j a hja hy
  exact Nat.not_odd_iff_even.mp hnot_odd

-- =====================================================================
-- Block 2: Cyclic Arc Connectivity & Horizontal Sweep Invariant
-- =====================================================================

/-- Step forward `t` times around the cycle `Fin n`. -/
private def cycStep {n : ℕ} [NeZero n] (u : Fin n) (t : ℕ) : Fin n :=
  (· + 1)^[t] u

private lemma cycStep_zero {n : ℕ} [NeZero n] (u : Fin n) : cycStep u 0 = u := rfl

private lemma cycStep_succ {n : ℕ} [NeZero n] (u : Fin n) (t : ℕ) :
    cycStep u (t + 1) = cycStep u t + 1 :=
  Function.iterate_succ_apply' (· + 1) t u

private lemma cycStep_succ_left {n : ℕ} [NeZero n] (u : Fin n) (t : ℕ) :
    cycStep u (t + 1) = cycStep (u + 1) t :=
  Function.iterate_succ_apply (· + 1) t u

private lemma cycStep_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u : Fin n) (t : ℕ) :
    (cycStep u t).val = (u.val + t) % n := by
  induction t with
  | zero => simp [cycStep_zero, Nat.mod_eq_of_lt u.isLt]
  | succ t ih =>
    rw [cycStep_succ, Fin.val_add, ih, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [Nat.mod_add_mod, add_assoc]

/-- `SameArc V u w`: `u` and `w` lie in the same contiguous cyclic arc of `Fin n` contained in `V`. -/
private def SameArc {n : ℕ} [NeZero n] (V : Finset (Fin n)) (u w : Fin n) : Prop :=
  (∃ m : ℕ, (∀ t ≤ m, cycStep u t ∈ V) ∧ cycStep u m = w) ∨
  (∃ m : ℕ, (∀ t ≤ m, cycStep w t ∈ V) ∧ cycStep w m = u)

private lemma sameArc_refl {n : ℕ} [NeZero n] {V : Finset (Fin n)} {u : Fin n} (hu : u ∈ V) :
    SameArc V u u := by
  refine Or.inl ⟨0, fun t ht => ?_, rfl⟩
  have h0 : t = 0 := by omega
  subst h0
  exact hu

private lemma sameArc_symm {n : ℕ} [NeZero n] {V : Finset (Fin n)} {u w : Fin n}
    (h : SameArc V u w) : SameArc V w u :=
  h.elim Or.inr Or.inl

private lemma sameArc_mono {n : ℕ} [NeZero n] {V W : Finset (Fin n)} (hVW : V ⊆ W)
    {u w : Fin n} (h : SameArc V u w) : SameArc W u w := by
  rcases h with ⟨m, hm, heq⟩ | ⟨m, hm, heq⟩
  · exact Or.inl ⟨m, fun t ht => hVW (hm t ht), heq⟩
  · exact Or.inr ⟨m, fun t ht => hVW (hm t ht), heq⟩

private lemma sameArc_step_right {n : ℕ} [NeZero n] {V : Finset (Fin n)} {u w : Fin n}
    (h : SameArc V u w) (hw : w + 1 ∈ V) : SameArc V u (w + 1) := by
  rcases h with ⟨m, hm, heq⟩ | ⟨m, hm, heq⟩
  · refine Or.inl ⟨m + 1, fun t ht => ?_, by rw [cycStep_succ, heq]⟩
    by_cases htm : t ≤ m
    · exact hm t htm
    · obtain rfl : t = m + 1 := by omega
      rw [cycStep_succ, heq]; exact hw
  · cases m with
    | zero =>
      have hwu : w = u := heq
      subst hwu
      refine Or.inl ⟨1, fun t ht => ?_, rfl⟩
      interval_cases t
      · exact hm 0 le_rfl
      · exact hw
    | succ m =>
      refine Or.inr ⟨m, fun t ht => ?_, by rw [← cycStep_succ_left, heq]⟩
      rw [← cycStep_succ_left]
      exact hm (t + 1) (by omega)

private lemma sameArc_step_left {n : ℕ} [NeZero n] {V : Finset (Fin n)} {u w : Fin n}
    (h : SameArc V u w) (hw : w - 1 ∈ V) : SameArc V u (w - 1) := by
  rcases h with ⟨m, hm, heq⟩ | ⟨m, hm, heq⟩
  · cases m with
    | zero =>
      have huw : u = w := heq
      subst huw
      refine Or.inr ⟨1, fun t ht => ?_, by rw [cycStep_succ, cycStep_zero, sub_add_cancel]⟩
      interval_cases t
      · exact hw
      · rw [cycStep_succ, cycStep_zero, sub_add_cancel]; exact hm 0 le_rfl
    | succ m =>
      refine Or.inl ⟨m, fun t ht => hm t (by omega), ?_⟩
      rw [cycStep_succ] at heq
      exact eq_sub_of_add_eq heq
  · refine Or.inr ⟨m + 1, fun t ht => ?_, by rw [cycStep_succ_left, sub_add_cancel, heq]⟩
    cases t with
    | zero => exact hw
    | succ t =>
      rw [cycStep_succ_left, sub_add_cancel]
      exact hm t (by omega)

/-- If `a ∉ V` and `SameArc V (a - 1) (a + 1)` in `Fin n` (`n ≥ 3`), then `V` contains every vertex except `a`. -/
private lemma sameArc_pred_succ_forces_full {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    {V : Finset (Fin n)} {a : Fin n} (ha : a ∉ V) (harc : SameArc V (a - 1) (a + 1)) :
    ∀ x : Fin n, x ≠ a → x ∈ V := by
  rcases harc with ⟨m, hm, heq⟩ | ⟨m, hm, heq⟩
  · -- Arc from `a - 1` going forward to `a + 1` must hit `a` at step `t = 1`!
    by_cases hm0 : m = 0
    · exfalso
      subst hm0
      have h0 : a - 1 = a + 1 := heq
      have h2 : cycStep (a - 1) 2 = a - 1 := by
        rw [cycStep_succ, cycStep_succ, cycStep_zero, sub_add_cancel, ← h0]
      have hv := congrArg Fin.val h2
      rw [cycStep_val (by omega)] at hv
      have hlt := (a - 1).isLt
      by_cases hsum : (a - 1).val + 2 < n
      · rw [Nat.mod_eq_of_lt hsum] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · exfalso
      have h1 := hm 1 (by omega)
      rw [cycStep_succ, cycStep_zero, sub_add_cancel] at h1
      exact ha h1
  · -- Arc from `a + 1` going forward to `a - 1` covers all `x ≠ a`!
    have hm_ge : n - 2 ≤ m := by
      by_contra hlt
      push Not at hlt
      have hstep2 : cycStep (a + 1) (m + 2) = a + 1 := by
        rw [cycStep_succ, cycStep_succ, heq, sub_add_cancel]
      have hv := congrArg Fin.val hstep2
      rw [cycStep_val (by omega)] at hv
      have hlt_a := (a + 1).isLt
      by_cases hsum : (a + 1).val + (m + 2) < n
      · rw [Nat.mod_eq_of_lt hsum] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    intro x hxa
    let d_val : ℕ := (x - (a + 1)).val
    have hd_lt : d_val < n := (x - (a + 1)).isLt
    have hd_ne : d_val ≠ n - 1 := by
      intro hd_eq
      apply hxa
      have h1 : x - (a + 1) + 1 = 0 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
        change (d_val + 1) % n = 0
        rw [hd_eq, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      have h2 : x - (a + 1) + (a + 1) = a + 1 - 1 := by
        have hsub : x - (a + 1) = -1 := eq_neg_of_add_eq_zero_left h1
        rw [hsub]; abel
      rw [sub_add_cancel, add_sub_cancel_right] at h2
      exact h2
    have hd_le : d_val ≤ n - 2 := by omega
    have hmem := hm d_val (le_trans hd_le hm_ge)
    have hx_eq : cycStep (a + 1) d_val = x := by
      apply Fin.ext
      rw [cycStep_val (by omega)]
      have hv : d_val = (x.val + (n - (a + 1).val)) % n := by
        dsimp [d_val]
        rw [Fin.val_sub, add_comm]
      have hlt_x := x.isLt
      have hlt_a := (a + 1).isLt
      rw [hv, Nat.add_mod_mod]
      have hsum : (a + 1).val + (x.val + (n - (a + 1).val)) = x.val + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_x]
    rwa [hx_eq] at hmem

/-- The lower endpoint of an edge `k` with respect to `dot2 d`. -/
private noncomputable def lowerEnd {n : ℕ} [NeZero n] (v : Fin n → ℝ × ℝ) (d : ℝ × ℝ) (k : Fin n) : Fin n :=
  if dot2 d (v k) < dot2 d (v (k + 1)) then k else k + 1

private lemma lowerEnd_lt_of_straddles {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    {y : ℝ} {k : Fin n} (hk : straddles v d y k) :
    dot2 d (v (lowerEnd v d k)) < y := by
  unfold lowerEnd
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos (lt_trans h1 h2)]; exact h1
  · rw [if_neg (not_lt.mpr (le_of_lt (lt_trans h1 h2)))]; exact h1

/-- Pairs of adjacent elements in a list of even length all satisfy `P`. -/
private def PairwiseMatched {α : Type*} (P : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => False
  | a :: b :: rest => P a b ∧ PairwiseMatched P rest

private lemma pairwiseMatched_mono {α : Type*} {P Q : α → α → Prop}
    (hPQ : ∀ a b, P a b → Q a b) : ∀ {L : List α}, PairwiseMatched P L → PairwiseMatched Q L
  | [], _ => trivial
  | [_], h => h
  | _ :: _ :: _, ⟨h1, h2⟩ => ⟨hPQ _ _ h1, pairwiseMatched_mono hPQ h2⟩

private lemma pairwiseMatched_append_even {α : Type*} {P : α → α → Prop} :
    ∀ {L1 L2 : List α}, Even L1.length →
      (PairwiseMatched P (L1 ++ L2) ↔ PairwiseMatched P L1 ∧ PairwiseMatched P L2)
  | [], L2, _ => by simp [PairwiseMatched]
  | [_], _, h => by simp at h
  | a :: b :: rest, L2, h => by
    have hrest : Even rest.length := by
      simp only [List.length_cons] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨k - 1, by omega⟩
    simp only [List.cons_append, PairwiseMatched, pairwiseMatched_append_even hrest, and_assoc]

private lemma pairwiseMatched_insert_pair {α : Type*} {P : α → α → Prop}
    {L1 L2 : List α} {a b : α} (heven : Even L1.length)
    (hL : PairwiseMatched P (L1 ++ L2)) (hab : P a b) :
    PairwiseMatched P (L1 ++ [a, b] ++ L2) := by
  rw [List.append_assoc, pairwiseMatched_append_even heven]
  rw [pairwiseMatched_append_even heven] at hL
  exact ⟨hL.1, hab, hL.2⟩

private lemma pairwiseMatched_extract_pair {α : Type*} {P : α → α → Prop}
    {L1 L2 : List α} {a b : α} (heven : Even L1.length)
    (hL : PairwiseMatched P (L1 ++ [a, b] ++ L2)) :
    P a b ∧ PairwiseMatched P (L1 ++ L2) := by
  rw [List.append_assoc, pairwiseMatched_append_even heven] at hL
  exact ⟨hL.2.1, (pairwiseMatched_append_even heven).mpr ⟨hL.1, hL.2.2⟩⟩

private lemma pairwiseMatched_replace_one {α : Type*} {P : α → α → Prop}
    {L2 : List α} {a b : α}
    (hrep1 : ∀ x, P x a → P x b) (hrep2 : ∀ x, P a x → P b x) :
    ∀ {L1 : List α}, PairwiseMatched P (L1 ++ a :: L2) → PairwiseMatched P (L1 ++ b :: L2)
  | [], hL => by
    cases L2 with
    | nil => exact hL
    | cons c rest => exact ⟨hrep2 c hL.1, hL.2⟩
  | [x], hL => ⟨hrep1 x hL.1, hL.2⟩
  | _ :: _ :: _, hL => ⟨hL.1, pairwiseMatched_replace_one hrep1 hrep2 hL.2⟩

-- =====================================================================
-- Block 3: Sorting straddling edges & Sweep Uniqueness Theorem
-- =====================================================================

private lemma edgeX_order_const_on_interval {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    (hd : d ≠ (0, 0)) (hS : IsSimplePolygon v) {j k : Fin n} (hjk : j ≠ k)
    {y1 y2 : ℝ} (hy12 : y1 ≤ y2)
    (hj : ∀ y ∈ Set.Icc y1 y2, straddles v d y j)
    (hk : ∀ y ∈ Set.Icc y1 y2, straddles v d y k)
    (h1 : edgeX v d y1 j < edgeX v d y1 k) :
    edgeX v d y2 j < edgeX v d y2 k := by
  by_contra hle
  push Not at hle
  have hne2 := edgeX_ne_of_simple hd hS hjk (hj y2 ⟨hy12, le_rfl⟩) (hk y2 ⟨hy12, le_rfl⟩)
  have h2 : edgeX v d y2 k < edgeX v d y2 j := lt_of_le_of_ne hle hne2.symm
  -- Linear interpolation: `edgeX v d y j - edgeX v d y k` is affine in `y`!
  let f : ℝ → ℝ := fun y => edgeX v d y k - edgeX v d y j
  have hf1 : 0 < f y1 := sub_pos.mpr h1
  have hf2 : f y2 < 0 := sub_neg.mpr h2
  let t : ℝ := f y1 / (f y1 - f y2)
  have ht0 : 0 < t := div_pos hf1 (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let ym : ℝ := (1 - t) * y1 + t * y2
  have hym : ym ∈ Set.Icc y1 y2 := ⟨by nlinarith, by nlinarith⟩
  have haff : ∀ k0 : Fin n, edgeX v d ym k0 = (1 - t) * edgeX v d y1 k0 + t * edgeX v d y2 k0 := by
    intro k0
    dsimp only [edgeX, ym]
    ring
  have hfym : f ym = 0 := by
    dsimp only [f]
    rw [haff k, haff j]
    have : (1 - t) * edgeX v d y1 k + t * edgeX v d y2 k -
        ((1 - t) * edgeX v d y1 j + t * edgeX v d y2 j) =
        (1 - t) * f y1 + t * f y2 := by dsimp [f]; ring
    rw [this]
    dsimp [t]
    have hden : f y1 - f y2 ≠ 0 := by linarith
    field_simp [hden]
    ring
  exact edgeX_ne_of_simple hd hS hjk (hj ym hym) (hk ym hym) (sub_eq_zero.mp hfym).symm

/-- For an edge `k` straddling `y_a`, as `y → y_a`, `edgeX v d y k` stays strictly on the same side
of `dot2 (rotR d) (v a)` as at `y_a`, and any incident edge `e` of `v_a` approaches `dot2 (rotR d) (v a)`. -/
private lemma edgeX_near_vertex_sep {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    (hd : d ≠ (0, 0)) (hS : IsSimplePolygon v)
    (_hdist : ∀ i j : Fin n, i ≠ j → dot2 d (v i) ≠ dot2 d (v j))
    (a : Fin n) :
    ∃ δ > 0,
      (∀ k : Fin n, straddles v d (dot2 d (v a)) k →
        ∀ y : ℝ, |y - dot2 d (v a)| ≤ δ →
          straddles v d y k ∧
          (dot2 (rotR d) (v a) < edgeX v d (dot2 d (v a)) k ↔
            dot2 (rotR d) (v a) < edgeX v d y k) ∧
          (∀ e ∈ ({a - 1, a} : Finset (Fin n)), straddles v d y e →
            (dot2 (rotR d) (v a) < edgeX v d (dot2 d (v a)) k ↔ edgeX v d y e < edgeX v d y k))) := by
  classical
  -- Simply take the minimum positive margin over all `k : Fin n`!
  let y0 := dot2 d (v a)
  let x0 := dot2 (rotR d) (v a)
  -- For each `k`, build a positive `δ_k` that works for `k`
  have hper : ∀ k : Fin n, ∃ δk > 0,
      straddles v d y0 k →
        ∀ y : ℝ, |y - y0| ≤ δk →
          straddles v d y k ∧
          (x0 < edgeX v d y0 k ↔ x0 < edgeX v d y k) ∧
          (∀ e ∈ ({a - 1, a} : Finset (Fin n)), straddles v d y e →
            (x0 < edgeX v d y0 k ↔ edgeX v d y e < edgeX v d y k)) := by
    intro k
    by_cases hk : straddles v d y0 k
    · have hgap : 0 < min |dot2 d (v k) - y0| |dot2 d (v (k + 1)) - y0| := by
        apply lt_min
        · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_pos.mpr (by linarith)
        · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_pos.mpr (by linarith)
      have hne := edgeX_ne_vertex_of_simple hd hS hk
      have hxgap : 0 < |edgeX v d y0 k - x0| := abs_pos.mpr (sub_ne_zero.mpr hne)
      let slopeK : ℝ := |(dot2 (rotR d) (v (k + 1)) - dot2 (rotR d) (v k)) /
        (dot2 d (v (k + 1)) - dot2 d (v k))|
      let slope1 : ℝ := |(dot2 (rotR d) (v a) - dot2 (rotR d) (v (a - 1))) /
        (dot2 d (v a) - dot2 d (v (a - 1)))|
      let slope2 : ℝ := |(dot2 (rotR d) (v (a + 1)) - dot2 (rotR d) (v a)) /
        (dot2 d (v (a + 1)) - dot2 d (v a))|
      let M : ℝ := slopeK + slope1 + slope2 + 1
      have hM : 0 < M := by positivity
      refine ⟨min (min |dot2 d (v k) - y0| |dot2 d (v (k + 1)) - y0| / 2)
        (|edgeX v d y0 k - x0| / (4 * M)), lt_min (by positivity) (by positivity), fun _ y hy => ?_⟩
      have hy_gap : |y - y0| ≤ min |dot2 d (v k) - y0| |dot2 d (v (k + 1)) - y0| / 2 :=
        le_trans hy (min_le_left _ _)
      have hy_x : |y - y0| ≤ |edgeX v d y0 k - x0| / (4 * M) :=
        le_trans hy (min_le_right _ _)
      have hstr : straddles v d y k := by
        have h1 : |y - y0| < |dot2 d (v k) - y0| := by
          have := le_trans hy_gap (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
          linarith [lt_of_lt_of_le hgap (min_le_left _ _)]
        have h2 : |y - y0| < |dot2 d (v (k + 1)) - y0| := by
          have := le_trans hy_gap (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          linarith [lt_of_lt_of_le hgap (min_le_right _ _)]
        rcases hk with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
        · have h1' : |dot2 d (v k) - y0| = y0 - dot2 d (v k) := by rw [abs_of_neg (by linarith)]; ring
          have h2' : |dot2 d (v (k + 1)) - y0| = dot2 d (v (k + 1)) - y0 := abs_of_pos (by linarith)
          rw [h1'] at h1; rw [h2'] at h2
          exact Or.inl ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
        · have h1' : |dot2 d (v k) - y0| = dot2 d (v k) - y0 := abs_of_pos (by linarith)
          have h2' : |dot2 d (v (k + 1)) - y0| = y0 - dot2 d (v (k + 1)) := by rw [abs_of_neg (by linarith)]; ring
          rw [h1'] at h1; rw [h2'] at h2
          exact Or.inr ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h1).2]⟩
      have hdiffK : |edgeX v d y k - edgeX v d y0 k| ≤ slopeK * |y - y0| := by
        have hlin : edgeX v d y k - edgeX v d y0 k =
            ((dot2 (rotR d) (v (k + 1)) - dot2 (rotR d) (v k)) /
              (dot2 d (v (k + 1)) - dot2 d (v k))) * (y - y0) := by
          dsimp only [edgeX]; ring
        rw [hlin, abs_mul]
      have hdiffK_lt : |edgeX v d y k - edgeX v d y0 k| < |edgeX v d y0 k - x0| / 3 := by
        have h1 : slopeK * |y - y0| ≤ M * (|edgeX v d y0 k - x0| / (4 * M)) := by
          have hsk : slopeK ≤ M := by dsimp [M]; linarith [abs_nonneg ((dot2 (rotR d) (v a) - dot2 (rotR d) (v (a - 1))) / (dot2 d (v a) - dot2 d (v (a - 1)))), abs_nonneg ((dot2 (rotR d) (v (a + 1)) - dot2 (rotR d) (v a)) / (dot2 d (v (a + 1)) - dot2 d (v a)))]
          exact mul_le_mul hsk hy_x (abs_nonneg _) hM.le
        have h2 : M * (|edgeX v d y0 k - x0| / (4 * M)) = |edgeX v d y0 k - x0| / 4 := by
          field_simp [hM.ne']
        linarith
      refine ⟨hstr, ?_, ?_⟩
      · constructor
        · intro hlt
          have hpos : |edgeX v d y0 k - x0| = edgeX v d y0 k - x0 := abs_of_pos (by linarith)
          linarith [(abs_lt.mp hdiffK_lt).1, hpos]
        · intro hlt
          by_contra hge
          push Not at hge
          have hneg : |edgeX v d y0 k - x0| = x0 - edgeX v d y0 k := by rw [abs_of_nonpos (by linarith)]; ring
          linarith [(abs_lt.mp hdiffK_lt).2, hneg]
      · intro e he hstre
        have hdiffE : |edgeX v d y e - x0| < |edgeX v d y0 k - x0| / 3 := by
          have he_cases : e = a - 1 ∨ e = a := by simpa using he
          rcases he_cases with he1 | he2
          · subst he1
            have ha1 : a - 1 + 1 = a := sub_add_cancel a 1
            have hlin : edgeX v d y (a - 1) - x0 =
                ((dot2 (rotR d) (v a) - dot2 (rotR d) (v (a - 1))) /
                  (dot2 d (v a) - dot2 d (v (a - 1)))) * (y - y0) := by
              dsimp only [edgeX]
              rw [ha1]
              have hden : dot2 d (v a) - dot2 d (v (a - 1)) ≠ 0 := by
                have := straddles_denom_ne_zero hstre; rwa [ha1] at this
              dsimp [x0, y0]
              field_simp [hden]
              ring
            rw [hlin, abs_mul]
            have hs1 : slope1 ≤ M := by dsimp [M]; linarith [abs_nonneg ((dot2 (rotR d) (v (k + 1)) - dot2 (rotR d) (v k)) / (dot2 d (v (k + 1)) - dot2 d (v k))), abs_nonneg ((dot2 (rotR d) (v (a + 1)) - dot2 (rotR d) (v a)) / (dot2 d (v (a + 1)) - dot2 d (v a)))]
            have h1 : slope1 * |y - y0| ≤ M * (|edgeX v d y0 k - x0| / (4 * M)) :=
              mul_le_mul hs1 hy_x (abs_nonneg _) hM.le
            have h2 : M * (|edgeX v d y0 k - x0| / (4 * M)) = |edgeX v d y0 k - x0| / 4 := by
              field_simp [hM.ne']
            linarith
          · rw [he2]
            have hlin : edgeX v d y a - x0 =
                ((dot2 (rotR d) (v (a + 1)) - dot2 (rotR d) (v a)) /
                  (dot2 d (v (a + 1)) - dot2 d (v a))) * (y - y0) := by
              dsimp only [edgeX, x0, y0]; ring
            rw [hlin, abs_mul]
            have hs2 : slope2 ≤ M := by dsimp [M]; linarith [abs_nonneg ((dot2 (rotR d) (v (k + 1)) - dot2 (rotR d) (v k)) / (dot2 d (v (k + 1)) - dot2 d (v k))), abs_nonneg ((dot2 (rotR d) (v a) - dot2 (rotR d) (v (a - 1))) / (dot2 d (v a) - dot2 d (v (a - 1))))]
            have h1 : slope2 * |y - y0| ≤ M * (|edgeX v d y0 k - x0| / (4 * M)) :=
              mul_le_mul hs2 hy_x (abs_nonneg _) hM.le
            have h2 : M * (|edgeX v d y0 k - x0| / (4 * M)) = |edgeX v d y0 k - x0| / 4 := by
              field_simp [hM.ne']
            linarith
        constructor
        · intro hlt
          have hpos : |edgeX v d y0 k - x0| = edgeX v d y0 k - x0 := abs_of_pos (by linarith)
          linarith [(abs_lt.mp hdiffK_lt).1, (abs_lt.mp hdiffE).2, hpos]
        · intro hlt
          by_contra hge
          push Not at hge
          have hneg : |edgeX v d y0 k - x0| = x0 - edgeX v d y0 k := by rw [abs_of_nonpos (by linarith)]; ring
          linarith [(abs_lt.mp hdiffK_lt).2, (abs_lt.mp hdiffE).1, hneg]
    · exact ⟨1, zero_lt_one, fun h => (hk h).elim⟩
  choose δf hδpos hδprop using hper
  let δ := Finset.univ.inf' Finset.univ_nonempty δf
  refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun k _ => hδpos k, fun k hk y hy => ?_⟩
  exact hδprop k hk y (le_trans hy (Finset.inf'_le δf (Finset.mem_univ k)))

/-- Sort a finset of straddling edges at height `y` in DECREASING order of `edgeX`. -/
private noncomputable def sortedEdges {n : ℕ} [NeZero n] (v : Fin n → ℝ × ℝ) (d : ℝ × ℝ) (y : ℝ) :
    List (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => straddles v d y k)).sort
    (lexLe (fun k => -edgeX v d y k))

private lemma sortedEdges_nodup {n : ℕ} [NeZero n] (v : Fin n → ℝ × ℝ) (d : ℝ × ℝ) (y : ℝ) :
    (sortedEdges v d y).Nodup :=
  Finset.sort_nodup _ _

private lemma mem_sortedEdges {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ} {y : ℝ} {k : Fin n} :
    k ∈ sortedEdges v d y ↔ straddles v d y k := by
  simp [sortedEdges]

private lemma sortedEdges_sorted {n : ℕ} [NeZero n] (v : Fin n → ℝ × ℝ) (d : ℝ × ℝ) (y : ℝ) :
    (sortedEdges v d y).Pairwise (fun j k => edgeX v d y k ≤ edgeX v d y j) := by
  refine (Finset.pairwise_sort _ _).imp ?_
  intro j k h
  have := lexLe_imp_le h
  linarith

private lemma sortedEdges_strict_sorted {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ} {y : ℝ}
    (hd : d ≠ (0, 0)) (hS : IsSimplePolygon v) :
    (sortedEdges v d y).Pairwise (fun j k => edgeX v d y k < edgeX v d y j) := by
  have haux : ∀ L : List (Fin n),
      L.Pairwise (fun j k => edgeX v d y k ≤ edgeX v d y j) →
      L.Nodup → (∀ a ∈ L, straddles v d y a) →
      L.Pairwise (fun j k => edgeX v d y k < edgeX v d y j) := by
    intro L
    induction L with
    | nil => intro _ _ _; exact List.Pairwise.nil
    | cons a rest ih =>
      intro hpw hnd hmem
      rw [List.pairwise_cons] at hpw ⊢
      rw [List.nodup_cons] at hnd
      refine ⟨fun b hb => ?_, ih hpw.2 hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem a hx))⟩
      have hle := hpw.1 b hb
      have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact lt_of_le_of_ne hle (edgeX_ne_of_simple hd hS hne
        (hmem a (List.mem_cons_self ..)) (hmem b (List.mem_cons_of_mem a hb))).symm
  exact haux _ (sortedEdges_sorted v d y) (sortedEdges_nodup v d y) (fun _ ha => mem_sortedEdges.mp ha)

/-- Two strictly-ordered nodup lists with the same membership are equal! -/
private lemma list_eq_of_strict_pairwise {α : Type*} {r : α → α → Prop}
    (hasym : ∀ a b, r a b → ¬ r b a) :
    ∀ {L1 L2 : List α}, L1.Pairwise r → L2.Pairwise r → (∀ x, x ∈ L1 ↔ x ∈ L2) → L1 = L2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => ((by simpa using (h b).mpr (List.mem_cons_self ..) : False)).elim
  | a :: _, [], _, _, h => ((by simpa using (h a).mp (List.mem_cons_self ..) : False)).elim
  | a :: t1, b :: t2, h1, h2, hmem => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      by_contra hne
      have ha2 : a ∈ t2 := by
        have := (hmem a).mp (List.mem_cons_self ..)
        exact (List.mem_cons.mp this).resolve_left hne
      have hb1 : b ∈ t1 := by
        have := (hmem b).mpr (List.mem_cons_self ..)
        exact (List.mem_cons.mp this).resolve_left (Ne.symm hne)
      exact hasym a b (h1.1 b hb1) (h2.1 a ha2)
    subst hab
    congr 1
    apply list_eq_of_strict_pairwise hasym h1.2 h2.2
    intro x
    by_cases hxa' : x = a
    · rw [hxa']
      have h1a : a ∉ t1 := fun hm => hasym a a (h1.1 a hm) (h1.1 a hm)
      have h2a : a ∉ t2 := fun hm => hasym a a (h2.1 a hm) (h2.1 a hm)
      simp [h1a, h2a]
    · have := hmem x
      simp [hxa'] at this
      exact this

private lemma sortedEdges_eq_on_interval {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ} {d : ℝ × ℝ}
    (hd : d ≠ (0, 0)) (hS : IsSimplePolygon v) {y1 y2 : ℝ} (hy12 : y1 ≤ y2)
    (hno : ∀ i : Fin n, dot2 d (v i) ∉ Set.Icc y1 y2) :
    sortedEdges v d y1 = sortedEdges v d y2 := by
  have hstr_eq : ∀ k : Fin n, straddles v d y1 k ↔ straddles v d y2 k := by
    intro k
    have hk1 := hno k
    have hk2 := hno (k + 1)
    simp only [Set.mem_Icc, not_and_or, not_le] at hk1 hk2
    unfold straddles
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by rcases hk2 with h | h <;> linarith⟩
    · exact Or.inr ⟨by linarith, by rcases hk1 with h | h <;> linarith⟩
    · exact Or.inl ⟨by rcases hk1 with h | h <;> linarith, by linarith⟩
    · exact Or.inr ⟨by rcases hk2 with h | h <;> linarith, by linarith⟩
  have hstr_all : ∀ k, straddles v d y1 k → ∀ y ∈ Set.Icc y1 y2, straddles v d y k := by
    intro k hk y ⟨hy1, hy2⟩
    have h1 := hk
    have h2 := (hstr_eq k).mp hk
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · linarith
    · linarith
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hpw2 : (sortedEdges v d y2).Pairwise (fun j k => edgeX v d y1 k < edgeX v d y1 j) := by
    refine (sortedEdges_strict_sorted hd hS (y := y2)).imp_of_mem ?_
    intro j k hj hk hlt
    have hj1 := (hstr_eq j).mpr (mem_sortedEdges.mp hj)
    have hk1 := (hstr_eq k).mpr (mem_sortedEdges.mp hk)
    by_contra hge
    push Not at hge
    have hne : j ≠ k := fun h => by subst h; linarith
    have hlt1 : edgeX v d y1 j < edgeX v d y1 k :=
      lt_of_le_of_ne hge (edgeX_ne_of_simple hd hS hne hj1 hk1)
    have hlt2 := edgeX_order_const_on_interval hd hS hne hy12 (hstr_all j hj1) (hstr_all k hk1) hlt1
    linarith
  apply list_eq_of_strict_pairwise (r := fun j k => edgeX v d y1 k < edgeX v d y1 j)
    (fun _ _ h => not_lt_of_gt h)
  · exact sortedEdges_strict_sorted hd hS
  · exact hpw2
  · intro k; rw [mem_sortedEdges, mem_sortedEdges, hstr_eq k]

/-- Unique global maximum for any generic direction `d`. -/
private lemma unique_local_max {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ}
    (hS : IsSimplePolygon v) (hC : ∀ i : Fin n, IsConvexVertex v i)
    {d : ℝ × ℝ} (hd : d ≠ (0, 0))
    (hdist : ∀ i j : Fin n, i ≠ j → dot2 d (v i) ≠ dot2 d (v j))
    (a : Fin n)
    (hmax : dot2 d (v (a - 1)) < dot2 d (v a) ∧ dot2 d (v (a + 1)) < dot2 d (v a)) :
    ∀ x : Fin n, dot2 d (v x) ≤ dot2 d (v a) := by
  classical
  -- Sort vertices in strictly increasing order of `dot2 d (v ·)`
  let verts : List (Fin n) := Finset.univ.sort (lexLe (fun i => dot2 d (v i)))
  have hverts_len : verts.length = n := by
    simp [verts, Finset.length_sort]
  have hverts_mem : ∀ i : Fin n, i ∈ verts := fun i => by simp [verts]
  have hverts_nd : verts.Nodup := Finset.sort_nodup _ _
  have hverts_strict : verts.Pairwise (fun i j => dot2 d (v i) < dot2 d (v j)) := by
    have hpw : verts.Pairwise (fun i j => dot2 d (v i) ≤ dot2 d (v j)) :=
      (Finset.pairwise_sort Finset.univ (lexLe (fun i => dot2 d (v i)))).imp (fun h => lexLe_imp_le h)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hpw i j hi hj hij
      have hne : verts[i] ≠ verts[j] := fun h => by
        have hinj := List.nodup_iff_injective_getElem.mp hverts_nd
        have heq := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      exact lt_of_le_of_ne hle (hdist _ _ hne))
  let V : ℕ → Finset (Fin n) := fun t =>
    Finset.univ.filter (fun x : Fin n => ∃ i : Fin n, i.val ≤ t ∧ verts[i.val]'(by omega) = x)
  have hV_card : ∀ t < n, (V t).card = t + 1 := by
    intro t ht
    let f : Fin (t + 1) → Fin n := fun i => verts[i.val]'(by omega)
    have hV_eq : V t = Finset.univ.image f := by
      ext x
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.val, by omega⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        have hilt : i.val < t + 1 := i.isLt
        exact ⟨⟨i.val, by omega⟩, by dsimp; omega, rfl⟩
    rw [hV_eq, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have hinj := List.nodup_iff_injective_getElem.mp hverts_nd
      have heq := hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
      exact Fin.ext (by simpa using congrArg Fin.val heq)
  have hverts_lt : ∀ {i j : ℕ} (hi : i < n) (hj : j < n), i < j →
      dot2 d (v (verts[i]'(by omega))) < dot2 d (v (verts[j]'(by omega))) := by
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hverts_strict i j (by omega) (by omega) hij
  have hmem_V_iff : ∀ {t : ℕ} (ht : t < n) (x : Fin n),
      x ∈ V t ↔ dot2 d (v x) ≤ dot2 d (v (verts[t]'(by omega))) := by
    intro t ht x
    obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hverts_mem x)
    rw [hverts_len] at hix_lt
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i.val = t
      · simp [h]
      · exact le_of_lt (hverts_lt i.isLt ht (by omega))
    · intro hle
      refine ⟨⟨ix, hix_lt⟩, ?_, hix_eq⟩
      by_contra hgt
      push Not at hgt
      have := hverts_lt ht hix_lt hgt
      rw [hix_eq] at this
      linarith
  -- Midpoint height between `verts[t]` and `verts[t+1]`
  let midY : (t : ℕ) → t + 1 < n → ℝ := fun t ht =>
    (dot2 d (v (verts[t]'(by omega))) + dot2 d (v (verts[t + 1]'(by omega)))) / 2
  have hmid_between : ∀ t (ht : t + 1 < n),
      dot2 d (v (verts[t]'(by omega))) < midY t ht ∧
      midY t ht < dot2 d (v (verts[t + 1]'(by omega))) := by
    intro t ht
    have hlt := hverts_lt (by omega) ht (Nat.lt_succ_self t)
    dsimp [midY]
    constructor <;> linarith
  -- Induction invariant: for every `t` with `t + 1 < n`, `sortedEdges v d (midY t ht)` is pairwise matched in `V t`,
  -- AND `verts[t]` is not a local maximum!
  have hinv : ∀ t (ht : t + 1 < n),
      PairwiseMatched (fun j k => SameArc (V t) (lowerEnd v d j) (lowerEnd v d k))
        (sortedEdges v d (midY t ht)) ∧
      ¬ (dot2 d (v (verts[t]'(by omega) - 1)) < dot2 d (v (verts[t]'(by omega))) ∧
         dot2 d (v (verts[t]'(by omega) + 1)) < dot2 d (v (verts[t]'(by omega)))) := by
    intro t
    induction t with
    | zero =>
      intro ht
      let v0 := verts[0]'(by omega)
      have hv0_min : ∀ x : Fin n, x ≠ v0 → dot2 d (v v0) < dot2 d (v x) := by
        intro x hx
        obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hverts_mem x)
        rw [hverts_len] at hix_lt
        have hix_pos : 0 < ix := by
          by_contra h0; have : ix = 0 := by omega
          subst this; exact hx hix_eq.symm
        rw [← hix_eq]
        exact hverts_lt (by omega) hix_lt hix_pos
      have hv0_ne_pred : v0 - 1 ≠ v0 := fin_sub_one_ne (by omega : 2 ≤ n) v0
      refine ⟨?_, fun hmax0 => by linarith [hv0_min (v0 - 1) hv0_ne_pred, hmax0.1]⟩
      have hstr_iff : ∀ k : Fin n, straddles v d (midY 0 ht) k ↔ k = v0 - 1 ∨ k = v0 := by
        intro k
        have hmb := hmid_between 0 ht
        have hother : ∀ x : Fin n, x ≠ v0 → midY 0 ht < dot2 d (v x) := by
          intro x hx
          obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hverts_mem x)
          rw [hverts_len] at hix_lt
          have hix_ge : 1 ≤ ix := by
            by_contra h0; have : ix = 0 := by omega
            subst this; exact hx hix_eq.symm
          by_cases h1 : ix = 1
          · subst h1; rw [← hix_eq]; exact hmb.2
          · have := hverts_lt ht hix_lt (by omega)
            rw [hix_eq] at this; linarith
        have hn3 := hS.1
        have hv0_ne_succ : v0 + 1 ≠ v0 := (fin_ne_add_one (by omega : 2 ≤ n) v0).symm
        constructor
        · intro hstr
          by_contra hneither
          push Not at hneither
          have hk1 : k ≠ v0 := hneither.2
          have hk2 : k + 1 ≠ v0 := fun h => hneither.1 (eq_sub_of_add_eq h)
          have h1 := hother k hk1
          have h2 := hother (k + 1) hk2
          rcases hstr with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
        · rintro (rfl | rfl)
          · have heq : v0 - 1 + 1 = v0 := sub_add_cancel v0 1
            rw [straddles, heq]
            exact Or.inr ⟨hmb.1, hother (v0 - 1) hv0_ne_pred⟩
          · exact Or.inl ⟨hmb.1, hother (v0 + 1) hv0_ne_succ⟩
      -- So `sortedEdges v d (midY 0 ht)` has length 2, consisting of `v0 - 1` and `v0`!
      have hcard2 : (sortedEdges v d (midY 0 ht)).length = 2 := by
        have hnd := sortedEdges_nodup v d (midY 0 ht)
        have hto : (sortedEdges v d (midY 0 ht)).toFinset = {v0 - 1, v0} := by
          ext k; simp [mem_sortedEdges, hstr_iff]
        have hlen := List.toFinset_card_of_nodup hnd
        rw [hto, Finset.card_pair hv0_ne_pred] at hlen
        exact hlen.symm
      cases hL : sortedEdges v d (midY 0 ht) with
      | nil => simp [hL] at hcard2
      | cons e1 rest =>
        cases rest with
        | nil => simp [hL] at hcard2
        | cons e2 rest2 =>
          cases rest2 with
          | cons _ _ => simp [hL] at hcard2
          | nil =>
            have he1 : e1 = v0 - 1 ∨ e1 = v0 := (hstr_iff e1).mp (mem_sortedEdges.mp (by simp [hL]))
            have he2 : e2 = v0 - 1 ∨ e2 = v0 := (hstr_iff e2).mp (mem_sortedEdges.mp (by simp [hL]))
            have hlow : ∀ e, (e = v0 - 1 ∨ e = v0) → lowerEnd v d e = v0 := by
              rintro e (rfl | rfl)
              · unfold lowerEnd
                rw [sub_add_cancel]
                rw [if_neg (not_lt.mpr (le_of_lt (hv0_min (v0 - 1) hv0_ne_pred)))]
              · unfold lowerEnd
                have hne : v0 + 1 ≠ v0 := (fin_ne_add_one (by omega : 2 ≤ n) v0).symm
                rw [if_pos (hv0_min (v0 + 1) hne)]
            refine ⟨?_, trivial⟩
            dsimp only
            rw [hlow e1 he1, hlow e2 he2]
            exact sameArc_refl ((hmem_V_iff (by omega) v0).mpr le_rfl)
    | succ t ih =>
      intro ht
      have hprev := (ih (by omega)).1
      -- Transition across vertex `w := verts[t + 1]` from `y_lo := midY t` to `y_hi := midY (t + 1)`
      let w := verts[t + 1]'(by omega)
      let yw := dot2 d (v w)
      let y_lo := midY t (by omega)
      let y_hi := midY (t + 1) ht
      have hylo_lt : y_lo < yw := (hmid_between t (by omega)).2
      have hyw_lt : yw < y_hi := (hmid_between (t + 1) ht).1
      -- Pick `ε > 0` small enough using `edgeX_near_vertex_sep` so that `y_lo' = yw - ε` and `y_hi' = yw + ε`
      -- give the exact same sorted lists as `y_lo` and `y_hi`!
      obtain ⟨δ, hδpos, hsep⟩ := edgeX_near_vertex_sep hd hS hdist w
      let ε : ℝ := min δ (min ((yw - y_lo) / 2) ((y_hi - yw) / 2))
      have hεpos : 0 < ε := lt_min hδpos (lt_min (by linarith) (by linarith))
      let y1 := yw - ε
      let y2 := yw + ε
      have hy_lo_le : y_lo ≤ y1 := by
        have : ε ≤ (yw - y_lo) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        dsimp [y1]; linarith
      have hy2_le : y2 ≤ y_hi := by
        have : ε ≤ (y_hi - yw) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        dsimp [y2]; linarith
      have hno1 : ∀ x : Fin n, dot2 d (v x) ∉ Set.Icc y_lo y1 := by
        intro x ⟨h1, h2⟩
        obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hverts_mem x)
        rw [hverts_len] at hix_lt
        by_cases hle : ix ≤ t
        · have hxle : dot2 d (v x) ≤ dot2 d (v (verts[t]'(by omega))) := by
            rw [← hix_eq]
            by_cases he : ix = t
            · simp [he]
            · exact le_of_lt (hverts_lt hix_lt (by omega) (by omega))
          linarith [(hmid_between t (by omega)).1]
        · have hxge : yw ≤ dot2 d (v x) := by
            rw [← hix_eq]
            by_cases he : ix = t + 1
            · simp [he, yw, w]
            · exact le_of_lt (hverts_lt (by omega) hix_lt (by omega))
          dsimp [y1] at h2; linarith
      have hno2 : ∀ x : Fin n, dot2 d (v x) ∉ Set.Icc y2 y_hi := by
        intro x ⟨h1, h2⟩
        obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hverts_mem x)
        rw [hverts_len] at hix_lt
        by_cases hle : ix ≤ t + 1
        · have hxle : dot2 d (v x) ≤ yw := by
            rw [← hix_eq]
            by_cases he : ix = t + 1
            · simp [he, yw, w]
            · exact le_of_lt (hverts_lt hix_lt (by omega) (by omega))
          dsimp [y2] at h1; linarith
        · have hxge : dot2 d (v (verts[t + 2]'(by omega))) ≤ dot2 d (v x) := by
            rw [← hix_eq]
            by_cases he : ix = t + 2
            · simp [he]
            · exact le_of_lt (hverts_lt ht hix_lt (by omega))
          linarith [(hmid_between (t + 1) ht).2]
      have hL1_eq : sortedEdges v d y_lo = sortedEdges v d y1 :=
        sortedEdges_eq_on_interval hd hS hy_lo_le hno1
      have hL2_eq : sortedEdges v d y2 = sortedEdges v d y_hi :=
        sortedEdges_eq_on_interval hd hS hy2_le hno2
      rw [hL1_eq] at hprev
      rw [← hL2_eq]
      -- Now compare `sortedEdges v d y1` and `sortedEdges v d y2`!
      have hsubV : V t ⊆ V (t + 1) := by
        intro x hx
        rw [hmem_V_iff (by omega)] at hx
        rw [hmem_V_iff (by omega)]
        exact le_trans hx (le_of_lt (hverts_lt (by omega) (by omega) (Nat.lt_succ_self t)))
      have hw_mem : w ∈ V (t + 1) := (hmem_V_iff (by omega) w).mpr le_rfl
      have hw_not_prev : w ∉ V t := by
        intro hmem
        have hle := (hmem_V_iff (by omega) w).mp hmem
        have hlt := hverts_lt (by omega) (by omega) (Nat.lt_succ_self t)
        linarith
      -- For every non-incident edge `k ∉ {w - 1, w}`, `straddles y1 k ↔ straddles yw k ↔ straddles y2 k`!
      have hnoninc : ∀ k : Fin n, k ≠ w - 1 → k ≠ w →
          (straddles v d y1 k ↔ straddles v d yw k) ∧
          (straddles v d y2 k ↔ straddles v d yw k) := by
        intro k hk1 hk2
        have hne1 : k ≠ w := hk2
        have hne2 : k + 1 ≠ w := fun h => hk1 (eq_sub_of_add_eq h)
        have hnot1 : dot2 d (v k) ∉ Set.Icc y1 y2 := by
          intro ⟨ha, hb⟩
          have : dot2 d (v k) = yw := by
            by_contra hneq
            obtain ⟨ik, hik_lt, hik_eq⟩ := List.mem_iff_getElem.mp (hverts_mem k)
            rw [hverts_len] at hik_lt
            by_cases hlt : ik ≤ t
            · have : dot2 d (v k) ≤ dot2 d (v (verts[t]'(by omega))) := by
                rw [← hik_eq]
                by_cases he : ik = t
                · simp [he]
                · exact le_of_lt (hverts_lt hik_lt (by omega) (by omega))
              linarith [(hmid_between t (by omega)).1]
            · by_cases he : ik = t + 1
              · apply hne1; rw [← hik_eq]; simp [w, he]
              · have : dot2 d (v (verts[t + 2]'(by omega))) ≤ dot2 d (v k) := by
                  rw [← hik_eq]
                  by_cases he2 : ik = t + 2
                  · simp [he2]
                  · exact le_of_lt (hverts_lt ht hik_lt (by omega))
                linarith [(hmid_between (t + 1) ht).2]
          exact hdist k w hne1 this
        have hnot2 : dot2 d (v (k + 1)) ∉ Set.Icc y1 y2 := by
          intro ⟨ha, hb⟩
          have : dot2 d (v (k + 1)) = yw := by
            by_contra hneq
            obtain ⟨ik, hik_lt, hik_eq⟩ := List.mem_iff_getElem.mp (hverts_mem (k + 1))
            rw [hverts_len] at hik_lt
            by_cases hlt : ik ≤ t
            · have : dot2 d (v (k + 1)) ≤ dot2 d (v (verts[t]'(by omega))) := by
                rw [← hik_eq]
                by_cases he : ik = t
                · simp [he]
                · exact le_of_lt (hverts_lt hik_lt (by omega) (by omega))
              linarith [(hmid_between t (by omega)).1]
            · by_cases he : ik = t + 1
              · apply hne2; rw [← hik_eq]; simp [w, he]
              · have : dot2 d (v (verts[t + 2]'(by omega))) ≤ dot2 d (v (k + 1)) := by
                  rw [← hik_eq]
                  by_cases he2 : ik = t + 2
                  · simp [he2]
                  · exact le_of_lt (hverts_lt ht hik_lt (by omega))
                linarith [(hmid_between (t + 1) ht).2]
          exact hdist (k + 1) w hne2 this
        have hy1w : y1 ≤ yw := by dsimp [y1]; linarith
        have hyw2 : yw ≤ y2 := by dsimp [y2]; linarith
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot1 hnot2
        unfold straddles
        constructor <;> constructor <;> rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
        · exact Or.inl ⟨by rcases hnot1 with h | h <;> linarith, by rcases hnot2 with h | h <;> linarith⟩
        · exact Or.inr ⟨by rcases hnot2 with h | h <;> linarith, by rcases hnot1 with h | h <;> linarith⟩
        · exact Or.inl ⟨by rcases hnot1 with h | h <;> linarith, by rcases hnot2 with h | h <;> linarith⟩
        · exact Or.inr ⟨by rcases hnot2 with h | h <;> linarith, by rcases hnot1 with h | h <;> linarith⟩
        · exact Or.inl ⟨by rcases hnot1 with h | h <;> linarith, by rcases hnot2 with h | h <;> linarith⟩
        · exact Or.inr ⟨by rcases hnot2 with h | h <;> linarith, by rcases hnot1 with h | h <;> linarith⟩
        · exact Or.inl ⟨by rcases hnot1 with h | h <;> linarith, by rcases hnot2 with h | h <;> linarith⟩
        · exact Or.inr ⟨by rcases hnot2 with h | h <;> linarith, by rcases hnot1 with h | h <;> linarith⟩
      -- Split `sortedEdges v d yw` into prefix `P` (to the right of `w`) and suffix `Q` (to the left of `w`)!
      let Lw := sortedEdges v d yw
      let P := Lw.filter (fun k => dot2 (rotR d) (v w) < edgeX v d yw k)
      let Q := Lw.filter (fun k => ¬ (dot2 (rotR d) (v w) < edgeX v d yw k))
      have hLw_eq : Lw = P ++ Q := by
        have hsplit : ∀ L : List (Fin n), L.Pairwise (fun j k => edgeX v d yw k < edgeX v d yw j) →
            L = L.filter (fun k => decide (dot2 (rotR d) (v w) < edgeX v d yw k)) ++
                L.filter (fun k => decide (¬ dot2 (rotR d) (v w) < edgeX v d yw k)) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hpw
            rw [List.pairwise_cons] at hpw
            by_cases hx : dot2 (rotR d) (v w) < edgeX v d yw x
            · rw [List.filter_cons, List.filter_cons, if_pos (by simp [hx]), if_neg (by simp [hx]),
                List.cons_append]
              congr 1
              exact ih hpw.2
            · have hxs : ∀ z ∈ xs, ¬ (dot2 (rotR d) (v w) < edgeX v d yw z) := by
                intro z hz hgt
                exact hx (lt_trans hgt (hpw.1 z hz))
              have hf1 : xs.filter (fun k => decide (dot2 (rotR d) (v w) < edgeX v d yw k)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro z hz
                simp [hxs z hz]
              have hf2 : xs.filter (fun k => decide (¬ dot2 (rotR d) (v w) < edgeX v d yw k)) = xs := by
                rw [List.filter_eq_self]
                intro z hz
                simp [hxs z hz]
              rw [List.filter_cons, List.filter_cons, if_neg (by simp [hx]), if_pos (by simp [hx]),
                hf1, hf2, List.nil_append]
        exact hsplit Lw (sortedEdges_strict_sorted hd hS (y := yw))
      -- Order among elements of `Lw` is identical at `y1`, `yw`, and `y2`!
      have hord_same : ∀ y ∈ Set.Icc y1 y2,
          Lw.Pairwise (fun j k => edgeX v d y k < edgeX v d y j) := by
        intro y ⟨hy1, hy2⟩
        have hpw := sortedEdges_strict_sorted hd hS (y := yw)
        refine hpw.imp_of_mem fun {j k} hj hk hlt => ?_
        have hstrj : straddles v d yw j := mem_sortedEdges.mp hj
        have hstrk : straddles v d yw k := mem_sortedEdges.mp hk
        have hne : j ≠ k := fun h => by subst h; linarith
        have hstr_Icc : ∀ m, straddles v d yw m → ∀ z ∈ Set.Icc y1 y2, straddles v d z m := by
          intro m hm z ⟨hz1, hz2⟩
          exact (hsep m hm z (abs_le.mpr ⟨by dsimp [y1] at hz1; linarith [min_le_left δ (min ((yw - y_lo) / 2) ((y_hi - yw) / 2))],
            by dsimp [y2] at hz2; linarith [min_le_left δ (min ((yw - y_lo) / 2) ((y_hi - yw) / 2))]⟩)).1
        by_cases hyw_le : y ≤ yw
        · by_contra hge; push Not at hge
          have hlt_y : edgeX v d y j < edgeX v d y k :=
            lt_of_le_of_ne hge (edgeX_ne_of_simple hd hS hne (hstr_Icc j hstrj y ⟨hy1, hy2⟩) (hstr_Icc k hstrk y ⟨hy1, hy2⟩))
          have := edgeX_order_const_on_interval hd hS hne hyw_le
            (fun z hz => hstr_Icc j hstrj z ⟨le_trans hy1 hz.1, le_trans hz.2 (by dsimp [y2]; linarith)⟩)
            (fun z hz => hstr_Icc k hstrk z ⟨le_trans hy1 hz.1, le_trans hz.2 (by dsimp [y2]; linarith)⟩)
            hlt_y
          linarith
        · have hyw_le' : yw ≤ y := le_of_not_ge hyw_le
          exact edgeX_order_const_on_interval hd hS hne.symm hyw_le'
            (fun z hz => hstr_Icc k hstrk z ⟨le_trans (by dsimp [y1]; linarith) hz.1, le_trans hz.2 hy2⟩)
            (fun z hz => hstr_Icc j hstrj z ⟨le_trans (by dsimp [y1]; linarith) hz.1, le_trans hz.2 hy2⟩)
            hlt
      -- Now split into the 4 sign cases for `dot2 d (v (w - 1))` and `dot2 d (v (w + 1))` vs `yw`!
      have hn3 := hS.1
      have hw_ne_pred : w - 1 ≠ w := fin_sub_one_ne (by omega : 2 ≤ n) w
      have hw_ne_succ : w + 1 ≠ w := (fin_ne_add_one (by omega : 2 ≤ n) w).symm
      have hpred_ne : dot2 d (v (w - 1)) ≠ yw := hdist (w - 1) w hw_ne_pred
      have hsucc_ne : dot2 d (v (w + 1)) ≠ yw := hdist (w + 1) w hw_ne_succ
      have hw1 : w - 1 + 1 = w := sub_add_cancel w 1
      have hinc_not_yw : ∀ e ∈ ({w - 1, w} : Finset (Fin n)), ¬ straddles v d yw e := by
        intro e he hstr
        rcases (by simpa using he : e = w - 1 ∨ e = w) with rfl | rfl
        · rw [straddles, hw1] at hstr
          rcases hstr with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
        · rw [straddles] at hstr
          rcases hstr with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      -- Helper to prove `sortedEdges v d y = L` using `list_eq_of_strict_pairwise`
      have hlist_eq : ∀ (y : ℝ) (L : List (Fin n)),
          L.Pairwise (fun j k => edgeX v d y k < edgeX v d y j) →
          (∀ k, k ∈ L ↔ straddles v d y k) → sortedEdges v d y = L := fun y L hpwL hmemL =>
        list_eq_of_strict_pairwise (fun _ _ h => not_lt_of_gt h)
          (sortedEdges_strict_sorted hd hS) hpwL (fun k => by rw [mem_sortedEdges, hmemL])
      -- Now 4 cases on `(y(w-1) < yw or > yw) × (y(w+1) < yw or > yw)`!
      have hy_lo_lt_pred_or : ∀ x : Fin n, dot2 d (v x) < yw → dot2 d (v x) < y1 := by
        intro x hx
        have hmem : x ∈ V t := by
          obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hverts_mem x)
          rw [hverts_len] at hix_lt
          have hix_le : ix ≤ t := by
            by_contra hgt; push Not at hgt
            by_cases he : ix = t + 1
            · rw [← hix_eq] at hx; simp [he, yw, w] at hx
            · have := hverts_lt (i := t + 1) (by omega) hix_lt (by omega)
              rw [hix_eq] at this; linarith
          exact (hmem_V_iff (by omega) x).mpr (by
            rw [← hix_eq]
            by_cases he : ix = t
            · simp [he]
            · exact le_of_lt (hverts_lt hix_lt (by omega) (by omega)))
        have hle := (hmem_V_iff (by omega) x).mp hmem
        have := (hmid_between t (by omega)).1
        linarith
      have hy_hi_gt_or : ∀ x : Fin n, yw < dot2 d (v x) → y2 < dot2 d (v x) := by
        intro x hx
        obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hverts_mem x)
        rw [hverts_len] at hix_lt
        have hix_ge : t + 2 ≤ ix := by
          by_contra hlt; push Not at hlt
          by_cases he : ix = t + 1
          · rw [← hix_eq] at hx; simp [he, yw, w] at hx
          · have := hverts_lt (j := t + 1) hix_lt (by omega) (by omega)
            rw [hix_eq] at this; linarith
        have hge : dot2 d (v (verts[t + 2]'(by omega))) ≤ dot2 d (v x) := by
          rw [← hix_eq]
          by_cases he : ix = t + 2
          · simp [he]
          · exact le_of_lt (hverts_lt ht hix_lt (by omega))
        linarith [(hmid_between (t + 1) ht).2]
      rcases lt_or_gt_of_ne hpred_ne with hpred_lt | hpred_gt <;>
        rcases lt_or_gt_of_ne hsucc_ne with hsucc_lt | hsucc_gt
      · -- CASE 1: Local maximum at `w`! Contradicts `t + 1 < n`!
        exfalso
        have hevenP : Even P.length := by
          have hE := even_right_crossings_at_extremum hS hC hd hdist w (Or.inr ⟨hpred_lt, hsucc_lt⟩)
          have hPcard : P.length = (Finset.univ.filter (fun k : Fin n =>
              straddles v d yw k ∧ dot2 (rotR d) (v w) < edgeX v d yw k)).card := by
            have hnd : P.Nodup := (sortedEdges_nodup v d yw).filter _
            rw [← List.toFinset_card_of_nodup hnd]
            congr 1; ext k; simp [P, Lw, mem_sortedEdges]
          rw [hPcard]; exact hE
        -- At `y1`, both `w - 1` and `w` straddle `y1` and sit strictly between `P` and `Q`!
        have hstr1 : straddles v d y1 (w - 1) := by
          rw [straddles, hw1]; exact Or.inl ⟨hy_lo_lt_pred_or (w - 1) hpred_lt, by dsimp [y1]; linarith⟩
        have hstr2 : straddles v d y1 w := by
          rw [straddles]; exact Or.inr ⟨hy_lo_lt_pred_or (w + 1) hsucc_lt, by dsimp [y1]; linarith⟩
        have hne12 : edgeX v d y1 (w - 1) ≠ edgeX v d y1 w :=
          edgeX_ne_of_simple hd hS hw_ne_pred hstr1 hstr2
        let eA := if edgeX v d y1 w < edgeX v d y1 (w - 1) then w - 1 else w
        let eB := if edgeX v d y1 w < edgeX v d y1 (w - 1) then w else w - 1
        have heAB_lt : edgeX v d y1 eB < edgeX v d y1 eA := by
          dsimp [eA, eB]; split_ifs with h
          · exact h
          · exact lt_of_le_of_ne (not_lt.mp h) hne12
        have hL1 : sortedEdges v d y1 = P ++ [eA, eB] ++ Q := by
          rw [List.append_assoc]
          apply hlist_eq y1 (P ++ eA :: eB :: Q)
          · have hpwPQ : (P ++ Q).Pairwise (fun j k => edgeX v d y1 k < edgeX v d y1 j) := by
              rw [← hLw_eq]; exact hord_same y1 ⟨le_rfl, by dsimp [y1, y2]; linarith⟩
            rw [List.pairwise_append] at hpwPQ ⊢
            refine ⟨hpwPQ.1, ?_, fun a ha b hb => ?_⟩
            · rw [List.pairwise_cons, List.pairwise_cons]
              refine ⟨fun b hb => ?_, fun b hb => ?_, hpwPQ.2.1⟩
              · rcases List.mem_cons.mp hb with rfl | hbQ
                · exact heAB_lt
                · have hbk : straddles v d yw b := mem_sortedEdges.mp (List.mem_of_mem_filter hbQ)
                  have hnotgt : ¬ dot2 (rotR d) (v w) < edgeX v d yw b := by
                    simpa using (List.mem_filter.mp hbQ).2
                  have hsep_b := (hsep b hbk y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).2.2
                  have heA_mem : eA ∈ ({w - 1, w} : Finset (Fin n)) := by dsimp [eA]; split_ifs <;> simp
                  have heA_str : straddles v d y1 eA := by dsimp [eA]; split_ifs <;> assumption
                  have hnotlt := mt (hsep_b eA heA_mem heA_str).mpr hnotgt
                  exact lt_of_le_of_ne (not_lt.mp hnotlt)
                    (edgeX_ne_of_simple hd hS (fun h => hinc_not_yw eA heA_mem (h ▸ hbk))
                      (hsep b hbk y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).1 heA_str)
              · have hbk : straddles v d yw b := mem_sortedEdges.mp (List.mem_of_mem_filter hb)
                have hnotgt : ¬ dot2 (rotR d) (v w) < edgeX v d yw b := by
                  simpa using (List.mem_filter.mp hb).2
                have hsep_b := (hsep b hbk y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).2.2
                have heB_mem : eB ∈ ({w - 1, w} : Finset (Fin n)) := by dsimp [eB]; split_ifs <;> simp
                have heB_str : straddles v d y1 eB := by dsimp [eB]; split_ifs <;> assumption
                have hnotlt := mt (hsep_b eB heB_mem heB_str).mpr hnotgt
                exact lt_of_le_of_ne (not_lt.mp hnotlt)
                  (edgeX_ne_of_simple hd hS (fun h => hinc_not_yw eB heB_mem (h ▸ hbk))
                    (hsep b hbk y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).1 heB_str)
            · rcases List.mem_cons.mp hb with rfl | hb2
              · have hak : straddles v d yw a := mem_sortedEdges.mp (List.mem_of_mem_filter ha)
                have hgt : dot2 (rotR d) (v w) < edgeX v d yw a := by simpa using (List.mem_filter.mp ha).2
                have heA_mem : eA ∈ ({w - 1, w} : Finset (Fin n)) := by dsimp [eA]; split_ifs <;> simp
                have heA_str : straddles v d y1 eA := by dsimp [eA]; split_ifs <;> assumption
                exact ((hsep a hak y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).2.2 eA heA_mem heA_str).mp hgt
              · rcases List.mem_cons.mp hb2 with rfl | hbQ
                · have hak : straddles v d yw a := mem_sortedEdges.mp (List.mem_of_mem_filter ha)
                  have hgt : dot2 (rotR d) (v w) < edgeX v d yw a := by simpa using (List.mem_filter.mp ha).2
                  have heB_mem : eB ∈ ({w - 1, w} : Finset (Fin n)) := by dsimp [eB]; split_ifs <;> simp
                  have heB_str : straddles v d y1 eB := by dsimp [eB]; split_ifs <;> assumption
                  exact ((hsep a hak y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).2.2 eB heB_mem heB_str).mp hgt
                · exact hpwPQ.2.2 a ha b hbQ
          · intro k
            by_cases hk1 : k = w - 1
            · subst hk1; simp only [List.mem_append, List.mem_cons, hstr1, iff_true]
              right; dsimp [eA, eB]; split_ifs <;> simp
            · by_cases hk2 : k = w
              · subst hk2; simp only [List.mem_append, List.mem_cons, hstr2, iff_true]
                right; dsimp [eA, eB]; split_ifs <;> simp
              · have heA_ne : k ≠ eA := by dsimp [eA]; split_ifs <;> assumption
                have heB_ne : k ≠ eB := by dsimp [eB]; split_ifs <;> assumption
                rw [List.mem_append, List.mem_cons, List.mem_cons, or_iff_right heA_ne,
                  or_iff_right heB_ne, ← List.mem_append, ← hLw_eq, mem_sortedEdges]
                exact (hnoninc k hk1 hk2).1.symm
        rw [hL1] at hprev
        have hpair := (pairwiseMatched_extract_pair hevenP hprev).1
        have hlow1 : lowerEnd v d (w - 1) = w - 1 := by
          unfold lowerEnd; rw [hw1, if_pos hpred_lt]
        have hlow2 : lowerEnd v d w = w + 1 := by
          unfold lowerEnd; rw [if_neg (not_lt.mpr (le_of_lt hsucc_lt))]
        have harc : SameArc (V t) (w - 1) (w + 1) := by
          dsimp [eA, eB] at hpair
          split_ifs at hpair
          · rwa [hlow1, hlow2] at hpair
          · rw [hlow2, hlow1] at hpair; exact sameArc_symm hpair
        have hfull := sameArc_pred_succ_forces_full hn3 hw_not_prev harc
        have hsub : Finset.univ.erase w ⊆ V t := fun x hx => hfull x (Finset.mem_erase.mp hx).1
        have hcard_ge := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin,
          hV_card t (by omega)] at hcard_ge
        omega
      · -- CASE 2: Monotone increasing (`y(w-1) < yw < y(w+1)`): `w - 1` replaced by `w`!
        have hstr1 : straddles v d y1 (w - 1) := by
          rw [straddles, hw1]; exact Or.inl ⟨hy_lo_lt_pred_or (w - 1) hpred_lt, by dsimp [y1]; linarith⟩
        have hstr2 : straddles v d y2 w := by
          rw [straddles]; exact Or.inl ⟨by dsimp [y2]; linarith, hy_hi_gt_or (w + 1) hsucc_gt⟩
        have hnot1 : ¬ straddles v d y1 w := by
          rw [straddles]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> (dsimp [y1] at *; linarith)
        have hnot2 : ¬ straddles v d y2 (w - 1) := by
          rw [straddles, hw1]; rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> (dsimp [y2] at *; linarith)
        have hL1 : sortedEdges v d y1 = P ++ (w - 1) :: Q := by
          apply hlist_eq y1 (P ++ (w - 1) :: Q)
          · have hpwPQ : (P ++ Q).Pairwise (fun j k => edgeX v d y1 k < edgeX v d y1 j) := by
              rw [← hLw_eq]; exact hord_same y1 ⟨le_rfl, by dsimp [y1, y2]; linarith⟩
            rw [List.pairwise_append] at hpwPQ ⊢
            refine ⟨hpwPQ.1, List.pairwise_cons.mpr ⟨fun b hbQ => ?_, hpwPQ.2.1⟩, fun a ha b hb => ?_⟩
            · have hbk : straddles v d yw b := mem_sortedEdges.mp (List.mem_of_mem_filter hbQ)
              have hnotgt : ¬ dot2 (rotR d) (v w) < edgeX v d yw b := by simpa using (List.mem_filter.mp hbQ).2
              have hsep_b := (hsep b hbk y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).2.2
              have hnotlt := mt (hsep_b (w - 1) (by simp) hstr1).mpr hnotgt
              exact lt_of_le_of_ne (not_lt.mp hnotlt)
                (edgeX_ne_of_simple hd hS (fun h => hinc_not_yw (w - 1) (by simp) (h ▸ hbk))
                  (hsep b hbk y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).1 hstr1)
            · rcases List.mem_cons.mp hb with rfl | hbQ
              · have hak : straddles v d yw a := mem_sortedEdges.mp (List.mem_of_mem_filter ha)
                have hgt : dot2 (rotR d) (v w) < edgeX v d yw a := by simpa using (List.mem_filter.mp ha).2
                exact ((hsep a hak y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).2.2 (w - 1) (by simp) hstr1).mp hgt
              · exact hpwPQ.2.2 a ha b hbQ
          · intro k
            by_cases hk1 : k = w - 1
            · subst hk1; simp [hstr1]
            · by_cases hk2 : k = w
              · subst hk2; simp [hnot1, hw_ne_pred.symm, show w ∉ P from fun hm => hinc_not_yw w (by simp) (mem_sortedEdges.mp (List.mem_of_mem_filter hm)),
                  show w ∉ Q from fun hm => hinc_not_yw w (by simp) (mem_sortedEdges.mp (List.mem_of_mem_filter hm))]
              · rw [List.mem_append, List.mem_cons, or_iff_right hk1, ← List.mem_append, ← hLw_eq, mem_sortedEdges]
                exact (hnoninc k hk1 hk2).1.symm
        have hL2 : sortedEdges v d y2 = P ++ w :: Q := by
          apply hlist_eq y2 (P ++ w :: Q)
          · have hpwPQ : (P ++ Q).Pairwise (fun j k => edgeX v d y2 k < edgeX v d y2 j) := by
              rw [← hLw_eq]; exact hord_same y2 ⟨by dsimp [y1, y2]; linarith, le_rfl⟩
            rw [List.pairwise_append] at hpwPQ ⊢
            refine ⟨hpwPQ.1, List.pairwise_cons.mpr ⟨fun b hbQ => ?_, hpwPQ.2.1⟩, fun a ha b hb => ?_⟩
            · have hbk : straddles v d yw b := mem_sortedEdges.mp (List.mem_of_mem_filter hbQ)
              have hnotgt : ¬ dot2 (rotR d) (v w) < edgeX v d yw b := by simpa using (List.mem_filter.mp hbQ).2
              have hsep_b := (hsep b hbk y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).2.2
              have hnotlt := mt (hsep_b w (by simp) hstr2).mpr hnotgt
              exact lt_of_le_of_ne (not_lt.mp hnotlt)
                (edgeX_ne_of_simple hd hS (fun h => hinc_not_yw w (by simp) (h ▸ hbk))
                  (hsep b hbk y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).1 hstr2)
            · rcases List.mem_cons.mp hb with rfl | hbQ
              · have hak : straddles v d yw a := mem_sortedEdges.mp (List.mem_of_mem_filter ha)
                have hgt : dot2 (rotR d) (v w) < edgeX v d yw a := by simpa using (List.mem_filter.mp ha).2
                exact ((hsep a hak y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).2.2 w (by simp) hstr2).mp hgt
              · exact hpwPQ.2.2 a ha b hbQ
          · intro k
            by_cases hk2 : k = w
            · subst hk2; simp [hstr2]
            · by_cases hk1 : k = w - 1
              · subst hk1; simp [hnot2, hw_ne_pred, show w - 1 ∉ P from fun hm => hinc_not_yw (w - 1) (by simp) (mem_sortedEdges.mp (List.mem_of_mem_filter hm)),
                  show w - 1 ∉ Q from fun hm => hinc_not_yw (w - 1) (by simp) (mem_sortedEdges.mp (List.mem_of_mem_filter hm))]
              · rw [List.mem_append, List.mem_cons, or_iff_right hk2, ← List.mem_append, ← hLw_eq, mem_sortedEdges]
                exact (hnoninc k hk1 hk2).2.symm
        rw [hL1] at hprev
        rw [hL2]
        refine ⟨?_, fun hmaxw => by linarith [hmaxw.2, hsucc_gt]⟩
        have hprev' := pairwiseMatched_mono (fun _ _ h => sameArc_mono hsubV h) hprev
        have hlow1 : lowerEnd v d (w - 1) = w - 1 := by unfold lowerEnd; rw [hw1, if_pos hpred_lt]
        have hlow2 : lowerEnd v d w = w := by unfold lowerEnd; rw [if_pos hsucc_gt]
        refine pairwiseMatched_replace_one (fun x hx => ?_) (fun x hx => ?_) hprev'
        · rw [hlow1] at hx; rw [hlow2]
          simpa [hw1] using sameArc_step_right hx (by simpa [hw1] using hw_mem)
        · rw [hlow1] at hx; rw [hlow2]
          exact sameArc_symm (by simpa [hw1] using sameArc_step_right (sameArc_symm hx) (by simpa [hw1] using hw_mem))
      · -- CASE 3: Monotone decreasing (`y(w+1) < yw < y(w-1)`): `w` replaced by `w - 1`!
        have hstr1 : straddles v d y1 w := by
          rw [straddles]; exact Or.inr ⟨hy_lo_lt_pred_or (w + 1) hsucc_lt, by dsimp [y1]; linarith⟩
        have hstr2 : straddles v d y2 (w - 1) := by
          rw [straddles, hw1]; exact Or.inr ⟨by dsimp [y2]; linarith, hy_hi_gt_or (w - 1) hpred_gt⟩
        have hnot1 : ¬ straddles v d y1 (w - 1) := by
          rw [straddles, hw1]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> (dsimp [y1] at *; linarith)
        have hnot2 : ¬ straddles v d y2 w := by
          rw [straddles]; rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> (dsimp [y2] at *; linarith)
        have hL1 : sortedEdges v d y1 = P ++ w :: Q := by
          apply hlist_eq y1 (P ++ w :: Q)
          · have hpwPQ : (P ++ Q).Pairwise (fun j k => edgeX v d y1 k < edgeX v d y1 j) := by
              rw [← hLw_eq]; exact hord_same y1 ⟨le_rfl, by dsimp [y1, y2]; linarith⟩
            rw [List.pairwise_append] at hpwPQ ⊢
            refine ⟨hpwPQ.1, List.pairwise_cons.mpr ⟨fun b hbQ => ?_, hpwPQ.2.1⟩, fun a ha b hb => ?_⟩
            · have hbk : straddles v d yw b := mem_sortedEdges.mp (List.mem_of_mem_filter hbQ)
              have hnotgt : ¬ dot2 (rotR d) (v w) < edgeX v d yw b := by simpa using (List.mem_filter.mp hbQ).2
              have hsep_b := (hsep b hbk y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).2.2
              have hnotlt := mt (hsep_b w (by simp) hstr1).mpr hnotgt
              exact lt_of_le_of_ne (not_lt.mp hnotlt)
                (edgeX_ne_of_simple hd hS (fun h => hinc_not_yw w (by simp) (h ▸ hbk))
                  (hsep b hbk y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).1 hstr1)
            · rcases List.mem_cons.mp hb with rfl | hbQ
              · have hak : straddles v d yw a := mem_sortedEdges.mp (List.mem_of_mem_filter ha)
                have hgt : dot2 (rotR d) (v w) < edgeX v d yw a := by simpa using (List.mem_filter.mp ha).2
                exact ((hsep a hak y1 (by rw [show y1 - yw = -ε by dsimp [y1]; ring, abs_neg, abs_of_pos hεpos]; exact min_le_left _ _)).2.2 w (by simp) hstr1).mp hgt
              · exact hpwPQ.2.2 a ha b hbQ
          · intro k
            by_cases hk2 : k = w
            · subst hk2; simp [hstr1]
            · by_cases hk1 : k = w - 1
              · subst hk1; simp [hnot1, hw_ne_pred, show w - 1 ∉ P from fun hm => hinc_not_yw (w - 1) (by simp) (mem_sortedEdges.mp (List.mem_of_mem_filter hm)),
                  show w - 1 ∉ Q from fun hm => hinc_not_yw (w - 1) (by simp) (mem_sortedEdges.mp (List.mem_of_mem_filter hm))]
              · rw [List.mem_append, List.mem_cons, or_iff_right hk2, ← List.mem_append, ← hLw_eq, mem_sortedEdges]
                exact (hnoninc k hk1 hk2).1.symm
        have hL2 : sortedEdges v d y2 = P ++ (w - 1) :: Q := by
          apply hlist_eq y2 (P ++ (w - 1) :: Q)
          · have hpwPQ : (P ++ Q).Pairwise (fun j k => edgeX v d y2 k < edgeX v d y2 j) := by
              rw [← hLw_eq]; exact hord_same y2 ⟨by dsimp [y1, y2]; linarith, le_rfl⟩
            rw [List.pairwise_append] at hpwPQ ⊢
            refine ⟨hpwPQ.1, List.pairwise_cons.mpr ⟨fun b hbQ => ?_, hpwPQ.2.1⟩, fun a ha b hb => ?_⟩
            · have hbk : straddles v d yw b := mem_sortedEdges.mp (List.mem_of_mem_filter hbQ)
              have hnotgt : ¬ dot2 (rotR d) (v w) < edgeX v d yw b := by simpa using (List.mem_filter.mp hbQ).2
              have hsep_b := (hsep b hbk y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).2.2
              have hnotlt := mt (hsep_b (w - 1) (by simp) hstr2).mpr hnotgt
              exact lt_of_le_of_ne (not_lt.mp hnotlt)
                (edgeX_ne_of_simple hd hS (fun h => hinc_not_yw (w - 1) (by simp) (h ▸ hbk))
                  (hsep b hbk y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).1 hstr2)
            · rcases List.mem_cons.mp hb with rfl | hbQ
              · have hak : straddles v d yw a := mem_sortedEdges.mp (List.mem_of_mem_filter ha)
                have hgt : dot2 (rotR d) (v w) < edgeX v d yw a := by simpa using (List.mem_filter.mp ha).2
                exact ((hsep a hak y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).2.2 (w - 1) (by simp) hstr2).mp hgt
              · exact hpwPQ.2.2 a ha b hbQ
          · intro k
            by_cases hk1 : k = w - 1
            · subst hk1; simp [hstr2]
            · by_cases hk2 : k = w
              · subst hk2; simp [hnot2, hw_ne_pred.symm, show w ∉ P from fun hm => hinc_not_yw w (by simp) (mem_sortedEdges.mp (List.mem_of_mem_filter hm)),
                  show w ∉ Q from fun hm => hinc_not_yw w (by simp) (mem_sortedEdges.mp (List.mem_of_mem_filter hm))]
              · rw [List.mem_append, List.mem_cons, or_iff_right hk1, ← List.mem_append, ← hLw_eq, mem_sortedEdges]
                exact (hnoninc k hk1 hk2).2.symm
        rw [hL1] at hprev
        rw [hL2]
        refine ⟨?_, fun hmaxw => by linarith [hmaxw.1, hpred_gt]⟩
        have hprev' := pairwiseMatched_mono (fun _ _ h => sameArc_mono hsubV h) hprev
        have hlow1 : lowerEnd v d w = w + 1 := by unfold lowerEnd; rw [if_neg (not_lt.mpr (le_of_lt hsucc_lt))]
        have hlow2 : lowerEnd v d (w - 1) = w := by unfold lowerEnd; rw [hw1, if_neg (not_lt.mpr (le_of_lt hpred_gt))]
        have hw1' : (w + 1) - 1 = w := add_sub_cancel_right w 1
        refine pairwiseMatched_replace_one (fun x hx => ?_) (fun x hx => ?_) hprev'
        · rw [hlow1] at hx; rw [hlow2]
          simpa [hw1'] using sameArc_step_left hx (by simpa [hw1'] using hw_mem)
        · rw [hlow1] at hx; rw [hlow2]
          exact sameArc_symm (by simpa [hw1'] using sameArc_step_left (sameArc_symm hx) (by simpa [hw1'] using hw_mem))
      · -- CASE 4: Local minimum at `w`! Inserts `[eA, eB]` at even prefix `P`!
        have hevenP : Even P.length := by
          have hE := even_right_crossings_at_extremum hS hC hd hdist w (Or.inl ⟨hpred_gt, hsucc_gt⟩)
          have hPcard : P.length = (Finset.univ.filter (fun k : Fin n =>
              straddles v d yw k ∧ dot2 (rotR d) (v w) < edgeX v d yw k)).card := by
            have hnd : P.Nodup := (sortedEdges_nodup v d yw).filter _
            rw [← List.toFinset_card_of_nodup hnd]
            congr 1; ext k; simp [P, Lw, mem_sortedEdges]
          rw [hPcard]; exact hE
        have hstr1 : straddles v d y2 (w - 1) := by
          rw [straddles, hw1]; exact Or.inr ⟨by dsimp [y2]; linarith, hy_hi_gt_or (w - 1) hpred_gt⟩
        have hstr2 : straddles v d y2 w := by
          rw [straddles]; exact Or.inl ⟨by dsimp [y2]; linarith, hy_hi_gt_or (w + 1) hsucc_gt⟩
        have hnot1 : ¬ straddles v d y1 (w - 1) := by
          rw [straddles, hw1]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> (dsimp [y1] at *; linarith)
        have hnot2 : ¬ straddles v d y1 w := by
          rw [straddles]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> (dsimp [y1] at *; linarith)
        have hne12 : edgeX v d y2 (w - 1) ≠ edgeX v d y2 w :=
          edgeX_ne_of_simple hd hS hw_ne_pred hstr1 hstr2
        let eA := if edgeX v d y2 w < edgeX v d y2 (w - 1) then w - 1 else w
        let eB := if edgeX v d y2 w < edgeX v d y2 (w - 1) then w else w - 1
        have heAB_lt : edgeX v d y2 eB < edgeX v d y2 eA := by
          dsimp [eA, eB]; split_ifs with h
          · exact h
          · exact lt_of_le_of_ne (not_lt.mp h) hne12
        have hL1 : sortedEdges v d y1 = P ++ Q := by
          apply hlist_eq y1 (P ++ Q)
          · rw [← hLw_eq]; exact hord_same y1 ⟨le_rfl, by dsimp [y1, y2]; linarith⟩
          · intro k
            by_cases hk1 : k = w - 1
            · subst hk1; rw [← hLw_eq, mem_sortedEdges]; simp [hnot1, hinc_not_yw (w - 1) (by simp)]
            · by_cases hk2 : k = w
              · subst hk2; rw [← hLw_eq, mem_sortedEdges]; simp [hnot2, hinc_not_yw w (by simp)]
              · rw [← hLw_eq, mem_sortedEdges]; exact (hnoninc k hk1 hk2).1.symm
        have hL2 : sortedEdges v d y2 = P ++ [eA, eB] ++ Q := by
          rw [List.append_assoc]
          apply hlist_eq y2 (P ++ eA :: eB :: Q)
          · have hpwPQ : (P ++ Q).Pairwise (fun j k => edgeX v d y2 k < edgeX v d y2 j) := by
              rw [← hLw_eq]; exact hord_same y2 ⟨by dsimp [y1, y2]; linarith, le_rfl⟩
            rw [List.pairwise_append] at hpwPQ ⊢
            refine ⟨hpwPQ.1, ?_, fun a ha b hb => ?_⟩
            · rw [List.pairwise_cons, List.pairwise_cons]
              refine ⟨fun b hb => ?_, fun b hb => ?_, hpwPQ.2.1⟩
              · rcases List.mem_cons.mp hb with rfl | hbQ
                · exact heAB_lt
                · have hbk : straddles v d yw b := mem_sortedEdges.mp (List.mem_of_mem_filter hbQ)
                  have hnotgt : ¬ dot2 (rotR d) (v w) < edgeX v d yw b := by simpa using (List.mem_filter.mp hbQ).2
                  have hsep_b := (hsep b hbk y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).2.2
                  have heA_mem : eA ∈ ({w - 1, w} : Finset (Fin n)) := by dsimp [eA]; split_ifs <;> simp
                  have heA_str : straddles v d y2 eA := by dsimp [eA]; split_ifs <;> assumption
                  have hnotlt := mt (hsep_b eA heA_mem heA_str).mpr hnotgt
                  exact lt_of_le_of_ne (not_lt.mp hnotlt)
                    (edgeX_ne_of_simple hd hS (fun h => hinc_not_yw eA heA_mem (h ▸ hbk))
                      (hsep b hbk y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).1 heA_str)
              · have hbk : straddles v d yw b := mem_sortedEdges.mp (List.mem_of_mem_filter hb)
                have hnotgt : ¬ dot2 (rotR d) (v w) < edgeX v d yw b := by simpa using (List.mem_filter.mp hb).2
                have hsep_b := (hsep b hbk y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).2.2
                have heB_mem : eB ∈ ({w - 1, w} : Finset (Fin n)) := by dsimp [eB]; split_ifs <;> simp
                have heB_str : straddles v d y2 eB := by dsimp [eB]; split_ifs <;> assumption
                have hnotlt := mt (hsep_b eB heB_mem heB_str).mpr hnotgt
                exact lt_of_le_of_ne (not_lt.mp hnotlt)
                  (edgeX_ne_of_simple hd hS (fun h => hinc_not_yw eB heB_mem (h ▸ hbk))
                    (hsep b hbk y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).1 heB_str)
            · rcases List.mem_cons.mp hb with rfl | hb2
              · have hak : straddles v d yw a := mem_sortedEdges.mp (List.mem_of_mem_filter ha)
                have hgt : dot2 (rotR d) (v w) < edgeX v d yw a := by simpa using (List.mem_filter.mp ha).2
                have heA_mem : eA ∈ ({w - 1, w} : Finset (Fin n)) := by dsimp [eA]; split_ifs <;> simp
                have heA_str : straddles v d y2 eA := by dsimp [eA]; split_ifs <;> assumption
                exact ((hsep a hak y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).2.2 eA heA_mem heA_str).mp hgt
              · rcases List.mem_cons.mp hb2 with rfl | hbQ
                · have hak : straddles v d yw a := mem_sortedEdges.mp (List.mem_of_mem_filter ha)
                  have hgt : dot2 (rotR d) (v w) < edgeX v d yw a := by simpa using (List.mem_filter.mp ha).2
                  have heB_mem : eB ∈ ({w - 1, w} : Finset (Fin n)) := by dsimp [eB]; split_ifs <;> simp
                  have heB_str : straddles v d y2 eB := by dsimp [eB]; split_ifs <;> assumption
                  exact ((hsep a hak y2 (by rw [show y2 - yw = ε by dsimp [y2]; ring, abs_of_pos hεpos]; exact min_le_left _ _)).2.2 eB heB_mem heB_str).mp hgt
                · exact hpwPQ.2.2 a ha b hbQ
          · intro k
            by_cases hk1 : k = w - 1
            · subst hk1; simp only [List.mem_append, List.mem_cons, hstr1, iff_true]
              right; dsimp [eA, eB]; split_ifs <;> simp
            · by_cases hk2 : k = w
              · subst hk2; simp only [List.mem_append, List.mem_cons, hstr2, iff_true]
                right; dsimp [eA, eB]; split_ifs <;> simp
              · have heA_ne : k ≠ eA := by dsimp [eA]; split_ifs <;> assumption
                have heB_ne : k ≠ eB := by dsimp [eB]; split_ifs <;> assumption
                rw [List.mem_append, List.mem_cons, List.mem_cons, or_iff_right heA_ne,
                  or_iff_right heB_ne, ← List.mem_append, ← hLw_eq, mem_sortedEdges]
                exact (hnoninc k hk1 hk2).2.symm
        rw [hL1] at hprev
        rw [hL2]
        refine ⟨?_, fun hmaxw => by linarith [hmaxw.1, hpred_gt]⟩
        have hprev' := pairwiseMatched_mono (fun _ _ h => sameArc_mono hsubV h) hprev
        have hlow1 : lowerEnd v d (w - 1) = w := by unfold lowerEnd; rw [hw1, if_neg (not_lt.mpr (le_of_lt hpred_gt))]
        have hlow2 : lowerEnd v d w = w := by unfold lowerEnd; rw [if_pos hsucc_gt]
        have hlowAB : lowerEnd v d eA = w ∧ lowerEnd v d eB = w := by
          dsimp [eA, eB]; split_ifs <;> exact ⟨by assumption, by assumption⟩
        refine pairwiseMatched_insert_pair hevenP hprev' ?_
        rw [hlowAB.1, hlowAB.2]
        exact sameArc_refl hw_mem
  -- Now conclude! Suppose `a` is a local maximum, and let `ia` be its index in `verts`!
  obtain ⟨ia, hia_lt, hia_eq⟩ := List.mem_iff_getElem.mp (hverts_mem a)
  rw [hverts_len] at hia_lt
  by_cases htop : ia = n - 1
  · -- `a` is the very last vertex in `verts`, so it is the global maximum!
    intro x
    obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hverts_mem x)
    rw [hverts_len] at hix_lt
    rw [← hix_eq, ← hia_eq]
    by_cases he : ix = ia
    · simp [he]
    · exact le_of_lt (hverts_lt hix_lt hia_lt (by omega))
  · -- Otherwise `ia + 1 < n`, contradicting the sweep invariant `(hinv ia _).2`!
    exfalso
    have hnotmax := (hinv ia (by omega)).2
    have hget : verts[ia]'(by omega) = a := hia_eq
    rw [hget] at hnotmax
    exact hnotmax hmax

-- =====================================================================
-- Block 4: Generic direction perturbation & Final Proof of IsConvexPolygon
-- =====================================================================

private lemma exists_generic_near {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ}
    (hinj : Function.Injective v) (d0 : ℝ × ℝ) (_hd0 : d0 ≠ (0, 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ × ℝ, d ≠ (0, 0) ∧ |d.1 - d0.1| < ε ∧ |d.2 - d0.2| < ε ∧
      ∀ i j : Fin n, i ≠ j → dot2 d (v i) ≠ dot2 d (v j) := by
  classical
  -- Consider `d(t) = (d0.1 + t, d0.2 + t^2)` for `t ∈ (0, δ)`!
  -- Each bad condition `dot2 (d(t)) (v i - v j) = 0` is a nonzero quadratic in `t` (at most 2 roots!),
  -- and `d(t) = 0` has at most 1 root! Since `(0, δ)` is infinite, pick `t` avoiding all finitely many roots!
  let δ : ℝ := min ε (min 1 (Real.sqrt ε)) / 2
  have hδ : 0 < δ := by positivity
  let badPair : Fin n × Fin n → Set ℝ := fun p =>
    if p.1 = p.2 then ∅ else {t : ℝ | dot2 (d0.1 + t, d0.2 + t ^ 2) (sub2 (v p.1) (v p.2)) = 0}
  have hfin : ∀ p : Fin n × Fin n, (badPair p).Finite := by
    intro ⟨i, j⟩
    dsimp [badPair]
    split_ifs with hij
    · exact Set.finite_empty
    · have hne : sub2 (v i) (v j) ≠ (0, 0) := by
        intro h
        apply hij
        apply hinj
        have h1 : (v i).1 - (v j).1 = 0 := congrArg Prod.fst h
        have h2 : (v i).2 - (v j).2 = 0 := congrArg Prod.snd h
        exact Prod.ext (by linarith) (by linarith)
      let a := (v i).2 - (v j).2
      let b := (v i).1 - (v j).1
      let c := d0.1 * b + d0.2 * a
      let P : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
      have hPne : P ≠ 0 := by
        intro hP0
        have h2 : P.coeff 2 = 0 := by rw [hP0]; simp
        have h1 : P.coeff 1 = 0 := by rw [hP0]; simp
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1
        norm_num at h2 h1
        apply hne
        exact Prod.ext h1 h2
      refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
        Polynomial.IsRoot.def, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      simp only [Set.mem_ofPred_eq, dot2, sub2] at ht
      dsimp [a, b, c]
      linarith
  let badAll : Set ℝ := {-d0.1} ∪ ⋃ p : Fin n × Fin n, badPair p
  have hfinAll : badAll.Finite :=
    (Set.finite_singleton (-d0.1)).union (Set.finite_iUnion hfin)
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  obtain ⟨t, htIoo, htNotBad⟩ := (hinf.sdiff hfinAll).nonempty
  refine ⟨(d0.1 + t, d0.2 + t ^ 2), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : d0.1 + t = 0 := congrArg Prod.fst h0
    apply htNotBad
    exact Or.inl (by simp; linarith)
  · have : |t| < ε := by
      rw [abs_of_pos htIoo.1]
      have : δ ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith [htIoo.2]
    simpa using this
  · have ht_lt1 : t < 1 := by
      have : δ ≤ 1 / 2 := div_le_div_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
      linarith [htIoo.2]
    have ht_lte : t < ε := by
      have : δ ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith [htIoo.2]
    have hsq : |t ^ 2| < ε := by
      rw [abs_of_pos (sq_pos_of_pos htIoo.1)]
      nlinarith [htIoo.1]
    simpa using hsq
  · intro i j hij heq
    apply htNotBad
    right
    refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
    simp only [badPair, hij, ↓reduceIte, Set.mem_ofPred_eq, dot2_sub_left]
    linarith

private lemma unique_local_min {n : ℕ} [NeZero n] {v : Fin n → ℝ × ℝ}
    (hS : IsSimplePolygon v) (hC : ∀ i : Fin n, IsConvexVertex v i)
    {d : ℝ × ℝ} (hd : d ≠ (0, 0))
    (hdist : ∀ i j : Fin n, i ≠ j → dot2 d (v i) ≠ dot2 d (v j))
    (a : Fin n)
    (hmin : dot2 d (v a) < dot2 d (v (a - 1)) ∧ dot2 d (v a) < dot2 d (v (a + 1))) :
    ∀ x : Fin n, dot2 d (v a) ≤ dot2 d (v x) := by
  let d' : ℝ × ℝ := (-d.1, -d.2)
  have hd' : d' ≠ (0, 0) := by
    intro h; apply hd; exact Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])
  have hdot_neg : ∀ p : ℝ × ℝ, dot2 d' p = -dot2 d p := fun p => by simp [d', dot2]; ring
  have hdist' : ∀ i j : Fin n, i ≠ j → dot2 d' (v i) ≠ dot2 d' (v j) := fun i j hij h =>
    hdist i j hij (by rw [hdot_neg, hdot_neg] at h; linarith)
  have hmax' : dot2 d' (v (a - 1)) < dot2 d' (v a) ∧ dot2 d' (v (a + 1)) < dot2 d' (v a) := by
    rw [hdot_neg, hdot_neg, hdot_neg]; exact ⟨by linarith [hmin.1], by linarith [hmin.2]⟩
  intro x
  have := unique_local_max hS hC hd' hdist' a hmax' x
  rw [hdot_neg, hdot_neg] at this
  linarith

theorem main_proof : type_of% @OMA.S_mse_550021.main := by
  intro n _ v hS hC i
  -- Normal vector to edge `e_i = v (i+1) - v i`: `dot2 n0 (p - v i) = cross2D (v (i+1) - v i) (p - v i)`!
  let w : ℝ × ℝ := sub2 (v (i + 1)) (v i)
  let n0 : ℝ × ℝ := (-w.2, w.1)
  have hdot_n0 : ∀ p : ℝ × ℝ, dot2 n0 (sub2 p (v i)) = cross2D w (sub2 p (v i)) := by
    intro p; simp [n0, w, dot2, cross2D, sub2]; ring
  have hdot_n0_i1 : dot2 n0 (v (i + 1)) = dot2 n0 (v i) := by
    have := hdot_n0 (v (i + 1))
    rw [dot2_sub_left] at this
    have hself : cross2D w (sub2 (v (i + 1)) (v i)) = 0 := cross2D_self w
    linarith
  have hn0_ne : n0 ≠ (0, 0) := by
    intro h
    have hnc := hS.2.2.1 i
    have hw0 : w = (0, 0) := Prod.ext (by linarith [congrArg Prod.snd h]) (by linarith [congrArg Prod.fst h])
    have hw1 : (v (i + 1)).1 - (v i).1 = 0 := congrArg Prod.fst hw0
    have hw2 : (v (i + 1)).2 - (v i).2 = 0 := congrArg Prod.snd hw0
    simp [cross2D, hw1, hw2] at hnc
  -- Helper: show that if `dot2 n0 (v (i-1)) > dot2 n0 (v i)`, then EVERY vertex has `dot2 n0 (v j) ≥ dot2 n0 (v i)`!
  have hside : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      0 < s * (dot2 n0 (v (i - 1)) - dot2 n0 (v i)) →
      ∀ j : Fin n, 0 ≤ s * (dot2 n0 (v j) - dot2 n0 (v i)) := by
    intro s hs hprev_pos
    let ns : ℝ × ℝ := (s * n0.1, s * n0.2)
    have hns_dot : ∀ p : ℝ × ℝ, dot2 ns p = s * dot2 n0 p := fun p => by simp [ns, dot2]; ring
    have hns_ne : ns ≠ (0, 0) := by
      intro h; apply hn0_ne
      rcases hs with rfl | rfl
      · simpa [ns] using h
      · exact Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])
    have hprev : dot2 ns (v i) < dot2 ns (v (i - 1)) := by
      rw [hns_dot, hns_dot]; linarith
    have hi1_eq : dot2 ns (v (i + 1)) = dot2 ns (v i) := by
      rw [hns_dot, hns_dot, hdot_n0_i1]
    -- Step 1: prove `dot2 ns (v i) < dot2 ns (v (i + 2))` (cannot have an S-bend)!
    have hnext_ne : dot2 ns (v (i + 2)) ≠ dot2 ns (v (i + 1)) := by
      intro heq
      have hnc := hS.2.2.1 (i + 1)
      have hi1_pred : i + 1 - 1 = i := add_sub_cancel_right i 1
      have hi1_succ : i + 1 + 1 = i + 2 := fin_add_one_add_one i
      rw [hi1_pred, hi1_succ] at hnc
      have hdiff : dot2 n0 (sub2 (v (i + 2)) (v (i + 1))) = 0 := by
        rw [dot2_sub_left]
        rw [hns_dot, hns_dot] at heq
        rcases hs with rfl | rfl <;> linarith
      have hcr : cross2D (sub2 (v (i + 2)) (v (i + 1))) (sub2 (v i) (v (i + 1))) = 0 := by
        simp only [dot2, n0, w, sub2, cross2D] at hdiff ⊢
        linarith
      exact hnc hcr
    have hnext : dot2 ns (v (i + 1)) < dot2 ns (v (i + 2)) := by
      by_contra hle
      push Not at hle
      have hlt : dot2 ns (v (i + 2)) < dot2 ns (v (i + 1)) := lt_of_le_of_ne hle hnext_ne
      -- Tilt `ns` by `t * w` for tiny `t > 0`, then perturb generically!
      have hw_norm : 0 < dot2 w w := by
        have hnc := hS.2.2.1 i
        by_contra h0; push Not at h0
        have hw1 : w.1 = 0 := by simp [dot2] at h0; nlinarith
        have hw2 : w.2 = 0 := by simp [dot2] at h0; nlinarith
        simp [cross2D, w, sub2] at hw1 hw2 hnc
        rw [hw1, hw2] at hnc; simp at hnc
      let g1 := dot2 ns (v (i - 1)) - dot2 ns (v i)
      let g2 := dot2 ns (v (i + 1)) - dot2 ns (v (i + 2))
      have hg1 : 0 < g1 := by linarith
      have hg2 : 0 < g2 := by linarith
      let t : ℝ := min (min (g1 / (4 * (|dot2 w (sub2 (v (i - 1)) (v i))| + 1)))
        (g2 / (4 * (|dot2 w (sub2 (v (i + 2)) (v (i + 1)))| + 1))))
        (g1 / (4 * (dot2 w w + 1)))
      have ht : 0 < t := lt_min (lt_min (div_pos hg1 (by positivity)) (div_pos hg2 (by positivity)))
        (div_pos hg1 (by positivity))
      let d0 : ℝ × ℝ := (ns.1 + t * w.1, ns.2 + t * w.2)
      have hd0_dot : ∀ p q, dot2 d0 (sub2 p q) = dot2 ns (sub2 p q) + t * dot2 w (sub2 p q) := by
        intro p q; simp [d0, dot2, sub2]; ring
      have hd0_i_i1 : 0 < dot2 d0 (sub2 (v (i + 1)) (v i)) := by
        rw [hd0_dot, dot2_sub_left, hi1_eq, sub_self, zero_add]
        exact mul_pos ht hw_norm
      have hd0_prev_ge : 3 * g1 / 4 ≤ dot2 d0 (sub2 (v (i - 1)) (v i)) := by
        rw [hd0_dot, dot2_sub_left]
        have ht1 : t ≤ g1 / (4 * (|dot2 w (sub2 (v (i - 1)) (v i))| + 1)) :=
          le_trans (min_le_left _ _) (min_le_left _ _)
        have hmul : |t * dot2 w (sub2 (v (i - 1)) (v i))| ≤ g1 / 4 := by
          rw [abs_mul, abs_of_pos ht]
          calc t * |dot2 w (sub2 (v (i - 1)) (v i))|
              ≤ (g1 / (4 * (|dot2 w (sub2 (v (i - 1)) (v i))| + 1))) *
                (|dot2 w (sub2 (v (i - 1)) (v i))| + 1) :=
                mul_le_mul ht1 (by linarith) (abs_nonneg _) (by positivity)
            _ = g1 / 4 := by field_simp
        linarith [(abs_le.mp hmul).1]
      have hd0_i_i1_le : dot2 d0 (sub2 (v (i + 1)) (v i)) ≤ g1 / 4 := by
        rw [hd0_dot, dot2_sub_left, hi1_eq, sub_self, zero_add]
        have ht3 : t ≤ g1 / (4 * (dot2 w w + 1)) := min_le_right _ _
        calc t * dot2 w w
            ≤ (g1 / (4 * (dot2 w w + 1))) * (dot2 w w + 1) :=
              mul_le_mul ht3 (by linarith) hw_norm.le (by positivity)
          _ = g1 / 4 := by field_simp
      have hd0_prev_i1 : 0 < dot2 d0 (sub2 (v (i - 1)) (v (i + 1))) := by
        have : dot2 d0 (sub2 (v (i - 1)) (v (i + 1))) =
            dot2 d0 (sub2 (v (i - 1)) (v i)) - dot2 d0 (sub2 (v (i + 1)) (v i)) := by
          rw [dot2_sub_left, dot2_sub_left, dot2_sub_left]; ring
        linarith
      have hd0_next : 0 < dot2 d0 (sub2 (v (i + 1)) (v (i + 2))) := by
        rw [hd0_dot, dot2_sub_left]
        have ht2 : t ≤ g2 / (4 * (|dot2 w (sub2 (v (i + 2)) (v (i + 1)))| + 1)) :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        have hsym : dot2 w (sub2 (v (i + 1)) (v (i + 2))) = -dot2 w (sub2 (v (i + 2)) (v (i + 1))) := by
          simp [dot2, sub2]; ring
        rw [hsym, mul_neg]
        have hmul : |t * dot2 w (sub2 (v (i + 2)) (v (i + 1)))| ≤ g2 / 4 := by
          rw [abs_mul, abs_of_pos ht]
          calc t * |dot2 w (sub2 (v (i + 2)) (v (i + 1)))|
              ≤ (g2 / (4 * (|dot2 w (sub2 (v (i + 2)) (v (i + 1)))| + 1))) *
                (|dot2 w (sub2 (v (i + 2)) (v (i + 1)))| + 1) :=
                mul_le_mul ht2 (by linarith) (abs_nonneg _) (by positivity)
            _ = g2 / 4 := by field_simp
        linarith [(abs_le.mp hmul).2]
      have hd0_ne : d0 ≠ (0, 0) := by
        intro h; rw [h] at hd0_i_i1; simp [dot2] at hd0_i_i1
      let m0 : ℝ := min (min (dot2 d0 (sub2 (v (i + 1)) (v i))) (dot2 d0 (sub2 (v (i + 1)) (v (i + 2)))))
        (dot2 d0 (sub2 (v (i - 1)) (v (i + 1))))
      have hm0 : 0 < m0 := lt_min (lt_min hd0_i_i1 hd0_next) hd0_prev_i1
      let M0 : ℝ := |((v (i + 1)).1 - (v i).1)| + |((v (i + 1)).2 - (v i).2)| +
        |((v (i + 1)).1 - (v (i + 2)).1)| + |((v (i + 1)).2 - (v (i + 2)).2)| +
        |((v (i - 1)).1 - (v (i + 1)).1)| + |((v (i - 1)).2 - (v (i + 1)).2)| + 1
      have hM0 : 0 < M0 := by positivity
      obtain ⟨d, hd_ne, hd1, hd2, hdist⟩ := exists_generic_near hS.2.1 d0 hd0_ne (m0 / (2 * M0)) (by positivity)
      have hstep0 : ∀ p q : ℝ × ℝ, |p.1 - q.1| + |p.2 - q.2| ≤ M0 →
          m0 ≤ dot2 d0 (sub2 p q) → dot2 d q < dot2 d p := by
        intro p q hnorm hge
        have heq : dot2 d (sub2 p q) - dot2 d0 (sub2 p q) =
            (d.1 - d0.1) * (p.1 - q.1) + (d.2 - d0.2) * (p.2 - q.2) := by
          simp [dot2, sub2]; ring
        have h1 : |dot2 d (sub2 p q) - dot2 d0 (sub2 p q)| ≤
            (m0 / (2 * M0)) * (|p.1 - q.1| + |p.2 - q.2|) := by
          rw [heq]
          calc |(d.1 - d0.1) * (p.1 - q.1) + (d.2 - d0.2) * (p.2 - q.2)|
              ≤ |(d.1 - d0.1) * (p.1 - q.1)| + |(d.2 - d0.2) * (p.2 - q.2)| := abs_add_le _ _
            _ = |d.1 - d0.1| * |p.1 - q.1| + |d.2 - d0.2| * |p.2 - q.2| := by rw [abs_mul, abs_mul]
            _ ≤ (m0 / (2 * M0)) * |p.1 - q.1| + (m0 / (2 * M0)) * |p.2 - q.2| :=
                add_le_add (mul_le_mul_of_nonneg_right hd1.le (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hd2.le (abs_nonneg _))
            _ = (m0 / (2 * M0)) * (|p.1 - q.1| + |p.2 - q.2|) := by ring
        have h2 : (m0 / (2 * M0)) * (|p.1 - q.1| + |p.2 - q.2|) ≤ m0 / 2 := by
          calc (m0 / (2 * M0)) * (|p.1 - q.1| + |p.2 - q.2|)
              ≤ (m0 / (2 * M0)) * M0 := mul_le_mul_of_nonneg_left hnorm (by positivity)
            _ = m0 / 2 := by field_simp [hM0.ne']
        rw [dot2_sub_left] at h1
        linarith [(abs_le.mp (le_trans h1 h2)).1]
      have hd_i_lt : dot2 d (v i) < dot2 d (v (i + 1)) :=
        hstep0 (v (i + 1)) (v i) (by dsimp [M0]; linarith [abs_nonneg ((v (i + 1)).1 - (v (i + 2)).1), abs_nonneg ((v (i + 1)).2 - (v (i + 2)).2), abs_nonneg ((v (i - 1)).1 - (v (i + 1)).1), abs_nonneg ((v (i - 1)).2 - (v (i + 1)).2)])
          (le_trans (min_le_left _ _) (min_le_left _ _))
      have hd_i2_lt : dot2 d (v (i + 2)) < dot2 d (v (i + 1)) :=
        hstep0 (v (i + 1)) (v (i + 2)) (by dsimp [M0]; linarith [abs_nonneg ((v (i + 1)).1 - (v i).1), abs_nonneg ((v (i + 1)).2 - (v i).2), abs_nonneg ((v (i - 1)).1 - (v (i + 1)).1), abs_nonneg ((v (i - 1)).2 - (v (i + 1)).2)])
          (le_trans (min_le_left _ _) (min_le_right _ _))
      have hd_i1_lt_prev : dot2 d (v (i + 1)) < dot2 d (v (i - 1)) :=
        hstep0 (v (i - 1)) (v (i + 1)) (by dsimp [M0]; linarith [abs_nonneg ((v (i + 1)).1 - (v i).1), abs_nonneg ((v (i + 1)).2 - (v i).2), abs_nonneg ((v (i + 1)).1 - (v (i + 2)).1), abs_nonneg ((v (i + 1)).2 - (v (i + 2)).2)])
          (min_le_right _ _)
      have hmax_i1 := unique_local_max hS hC hd_ne hdist (i + 1)
        ⟨by simpa [add_sub_cancel_right i 1] using hd_i_lt,
         by simpa [fin_add_one_add_one i] using hd_i2_lt⟩ (i - 1)
      linarith
    -- Step 2: Now BOTH `v (i - 1)` and `v (i + 2)` are strictly above `v i` and `v (i + 1)`!
    intro j
    by_contra hneg
    push Not at hneg
    have hj_lt : dot2 ns (v j) < dot2 ns (v i) := by
      rw [hns_dot, hns_dot]; linarith
    -- Perturb `ns` slightly to a generic `d` preserving `dot2 d (v j) < dot2 d (v i), dot2 d (v (i+1))`
    -- and `dot2 d (v i) < dot2 d (v (i-1))` and `dot2 d (v (i+1)) < dot2 d (v (i+2))`!
    let m := min (min (dot2 ns (v (i - 1)) - dot2 ns (v i)) (dot2 ns (v (i + 2)) - dot2 ns (v (i + 1))))
      (dot2 ns (v i) - dot2 ns (v j))
    have hm : 0 < m := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    let Mv : ℝ := |((v (i - 1)).1 - (v i).1)| + |((v (i - 1)).2 - (v i).2)| +
      |((v (i + 2)).1 - (v (i + 1)).1)| + |((v (i + 2)).2 - (v (i + 1)).2)| +
      |((v i).1 - (v j).1)| + |((v i).2 - (v j).2)| +
      |((v (i + 1)).1 - (v j).1)| + |((v (i + 1)).2 - (v j).2)| + 1
    have hMv : 0 < Mv := by positivity
    obtain ⟨d, hd_ne, hd1, hd2, hdist⟩ := exists_generic_near hS.2.1 ns hns_ne (m / (2 * Mv)) (by positivity)
    have hpert : ∀ p q : ℝ × ℝ,
        |dot2 d (sub2 p q) - dot2 ns (sub2 p q)| ≤
          (m / (2 * Mv)) * (|p.1 - q.1| + |p.2 - q.2|) := by
      intro p q
      have heq : dot2 d (sub2 p q) - dot2 ns (sub2 p q) =
          (d.1 - ns.1) * (p.1 - q.1) + (d.2 - ns.2) * (p.2 - q.2) := by
        simp [dot2, sub2]; ring
      rw [heq]
      calc |(d.1 - ns.1) * (p.1 - q.1) + (d.2 - ns.2) * (p.2 - q.2)|
          ≤ |(d.1 - ns.1) * (p.1 - q.1)| + |(d.2 - ns.2) * (p.2 - q.2)| := abs_add_le _ _
        _ = |d.1 - ns.1| * |p.1 - q.1| + |d.2 - ns.2| * |p.2 - q.2| := by rw [abs_mul, abs_mul]
        _ ≤ (m / (2 * Mv)) * |p.1 - q.1| + (m / (2 * Mv)) * |p.2 - q.2| :=
            add_le_add (mul_le_mul_of_nonneg_right hd1.le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hd2.le (abs_nonneg _))
        _ = (m / (2 * Mv)) * (|p.1 - q.1| + |p.2 - q.2|) := by ring
    have hstep_lt : ∀ p q : ℝ × ℝ, |p.1 - q.1| + |p.2 - q.2| ≤ Mv →
        m ≤ dot2 ns (sub2 p q) → dot2 d q < dot2 d p := by
      intro p q hnorm hns_ge
      have h1 := hpert p q
      have h2 : (m / (2 * Mv)) * (|p.1 - q.1| + |p.2 - q.2|) ≤ m / 2 := by
        calc (m / (2 * Mv)) * (|p.1 - q.1| + |p.2 - q.2|)
            ≤ (m / (2 * Mv)) * Mv := mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = m / 2 := by field_simp [hMv.ne']
      rw [dot2_sub_left] at h1
      linarith [(abs_le.mp (le_trans h1 h2)).1]
    have hd_prev : dot2 d (v i) < dot2 d (v (i - 1)) :=
      hstep_lt (v (i - 1)) (v i) (by dsimp [Mv]; linarith [abs_nonneg ((v (i + 2)).1 - (v (i + 1)).1), abs_nonneg ((v (i + 2)).2 - (v (i + 1)).2), abs_nonneg ((v i).1 - (v j).1), abs_nonneg ((v i).2 - (v j).2), abs_nonneg ((v (i + 1)).1 - (v j).1), abs_nonneg ((v (i + 1)).2 - (v j).2)])
        (by rw [dot2_sub_left]; exact le_trans (min_le_left _ _) (min_le_left _ _))
    have hd_next : dot2 d (v (i + 1)) < dot2 d (v (i + 2)) :=
      hstep_lt (v (i + 2)) (v (i + 1)) (by dsimp [Mv]; linarith [abs_nonneg ((v (i - 1)).1 - (v i).1), abs_nonneg ((v (i - 1)).2 - (v i).2), abs_nonneg ((v i).1 - (v j).1), abs_nonneg ((v i).2 - (v j).2), abs_nonneg ((v (i + 1)).1 - (v j).1), abs_nonneg ((v (i + 1)).2 - (v j).2)])
        (by rw [dot2_sub_left]; exact le_trans (min_le_left _ _) (min_le_right _ _))
    have hd_j1 : dot2 d (v j) < dot2 d (v i) :=
      hstep_lt (v i) (v j) (by dsimp [Mv]; linarith [abs_nonneg ((v (i - 1)).1 - (v i).1), abs_nonneg ((v (i - 1)).2 - (v i).2), abs_nonneg ((v (i + 2)).1 - (v (i + 1)).1), abs_nonneg ((v (i + 2)).2 - (v (i + 1)).2), abs_nonneg ((v (i + 1)).1 - (v j).1), abs_nonneg ((v (i + 1)).2 - (v j).2)])
        (by rw [dot2_sub_left]; exact min_le_right _ _)
    have hd_j2 : dot2 d (v j) < dot2 d (v (i + 1)) :=
      hstep_lt (v (i + 1)) (v j) (by dsimp [Mv]; linarith [abs_nonneg ((v (i - 1)).1 - (v i).1), abs_nonneg ((v (i - 1)).2 - (v i).2), abs_nonneg ((v (i + 2)).1 - (v (i + 1)).1), abs_nonneg ((v (i + 2)).2 - (v (i + 1)).2), abs_nonneg ((v i).1 - (v j).1), abs_nonneg ((v i).2 - (v j).2)])
        (by rw [dot2_sub_left, hi1_eq]; exact min_le_right _ _)
    have hi_ne_i1 : i ≠ i + 1 := fin_ne_add_one (by have := hS.1; omega) i
    rcases lt_or_gt_of_ne (hdist i (i + 1) hi_ne_i1) with hlt | hgt
    · have hmin_i := unique_local_min hS hC hd_ne hdist i ⟨hd_prev, hlt⟩ j
      linarith
    · have hmin_i1 := unique_local_min hS hC hd_ne hdist (i + 1)
        ⟨by simpa [add_sub_cancel_right i 1] using hgt,
         by simpa [fin_add_one_add_one i] using hd_next⟩ j
      linarith
  have hnc_i := hS.2.2.1 i
  have hdiff_ne : dot2 n0 (v (i - 1)) - dot2 n0 (v i) ≠ 0 := by
    rw [← dot2_sub_left, hdot_n0]
    exact hnc_i
  rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
  · right
    intro j
    have h := hside (-1) (Or.inr rfl) (by linarith) j
    rw [← dot2_sub_left, hdot_n0] at h
    change cross2D w (sub2 (v j) (v i)) ≤ 0
    linarith
  · left
    intro j
    have h := hside 1 (Or.inl rfl) (by linarith) j
    rw [← dot2_sub_left, hdot_n0] at h
    change 0 ≤ cross2D w (sub2 (v j) (v i))
    linarith

end OMAMse550021

theorem OMA.solution : type_of% @OMA.S_mse_550021.main :=
  OMAMse550021.main_proof
