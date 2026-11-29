import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3
import Mathlib

/-! On a smaller collection of triple columns, enough four-point lines survive
to require all three of their other points to lie outside the selected columns. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1

open Finset
open scoped Classical

/-- Discard every line that fails to contain exactly one red point. At a red
point q we lose at most one line per red point outside q's vertical column. -/
def H1 : Prop :=
  ∀ (R L : Finset (ℝ × ℝ)) (q : ℝ × ℝ), q ∈ R →
    let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
    let clean := L.filter fun l => (R.filter (onLine l)).card = 1
    (L.filter (fun l => onLine l q)).card ≤
      (clean.filter (fun l => onLine l q)).card + (R.filter (fun r => r.1 ≠ q.1)).card

theorem pencil_loss : H1 := by
  classical
  intro R L q hq
  let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  let through := L.filter fun l => onLine l q
  let clean := L.filter fun l => (R.filter (onLine l)).card = 1
  let kept := clean.filter fun l => onLine l q
  let other := R.filter fun r => r.1 ≠ q.1
  let joinPoints := fun r : ℝ × ℝ =>
    let m := (r.2 - q.2) / (r.1 - q.1)
    (m, q.2 - m * q.1)
  change through.card ≤ kept.card + other.card
  have cover : through ⊆ kept ∪ other.image joinPoints := by
    intro l hl
    obtain ⟨hlL, hlq⟩ := mem_filter.mp hl
    by_cases good : (R.filter (onLine l)).card = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hlL, good⟩, hlq⟩)
    · have second : ∃ r ∈ R, onLine l r ∧ r ≠ q := by
        by_contra! no
        apply good
        have only : R.filter (onLine l) = {q} := by
          ext r
          simp only [mem_filter, mem_singleton]
          exact ⟨fun h => no r h.1 h.2, fun h => h ▸ ⟨hq, hlq⟩⟩
        rw [only, card_singleton]
      obtain ⟨r, hr, hlr, hrq⟩ := second
      change q.2 = l.1 * q.1 + l.2 at hlq
      change r.2 = l.1 * r.1 + l.2 at hlr
      have ne : r.1 ≠ q.1 := fun e => hrq (Prod.ext e (by simpa [e, hlq] using hlr))
      have slope : (r.2-q.2)/(r.1-q.1) = l.1 := by
        apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
        rw [hlr, hlq]
        ring
      apply mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨hr, ne⟩, ?_⟩)
      apply Prod.ext
      · exact slope
      · change q.2 - (r.2-q.2)/(r.1-q.1) * q.1 = l.2
        rw [slope, hlq]
        ring
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

/-- A point outside a set E meeting every selected line lies on at most |E|
selected lines. Thus every column with a point above this threshold contains
a member of E. This handles the small-transversal case for every density. -/
theorem columns_of_transversal (S L : Finset (ℝ × ℝ)) (C : Finset ℝ)
    (E : Finset (ℝ × ℝ)) (a : ℝ) (size : (E.card : ℝ) ≤ a)
    (marked : ∀ x ∈ C, ∃ q ∈ S, q.1 = x)
    (hit : ∀ l ∈ L, ∃ p ∈ E, p.2 = l.1*p.1+l.2)
    (rich : ∀ q ∈ S, q.1 ∈ C → a < ((L.filter
      (fun l => q.2 = l.1*q.1+l.2)).card : ℝ)) : (C.card : ℝ) ≤ a := by
  classical
  have subset : C ⊆ E.image Prod.fst := by
    intro x hx
    obtain ⟨q, hqS, rfl⟩ := marked x hx
    by_contra outside
    have qout : q ∉ E := fun h => outside (mem_image_of_mem _ h)
    let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1*p.1+l.2
    let R := insert q E
    let clean := L.filter fun l => (R.filter (onLine l)).card = 1
    have empty : (clean.filter (fun l => onLine l q)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨hc, hq⟩ := mem_filter.mp hl
      obtain ⟨hlL, hone⟩ := mem_filter.mp hc
      obtain ⟨p, hp, hpl⟩ := hit l hlL
      have qp : q ≠ p := fun e => qout (e ▸ hp)
      have both : ({q,p} : Finset (ℝ × ℝ)) ⊆ R.filter (onLine l) := by
        apply insert_subset
        · exact mem_filter.mpr ⟨mem_insert_self .., hq⟩
        · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_insert_of_mem hp, hpl⟩)
      have := card_le_card both
      rw [card_pair qp, hone] at this
      omega
    have other : (R.filter (fun p => p.1 ≠ q.1)) ⊆ E := by
      intro p hp
      obtain ⟨hr, diff⟩ := mem_filter.mp hp
      exact (mem_insert.mp hr).resolve_left (fun e => diff (congrArg Prod.fst e))
    have loss := pencil_loss R L q (mem_insert_self ..)
    change (L.filter (fun l => onLine l q)).card ≤
      (clean.filter (fun l => onLine l q)).card + (R.filter (fun p => p.1 ≠ q.1)).card at loss
    rw [empty, card_empty, zero_add] at loss
    have bound := loss.trans (card_le_card other)
    exact (not_lt_of_ge ((Nat.cast_le.mpr bound : ((L.filter (fun l => onLine l q)).card : ℝ) ≤ E.card).trans size)) (rich q hqS hx)
  exact (Nat.cast_le.mpr ((card_le_card subset).trans card_image_le)).trans size

/-- The residual geometry only involves four-point lines with one point on the
selected columns and the other three on unselected columns. Every small
set of marked or unmarked points also misses a selected line. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ (S L : Finset (ℝ × ℝ)) (D : Finset ℝ),
    (∀ x : ℝ, (S.filter (fun q => q.1 = x)).card ≤ 3) →
    (∀ x ∈ D, (S.filter (fun q => q.1 = x)).card = 3) →
    (∀ m b : ℝ, (S.filter (fun q => q.2 = m * q.1 + b)).card ≤ 4) →
    (∀ l ∈ L, (S.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4) →
    (∀ l ∈ L, (S.filter (fun q => q.1 ∈ D ∧ q.2 = l.1 * q.1 + l.2)).card = 1) →
    (∀ q ∈ S, q.1 ∈ D → ε * S.card + K <
      ((L.filter (fun l => q.2 = l.1 * q.1 + l.2)).card : ℝ)) →
    (∀ E ⊆ S, (E.card : ℝ) ≤ ε * S.card + K → ∃ l ∈ L,
      ∀ p ∈ E, p.2 ≠ l.1 * p.1 + l.2) →
    (D.card : ℝ) ≤ ε * S.card + K

private theorem other_rows (S : Finset (ℝ × ℝ)) (D : Finset ℝ) (q : ℝ × ℝ)
    (cap : ∀ x : ℝ, (S.filter (fun r => r.1 = x)).card ≤ 3) :
    ((S.filter (fun r => r.1 ∈ D)).filter (fun r => r.1 ≠ q.1)).card ≤ 3 * D.card := by
  classical
  let fiber := fun x : ℝ => S.filter fun r => r.1 = x
  have cover : ((S.filter (fun r => r.1 ∈ D)).filter fun r => r.1 ≠ q.1) ⊆ D.biUnion fiber := by
    intro p hp
    obtain ⟨hs, hd⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_biUnion.mpr ⟨p.1, hd, mem_filter.mpr ⟨hs, rfl⟩⟩
  calc
    _ ≤ (D.biUnion fiber).card := card_le_card cover
    _ ≤ ∑ x ∈ D, (fiber x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ D, 3 := sum_le_sum fun x _ => cap x
    _ = _ := by simp [Nat.mul_comm]

/-- Retain just over an eighth of the original degree threshold in columns.
The three points per selected column remove at most three pencil lines each. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R3.H2 := by
  classical
  intro loss residual δ hδ
  obtain ⟨K, bound⟩ := residual (δ / 8) (by positivity)
  refine ⟨8 * (K+1), ?_⟩
  intro S L C cap full nonvert four rich
  by_contra! many
  let u : ℝ := δ / 8 * S.card + K
  let t := ⌊u⌋₊ + 1
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have lo : u < (t : ℝ) := by simpa [t] using Nat.lt_floor_add_one u
  have hi : (t : ℝ) ≤ u + 1 := by
    simpa [t] using add_le_add_right (Nat.floor_le u0) (1 : ℝ)
  have budget : u + 3 * (t : ℝ) ≤ δ * S.card + (8 * (K+1) : ℕ) := by
    dsimp [u] at hi ⊢
    push_cast
    nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg S.card), Nat.cast_nonneg (α := ℝ) K]
  have size : t ≤ C.card := by
    have cr : (t : ℝ) ≤ C.card := by linarith
    exact_mod_cast cr
  obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq size
  let R := S.filter fun q => q.1 ∈ D
  let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  let clean := L.filter fun l => (R.filter (onLine l)).card = 1
  have cleanFour (l) (hl : l ∈ clean) := four l (mem_filter.mp hl).1
  have single (l) (hl : l ∈ clean) :
      (S.filter (fun q => q.1 ∈ D ∧ q.2 = l.1*q.1+l.2)).card = 1 := by
    simpa [R, onLine, Finset.filter_filter, and_comm] using (mem_filter.mp hl).2
  have kept (q) (hq : q ∈ S) (hqD : q.1 ∈ D) :
      u < ((clean.filter (fun l => onLine l q)).card : ℝ) := by
    have before := rich q hq (hDC hqD)
    have diff := loss R L q (mem_filter.mpr ⟨hq, hqD⟩)
    change (L.filter (fun l => onLine l q)).card ≤
      (clean.filter (fun l => onLine l q)).card + (R.filter (fun r => r.1 ≠ q.1)).card at diff
    have after := diff.trans (Nat.add_le_add_left (other_rows S D q cap) _)
    rw [hD] at after
    have afterR : ((L.filter (fun l => onLine l q)).card : ℝ) ≤
        (clean.filter (fun l => onLine l q)).card + 3*(t : ℝ) := by exact_mod_cast after
    change δ * S.card + (8 * (K+1) : ℕ) < ((L.filter (fun l => onLine l q)).card : ℝ) at before
    linarith
  have avoid (E : Finset (ℝ × ℝ)) (_ : E ⊆ S) (hE : (E.card : ℝ) ≤ u) :
      ∃ l ∈ clean, ∀ p ∈ E, p.2 ≠ l.1*p.1+l.2 := by
    by_contra! allHit
    have marked (x) (hx : x ∈ D) : ∃ q ∈ S, q.1 = x := by
      have positive : 0 < (S.filter (fun q => q.1=x)).card := by rw [full x (hDC hx)]; decide
      obtain ⟨q, hq⟩ := card_pos.mp positive
      exact ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    have few := columns_of_transversal S clean D E u hE marked allHit kept
    rw [hD] at few
    exact (not_lt_of_ge few) lo
  have small := bound S clean D cap (fun x hx => full x (hDC hx)) nonvert cleanFour single kept avoid
  rw [hD] at small
  exact (not_lt_of_ge small) lo

end OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1
