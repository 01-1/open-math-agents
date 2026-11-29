import FormalConjectures.Paper.LatinSquare
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! Stability under editing cells. A family of partial transversals in a
template square bounds the number of edits that any counterexample must
make to that template. Cells used in multiple members are counted with
multiplicity. -/
namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2

open Finset
open scoped BigOperators

private abbrev Cell (n : ℕ) := Fin n × Fin n

private def edits {n : ℕ} (L T : LatinSquare n) : Finset (Cell n) :=
  univ.filter fun x => L.mat x.1 x.2 ≠ T.mat x.1 x.2

private def independent {n : ℕ} (T : LatinSquare n) (s : Finset (Cell n)) : Prop :=
  Function.Injective (fun x : s => x.val.1) ∧
  Function.Injective (fun x : s => x.val.2) ∧
  Function.Injective (fun x : s => T.mat x.val.1 x.val.2)

private def family {n : ℕ} (T : LatinSquare n) (B k cap : ℕ) : Prop :=
  ∃ s : Fin B → Finset (Cell n),
    (∀ b, (s b).card = k ∧ independent T (s b)) ∧
    ∀ x, (∑ b : Fin B, if x ∈ s b then 1 else 0) ≤ cap

private def groupBased {n : ℕ} (T : LatinSquare n) : Prop :=
  ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
    ∀ i j, h (T.mat i j) = f i * g j

private theorem keep_good {n : ℕ} (L T : LatinSquare n) (s : Finset (Cell n))
    (hs : independent T s) (hn : n-1 ≤ (s \ edits L T).card) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  classical
  let good := s \ edits L T
  have hc : Fintype.card (Fin (n-1)) ≤ Fintype.card (↥good) := by
    simpa [good] using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Fin (n-1) → ↥s := fun i =>
    ⟨(e i).val, (Finset.mem_sdiff.mp (e i).property).1⟩
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    exact congrArg Subtype.val h
  have eqcell (i : Fin (n-1)) : L.mat (f i).val.1 (f i).val.2 =
      T.mat (f i).val.1 (f i).val.2 := by
    have h := (Finset.mem_sdiff.mp (e i).property).2
    simpa [f, edits] using h
  refine ⟨fun i => (f i).val.1, fun i => (f i).val.2,
    hs.1.comp hf, hs.2.1.comp hf, ?_⟩
  intro i j h
  apply hf
  apply hs.2.2
  rw [← eqcell i, ← eqcell j]
  exact h

private theorem repair {n B k cap miss : ℕ} (L T : LatinSquare n)
    (F : family T B k cap) (hs : n-1+miss ≤ k+1)
    (budget : cap * (edits L T).card < B*miss) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  classical
  obtain ⟨s, hsize, hcap⟩ := F
  let D := edits L T
  have count (b : Fin B) :
      (s b ∩ D).card = ∑ x ∈ D, if x ∈ s b then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [and_comm]
  have total : (∑ b : Fin B, (s b ∩ D).card) ≤ cap*D.card := by
    calc
      _ = ∑ x ∈ D, ∑ b : Fin B, if x ∈ s b then 1 else 0 := by
        simp_rw [count]
        rw [Finset.sum_comm]
      _ ≤ ∑ _x ∈ D, cap := Finset.sum_le_sum (fun x _ => hcap x)
      _ = cap*D.card := by simp [Nat.mul_comm]
  obtain ⟨b, hb⟩ : ∃ b : Fin B, (s b ∩ D).card < miss := by
    by_contra! h
    have hh := Finset.sum_le_sum (s := (univ : Finset (Fin B))) (fun b _ => h b)
    have hl : B*miss ≤ ∑ b : Fin B, (s b ∩ D).card := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul] using hh
    exact (Nat.not_le_of_gt budget) (hl.trans total)
  apply keep_good L T (s b) (hsize b).2
  have heq := Finset.card_sdiff_add_card_inter (s b) D
  change n-1 ≤ (s b \ D).card
  rw [(hsize b).1] at heq
  omega

private theorem near_budget {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n+1) :
    (n-1)*d < (n*n)*1 := by
  cases n with
  | zero => omega
  | succ t =>
    have hb := Nat.mul_le_mul_left t hd
    simp only [Nat.succ_sub_one, Nat.mul_one]
    exact lt_of_le_of_lt hb (by nlinarith)

/-- Translate a near transversal of a group-based square by independent
left and right group elements. Each cell occurs in n-1 of the n² sets,
counting repeated sets. The existence theorem for the initial near
transversal is Goddyn and Halasz, All group-based latin squares possess
near transversals. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : LatinSquare n), 2 ≤ n → groupBased T → family T (n*n) (n-1) (n-1)

/-- The remaining squares are at distance at least n+2 from all group
tables up to isotopy, and at distance at least 2n from every square with
a decomposition into disjoint full transversals. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n), 2 ≤ n →
    (∀ T : LatinSquare n, groupBased T → n+1 < (edits L T).card) →
    (∀ T : LatinSquare n, family T n n 1 → 2*n ≤ (edits L T).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → type_of% @LatinSquare.latinSquareNearTransversal := by
  intro hgroup hfar n L
  classical
  by_cases hn : 2 ≤ n
  · by_cases hg : ∃ T : LatinSquare n, groupBased T ∧ (edits L T).card ≤ n+1
    · obtain ⟨T, ht, hd⟩ := hg
      exact repair (miss := 1) L T (hgroup n T hn ht) (by omega) (near_budget hn hd)
    · by_cases ht : ∃ T : LatinSquare n, family T n n 1 ∧ (edits L T).card < 2*n
      · obtain ⟨T, hf, hd⟩ := ht
        exact repair (miss := 2) L T hf (by omega) (by simpa [Nat.mul_comm] using hd)
      · apply hfar n L hn
        · intro T hT
          exact Nat.lt_of_not_ge (fun hd => hg ⟨T, hT, hd⟩)
        · intro T hT
          exact Nat.le_of_not_gt (fun hd => ht ⟨T, hT, hd⟩)
  · have he : n-1 = 0 := by omega
    change ∃ (ρ σ : Fin (n-1) → Fin n), Function.Injective ρ ∧ Function.Injective σ ∧
      Function.Injective (fun i => L.mat (ρ i) (σ i))
    rw [he]
    exact ⟨Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩

end OMA.R_LatinSquare_latinSquareNearTransversal_R2
