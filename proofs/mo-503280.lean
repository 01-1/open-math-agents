import OMAStatements.S_mo_503280
import Mathlib
open Finset OMA.S_mo_503280
private noncomputable def evt {n} (s : Box n) : Finset (Pixel n → Bool) := by classical exact univ.filter fun c => monoBox c s
private theorem countI {n} (T : Finset (Box n)) (h : T.Nonempty) : (T.inf' h evt).card = 2 ^ classes T := by
  classical
  let e : ↥(T.inf' h evt) ≃ (Quot (link T) → Bool) := {
    toFun := fun c => Quot.lift c.val (by
      intro p q hp
      obtain ⟨s,hs,ha,hb⟩ := hp
      have H := c.property
      simp only [Finset.mem_inf', evt, mem_filter, mem_univ, true_and] at H
      exact H s hs p q ha hb)
    invFun := fun f => ⟨fun p => f (Quot.mk _ p), by
      simp only [Finset.mem_inf', evt, mem_filter, mem_univ, true_and]
      intro s hs p q hp hq
      exact congrArg f (Quot.sound ⟨s,hs,hp,hq⟩)⟩
    left_inv := fun _ => rfl
    right_inv := fun f => by funext x; induction x using Quot.ind; rfl }
  letI := Fintype.ofFinite (Quot (link T))
  calc
    (T.inf' h evt).card = Fintype.card ↥(T.inf' h evt) := (Fintype.card_coe _).symm
    _ = Fintype.card (Quot (link T) → Bool) := Fintype.card_congr e
    _ = 2 ^ classes T := by simp [classes, Nat.card_eq_fintype_card]
private theorem tail {n i} (c : Pixel n → Bool) : c ∈ (candidates n (i+1)).biUnion evt ↔ i < largest c := by
  classical
  simp only [mem_biUnion, candidates, mem_filter, mem_univ, true_and, evt, largest, Nat.lt_iff_add_one_le, Finset.le_sup_iff (Nat.zero_lt_succ i)]
  aesop
private theorem calcN (n : ℕ) : (∑ c : Pixel n → Bool, (largest c : ℤ)) = numerator n := by
  classical
  calc
    _ = ∑ c : Pixel n → Bool, ∑ i ∈ range n, (if i < largest c then (1:ℤ) else 0) := by
      apply sum_congr rfl; intro c _
      have h : largest c ≤ n := Finset.sup_le fun s _ => by exact Nat.le_of_lt_succ s.2.isLt
      rw [sum_boole]
      have he : (range n).filter (fun i => i < largest c) = range (largest c) := by ext i; simp; omega
      simp [he]
    _ = ∑ i ∈ range n, (((candidates n (i+1)).biUnion evt).card : ℤ) := by
      rw [sum_comm]; apply sum_congr rfl; intro i _
      rw [sum_boole]
      have he : (univ.filter (fun c : Pixel n → Bool => i < largest c)) =
          (candidates n (i+1)).biUnion evt := by
        ext c
        simp only [mem_filter, mem_univ, true_and, tail]
      rw [he]
    _ = _ := by
      unfold numerator
      apply sum_congr rfl
      intro i hi
      rw [inclusion_exclusion_card_biUnion]
      simp_rw [countI]
      push_cast
      simpa using (Finset.sum_attach
        ((candidates n (i+1)).powerset.filter Finset.Nonempty)
        (fun T => (-1 : ℤ) ^ (T.card+1) * 2 ^ classes T))
 theorem OMA.solution : type_of% @OMA.S_mo_503280.main := by
  intro n _; congr 1; exact_mod_cast calcN n
