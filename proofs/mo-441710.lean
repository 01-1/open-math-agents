import OMAStatements.S_mo_441710
import Mathlib

open OMA.S_mo_441710
private abbrev Seg := ℕ × (ℕ → ℕ)
private def ext (p q : Seg) : Prop := p.1 ≤ q.1 ∧ q.2 ∈ cyl p.1 p.2
private theorem transExt {p q r : Seg} (h : ext p q) (g : ext q r) : ext p r :=
  ⟨h.1.trans g.1, fun k hk => (g.2 k (hk.trans_le h.1)).trans (h.2 k hk)⟩

theorem OMA.solution : type_of% @OMA.S_mo_441710.main := by
  classical
  intro C h
  have step (i : ℕ) (p : Seg) (a : ℕ) : ∃ q : Seg, ext p q ∧ p.1 < q.1 ∧ q.2 p.1 = a ∧ cyl q.1 q.2 ⊆ C i := by
    let r := Function.update p.2 p.1 a
    obtain ⟨m, hm, s, hs, hc⟩ := h i (p.1+1) r
    refine ⟨(m,s), ⟨by dsimp; omega, ?_⟩, hm, ?_, hc⟩
    · intro k hk
      exact (hs k (by omega)).trans (Function.update_of_ne (Nat.ne_of_lt hk) _ _)
    · simpa [r] using hs p.1 (Nat.lt_succ_self _)
  choose next hn using step
  let P (x : ℕ → ℕ) : ℕ → Seg := Nat.rec (0, fun _ => 0) (fun i p => next i p (x i))
  have H x i := hn i (P x i) (x i)
  have chain (x : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) : ext (P x i) (P x j) := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ j _ ih => exact transExt ih (H x j).1
  have len x i : i ≤ (P x i).1 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (H x i).2.1)
  let F (x : ℕ → ℕ) (k : ℕ) := (P x (k+1)).2 k
  have agrees x i : F x ∈ cyl (P x i).1 (P x i).2 := by
    intro k hk
    by_cases he : i ≤ k+1
    · exact (chain x he).2 k hk
    · exact ((chain x (Nat.le_of_not_ge he)).2 k ((Nat.lt_succ_self k).trans_le (len x (k+1)))).symm
  let G (x : ℕ → ℕ) : ↑(⋂ i, C i) := ⟨F x, Set.mem_iInter.mpr (fun i => (H x i).2.2.2 (agrees x (i+1)))⟩
  have inj : Function.Injective G := by
    intro x y eq
    have eqF : F x = F y := congrArg Subtype.val eq
    have readval z i : F z (P z i).1 = z i := ((agrees z (i+1)) _ (H z i).2.1).trans (H z i).2.2.1
    have aux i : P x i = P y i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hi : x i = y i := by rw [← readval x i, ← readval y i, eqF, ih]
        change next i (P x i) (x i) = next i (P y i) (y i)
        rw [ih, hi]
    funext i
    rw [← readval x i, ← readval y i, eqF, aux i]
  have eq := le_antisymm (Cardinal.mk_set_le (⋂ i, C i)) (Cardinal.mk_le_of_injective inj)
  simpa [Cardinal.mk_arrow, Cardinal.aleph0_power_aleph0] using eq
