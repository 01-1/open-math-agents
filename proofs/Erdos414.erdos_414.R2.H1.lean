import OMAReductions.R_Erdos414_erdos_414_R2
import Mathlib

-- Step Erdos414.erdos_414.R2.H1: hypothesis H1 of reduction Erdos414.erdos_414.R2
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R2.H1 := by
  intro hyp
  set f : ℕ → ℕ := fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1) with hf
  have hfh : ∀ x, 0 < x → f x = Erdos414.h x := by
    intro x hx
    simp only [hf, Erdos414.h, Nat.card_divisors hx.ne']
  have hpos : ∀ x, 0 < x → 0 < Erdos414.h x := by
    intro x hx; unfold Erdos414.h; omega
  have hit : ∀ i x, 0 < x → f^[i] x = Erdos414.h^[i] x := by
    intro i
    induction i with
    | zero => intro x _; rfl
    | succ i ih =>
      intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hfh x hx]
      exact ih _ (hpos x hx)
  let Meet : ℕ → ℕ → Prop := fun a b => ∃ i j, Erdos414.h^[i] a = Erdos414.h^[j] b
  have symm : ∀ a b, Meet a b → Meet b a := by
    rintro a b ⟨i, j, e⟩; exact ⟨j, i, e.symm⟩
  have trans : ∀ a b c, Meet a b → Meet b c → Meet a c := by
    rintro a b c ⟨i, j, e1⟩ ⟨k, l, e2⟩
    refine ⟨i + k, j + l, ?_⟩
    calc Erdos414.h^[i + k] a = Erdos414.h^[k] (Erdos414.h^[i] a) := by
            rw [add_comm, Function.iterate_add_apply]
      _ = Erdos414.h^[k] (Erdos414.h^[j] b) := by rw [e1]
      _ = Erdos414.h^[j] (Erdos414.h^[k] b) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      _ = Erdos414.h^[j] (Erdos414.h^[l] c) := by rw [e2]
      _ = Erdos414.h^[j + l] c := by rw [Function.iterate_add_apply]
  have key : ∀ n, 0 < n → Meet n 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · have : n = 1 := by omega
        subst this; exact ⟨0, 0, rfl⟩
      · obtain ⟨m, hm1, hmn, i, j, e⟩ := hyp n h2
        rw [hit i n hn, hit j m hm1] at e
        exact trans n m 1 ⟨i, j, e⟩ (ih m hmn hm1)
  intro m hm n hn
  exact trans m 1 n (key m hm) (symm n 1 (key n hn))
