import OMAStatements.S_mo_38211
import Mathlib


open OMA.S_mo_38211

theorem OMA.solution : type_of% @OMA.S_mo_38211.main := by
  let p : ℕ → ℕ × ℕ := fun n => Nat.rec (3, 1) (fun _ q => (3 * q.1 + 8 * q.2, q.1 + 3 * q.2)) n
  have hp0 : p 0 = (3, 1) := rfl
  have hps : ∀ n, p (n + 1) = (3 * (p n).1 + 8 * (p n).2, (p n).1 + 3 * (p n).2) := by
    intro n
    rfl
  have hnorm : ∀ n, (p n).1 ^ 2 = 8 * (p n).2 ^ 2 + 1 := by
    intro n
    induction n with
    | zero =>
        norm_num [hp0]
    | succ n ih =>
        rw [hps n]
        dsimp
        nlinarith [ih]
  have hk : ∀ n, (p n).2 ≥ n + 1 := by
    intro n
    induction n with
    | zero =>
        norm_num [hp0]
    | succ n ih =>
        rw [hps n]
        dsimp
        omega
  apply Set.infinite_of_forall_exists_gt
  intro a
  let m := a + 1
  let k := (p m).2
  let n := 8 * k ^ 2
  refine ⟨n, ?_, ?_⟩
  · have h1 : IsSumTwoSquares n := by
      dsimp [n, k]
      refine ⟨2 * (p m).2, 2 * (p m).2, ?_⟩
      ring
    have h2 : IsSumTwoSquares (n + 1) := by
      dsimp [n, k]
      refine ⟨(p m).1, 0, ?_⟩
      rw [hnorm m]
      simp
    have h3 : IsSumTwoSquares (n + 2) := by
      dsimp [n, k]
      have hk1 : 1 ≤ (p m).2 := by
        have := hk m
        omega
      refine ⟨2 * (p m).2 - 1, 2 * (p m).2 + 1, ?_⟩
      have hsub : 2 * (p m).2 - 1 + 1 = 2 * (p m).2 := Nat.sub_add_cancel (by omega)
      nlinarith [hsub]
    exact ⟨h1, h2, h3⟩
  · have hkge : k ≥ m + 1 := hk m
    have hkgt : a < k := by
      dsimp [m] at hkge
      omega
    have hk1 : 1 ≤ k := by omega
    have hk_le : k ≤ 8 * k ^ 2 := by nlinarith [hk1]
    dsimp [n]
    omega
