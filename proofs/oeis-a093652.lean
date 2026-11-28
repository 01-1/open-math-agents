import OMAStatements.S_oeis_a093652
import Mathlib

namespace LTS_A093652

open OMA.S_oeis_a093652

def Invariant (p : ℤ × ℤ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ 4*p.1 < 7*p.2 ∧ 3*p.2 ≤ 4*p.1

theorem single (p : ℤ × ℤ) (h : Invariant p) : step p = (p.1+p.2,p.2) := by
  obtain ⟨_,_,hs,_⟩ := h
  unfold step
  rw [if_neg (by omega)]

theorem double (p : ℤ × ℤ) (h : Invariant p) :
    step (step p) = (2*p.1+3*p.2,p.1+2*p.2) := by
  rw [single p h]
  obtain ⟨_,_,_,hs⟩ := h
  unfold step
  simp only [Prod.fst, Prod.snd]
  rw [if_pos (by omega)]
  apply Prod.ext <;> simp <;> ring

def E (n : ℕ) : ℤ × ℤ := state (2*n)

theorem even_inv (n : ℕ) : Invariant (E n) := by
  induction n with
  | zero => norm_num [E,state,Invariant]
  | succ n ih =>
      unfold E at ih ⊢
      rw [show 2*(n+1)=2*n+2 by omega, state, state, double _ ih]
      obtain ⟨hx,hy,h1,h2⟩ := ih
      unfold Invariant
      dsimp
      omega

theorem even_step (n : ℕ) : E (n+1) = (2*(E n).1+3*(E n).2,(E n).1+2*(E n).2) := by
  have h := even_inv n
  unfold E at h ⊢
  rw [show 2*(n+1)=2*n+2 by omega, state, state, double _ h]

theorem odd_first (n : ℕ) : (state (2*n+1)).1 = (E n).1+(E n).2 := by
  have h := even_inv n
  unfold E at h ⊢
  rw [state, single _ h]

theorem vector_rec (n : ℕ) : E (n+2) =
    (4*(E (n+1)).1-(E n).1,4*(E (n+1)).2-(E n).2) := by
  rw [even_step (n+1), even_step n]
  apply Prod.ext <;> simp <;> ring

theorem first_rec (n : ℕ) : (state (n+4)).1 =
    4*(state (n+2)).1-(state n).1 := by
  let m := n/2
  by_cases h : n%2=0
  · rw [show n=2*m by dsimp [m]; omega, show 2*m+4=2*(m+2) by omega,
      show 2*m+2=2*(m+1) by omega]
    exact congrArg Prod.fst (vector_rec m)
  · rw [show n=2*m+1 by dsimp [m]; omega, show 2*m+1+4=2*(m+2)+1 by omega,
      show 2*m+1+2=2*(m+1)+1 by omega, odd_first (m+2), odd_first (m+1), odd_first m]
    have h1 := congrArg Prod.fst (vector_rec m)
    have h2 := congrArg Prod.snd (vector_rec m)
    dsimp at h1 h2
    linarith

theorem sequence (n : ℕ) : bZero n = (state n).1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | _ | _ | _ | n
      · decide
      · decide
      · decide
      · decide
      · rw [bZero, first_rec, ih (n+2) (by omega), ih n (by omega)]

end LTS_A093652

open OMA.S_oeis_a093652 in
theorem OMA.solution : type_of% @OMA.S_oeis_a093652.main := by
  intro n _
  exact LTS_A093652.sequence (n-1)
