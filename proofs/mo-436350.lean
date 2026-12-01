import OMAStatements.S_mo_436350
import Mathlib
open OMA.S_mo_436350
theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro a b hd hn hp
  classical
  let s := a ∪ b
  let N := ∏ p ∈ s, p
  have hN : 0 < N := Finset.prod_pos (fun p h => (hp p h).1.pos)
  have co : (↑s : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp' q hq' hne
    exact (Nat.coprime_primes (hp p hp').1 (hp q hq').1).mpr hne
  let tab (t : Finset ℕ) (k : Key t) : Fin N :=
    ⟨(Nat.chineseRemainderOfFinset (fun p => if h : p ∈ t then (k ⟨p,h⟩).val else 0) id s (fun p h => (hp p h).1.ne_zero) co).val % N, Nat.mod_lt _ hN⟩
  have spec (t : Finset ℕ) (k : Key t) (p : ℕ) (h : p ∈ s) :
      (tab t k).val ≡ (if h : p ∈ t then (k ⟨p,h⟩).val else 0) [MOD p] := by
    have d : p ∣ N := Finset.dvd_prod_of_mem id h
    dsimp only [tab]
    exact ((Nat.mod_modEq _ N).of_dvd d).trans ((Nat.chineseRemainderOfFinset _ id s _ co).property p h)
  refine ⟨tab a, tab b, ?_⟩
  intro z hz
  dsimp only
  let ka := key a (fun p h => (hp p (Finset.mem_union_left _ h)).1.pos) z
  let kb := key b (fun p h => (hp p (Finset.mem_union_right _ h)).1.pos) z
  let x := (tab a ka).val
  let y := (tab b kb).val
  change 2*z < N ↔ 2*(x+y) < N ∨ (N ≤ x+y ∧ 2*(x+y) < 3*N)
  have hall (p) (h : p ∈ s) : x+y ≡ z [MOD p] := by
    have eq := (spec a ka p h).add (spec b kb p h)
    rcases Finset.mem_union.mp h with ha | hb
    · have hb := Finset.disjoint_left.mp hd ha
      simpa [x,y,ha,hb,ka,key,Nat.ModEq] using eq
    · have ha := Finset.disjoint_right.mp hd hb
      simpa [x,y,ha,hb,kb,key,Nat.ModEq] using eq
  have eq : x+y ≡ z [MOD N] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [show (N : ℤ) = ∏ p ∈ s, (p : ℤ) by simp [N]]
    apply Finset.prod_dvd_of_coprime
    · intro p hp' q hq' hne
      exact_mod_cast (co hp' hq' hne).isCoprime
    · intro p h
      exact Nat.modEq_iff_dvd.mp (hall p h)
  change (x+y)%N = z%N at eq
  rw [Nat.mod_eq_of_lt hz] at eq
  have hx : x < N := (tab a ka).isLt
  have hy : y < N := (tab b kb).isLt
  by_cases h : x+y < N
  · rw [Nat.mod_eq_of_lt h] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : N ≤ x+y), Nat.mod_eq_of_lt (by omega)] at eq
    omega
