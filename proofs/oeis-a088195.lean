import OMAStatements.S_oeis_a088195

/-!
Disproof of the conjunction stated for OEIS A088195 (Adorjan).
Counterexample: the consecutive primes q = 574003 and p = 574031.
The largest quadratic residue modulo q is 574001 and modulo p it is 574000, so the first
difference is -1, while p - 574000 = 31 is not 7. The non-residues are certified with Euler's
criterion, evaluated in the kernel.
-/
namespace OMAx
open OMA.S_oeis_a088195

theorem nonsq (p a : ℕ) [hp : Fact p.Prime] (h2 : 2 < p) (h : a ^ (p / 2) % p = p - 1) :
    ¬ IsSquare ((a : ℕ) : ZMod p) := by
  intro hs
  by_cases ha : ((a : ℕ) : ZMod p) = 0
  · have : ((a ^ (p / 2) : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, ha, Nat.cast_zero, zero_pow (by omega : p / 2 ≠ 0)]
    rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod] at this
    omega
  · have h1 := (ZMod.euler_criterion p ha).mp hs
    have : ((a ^ (p / 2) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, h1, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)] at this
    omega

theorem sqA : IsSquare ((574000 : ℕ) : ZMod 574031) := ⟨282179, by decide +kernel⟩
theorem sqB : IsSquare ((574001 : ℕ) : ZMod 574003) := ⟨203522, by decide +kernel⟩
theorem powsA : ∀ a ∈ Finset.Icc 574001 574030, a ^ (574031 / 2) % 574031 = 574031 - 1 := by decide +kernel
theorem powsB : 574002 ^ (574003 / 2) % 574003 = 574003 - 1 := by decide +kernel

theorem mem_aux (p a : ℕ) (inst : DecidablePred fun a : ℕ => IsSquare (a : ZMod p)) :
    a ∈ @Finset.filter _ (fun a : ℕ => IsSquare (a : ZMod p)) inst (Finset.range p) ↔
      a < p ∧ IsSquare (a : ZMod p) := by
  rw [Finset.mem_filter, Finset.mem_range]

theorem lrA : largestResidue 574031 = 574000 := by
  have : Fact (Nat.Prime 574031) := ⟨by norm_num⟩
  unfold largestResidue
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    rw [mem_aux] at ha
    by_contra hc
    have hm : a ∈ Finset.Icc 574001 574030 := Finset.mem_Icc.mpr ⟨by have : 574000 < a := Nat.lt_of_not_le hc; omega, by omega⟩
    exact nonsq 574031 a (by norm_num) (powsA a hm) ha.2
  · exact Finset.le_sup (f := id) ((mem_aux _ _ _).mpr ⟨by norm_num, sqA⟩)

theorem lrB : largestResidue 574003 = 574001 := by
  have : Fact (Nat.Prime 574003) := ⟨by norm_num⟩
  unfold largestResidue
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    rw [mem_aux] at ha
    by_contra hc
    have hm : a = 574002 := by have : 574001 < a := Nat.lt_of_not_le hc; omega
    subst hm
    exact nonsq 574003 574002 (by norm_num) powsB ha.2
  · exact Finset.le_sup (f := id) ((mem_aux _ _ _).mpr ⟨by norm_num, sqB⟩)

theorem gap : ∀ r : ℕ, 574003 < r → r < 574031 → ¬ r.Prime := by
  intro r h1 h2
  interval_cases r <;> norm_num

end OMAx

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088195.main) := by
  intro h
  have h1 := (h 574003 574031 (by norm_num) (by norm_num) (by norm_num) OMAx.gap
    (by rw [OMAx.lrA, OMAx.lrB]; norm_num)).1
  rw [OMAx.lrA, OMAx.lrB] at h1
  have := h1 (by norm_num)
  omega
