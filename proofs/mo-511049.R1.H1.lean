import OMAReductions.R_mo_511049_R1

/-!
# The even case of MO 511049

Let `m = 2s + 2` be even, `x = 2m - 1 = 4s + 3` and `q = 8m^2 - 8m + 1 = 2x^2 - 1`, a prime.
Suppose `q ∣ 2^m - 1`. Working in `ZMod q`:

* `2 x^2 = 1`, hence `x^(2m) * 2^m = (2 x^2)^m = 1`, and with `2^m = 1` we get `x^(2m) = 1`.
* `q / 2 = 2m (2m - 2) = (2m)(4s + 2)`, so `x^(q/2) = 1`. By Euler's criterion
  (`legendreSym.eq_pow`) the Legendre symbol `(x / q)` is `1` modulo `q`.
* On the other hand `(x / q) = J(x | q) = J(q | x)` by quadratic reciprocity for the Jacobi
  symbol (`q ≡ 1 mod 4`), `J(q | x) = J(-1 | x)` since `q ≡ -1 mod x`, and
  `J(-1 | x) = χ₄(x) = -1` since `x ≡ 3 mod 4`.
* So `-1 = 1` in `ZMod q`, i.e. `2 = 0`, contradicting `2 x^2 = 1`.
-/

namespace OMAProof.MO511049

theorem key (s : ℕ) (hq : (32 * s ^ 2 + 48 * s + 17).Prime)
    (h2m : (2 : ZMod (32 * s ^ 2 + 48 * s + 17)) ^ (2 * s + 2) = 1) : False := by
  set q := 32 * s ^ 2 + 48 * s + 17 with hqdef
  have := Fact.mk hq
  set x : ℕ := 4 * s + 3 with hxdef
  have h2x : (2 : ZMod q) * (x : ZMod q) ^ 2 = 1 := by
    have hn : 2 * x ^ 2 = q + 1 := by rw [hqdef, hxdef]; ring
    have e : (2 : ZMod q) * (x : ZMod q) ^ 2 = ((q : ℕ) : ZMod q) + 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod q) hn
      push_cast at this
      exact this
    rw [e, ZMod.natCast_self, zero_add]
  have hx2m : (x : ZMod q) ^ (2 * (2 * s + 2)) = 1 := by
    have e : ((2 : ZMod q) * (x : ZMod q) ^ 2) ^ (2 * s + 2)
        = (2 : ZMod q) ^ (2 * s + 2) * (x : ZMod q) ^ (2 * (2 * s + 2)) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 (2 * s + 2)]
    rw [h2x, one_pow, h2m, one_mul] at e
    exact e.symm
  have hdiv : q / 2 = 2 * (2 * s + 2) * (4 * s + 2) := by
    have e : 2 * (2 * s + 2) * (4 * s + 2) = 16 * s ^ 2 + 24 * s + 8 := by ring
    rw [e, hqdef]; omega
  have hpow : (x : ZMod q) ^ (q / 2) = 1 := by
    rw [hdiv, pow_mul, hx2m, one_pow]
  have hleg : ((legendreSym q (x : ℤ) : ℤ) : ZMod q) = 1 := by
    rw [legendreSym.eq_pow]; push_cast; exact hpow
  have hxodd : Odd x := ⟨2 * s + 1, by rw [hxdef]; ring⟩
  have hq4 : q % 4 = 1 := by rw [hqdef]; omega
  have hmod : ((q : ℕ) : ℤ) % ((x : ℕ) : ℤ) = (-1) % ((x : ℕ) : ℤ) := by
    have e : ((q : ℕ) : ℤ) = -1 + ((x : ℕ) : ℤ) * (2 * (x : ℤ)) := by
      rw [hqdef, hxdef]; push_cast; ring
    rw [e, Int.add_mul_emod_self_left]
  have hJ : legendreSym q (x : ℤ) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hxodd,
      jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hxodd,
      ZMod.χ₄_nat_three_mod_four (by rw [hxdef]; omega)]
  rw [hJ] at hleg
  push_cast at hleg
  have h20 : (2 : ZMod q) = 0 := by linear_combination -hleg
  rw [h20, zero_mul] at h2x
  exact zero_ne_one h2x

end OMAProof.MO511049

theorem OMA.solution : OMA.R_mo_511049_R1.H1 := by
  intro m hm he hq hd
  obtain ⟨r, rfl⟩ := he
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have e1 : 8 * (s + 1 + (s + 1)) ^ 2 = 32 * s ^ 2 + 48 * s + 16 + 8 * (s + 1 + (s + 1)) := by
    ring
  have hqe : 8 * (s + 1 + (s + 1)) ^ 2 - 8 * (s + 1 + (s + 1)) + 1 = 32 * s ^ 2 + 48 * s + 17 := by
    omega
  rw [hqe] at hq hd
  have hm2 : s + 1 + (s + 1) = 2 * s + 2 := by ring
  rw [hm2] at hd
  apply OMAProof.MO511049.key s hq
  have h0 : (((2 ^ (2 * s + 2) - 1 : ℕ)) : ZMod (32 * s ^ 2 + 48 * s + 17)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [Nat.cast_sub Nat.one_le_two_pow] at h0
  push_cast at h0
  exact sub_eq_zero.1 h0
