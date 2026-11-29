import FormalConjectures.ErdosProblems.«770»

/-! Primes `p ≡ -1 (mod 8 K!)` make `1..K` quadratic residues mod `p`, forcing `h((p-1)/2) > K`. -/

open Erdos770 Finset

theorem OMA.solution : type_of% @Erdos770.erdos_770.variants.odd_h_unbounded := by
  intro a
  let K := a + 2
  have : NeZero (8 * K.factorial) := ⟨by positivity⟩
  obtain ⟨p, hpK, hp, hpa⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 8 * K.factorial) isUnit_one.neg K
  have := Fact.mk hp
  have hdvd : 8 * K.factorial ∣ p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hpa]; ring
  have h8 : 8 ∣ p + 1 := dvd_trans ⟨_, rfl⟩ hdvd
  let n := p / 2
  have hpO : Odd p := Nat.odd_iff.2 (by omega)
  have hj2 : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two hpO, ZMod.χ₈_nat_mod_eight, show p % 8 = 7 by omega]; decide
  have hj (i : ℕ) : 0 < i → i ≤ K → jacobiSym (i : ℤ) p = 1 := by
    induction i using Nat.strong_induction_on with | h i ih =>
    intro h0 hK
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ho
    · rw [show ((j + j : ℕ) : ℤ) = 2 * j by omega, jacobiSym.mul_left, hj2,
        ih j (by omega) (by omega) (by omega), one_mul]
    · have hm : (-1 : ℤ) ≡ p [ZMOD i] := Int.modEq_iff_dvd.2 <| by
        simpa [sub_neg_eq_add] using Int.natCast_dvd_natCast.2
          ((Nat.dvd_factorial h0 hK).trans ((dvd_mul_left _ _).trans hdvd))
      rw [jacobiSym.quadratic_reciprocity' ho hpO, jacobiSym.mod_left' hm.symm,
        ← show qrSign p i = jacobiSym (-1) i by
          rw [qrSign, ZMod.χ₄_nat_three_mod_four (by omega)], ← sq]
      exact qrSign.sq_eq_one hpO ho
  let M := 2 ^ n - 1
  have hM : 2 < M := by
    have := Nat.pow_le_pow_right zero_lt_two (i := 3) (by omega : 3 ≤ n); omega
  let g (m : ℕ) := ((Icc 2 m).image fun i => i ^ n - 1).gcd id
  have hmem : (M : ℕ∞) ∈ {m : ℕ∞ | 2 < m ∧ g m.toNat = 1} := by
    refine ⟨by exact_mod_cast hM, Nat.dvd_one.1 ?_⟩
    have d2 : g M ∣ 2 ^ n - 1 := gcd_dvd (mem_image_of_mem _ (mem_Icc.2 ⟨le_rfl, hM.le⟩))
    have dM : g M ∣ M ^ n - 1 := gcd_dvd (mem_image_of_mem _ (mem_Icc.2 ⟨hM.le, le_rfl⟩))
    have : 1 ≤ M ^ n := Nat.one_le_pow n M (by omega)
    exact (show M ^ n - (M ^ n - 1) = 1 by omega) ▸ Nat.dvd_sub (dvd_pow d2 (by omega)) dM
  have hge : ((K + 1 : ℕ) : ℕ∞) ≤ h n := le_sInf fun x ⟨_, hg⟩ => by
    induction x using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      by_contra hk; rw [Nat.cast_le] at hk
      have hpG : p ∣ g k := dvd_gcd fun b hb => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
        rw [mem_Icc] at hi
        have eq := legendreSym.eq_pow p i
        rw [jacobiSym.legendreSym.to_jacobiSym, hj i (by omega) (by omega)] at eq
        rw [id, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
        push_cast; simpa [n] using sub_eq_zero.2 eq.symm
      exact hp.one_lt.ne' (Nat.dvd_one.1 (hg ▸ hpG))
  have hne : h n ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top M) (sInf_le hmem)
  refine ⟨(h n).toNat, ⟨h n, ⟨n, Nat.odd_iff.2 (by omega), rfl⟩, rfl⟩, ?_⟩
  rw [← ENat.natCast_toNat hne, Nat.cast_le] at hge; omega
